import FormalConjectures.WrittenOnTheWallII.GraphConjecture180

/-!
# A weak expansion criterion for WOWII 180

A tight family of residual vertices need only have a two-edge connection to
an earlier ordinary odd vertex. For a maximum independent set minimizing the
number of odd vertices, the exchange argument supplies such connections when
odd neighbours shared by residual representatives do not link different layers.
The construction of spanning trees and the strict case are from FC-1 and FC-2.
-/
open SimpleGraph Finset
namespace FC2Weak
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {r : V}
-- Reachability inside S, phrased universally to avoid moving between subtypes.
def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (H : SimpleGraph V), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
    ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y

structure Grows (G : SimpleGraph V) (S U : Finset V) : Prop where
  sub : S ⊆ U
  link : Linked G S
  near : ∀ x ∈ U, x ∉ S → ∃ y ∈ S, G.Adj x y

def Free (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

variable {S U A D : Finset V}

omit [Fintype V] [DecidableEq V] in
lemma start {r : V} (hr : r ∈ U) (hne : ∀ x ∈ U, x ≠ r → G.Adj x r) :
    Grows G {r} U where
  sub := singleton_subset_iff.mpr hr
  link := by
    intro H _ x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  near := fun x hx hx' => ⟨r, mem_singleton_self _, hne x hx (by simpa using hx')⟩

omit [Fintype V] in
lemma Grows.expand (h : Grows G S U) {T W : Finset V}
    (hs : S ⊆ T) (ht : T ⊆ U) (hu : U ⊆ W)
    (hw : ∀ x ∈ W, x ∉ U → ∃ y ∈ T, G.Adj x y) :
    Grows G T W where
  sub := ht.trans hu
  link := by
    intro H he x hx y hy
    have go : ∀ z ∈ T, ∃ t ∈ S, H.Reachable z t := by
      intro z hz
      by_cases hz' : z ∈ S
      · exact ⟨z, hz', .rfl⟩
      obtain ⟨t, hts, hzt⟩ := h.near z (ht hz) hz'
      exact ⟨t, hts, (he z hz t (hs hts) hzt).reachable⟩
    obtain ⟨u, hu', xu⟩ := go x hx
    obtain ⟨v, hv', yv⟩ := go y hy
    exact xu.trans ((h.link H (fun a ha b hb => he a (hs ha) b (hs hb)) u hu' v hv').trans yv.symm)
  near := by
    intro x hx hx'
    by_cases hxu : x ∈ U
    · obtain ⟨y, hy, hxy⟩ := h.near x hxu (mt (@hs x) hx')
      exact ⟨y, hs hy, hxy⟩
    exact hw x hx hxu

omit [Fintype V] in
lemma Grows.step (h : Grows G S U) {x y : V} (hx : x ∈ U) (he : G.Adj x y) :
    Grows G (insert x S) (insert y U) := by
  refine h.expand (subset_insert _ _) (insert_subset hx h.sub) (subset_insert _ _) ?_
  intro z hz hzu
  rw [(mem_insert.mp hz).resolve_right hzu]
  exact ⟨x, mem_insert_self _ _, he.symm⟩

lemma Grows.finish (h : Grows G S U) {T : Finset V}
    (hT : T ⊆ U \ S) (hout : ∀ x ∉ U, ∃ y ∈ U \ T, G.Adj x y) :
    Grows G (U \ T) univ := by
  refine h.expand ?_ sdiff_subset (subset_univ _) (fun x _ => hout x)
  intro x hx
  exact mem_sdiff.mpr ⟨h.sub hx, fun ht => (mem_sdiff.mp (hT ht)).2 hx⟩

omit [DecidableEq V] in
lemma from_tree [DecidableRel G.Adj] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hle : T ≤ G) (ht : T.IsTree) (hleaves : ∀ x ∈ S, T.degree x = 1) :
    (S.card : ℝ) ≤ Ls G := by
  classical
  let R := toSubgraph T hle
  have hr : R.IsSpanning := toSubgraph.isSpanning T hle
  have htr : R.coe.IsTree := (R.spanningCoeEquivCoeOfSpanning hr).isTree_iff.mp ht
  let F (J : G.Subgraph) := J.verts.toFinset.filter fun x => J.degree x = 1
  have hsub : S ⊆ F R := by
    intro x hx
    refine mem_filter.mpr ⟨Set.mem_toFinset.mpr (hr x), ?_⟩
    exact (degree_toSubgraph G T hle).trans (hleaves x hx)
  refine le_trans (b := ((F R).card : ℝ)) (by exact_mod_cast card_le_card hsub) ?_
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro z ⟨J, _, rfl⟩
    change ((F J).card : ℝ) ≤ _
    exact_mod_cast (F J).card_le_univ
  · exact ⟨R, ⟨hr, htr⟩, rfl⟩

/-- Retain all edges within the core, but only one incident edge at each
outside vertex. Any spanning tree in that graph keeps those leaves. -/
lemma Grows.leaves [Nontrivial V] [DecidableRel G.Adj] (h : Grows G S univ) :
    ((Sᶜ.card : ℕ) : ℝ) ≤ Ls G := by
  classical
  have near (x : V) : ∃ y ∈ S, x = y ∨ G.Adj x y := by
    by_cases hx : x ∈ S
    · exact ⟨x, hx, Or.inl rfl⟩
    obtain ⟨y, hy, hxy⟩ := h.near x (mem_univ _) hx
    exact ⟨y, hy, Or.inr hxy⟩
  choose f hf he using near
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧
        ((x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ f x = y) ∨ (y ∉ S ∧ f y = x))
    symm := by
      constructor
      intro x y he'
      exact ⟨he'.1.symm, by rcases he'.2 with h | h | h <;> tauto⟩
    loopless := ⟨fun _ h' => h'.1.ne rfl⟩ }
  have le : H ≤ G := fun _ _ he' => he'.1
  have go (x : V) : H.Reachable x (f x) := by
    by_cases hx : x ∈ S
    · exact h.link H (fun _ hu _ hv he' => ⟨he', Or.inl ⟨hu, hv⟩⟩) x hx _ (hf x)
    have hne : x ≠ f x := fun e => hx (e.symm ▸ hf x)
    exact Adj.reachable (G := H) ⟨(he x).resolve_left hne, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
  have hc : H.Connected := by
    refine ⟨fun x y => (go x).trans (Reachable.trans ?_ (go y).symm)⟩
    exact h.link H (fun _ hu _ hv he' => ⟨he', Or.inl ⟨hu, hv⟩⟩) _ (hf x) _ (hf y)
  obtain ⟨T, ht, tree⟩ := hc.exists_isTree_le
  refine from_tree (ht.trans le) tree ?_
  intro x hx
  have hx' := mem_compl.mp hx
  have hy : ∀ y, T.Adj x y → y = f x := by
    intro y hxy
    rcases (ht hxy).2 with hm | hm | hm
    · exact (hx' hm.1).elim
    · exact hm.2.symm
    · exact (hx' (hm.2 ▸ hf y)).elim
  obtain ⟨z, hz⟩ := (mem_support T).mp (by rw [tree.connected.preconnected.support_eq_univ]; trivial :
    x ∈ T.support)
  exact degree_eq_one_iff_existsUnique_adj.mpr ⟨z, hz, fun y hxy => (hy y hxy).trans (hy z hz).symm⟩

lemma bipartite (ha : Free G A) (hd : Free G D) (hs : D ⊆ Aᶜ) :
    ((A.card + D.card : ℕ) : ℝ) ≤ b G := by
  have hdis : Disjoint A D := disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hs hy)) hx
  unfold b
  rw [← card_union_of_disjoint hdis]
  norm_cast
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  refine ⟨A ∪ D, (induce_isBipartite_iff_exists_coloring _ _).mpr ?_, rfl⟩
  refine ⟨fun x => if x ∈ A then 0 else 1, ?_⟩
  intro x hx y hy hxy
  by_cases hxa : x ∈ A <;> by_cases hya : y ∈ A
  · exact (ha x hxa y hya hxy).elim
  · simp [hxa, hya]
  · simp [hxa, hya]
  exact (hd x ((mem_union.mp hx).resolve_left hxa) y ((mem_union.mp hy).resolve_left hya) hxy).elim

omit [DecidableEq V] in
lemma enlarge {P : Finset V → Prop} (he : ∃ U, P U) :
    ∃ U, P U ∧ ∀ W, P W → W.card ≤ U.card := by
  classical
  obtain ⟨W, hw⟩ := he
  let z := univ.filter P
  obtain ⟨U, hu, hm⟩ := exists_max_image z card ⟨W, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

omit [Fintype V] in
lemma Free.add (h : Free G D) {y : V} (hn : ∀ x ∈ D, ¬ G.Adj x y) :
    Free G (insert y D) := by
  intro u hu v hv
  rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
  · rw [h1, h2]; exact G.irrefl
  · rw [h1]; exact fun he => hn v h2 he.symm
  · rw [h2]; exact hn u h1
  · exact h u h1 v h2


omit [Fintype V] in
lemma Linked.extend (h : Linked G S) {x z : V} (hx : x ∈ S) (hxz : G.Adj x z) :
    Linked G (insert z S) := by
  have ht : Grows G S S := ⟨Subset.rfl, h, fun _ ha hb => (hb ha).elim⟩
  have hg : Grows G S (insert z S) := by
    refine ht.expand Subset.rfl Subset.rfl (subset_insert _ _) ?_
    intro u hu hu'
    rw [(mem_insert.mp hu).resolve_right hu']
    exact ⟨x, hx, hxz.symm⟩
  exact (hg.expand (subset_insert _ _) Subset.rfl Subset.rfl
    (fun _ hm hn => (hn hm).elim)).link

omit [Fintype V] [DecidableEq V] in
lemma descend (hc : G.Connected) {x : V} (hne : x ≠ r) :
    ∃ z, G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h p =>
    refine ⟨z, h, ?_⟩
    rw [dist_comm, dist_comm (u := r) (v := z)]
    have hl := dist_le p
    have hu := hc.dist_triangle (u := x) (v := z) (w := r)
    rw [dist_eq_one_iff_adj.mpr h] at hu
    rw [Walk.length_cons] at hp
    omega

omit [Fintype V] [DecidableEq V] in
def Child (G : SimpleGraph V) (r x : V) : Prop :=
  ∃ z, G.Adj x z ∧ G.dist r z = G.dist r x + 1

noncomputable def oddSet (G : SimpleGraph V) (r : V) : Finset V :=
  (univ.filter fun x => Even (G.dist r x))ᶜ

lemma odd_iff (x : V) : x ∈ oddSet G r ↔ G.dist r x % 2 = 1 := by
  simp only [oddSet, mem_compl, mem_filter, mem_univ, true_and, Nat.even_iff]
  omega

lemma parent (hc : G.Connected) {x : V} (hx : x ∈ oddSet G r) :
    ∃ z ∉ oddSet G r, G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  have hx' := (odd_iff _).mp hx
  obtain ⟨z, he, hd⟩ := descend hc (r := r) (x := x)
    (fun e => by rw [e, dist_self] at hx'; omega)
  exact ⟨z, by rw [odd_iff]; omega, he, hd⟩

lemma oddParent (hc : G.Connected) {x : V} (hx : x ∉ oddSet G r) (hn : x ≠ r) :
    ∃ z ∈ oddSet G r, Child G r z ∧ G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  rw [odd_iff] at hx
  obtain ⟨z, he, hd⟩ := descend hc hn
  exact ⟨z, by rw [odd_iff]; omega, ⟨x, he.symm, hd⟩, he, hd⟩


variable {B C Y T R : Finset V}

omit [Fintype V] in
lemma Linked.glue (h : Linked G S) (h' : Linked G R) {x z : V}
    (hx : x ∈ S) (hz : z ∈ R) (he : G.Adj x z) : Linked G (S ∪ R) := by
  intro H hh u hu v hv
  have path (w : V) (hw : w ∈ S ∪ R) : H.Reachable w x := by
    rcases mem_union.mp hw with hs | hr
    · exact h H (fun _ ha _ hb => hh _ (mem_union_left _ ha) _ (mem_union_left _ hb)) _ hs _ hx
    · exact (h' H (fun _ ha _ hb => hh _ (mem_union_right _ ha) _ (mem_union_right _ hb))
        _ hr _ hz).trans (hh _ (mem_union_left _ hx) _ (mem_union_right _ hz) he).reachable.symm
  exact (path _ hu).trans (path _ hv).symm

def Near (G : SimpleGraph V) (S : Finset V) (x : V) : Prop :=
  x ∈ S ∨ ∃ s ∈ S, G.Adj s x

omit [Fintype V] in
lemma Linked.add (h : Linked G S) {x : V} (hx : Near G S x) :
    Linked G (insert x S) := by
  rcases hx with hx | ⟨s, hs, hsx⟩
  · rwa [insert_eq_of_mem hx]
  · exact h.extend hs hsx

open scoped Classical in
noncomputable def nb (G : SimpleGraph V) (B T : Finset V) :=
  B.filter (fun x => ∃ t ∈ T, G.Adj x t)

omit [Fintype V] [DecidableEq V] in
lemma mem_nb {x : V} : x ∈ nb G B T ↔ x ∈ B ∧ ∃ t ∈ T, G.Adj x t := by
  classical
  exact mem_filter

def Closed (G : SimpleGraph V) (B Y U : Finset V) : Prop :=
  U ⊆ Y ∧ ∀ x ∈ nb G B U, ∀ y ∈ Y, G.Adj x y → y ∈ U

omit [Fintype V] in
lemma Closed.join (h : Closed G B Y U) (h' : Closed G B Y T) :
    Closed G B Y (U ∪ T) := by
  refine ⟨union_subset h.1 h'.1, ?_⟩
  intro x hx y hy he
  obtain ⟨hb, z, hz, hxz⟩ := mem_nb.mp hx
  rcases mem_union.mp hz with hu | ht
  · exact mem_union_left _ (h.2 _ (mem_nb.mpr ⟨hb, _, hu, hxz⟩) _ hy he)
  · exact mem_union_right _ (h'.2 _ (mem_nb.mpr ⟨hb, _, ht, hxz⟩) _ hy he)

omit [Fintype V] [DecidableEq V] in
lemma Closed.nb_disjoint (h : Closed G B Y U) (ht : T ⊆ Y) (hd : Disjoint U T) :
    Disjoint (nb G B U) (nb G B T) := by
  rw [Finset.disjoint_left]
  intro x hx hx'
  obtain ⟨_, y, hy, he⟩ := mem_nb.mp hx'
  exact disjoint_left.mp hd (h.2 _ hx _ (ht hy) he) hy

omit [Fintype V] in
lemma nb_union (G : SimpleGraph V) (B U T : Finset V) :
    nb G B (U ∪ T) = nb G B U ∪ nb G B T := by
  ext x
  simp only [mem_nb, mem_union]
  grind

lemma cluster {y : V} (hy : y ∈ Y) (hu : Closed G B Y U) (hn : y ∉ U) :
    ∃ T R : Finset V, y ∈ T ∧ T ⊆ R ∧ Closed G B Y T ∧ Disjoint U T ∧
      Linked G R ∧ R.card + 1 ≤ 2 * T.card := by
  let P (T : Finset V) := y ∈ T ∧ T ⊆ Y ∧ Disjoint U T ∧
    ∃ R : Finset V, T ⊆ R ∧ Linked G R ∧ R.card + 1 ≤ 2 * T.card
  have hp : P {y} := by
    refine ⟨mem_singleton_self _, singleton_subset_iff.mpr hy, disjoint_singleton_right.mpr hn,
      {y}, Subset.rfl, ?_, by simp⟩
    exact (start (G := G) (mem_singleton_self y) (fun _ h he => (he (mem_singleton.mp h)).elim)).link
  obtain ⟨T, ⟨hyt, ht, hd, R, htr, hl, hsz⟩, hm⟩ := enlarge (P := P) ⟨_, hp⟩
  refine ⟨T, R, hyt, htr, ⟨ht, ?_⟩, hd, hl, hsz⟩
  intro x hx z hz hxz
  by_contra hnz
  obtain ⟨hb, w, hw, hxw⟩ := mem_nb.mp hx
  have hzu : z ∉ U := fun h =>
    disjoint_left.mp hd (hu.2 x (mem_nb.mpr ⟨hb, z, h, hxz⟩) w (ht hw) hxw) hw
  have hnew : P (insert z T) := by
    refine ⟨mem_insert_of_mem hyt, insert_subset hz ht, disjoint_insert_right.mpr ⟨hzu, hd⟩,
      insert z (insert x R), insert_subset (mem_insert_self _ _)
        (htr.trans ((subset_insert _ _).trans (subset_insert _ _))),
      (hl.extend (htr hw) hxw.symm).extend (mem_insert_self _ _) hxz, ?_⟩
    have := card_insert_le z (insert x R)
    have := card_insert_le x R
    rw [card_insert_of_notMem hnz]
    omega
  exact (not_lt.mpr (hm _ hnew)) (card_lt_card (ssubset_insert hnz))

def Expands (G : SimpleGraph V) (B Y : Finset V) : Prop :=
  ∀ T, Closed G B Y T → T.Nonempty → T.card ≤ (nb G B T).card

/-- Only tight closed families require a shorter attachment to the old part. -/
def Anchored (G : SimpleGraph V) (r : V) (C B Y : Finset V) : Prop :=
  ∀ (T : Finset V), Closed G B Y T → T.card = (nb G B T).card →
    ∀ y ∈ T, y ≠ r →
    ∃ t ∈ T, ∃ c ∈ C, G.dist r c < G.dist r y ∧ ∃ z, G.Adj c z ∧ G.Adj z t

/-- U is the part of Y reached so far. The second independent set will be D ∪ Y. -/
structure Stage (G : SimpleGraph V) (C B Y S U : Finset V) : Prop where
  linked : Linked G S
  sub : U ⊆ S
  closed : Closed G B Y U
  pays : ∃ D ⊆ S ∩ C, Free G D ∧ (∀ d ∈ D, ∀ y ∈ Y, ¬ G.Adj d y) ∧
    S.card + 1 ≤ (S ∩ C).card + U.card + (nb G B U).card + D.card

omit [Fintype V] [DecidableEq V] in
lemma closed_empty (G : SimpleGraph V) (B Y : Finset V) : Closed G B Y ∅ :=
  ⟨empty_subset _, fun _ h => by simp [mem_nb] at h⟩

omit [Fintype V] in
lemma start_c (G : SimpleGraph V) (B : Finset V) {c : V} (hc : c ∈ C)
    (hy : ∀ y ∈ Y, ¬ G.Adj c y) : Stage G C B Y {c} ∅ := by
  refine ⟨(start (G := G) (mem_singleton_self c)
    (fun _ h he => (he (mem_singleton.mp h)).elim)).link,
    empty_subset _, closed_empty _ _ _, {c}, singleton_subset_iff.mpr
      (mem_inter.mpr ⟨mem_singleton_self _, hc⟩), ?_, ?_, ?_⟩
  · intro x hx z hz
    rw [mem_singleton.mp hx, mem_singleton.mp hz]
    exact G.irrefl
  · intro d hd
    rw [mem_singleton.mp hd]
    exact hy
  · simp [hc]

lemma start_y (C : Finset V) (hex : Expands G B Y) {y : V} (hy : y ∈ Y) :
    ∃ S U, Stage G C B Y S U ∧ y ∈ S := by
  obtain ⟨T, R, ht, hr, hcl, _, hl, hsz⟩ := cluster hy
    (closed_empty G B Y) (notMem_empty _)
  refine ⟨R, T, ⟨hl, hr, hcl, ∅, empty_subset _, ?_, ?_, ?_⟩, hr ht⟩
  · simp [Free]
  · simp
  · have := hex T hcl ⟨_, ht⟩
    omega

omit [Fintype V] in
lemma Stage.add_c (h : Stage G C B Y S U) {c : V} (hc : c ∈ C)
    (ht : Near G S c ∨ ∃ x, Near G S x ∧ G.Adj x c)
    (hy : ∀ y ∈ Y, G.Adj c y → y ∈ S) :
    ∃ S', S ⊆ S' ∧ c ∈ S' ∧ Stage G C B Y S' U := by
  obtain ⟨D, hd, hf, hdy, hsize⟩ := h.pays
  by_cases hn : c ∈ S
  · exact ⟨_, Subset.rfl, hn, h⟩
  have hc' : c ∉ S ∩ C := fun h => hn (mem_inter.mp h).1
  have hcsize : ((insert c S) ∩ C).card = (S ∩ C).card + 1 := by
    rw [insert_inter_of_mem hc, card_insert_of_notMem hc']
  by_cases hi : Near G S c
  · refine ⟨_, subset_insert _ _, mem_insert_self _ _, h.linked.add hi,
      h.sub.trans (subset_insert _ _), h.closed, D,
      hd.trans (inter_subset_inter (subset_insert _ _) Subset.rfl), hf, hdy, ?_⟩
    rw [hcsize, card_insert_of_notMem hn]
    omega
  obtain ⟨x, hx, hxc⟩ := ht.resolve_left hi
  let S' := insert c (insert x S)
  have ss : S ⊆ S' := (subset_insert _ _).trans (subset_insert _ _)
  have ss' : insert c S ⊆ S' := insert_subset (mem_insert_self _ _) ss
  refine ⟨S', ss, mem_insert_self _ _, (h.linked.add hx).extend (mem_insert_self _ _) hxc,
    h.sub.trans ss, h.closed, insert c D, insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hc⟩)
      (hd.trans (inter_subset_inter ss Subset.rfl)),
    hf.add (fun z hz e => hi (Or.inr ⟨_, (mem_inter.mp (hd hz)).1, e⟩)), ?_, ?_⟩
  · intro d hd' y hy' e
    rcases mem_insert.mp hd' with rfl | hz
    · exact hi (Or.inr ⟨_, hy _ hy' e, e.symm⟩)
    · exact hdy _ hz _ hy' e
  · rw [card_insert_of_notMem (fun hz => hc' (hd hz))]
    have h₁ := card_le_card (inter_subset_inter ss' (Subset.rfl : C ⊆ C))
    have h₂ : S'.card ≤ (insert x S).card + 1 := card_insert_le _ _
    have := card_insert_le x S
    omega

lemma Stage.add_y (h : Stage G C B Y S U) (hex : Expands G B Y) {y x a : V}
    (hy : y ∈ Y) (hx : Near G S x) (hxa : G.Adj x a) (hay : G.Adj a y)
    (short : ∀ T, Closed G B Y T → T.card = (nb G B T).card → y ∈ T →
      ∃ t ∈ T, ∃ z, Near G S z ∧ G.Adj z t) :
    ∃ S' U', S ⊆ S' ∧ y ∈ S' ∧ Stage G C B Y S' U' := by
  by_cases hn : y ∈ U
  · exact ⟨_, _, Subset.rfl, h.sub hn, h⟩
  obtain ⟨T, R, ht, hr, hcl, hd, hl, hsz⟩ := cluster hy h.closed hn
  obtain ⟨D, hd', hf, hdy, hsize⟩ := h.pays
  have hlk : ∃ W, S ⊆ W ∧ Linked G W ∧
      W.card + T.card ≤ S.card + (nb G B T).card + 1 ∧
      ∃ w ∈ W, ∃ t ∈ T, G.Adj w t := by
    have hex' := hex T hcl ⟨_, ht⟩
    by_cases heq : T.card = (nb G B T).card
    · obtain ⟨t, hty, z, hz, hzt⟩ := short T hcl heq ht
      refine ⟨insert z S, subset_insert _ _, h.linked.add hz, ?_, z, mem_insert_self _ _,
        t, hty, hzt⟩
      have := card_insert_le z S
      omega
    · refine ⟨insert a (insert x S), (subset_insert _ _).trans (subset_insert _ _),
        (h.linked.add hx).extend (mem_insert_self _ _) hxa, ?_, a, mem_insert_self _ _,
        y, ht, hay⟩
      have := card_insert_le x S
      have := card_insert_le a (insert x S)
      omega
  obtain ⟨W, hsw, hlw, chw, w, hw, t, htt, hwt⟩ := hlk
  let S' := W ∪ R
  have ss : S ⊆ S' := hsw.trans subset_union_left
  have hg := hlw.glue hl hw (hr htt) hwt
  refine ⟨S', U ∪ T, ss, mem_union_right _ (hr ht), hg,
    union_subset (h.sub.trans ss) (hr.trans subset_union_right),
    h.closed.join hcl, D, hd'.trans (inter_subset_inter ss Subset.rfl), hf, hdy, ?_⟩
  have h₁ := card_le_card (inter_subset_inter ss (Subset.rfl : C ⊆ C))
  have h₂ : S'.card ≤ W.card + R.card := card_union_le _ _
  rw [card_union_of_disjoint hd, nb_union, card_union_of_disjoint (h.closed.nb_disjoint hcl.1 hd)]
  omega

/-- Apart from the root, each even vertex can be reached from a previous
ordinary odd vertex, or is covered by Y at the same level. -/
structure Plan (G : SimpleGraph V) (r : V) (C B Y : Finset V) : Prop where
  expands : Expands G B Y
  anchored : Anchored G r C B Y
  root : r ∈ Y ∨ ∃ c ∈ C, G.Adj r c ∧ ∀ y ∈ Y, ¬ G.Adj c y
  co : C ⊆ oddSet G r
  ye : ∀ y ∈ Y, y ∉ oddSet G r
  lower : ∀ c ∈ C, ∀ y ∈ Y, G.Adj c y → G.dist r y < G.dist r c
  levels : ∀ x ∉ oddSet G r, x ≠ r →
    (∃ c ∈ C, G.Adj x c ∧ G.dist r c < G.dist r x) ∨
    (∃ y ∈ Y, (y = x ∨ G.Adj y x) ∧ G.dist r y ≤ G.dist r x)

lemma build (hc : G.Connected) (hp : Plan G r C B Y) :
    ∃ S U, Stage G C B Y S U ∧ Near G S r ∧ C ⊆ S ∧ Y ⊆ S ∧
      ∀ x ∉ oddSet G r, Near G S x := by
  let P (S : Finset V) := Near G S r ∧ ∃ U, Stage G C B Y S U
  have init : ∃ S, P S := by
    rcases hp.root with hy | ⟨c, hcc, he, hcy⟩
    · obtain ⟨S, U, hs, hr⟩ := start_y C hp.expands hy
      exact ⟨S, Or.inl hr, U, hs⟩
    · exact ⟨{c}, Or.inr ⟨_, mem_singleton_self _, he.symm⟩, ∅, start_c G B hcc hcy⟩
  obtain ⟨S, ⟨hr, U, hs⟩, hm⟩ := enlarge init
  have stop {W T : Finset V} (ss : S ⊆ W) (hw : Stage G C B Y W T) : W ⊆ S := by
    have hr' : Near G W r := by
      rcases hr with h | ⟨w, hw, hw'⟩
      · exact Or.inl (ss h)
      · exact Or.inr ⟨_, ss hw, hw'⟩
    exact (eq_of_subset_of_card_le ss (hm _ ⟨hr', T, hw⟩)).symm.subset
  have reach : ∀ v, v ∈ C ∪ Y → v ∈ S := by
    intro v
    induction v using WellFounded.induction (measure (G.dist r)).wf with
    | h v ih =>
      intro hv
      have prior (x : V) (hx : x ∉ oddSet G r) (hd : G.dist r x < G.dist r v) :
          Near G S x := by
        by_cases he : x = r
        · rwa [he]
        rcases hp.levels x hx he with ⟨c, hcc, hxc, hdc⟩ | ⟨y, hy, hx', hdy⟩
        · exact Or.inr ⟨_, ih c (hdc.trans hd) (mem_union_left _ hcc), hxc.symm⟩
        · have hys := ih y (hdy.trans_lt hd) (mem_union_right _ hy)
          rcases hx' with rfl | hxy
          · exact Or.inl hys
          · exact Or.inr ⟨_, hys, hxy⟩
      rcases mem_union.mp hv with hvc | hvy
      · obtain ⟨x, hx, he, hd⟩ := parent hc (hp.co hvc)
        obtain ⟨W, ss, hw, ht⟩ := hs.add_c hvc (Or.inr
          ⟨_, prior x hx (by omega), he.symm⟩) (fun y hy e =>
            ih y (hp.lower _ hvc _ hy e) (mem_union_right _ hy))
        exact stop ss ht hw
      · by_cases hev : v = r
        · subst v
          rcases hr with h | ⟨c, hcs, he⟩
          · exact h
          · obtain ⟨W, T, ss, hw, ht⟩ := hs.add_y hp.expands hvy
              (Or.inr ⟨_, hcs, he⟩ : Near G S r) he.symm he
              (fun _ _ _ ht => ⟨r, ht, c, Or.inl hcs, he⟩)
            exact stop ss ht hw
        obtain ⟨a, ha, _, hva, hd⟩ := oddParent hc (hp.ye _ hvy) hev
        obtain ⟨x, hx, hax, hd'⟩ := parent hc ha
        obtain ⟨W, T, ss, hw, ht⟩ := hs.add_y hp.expands hvy
          (prior x hx (by omega)) hax.symm hva.symm (by
            intro T hcl heq hvt
            obtain ⟨t, ht, c, hc', hcold, z, e, e'⟩ :=
              hp.anchored T hcl heq v hvt hev
            exact ⟨t, ht, z, Or.inr ⟨c, ih c hcold (mem_union_left _ hc'), e⟩, e'⟩)
        exact stop ss ht hw
  refine ⟨S, U, hs, hr, fun _ h => reach _ (mem_union_left _ h),
    fun _ h => reach _ (mem_union_right _ h), ?_⟩
  intro x hx
  by_cases he : x = r
  · rwa [he]
  rcases hp.levels x hx he with ⟨c, hcc, hxc, _⟩ | ⟨y, hy, hx', _⟩
  · exact Or.inr ⟨_, reach _ (mem_union_left _ hcc), hxc.symm⟩
  · have hys := reach y (mem_union_right _ hy)
    rcases hx' with rfl | hxy
    · exact Or.inl hys
    · exact Or.inr ⟨_, hys, hxy⟩

omit [Fintype V] in
lemma Free.merge {P Q : Finset V} (hp : Free G P) (hq : Free G Q)
    (hx : ∀ p ∈ P, ∀ q ∈ Q, ¬ G.Adj p q) : Free G (P ∪ Q) := by
  intro u hu v hv e
  rcases mem_union.mp hu with hu' | hu' <;> rcases mem_union.mp hv with hv' | hv'
  · exact hp u hu' v hv' e
  · exact hx u hu' v hv' e
  · exact hx v hv' u hu' e.symm
  · exact hq u hu' v hv' e

/-- S covers every even vertex. The odd vertices outside the paid set J
can each be handled by adding one parent. -/
lemma finish {J : Finset V} (hc : G.Connected) (hl : Linked G S)
    (he : ∀ x ∉ oddSet G r, Near G S x)
    (hj : ∀ x ∈ J, Near G S x) :
    ∃ T, Grows G T univ ∧ T.card ≤ S.card + (oddSet G r \ J).card := by
  classical
  let O := oddSet G r
  let W := (S ∪ Oᶜ) ∪ J
  have hg : Grows G S W := by
    refine ⟨subset_union_left.trans subset_union_left, hl, ?_⟩
    intro x hx hn
    have hn' : Near G S x := by
      rcases mem_union.mp hx with hx' | hx'
      · exact he _ (mem_compl.mp ((mem_union.mp hx').resolve_left hn))
      · exact hj _ hx'
    obtain ⟨y, hy, e⟩ := hn'.resolve_left hn
    exact ⟨_, hy, e.symm⟩
  have hex : ∀ x ∈ O \ J, ∃ y ∉ O, G.Adj x y := by
    intro x hx
    obtain ⟨z, hz, e, _⟩ := parent hc (mem_sdiff.mp hx).1
    exact ⟨z, hz, e⟩
  choose! f hf hf' using hex
  refine ⟨S ∪ (O \ J).image f, hg.expand subset_union_left
    (union_subset hg.sub ?_) (subset_univ _) ?_,
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)⟩
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
    exact mem_union_left _ (mem_union_right _ (mem_compl.mpr (hf _ hx)))
  · intro x _ hx
    have hx' : x ∈ O \ J := by
      simp only [W, mem_union, mem_compl, not_or, not_not] at hx
      exact mem_sdiff.mpr ⟨hx.1.2, hx.2⟩
    exact ⟨_, mem_union_right _ (mem_image_of_mem f hx'), hf' _ hx'⟩

lemma bound [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected) (ha : Free G A)
    (hp : Plan G r (oddSet G r \ A) (A ∩ oddSet G r) Y)
    (hy : Free G Y) (hya : Y ⊆ Aᶜ) :
    1 + (A.card : ℝ) + (distEven G r : ℝ) ≤ Ls G + b G := by
  let O := oddSet G r
  let C := O \ A
  let B := A ∩ O
  obtain ⟨S, U, hs, _, hcs, _, he⟩ := build hc hp
  obtain ⟨D, hd, hf, hdy, hsize⟩ := hs.pays
  have hbj : D ∪ Y ⊆ Aᶜ := union_subset
    (fun _ hx => mem_compl.mpr (mem_sdiff.mp (mem_inter.mp (hd hx)).2).2) hya
  have hbi := bipartite ha (hf.merge hy hdy) hbj
  have hdj : Disjoint D Y := Finset.disjoint_left.mpr fun _ h h' =>
    hp.ye _ h' (hp.co (mem_inter.mp (hd h)).2)
  rw [card_union_of_disjoint hdj] at hbi
  let J := C ∪ nb G B U
  have hnb : nb G B U ⊆ B := fun _ h => (mem_nb.mp h).1
  have hjo : J ⊆ O := union_subset sdiff_subset (hnb.trans inter_subset_right)
  have hj : ∀ x ∈ J, Near G S x := by
    intro x hx
    rcases mem_union.mp hx with h | h
    · exact Or.inl (hcs h)
    · obtain ⟨_, y, hy, hxy⟩ := mem_nb.mp h
      exact Or.inr ⟨_, hs.sub hy, hxy.symm⟩
  obtain ⟨T, ht, ht'⟩ := finish hc hs.linked he hj
  change T.card ≤ S.card + (O \ J).card at ht'
  change S.card + 1 ≤ (S ∩ C).card + U.card + (nb G B U).card + D.card at hsize
  have heq : J.card = C.card + (nb G B U).card := card_union_of_disjoint
    (Finset.disjoint_left.mpr fun _ h h' =>
      (mem_sdiff.mp h).2 (mem_inter.mp (hnb h')).1)
  have hc' : (S ∩ C).card ≤ C.card := card_le_card inter_subset_right
  have hu := card_le_card hs.closed.1
  rw [card_sdiff_of_subset hjo] at ht'
  have := card_le_card hjo
  have hdist : distEven G r = Oᶜ.card := by simp [O, oddSet, distEven]
  refine le_trans ?_ (add_le_add ht.leaves hbi)
  norm_cast
  have := card_compl_add_card O
  have := card_compl_add_card T
  omega

/-- A residual even vertex has no parent outside A. At the root we
instead require all neighbours to be in A. -/
def Residual (G : SimpleGraph V) (r : V) (A : Finset V) (x : V) : Prop :=
  x ∉ oddSet G r ∧ ∀ c ∈ oddSet G r \ A, G.Adj x c →
    x ≠ r ∧ G.dist r x < G.dist r c

lemma residual_out [Nontrivial V] (hc : G.Connected) (ha : Free G A) {x : V}
    (hx : Residual G r A x) : x ∉ A := by
  intro hxa
  by_cases hr : x = r
  · subst x
    obtain ⟨c, he⟩ := (mem_support G (v := r)).mp
      (by rw [hc.preconnected.support_eq_univ]; trivial)
    have hco : c ∈ oddSet G r := by rw [odd_iff, dist_eq_one_iff_adj.mpr he]
    exact (hx.2 c (mem_sdiff.mpr ⟨hco, fun h => ha r hxa _ h he⟩) he).1 rfl
  · obtain ⟨c, hco, _, he, hd⟩ := oddParent hc hx.1 hr
    have := (hx.2 c (mem_sdiff.mpr ⟨hco, fun h => ha x hxa _ h he⟩) he).2
    omega

omit [Fintype V] [DecidableEq V] in
lemma dist_step (hc : G.Connected) (r : V) {x y : V} (he : G.Adj x y) :
    G.dist r y ≤ G.dist r x + 1 := by
  simpa only [dist_eq_one_iff_adj.mpr he] using (hc.dist_triangle (u := r) (v := x) (w := y))

lemma construct_plan (hc : G.Connected)
    (hr : ∀ y ∈ Y, Residual G r A y)
    (hcover : ∀ x, Residual G r A x → Near G Y x)
    (hex : Expands G (A ∩ oddSet G r) Y)
    (hanchor : Anchored G r (oddSet G r \ A) (A ∩ oddSet G r) Y) :
    Plan G r (oddSet G r \ A) (A ∩ oddSet G r) Y := by
  have h0 : r ∉ oddSet G r := by rw [odd_iff, dist_self]; decide
  refine ⟨hex, hanchor, ?_, sdiff_subset, fun _ hy => (hr _ hy).1,
    fun c h y hy e => ((hr y hy).2 c h e.symm).2, ?_⟩
  · by_cases h : Residual G r A r
    · left
      rcases hcover r h with h' | ⟨y, hy, he⟩
      · exact h'
      · have ho : y ∈ oddSet G r := by rw [odd_iff, dist_eq_one_iff_adj.mpr he.symm]
        exact ((hr y hy).1 ho).elim
    · right
      obtain ⟨c, hc1, he⟩ : ∃ c ∈ oddSet G r \ A, G.Adj r c := by
        by_contra! h'
        exact h ⟨h0, fun c hc he => (h' c hc he).elim⟩
      refine ⟨c, hc1, he, fun y hy e => ?_⟩
      have ht := (hr y hy).2 c hc1 e.symm
      rw [dist_eq_one_iff_adj.mpr he] at ht
      exact ht.1 (by
        have hdist : G.dist r y = 0 := by omega
        exact (SimpleGraph.Connected.dist_eq_zero_iff hc).mp hdist |>.symm)
  · intro x hx hn
    by_cases h : Residual G r A x
    · right
      rcases hcover x h with h' | ⟨y, hy, he⟩
      · exact ⟨_, h', Or.inl rfl, le_rfl⟩
      · refine ⟨_, hy, Or.inr he, ?_⟩
        have := dist_step hc r he.symm
        have := (hr y hy).1
        rw [odd_iff] at hx this
        omega
    · left
      by_contra! h'
      apply h
      refine ⟨hx, fun c hc' he => ⟨hn, ?_⟩⟩
      have := h' c hc' he
      have ho := (mem_sdiff.mp hc').1
      rw [odd_iff] at hx ho
      omega

def Best (G : SimpleGraph V) (r : V) (A : Finset V) : Prop :=
  G.IsNIndepSet G.indepNum A ∧ ∀ A' : Finset V, G.IsNIndepSet G.indepNum A' →
    (A ∩ oddSet G r).card ≤ (A' ∩ oddSet G r).card

lemma best_exists (G : SimpleGraph V) (r : V) : ∃ A, Best G r A := by
  classical
  obtain ⟨A, ha⟩ := exists_isNIndepSet_indepNum (G := G)
  let W := univ.filter (G.IsNIndepSet G.indepNum)
  obtain ⟨A', ha', hm⟩ := exists_min_image W (fun T => (T ∩ oddSet G r).card)
    ⟨_, mem_filter.mpr ⟨mem_univ _, ha⟩⟩
  exact ⟨_, (mem_filter.mp ha').2, fun _ h => hm _ (mem_filter.mpr ⟨mem_univ _, h⟩)⟩

lemma Best.free (ha : Best G r A) : Free G A :=
  fun _ hx _ hy he => ha.1.isIndepSet hx hy he.ne he

/-- An exchange of T against its A-neighbours cannot preserve cardinality
while strictly reducing the number of odd vertices. -/
lemma Best.expansion [Nontrivial V] (ha : Best G r A) (hc : G.Connected)
    (hy : Free G Y) (hr : ∀ y ∈ Y, Residual G r A y)
    (hh : ∀ y ∈ Y, ∀ z ∈ A, G.Adj y z → z ∈ oddSet G r) :
    ∀ T ⊆ Y, T.Nonempty → T.card < (nb G (A ∩ oddSet G r) T).card := by
  intro T ht hn
  let O := oddSet G r
  let W := nb G (A ∩ O) T
  have hw : W ⊆ A ∩ O := fun _ h => (mem_nb.mp h).1
  have hwa : W ⊆ A := hw.trans inter_subset_left
  have ht' : Free G T := fun _ hx _ hy' => hy _ (ht hx) _ (ht hy')
  have hf : Free G ((A \ W) ∪ T) := by
    refine Free.merge (fun _ hx _ hy => ha.free _ (mem_sdiff.mp hx).1 _
      (mem_sdiff.mp hy).1) ht' ?_
    intro z hz t htz he
    obtain ⟨hza, hzw⟩ := mem_sdiff.mp hz
    exact hzw (mem_nb.mpr ⟨mem_inter.mpr ⟨hza, hh _ (ht htz) _ hza he.symm⟩, t, htz, he⟩)
  have hi : G.IsIndepSet (((A \ W) ∪ T : Finset V) : Set V) :=
    fun _ hx _ hy' _ => hf _ hx _ hy'
  have hd : Disjoint (A \ W) T := Finset.disjoint_left.mpr fun _ h h' =>
    residual_out hc ha.free (hr _ (ht h')) (mem_sdiff.mp h).1
  have he : ((A \ W) ∪ T).card = A.card - W.card + T.card := by
    rw [card_union_of_disjoint hd, card_sdiff_of_subset hwa]
  have hle := hi.card_le_indepNum
  have hcard := ha.1.card_eq
  have hwle := card_le_card hwa
  change T.card < W.card
  by_contra! h
  have hn' := ha.2 ((A \ W) ∪ T) ⟨hi, by omega⟩
  have hsame : ((A \ W) ∪ T) ∩ O = (A ∩ O) \ W := by
    ext x
    have hto : x ∈ T → x ∉ O := fun h => (hr _ (ht h)).1
    simp only [mem_sdiff, mem_union, mem_inter]
    tauto
  change (A ∩ O).card ≤ (((A \ W) ∪ T) ∩ O).card at hn'
  rw [hsame, card_sdiff_of_subset hw] at hn'
  have := card_pos.mpr hn
  have := card_le_card hw
  omega


/-- The odd vertices used to connect representatives may be children or parents,
but no one of them joins representatives at different distances. -/
def Layered (G : SimpleGraph V) (r : V) (B Y : Finset V) : Prop :=
  ∀ b ∈ B, ∀ x ∈ Y, ∀ y ∈ Y, G.Adj b x → G.Adj b y → G.dist r x = G.dist r y

lemma Best.anchor [Nontrivial V] (ha : Best G r A) (hc : G.Connected)
    (hy : Free G Y) (hr : ∀ y ∈ Y, Residual G r A y)
    (hex : Expands G (A ∩ oddSet G r) Y)
    (hl : Layered G r (A ∩ oddSet G r) Y) :
    Anchored G r (oddSet G r \ A) (A ∩ oddSet G r) Y := by
  intro T hcl heq y hyt hyr
  let B := A ∩ oddSet G r
  let K := T.filter fun t => G.dist r t = G.dist r y
  have hk : K ⊆ T := filter_subset _ _
  have hky := hk.trans hcl.1
  have hkne : K.Nonempty := ⟨y, mem_filter.mpr ⟨hyt, rfl⟩⟩
  have hkc : Closed G B Y K := by
    refine ⟨hky, ?_⟩
    intro b hb t ht he
    obtain ⟨hba, x, hx, hb'⟩ := mem_nb.mp hb
    have hbt : b ∈ nb G B T := mem_nb.mpr ⟨hba, x, hk hx, hb'⟩
    exact mem_filter.mpr ⟨hcl.2 b hbt t ht he, (hl b hba t ht x (hky hx) he hb').trans
      (mem_filter.mp hx).2⟩
  have hkl : (nb G B K).card ≤ K.card := by
    have hsub : T \ K ⊆ Y := sdiff_subset.trans hcl.1
    have hdiff : Closed G B Y (T \ K) := by
      refine ⟨hsub, ?_⟩
      intro b hb x hx he
      obtain ⟨hba, u, hu, he'⟩ := mem_nb.mp hb
      obtain ⟨hut, huk⟩ := mem_sdiff.mp hu
      have hbt : b ∈ nb G B T := mem_nb.mpr ⟨hba, u, hut, he'⟩
      refine mem_sdiff.mpr ⟨hcl.2 b hbt x hx he, fun hxk => ?_⟩
      exact huk (hkc.2 b (mem_nb.mpr ⟨hba, x, hxk, he⟩) u (hcl.1 hut) he')
    have hd : Disjoint K (T \ K) := disjoint_sdiff_self_left.symm
    have hn : (T \ K).card ≤ (nb G B (T \ K)).card := by
      by_cases hw : (T \ K).Nonempty
      · exact hex _ hdiff hw
      · rw [not_nonempty_iff_eq_empty.mp hw, card_empty]
        exact Nat.zero_le _
    have hun : nb G B T = nb G B K ∪ nb G B (T \ K) := by
      rw [← nb_union, union_sdiff_of_subset hk]
    have he := congrArg Finset.card hun
    rw [card_union_of_disjoint (hkc.nb_disjoint hsub hd)] at he
    rw [card_sdiff_of_subset hk] at hn
    change T.card = (nb G B T).card at heq
    have := card_le_card hk
    omega
  have haux : ∃ t ∈ K, ∃ z ∈ A, G.Adj t z ∧ z ∉ oddSet G r := by
    by_contra! h
    have hfree : Free G K := fun _ hx _ hx' => hy _ (hky hx) _ (hky hx')
    exact not_lt.mpr hkl (ha.expansion hc hfree (fun t ht => hr t (hky ht)) h K Subset.rfl hkne)
  obtain ⟨t, ht, z, hz, haz, hzo⟩ := haux
  have hadj : G.dist r z = G.dist r t := by
    have hto := (hr _ (hky ht)).1
    rw [odd_iff] at hzo hto
    have := dist_step hc r haz
    have := dist_step hc r haz.symm
    omega
  have hzy := hadj.trans (mem_filter.mp ht).2
  have hzne : z ≠ r := by
    intro he
    have : G.dist r y = 0 := by rw [← hzy, he, SimpleGraph.dist_self]
    exact hyr ((SimpleGraph.Connected.dist_eq_zero_iff hc).mp this).symm
  obtain ⟨c, hco, _, hzc, hcd⟩ := oddParent hc hzo hzne
  exact ⟨t, hk ht, c, mem_sdiff.mpr ⟨hco, fun hca => ha.free _ hz _ hca hzc⟩,
    by omega, z, hzc.symm, haz.symm⟩

variable [Nontrivial V] [DecidableRel G.Adj]

/-- A weak Hall inequality on closed families suffices if each tight one can
be reached from an earlier ordinary odd vertex by two edges. -/
theorem anchored180 (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (r : V) (hr : ∀ x, G.distEven x ≤ G.distEven r)
    (A Y : Finset V) (ha : G.IsNIndepSet G.indepNum A) (hf : Free G Y)
    (hy : ∀ y ∈ Y, Residual G r A y)
    (hcover : ∀ x, Residual G r A x → Near G Y x)
    (hex : Expands G (A ∩ oddSet G r) Y)
    (hanchor : Anchored G r (oddSet G r \ A) (A ∩ oddSet G r) Y) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  have he : (Finset.univ.image (distEven G)).max' (by simp) = distEven G r := by
    apply le_antisymm
    · apply max'_le
      intro x hx
      obtain ⟨y, _, rfl⟩ := mem_image.mp hx
      exact hr y
    · exact le_max' _ _ (mem_image_of_mem _ (mem_univ r))
  have hfree : Free G A := fun _ hx _ hy he => ha.isIndepSet hx hy he.ne he
  have hp := construct_plan h hy hcover hex hanchor
  have hb := bound h hfree hp hf (fun _ hx => mem_compl.mpr
    (residual_out h hfree (hy _ hx)))
  simpa only [he, ha.card_eq] using hb

/-- For an optimal independent set, a weak Hall condition on closed families suffices
when odd neighbors shared by residual representatives do not cross layers. -/
theorem weak180 (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (r : V) (hr : ∀ x, G.distEven x ≤ G.distEven r)
    (A Y : Finset V) (ha : Best G r A) (hf : Free G Y)
    (hy : ∀ y ∈ Y, Residual G r A y)
    (hcover : ∀ x, Residual G r A x → Near G Y x)
    (hex : Expands G (A ∩ oddSet G r) Y)
    (hl : Layered G r (A ∩ oddSet G r) Y) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  exact anchored180 G h r hr A Y ha.1 hf hy hcover hex (ha.anchor h hf hy hex hl)
end FC2Weak

#print axioms FC2Weak.bound
#print axioms FC2Weak.Best.anchor
#print axioms FC2Weak.anchored180
#print axioms FC2Weak.weak180
