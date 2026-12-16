import FormalConjectures.WrittenOnTheWallII.GraphConjecture182
import FormalConjectures.WrittenOnTheWallII.GraphConjecture183

/-!
Proofs of Written on the Wall II, Conjectures 182 and 183.

A common bound for Ls + b reduces both inequalities to a vertex with
exactly one other vertex outside its closed radius-two ball. We eliminate
that case using a longest induced path through this pair and two
applications of the two-gap lemma on an induced cycle.
We reuse the elementary connected domination and two-colouring lemmas of proof_177.lean.
-/
open SimpleGraph Finset
namespace SquareBound
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}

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

omit [Fintype V] [DecidableEq V] in
lemma closed (hc : G.Connected) {p : V → Prop}
    (edge : ∀ x y, p x → G.Adj x y → p y) {x y : V} (hx : p x) : p y := by
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (edge _ _ hx h)

omit [DecidableEq V] in
lemma enlarge {P : Finset V → Prop} (he : ∃ U, P U) :
    ∃ U, P U ∧ ∀ W, P W → W.card ≤ U.card := by
  classical
  obtain ⟨W, hw⟩ := he
  let z := univ.filter P
  obtain ⟨U, hu, hm⟩ := exists_max_image z card ⟨W, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

omit [Fintype V] in
lemma Free.pair {x y : V} (hne : ¬ G.Adj x y) : Free G {x, y} := by
  intro u hu v hv
  simp only [mem_insert, mem_singleton] at hu hv
  rcases hu with rfl | rfl <;> rcases hv with rfl | rfl
  · exact G.irrefl
  · exact hne
  · exact fun h => hne h.symm
  · exact G.irrefl

omit [Fintype V] in
lemma Free.add (h : Free G D) {y : V} (hn : ∀ x ∈ D, ¬ G.Adj x y) :
    Free G (insert y D) := by
  intro u hu v hv
  rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
  · rw [h1, h2]; exact G.irrefl
  · rw [h1]; exact fun he => hn v h2 he.symm
  · rw [h2]; exact hn u h1
  · exact h u h1 v h2


/-- The two colour classes in a visited set are independent. At most
one coloured vertex can be adjacent to an unvisited vertex. -/
def State (G : SimpleGraph V) (k : ℕ) (U : Finset V) : Prop :=
  U.Nonempty ∧ ∃ S A D : Finset V, Grows G S U ∧ Free G A ∧ Free G D ∧
    A ⊆ U ∧ D ⊆ U ∧ D ⊆ Aᶜ ∧ S.card + k ≤ A.card + D.card ∧
    (∀ x ∈ A, ∀ y ∉ U, ¬ G.Adj x y) ∧
    ∃ r : V, ∀ x ∈ D, ∀ y ∉ U, G.Adj x y → x = r

variable [Nontrivial V] [DecidableRel G.Adj]

lemma bound (hc : G.Connected) {k : ℕ} (st : State G k U) :
    (Fintype.card V : ℝ) + k ≤ Ls G + b G := by
  obtain ⟨W, ⟨⟨u, hu⟩, T, P, Q, h, hp, hq, sp, sq, dis, sz, stop, r, act⟩, hm⟩ :=
    enlarge (P := State G k) ⟨U,st⟩
  by_cases hw : W = univ
  · subst W
    have hl := h.leaves
    have hb := bipartite hp hq dis
    have hnat : Fintype.card V + k ≤ Tᶜ.card + (P.card + Q.card) := by
      have := card_add_card_compl T
      omega
    exact le_trans (by exact_mod_cast hnat) (add_le_add hl hb)
  have pick : ∃ x ∈ W, (∃ y ∉ W, G.Adj x y) ∧
      ∀ a ∈ Q, ∀ z ∉ W, G.Adj a z → a = x := by
    by_cases active : ∃ a ∈ Q, ∃ z ∉ W, G.Adj a z
    · obtain ⟨a, ha, z, hz, e⟩ := active
      rw [← act a ha z hz e] at act
      exact ⟨a, sq ha, ⟨z, hz, e⟩, act⟩
    have ex : ∃ x ∈ W, ∃ y ∉ W, G.Adj x y := by
      by_contra hn
      apply hw
      apply eq_univ_of_forall
      intro v
      exact closed hc (p := fun i => i ∈ W) (fun x y hx e => by
        by_contra hy
        exact hn ⟨x, hx, y, hy, e⟩) hu
    obtain ⟨x,hx,he⟩ := ex
    exact ⟨x,hx,he,fun a ha z hz e => (active ⟨a,ha,z,hz,e⟩).elim⟩
  obtain ⟨x,hx,⟨y,hy,e⟩,hx'⟩ := pick
  let R := W ∪ G.neighborFinset x
  have sub : W ⊆ R := subset_union_left
  have hyR : y ∈ R := mem_union_right _ ((G.mem_neighborFinset x y).mpr e)
  have h' : Grows G (insert x T) R := by
    refine h.expand (subset_insert _ _) (insert_subset hx h.sub) sub ?_
    intro z hz hzw
    exact ⟨x, mem_insert_self _ _, ((G.mem_neighborFinset x z).mp
      ((mem_union.mp hz).resolve_left hzw)).symm⟩
  have hR : State G k R := by
    refine ⟨⟨y,hyR⟩, insert x T, Q, insert y P, h', hq,
      hp.add (fun z hz => stop z hz y hy), sq.trans sub, insert_subset hyR (sp.trans sub),
      ?_, ?_, ?_, y, ?_⟩
    · intro z hz
      apply mem_compl.mpr
      intro hzq
      rcases mem_insert.mp hz with rfl | hz
      · exact hy (sq hzq)
      · exact mem_compl.mp (dis hzq) hz
    · rw [card_insert_of_notMem (show y ∉ P from fun h => hy (sp h))]
      have := card_insert_le x T
      omega
    · intro a ha z hz he
      rw [hx' a ha z (fun h => hz (sub h)) he] at he
      exact hz (mem_union_right _ ((G.mem_neighborFinset x z).mpr he))
    · intro a ha z hz he
      exact (mem_insert.mp ha).resolve_right (fun h => stop a h z (fun h => hz (sub h)) he)
  exact (not_lt.mpr (hm R hR) (card_lt_card ⟨sub, fun t => hy (t hyR)⟩)).elim

/-- A bipartite connected set with three vertices that can be omitted
    from its connected dominating set. -/
def ClawState (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∃ S A D : Finset V, W = A ∪ D ∧ Disjoint A D ∧ Grows G S W ∧
    Free G A ∧ Free G D ∧ S.card + 3 ≤ W.card

/-- At maximality, every outside neighbour sees both colour classes.
    Thus all leaves of one colour may be omitted simultaneously. -/
lemma claw_finish (hc : G.Connected) {W : Finset V} (eq : W = A ∪ D)
    (dis : Disjoint A D) (grow : Grows G S W) (fa : Free G A) (fd : Free G D)
    (sz : S.card + 3 ≤ W.card) (many : (S ∪ D).card + 2 ≤ W.card)
    (maxi : ∀ T, ClawState G T → T.card ≤ W.card) :
    (Fintype.card V : ℝ) + 2 ≤ Ls G + b G := by
  classical
  have asub : A ⊆ W := eq ▸ subset_union_left
  have dsub : D ⊆ W := eq ▸ subset_union_right
  let R := W ∪ (univ.filter fun t => ∃ d ∈ D, G.Adj d t)
  have sw : W ⊆ R := subset_union_left
  have cover (x : V) (hx : x ∈ D) (t : V) (e : G.Adj x t) : t ∈ R :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, x, hx, e⟩)
  have closedA : ∀ x ∈ A, ∀ t ∉ R, ¬ G.Adj x t := by
    intro x hx t ht e
    have tw : t ∉ W := fun hw => ht (sw hw)
    have hT : ClawState G (insert t W) := by
      refine ⟨insert x S, A, insert t D, ?_, ?_, grow.step (asub hx) e, fa,
        fd.add (fun d hd ed => ht (cover d hd t ed)), ?_⟩
      · rw [eq, union_insert]
      · exact disjoint_insert_right.mpr ⟨fun h => tw (asub h), dis⟩
      · rw [card_insert_of_notMem tw]
        have := card_insert_le x S
        omega
    have bad := maxi _ hT
    rw [card_insert_of_notMem tw] at bad
    omega
  have hR : Grows G (S ∪ D) R := by
    refine grow.expand subset_union_left (union_subset grow.sub dsub) sw ?_
    intro t ht tw
    obtain ⟨x,hx,e⟩ := (mem_filter.mp ((mem_union.mp ht).resolve_left tw)).2
    exact ⟨x, mem_union_right _ hx, e.symm⟩
  have pos : 0 < W.card := by omega
  obtain ⟨x,hx⟩ := card_pos.mp pos
  have state : State G 2 R := by
    refine ⟨⟨x,sw hx⟩, S ∪ D, A, D, hR, fa, fd, asub.trans sw, dsub.trans sw,
      ?_, ?_, closedA, x, ?_⟩
    · exact fun _ hd => mem_compl.mpr (fun ha => disjoint_left.mp dis ha hd)
    · rwa [eq, card_union_of_disjoint dis] at many
    · exact fun d hd t ht e => (ht (cover d hd t e)).elim
  simpa using bound hc state

lemma claw_state_bound (hc : G.Connected) {W : Finset V} (init : ClawState G W) :
    (Fintype.card V : ℝ) + 2 ≤ Ls G + b G := by
  obtain ⟨T, ⟨S, A, D, eq, dis, grow, fa, fd, sz⟩, maxi⟩ :=
    enlarge (P := ClawState G) ⟨W,init⟩
  by_cases many : (S ∪ D).card + 2 ≤ T.card
  · exact claw_finish hc eq dis grow fa fd sz many maxi
  have few : (S ∪ A).card + 2 ≤ T.card := by
    have hu : (S ∪ A) ∪ (S ∪ D) = T := by
      rw [union_union_union_comm, union_idempotent, ← eq, union_eq_right.mpr grow.sub]
    have hi : (S ∪ A) ∩ (S ∪ D) = S := by
      rw [← union_inter_distrib_left, disjoint_iff_inter_eq_empty.mp dis, union_empty]
    have hs := card_union_add_card_inter (S ∪ A) (S ∪ D)
    rw [hu,hi] at hs
    omega
  exact claw_finish hc (eq.trans (union_comm _ _)) dis.symm grow fd fa sz few maxi

lemma claw_bound (hc : G.Connected) {v x y z : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (nxy : x ≠ y) (nxz : x ≠ z) (nyz : y ≠ z)
    (xy : ¬ G.Adj x y) (xz : ¬ G.Adj x z) (yz : ¬ G.Adj y z) :
    (Fintype.card V : ℝ) + 2 ≤ Ls G + b G := by
  apply claw_state_bound (W := {v,x,y,z}) hc
  refine ⟨{v}, {v}, {x,y,z}, by rw [singleton_union], by simp [hx.ne,hy.ne,hz.ne],
    start (mem_insert_self _ _) ?_, by simp [Free], ?_, ?_⟩
  · intro w hw ne
    simp only [mem_insert, mem_singleton] at hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact (ne rfl).elim
    · exact hx.symm
    · exact hy.symm
    · exact hz.symm
  · refine (Free.pair yz).add ?_
    intro w hw e
    rcases mem_insert.mp hw with rfl | hw
    · exact xy e.symm
    · rw [mem_singleton.mp hw] at e
      exact xz e.symm
  · simp [hx.ne,hy.ne,hz.ne,nxy,nxz,nyz]

lemma univ_bound (hc : G.Connected) : (Fintype.card V : ℝ) + 1 ≤ Ls G + b G := by
  obtain ⟨v⟩ := (inferInstance : Nonempty V)
  obtain ⟨x,hx⟩ := (mem_support G).mp (by rw [hc.preconnected.support_eq_univ]; trivial :
    v ∈ G.support)
  let W := insert v (G.neighborFinset v)
  have h : Grows G {v} W := start (mem_insert_self _ _) (fun y hy hne =>
    ((G.mem_neighborFinset v y).mp ((mem_insert.mp hy).resolve_left hne)).symm)
  suffices State G 1 W by simpa using bound hc this
  refine ⟨⟨v,mem_insert_self _ _⟩, {v}, {v}, {x}, h, ?_, ?_, h.sub, ?_, ?_, ?_, ?_, x, ?_⟩
  · simp [Free]
  · simp [Free]
  · exact singleton_subset_iff.mpr (mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hx))
  · simp [hx.ne]
  · simp
  · intro a ha b hb he
    rw [mem_singleton.mp ha] at he
    exact hb (mem_insert_of_mem ((G.mem_neighborFinset v b).mpr he))
  · simp

lemma leaf_bound (hc : G.Connected) {x v y : V}
    (hx : G.Adj v x) (hy : G.Adj v y) (hne : y ≠ x)
    (leaf : ∀ a, G.Adj x a → a = v) :
    (Fintype.card V : ℝ) + 2 ≤ Ls G + b G := by
  let W := insert v (G.neighborFinset v)
  have h : Grows G {v} W := start (mem_insert_self _ _) (fun z hz hne =>
    ((G.mem_neighborFinset v z).mp ((mem_insert.mp hz).resolve_left hne)).symm)
  suffices State G 2 W by simpa using bound hc this
  refine ⟨⟨v,mem_insert_self _ _⟩, {v}, {v}, {y,x}, h, ?_, ?_, h.sub, ?_, ?_, ?_, ?_, y, ?_⟩
  · simp [Free]
  · exact Free.pair (fun he => hy.ne (leaf y he.symm).symm)
  · exact insert_subset (mem_insert_of_mem ((G.mem_neighborFinset v y).mpr hy))
      (singleton_subset_iff.mpr (mem_insert_of_mem ((G.mem_neighborFinset v x).mpr hx)))
  · simp [hx.ne,hy.ne]
  · simp [hne]
  · intro a ha b hb he
    rw [mem_singleton.mp ha] at he
    exact hb (mem_insert_of_mem ((G.mem_neighborFinset v b).mpr he))
  · intro a ha b hb he
    rcases mem_insert.mp ha with eq | ha
    · exact eq
    rw [mem_singleton.mp ha] at he
    exact (hb (mem_insert.mpr (.inl (leaf b he)))).elim

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma layers (hc : G.Connected) {v z : V} {i : ℕ} (hi : i ≤ G.dist v z) :
    ∃ a, G.dist v a = i := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v z
  have h₁ := dist_le (p.take i)
  have h₂ := dist_le (p.drop i)
  rw [Walk.take_length] at h₁
  rw [Walk.drop_length] at h₂
  have h := hc.dist_triangle (u := v) (v := p.getVert i) (w := z)
  exact ⟨p.getVert i, by omega⟩

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma prev (hc : G.Connected) {v z : V} (hi : 0 < G.dist v z) :
    ∃ a, G.Adj z a ∧ G.dist v a + 1 = G.dist v z := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist z v
  rw [dist_comm] at hp
  cases p with
  | nil => simp at hi
  | @cons _ a _ e q =>
    have h := dist_le q
    rw [dist_comm] at h
    rw [Walk.length_cons] at hp
    have := e.diff_dist_adj (u := v)
    exact ⟨a,e,by omega⟩

open scoped Classical in
/-- Each layer after layer two contains at least one vertex.
Equality in the counting bound gives a leaf if eccentricity is at least four. -/
lemma layer_bound (hc : G.Connected) (v : V) :
    let d := (G.eccent v).toNat
    let a := (graphSquare G).degree v
    a + d ≤ Fintype.card V + 1 ∧
    (a + d = Fintype.card V + 1 → 4 ≤ d → (Fintype.card V : ℝ) + 2 ≤ Ls G + b G) := by
  classical
  intro d a
  obtain ⟨z,hz⟩ := G.exists_edist_eq_eccent_of_finite v
  have hdz : G.dist v z = d := by simp only [d, SimpleGraph.dist, hz]
  have upper (w : V) : G.dist v w ≤ d := by
    rw [← hdz]
    have h : G.edist v w ≤ G.edist v z := by rw [hz]; exact edist_le_eccent
    rw [← (hc v w).coe_dist_eq_edist, ← (hc v z).coe_dist_eq_edist] at h
    exact_mod_cast h
  let H := graphSquare G
  let X := insert v (H.neighborFinset v)
  have hcX : X.card = a + 1 := by
    rw [show X = insert v (H.neighborFinset v) from rfl, card_insert_of_notMem (by simp)]
    rw [card_neighborFinset_eq_degree]
  have out (w : V) (hw : 3 ≤ G.dist v w) : w ∈ Xᶜ := by
    apply mem_compl.mpr
    intro he
    rcases mem_insert.mp he with rfl | hn
    · simp at hw
    have h : G.edist v w ≤ 2 := ((H.mem_neighborFinset v w).mp hn).2
    rw [← (hc v w).coe_dist_eq_edist] at h
    have : G.dist v w ≤ 2 := by exact_mod_cast h
    omega
  have count : (Icc 3 d : Finset ℕ) ⊆ Xᶜ.image (G.dist v) := by
    intro i hi
    obtain ⟨lo,up⟩ := mem_Icc.mp hi
    obtain ⟨w,hw⟩ := layers hc (v := v) (z := z) (i := i) (by omega)
    exact mem_image.mpr ⟨w,out _ (by omega),hw⟩
  have l := card_le_card count
  rw [Nat.card_Icc] at l
  have u : (Xᶜ.image (G.dist v)).card ≤ Xᶜ.card := card_image_le
  have := card_add_card_compl X
  refine ⟨by omega, fun eq hd => ?_⟩
  have inj : Set.InjOn (G.dist v) (↑(Xᶜ) : Set V) := card_image_iff.mp (by omega)
  obtain ⟨x,hx,dx⟩ := prev hc (v := v) (z := z) (by omega)
  obtain ⟨y,hy,dy⟩ := prev hc (v := v) (z := x) (by omega)
  have ne : y ≠ z := by intro h; rw [h] at dy; omega
  apply leaf_bound hc hx.symm hy ne
  intro w hw
  have up := upper w
  have h := hw.diff_dist_adj (u := v)
  have ne' : G.dist v w ≠ d := by
    intro heq
    exact hw.ne (inj (out z (by omega)) (out w (by omega)) (hdz.trans heq.symm))
  exact inj (out w (by omega)) (out x (by omega)) (by omega)

end SquareBound
namespace SquareMetric
open SimpleGraph

variable {V : Type*} {G : SimpleGraph V}

lemma connected (hc : G.Connected) : (graphSquare G).Connected := by
  apply hc.mono
  intro u v e
  exact ⟨e.ne, by rw [edist_eq_one_iff_adj.mpr e]; norm_num⟩

lemma one_step {u v : V} (p : G.Walk u v) (hp : p.length ≤ 2) :
    (graphSquare G).dist u v ≤ 1 := by
  by_cases e : u = v
  · simp [e]
  have hadj : (graphSquare G).Adj u v := by
    refine ⟨e, (edist_le p).trans ?_⟩
    exact_mod_cast hp
  exact (dist_eq_one_iff_adj.mpr hadj).le

lemma shorten (hc : G.Connected) {u v : V} (p : G.Walk u v) (n : ℕ) (hp : p.length ≤ n) :
    2 * (graphSquare G).dist u v ≤ n + 1 := by
  induction n using Nat.strong_induction_on generalizing u v with
  | h n ih =>
    by_cases small : n ≤ 1
    · have h1 := one_step p (by omega)
      by_cases zero : p.length = 0
      · have d : G.dist u v = 0 := by have := dist_le p; omega
        have := hc.dist_eq_zero_iff.mp d
        simp [this]
      omega
    have d := (connected hc).dist_triangle (u := u) (v := p.getVert 2) (w := v)
    have h1 := one_step (p.take 2) (by rw [Walk.take_length]; exact inf_le_left)
    have h2 := ih (n-2) (by omega) (p.drop 2) (by rw [Walk.drop_length]; omega)
    omega

lemma expand (hc : G.Connected) {u v : V} (p : (graphSquare G).Walk u v) :
    G.dist u v ≤ 2 * p.length := by
  induction p with
  | nil => simp
  | @cons u w v e p ih =>
    have h : G.edist u w ≤ 2 := e.2
    rw [← (hc u w).coe_dist_eq_edist] at h
    have d : G.dist u w ≤ 2 := by exact_mod_cast h
    have t := hc.dist_triangle (u := u) (v := w) (w := v)
    rw [Walk.length_cons]
    omega

variable [Fintype V]

lemma ecc_bound (hc : G.Connected) (v : V) :
    2 * ((graphSquare G).eccent v).toNat ≤ (G.eccent v).toNat + 1 := by
  obtain ⟨u,hu⟩ := (graphSquare G).exists_edist_eq_eccent_of_finite v
  obtain ⟨w,hw⟩ := G.exists_edist_eq_eccent_of_finite v
  have fin : G.eccent v ≠ ⊤ := hw ▸ edist_ne_top_iff_reachable.mpr (hc v w)
  have bd : G.dist v u ≤ (G.eccent v).toNat :=
    ENat.toNat_le_toNat edist_le_eccent fin
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist v u
  rw [← hu]
  exact shorten hc p _ (hp.le.trans bd)

lemma rad (hc : G.Connected) (v : V) :
    2 * (graphSquare G).radius.toNat ≤ (G.eccent v).toNat + 1 := by
  have fin : (graphSquare G).eccent v ≠ ⊤ := by
    obtain ⟨w,hw⟩ := (graphSquare G).exists_edist_eq_eccent_of_finite v
    exact hw ▸ edist_ne_top_iff_reachable.mpr (connected hc v w)
  exact (Nat.mul_le_mul_left 2 (ENat.toNat_le_toNat radius_le_eccent fin)).trans
    (ecc_bound hc v)

lemma rad_small (hc : G.Connected) (v : V) (h : (G.eccent v).toNat ≤ 2) :
    2 * (graphSquare G).radius.toNat ≤ 2 := by
  have := rad hc v
  omega

variable [Nontrivial V]

lemma per_bound (hc : G.Connected) (v : V)
    (hv : v ∈ (graphSquare G).maxEccentricityVertices) :
    G.diam ≤ 2 * ((graphSquare G).eccent v).toNat := by
  change (graphSquare G).eccent v = (graphSquare G).ediam at hv
  obtain ⟨a,b,hab⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := (connected hc).exists_walk_length_eq_dist a b
  have d := expand hc p
  rw [hp, hab] at d
  rw [hv]
  exact d.trans (Nat.mul_le_mul_left 2 (dist_le_diam
    (connected_iff_ediam_ne_top.mp (connected hc))))

lemma per (hc : G.Connected) (v : V)
    (hv : v ∈ (graphSquare G).maxEccentricityVertices) :
    G.diam ≤ (G.eccent v).toNat + 1 :=
  (per_bound hc v hv).trans (ecc_bound hc v)

lemma per_small (hc : G.Connected) (v : V)
    (hv : v ∈ (graphSquare G).maxEccentricityVertices) (h : (G.eccent v).toNat ≤ 2) :
    G.diam ≤ 2 := by
  have := per_bound hc v hv
  have := ecc_bound hc v
  omega

end SquareMetric

namespace SquareBound
open scoped Classical
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]
    {G : SimpleGraph V} [DecidableRel G.Adj]

/-- A common obstruction. The farthest layer consists of one vertex at
distance three. The required distance term must be exactly four. -/
lemma obstruction (hc : G.Connected) {v : V} {t : ℕ}
    (ht : t ≤ (G.eccent v).toNat + 1)
    (hs : (G.eccent v).toNat ≤ 2 → t ≤ 2)
    (bad : ¬ (((graphSquare G).degree v : ℝ) + t ≤ Ls G + b G)) :
    (G.eccent v).toNat = 3 ∧ (graphSquare G).degree v + 2 = Fintype.card V ∧
      t = 4 ∧ Ls G + b G < (Fintype.card V : ℝ) + 2 := by
  have hn := univ_bound hc
  have hi : Fintype.card V + 1 < (graphSquare G).degree v + t := by
    exact_mod_cast lt_of_le_of_lt hn (lt_of_not_ge bad)
  have := (graphSquare G).degree_lt_card_verts v
  obtain ⟨hl,leaf⟩ := layer_bound hc v
  have eq : (graphSquare G).degree v + (G.eccent v).toNat = Fintype.card V + 1 := by omega
  have hlt : Ls G + b G < (Fintype.card V : ℝ) + 2 := by
    have le : (graphSquare G).degree v + t ≤ Fintype.card V + 2 := by omega
    exact lt_of_lt_of_le (lt_of_not_ge bad) (by exact_mod_cast le)
  have small : (G.eccent v).toNat < 4 :=
    lt_of_not_ge (fun h => hlt.not_ge (leaf eq h))
  exact ⟨by omega, by omega, by omega, hlt⟩

theorem reduction183 (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (bad : ¬ (((graphSquare G).maxDegree : ℝ) +
      2 * (graphSquare G).radius.toNat ≤ Ls G + b G)) :
    ∃ v, (G.eccent v).toNat = 3 ∧ (graphSquare G).degree v + 2 = Fintype.card V ∧
      2 * (graphSquare G).radius.toNat = 4 ∧ Ls G + b G < (Fintype.card V : ℝ) + 2 := by
  obtain ⟨v,hv⟩ := (graphSquare G).exists_maximal_degree_vertex
  rw [hv] at bad
  exact ⟨v,obstruction h (SquareMetric.rad h v) (SquareMetric.rad_small h v)
    (by push_cast; exact bad)⟩

theorem reduction182 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (bad :
    let H := graphSquare G
    let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
    ¬ (((B.sup fun v => H.degree v : ℕ) : ℝ) + G.diam ≤ Ls G + b G)) :
    ∃ v, (G.eccent v).toNat = 3 ∧ (graphSquare G).degree v + 2 = Fintype.card V ∧
      G.diam = 4 ∧ Ls G + b G < (Fintype.card V : ℝ) + 2 := by
  let H := graphSquare G
  let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
  have hB : B.Nonempty := by
    obtain ⟨x,y,hxy⟩ := H.exists_edist_eq_ediam_of_finite
    exact ⟨x,mem_filter.mpr ⟨mem_univ _, le_antisymm eccent_le_ediam (hxy ▸ edist_le_eccent)⟩⟩
  obtain ⟨v,hv,eq⟩ := exists_mem_eq_sup B hB (fun v => H.degree v)
  change ¬ (((B.sup (fun v => H.degree v) : ℕ) : ℝ) + G.diam ≤ Ls G + b G) at bad
  rw [eq] at bad
  have he := (mem_filter.mp hv).2
  exact ⟨v,obstruction hG (SquareMetric.per hG v he) (SquareMetric.per_small hG v he) bad⟩

end SquareBound

namespace SquareBound
variable {V : Type*} {G : SimpleGraph V}

def Outside (p : ℕ → V) (n : ℕ) (x : V) : Prop := ∀ i < n, x ≠ p i

def Visits (p : ℕ → V) (n : ℕ) (x : V) : Prop := ∃ i < n, p i = x

structure Chain (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ i < n, ∀ j < n, p i = p j → i = j
  adj : ∀ i j, i < j → j < n → (G.Adj (p i) (p j) ↔ i+1 = j)

structure RingPath (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop where
  inj : ∀ i < n, ∀ j < n, p i = p j → i = j
  adj : ∀ i j, i < j → j < n → (G.Adj (p i) (p j) ↔ i+1 = j ∨ (i = 0 ∧ j+1 = n))

def NoPair (G : SimpleGraph V) (p : ℕ → V) (n : ℕ) : Prop :=
  ∀ x, Outside p n x → ∀ i, i+1 < n →
    (∀ k < n, G.Adj x (p k) ↔ k = i ∨ k = i+1) → False

def Extension (G : SimpleGraph V) : Prop :=
  ∀ (p : ℕ → V) (n : ℕ), 4 ≤ n → Chain G p n →
    (∀ q : ℕ → V, Chain G q (n+1) → (∀ i < n, Visits q (n+1) (p i)) → False) →
    Even n ∧ ∃ x, Outside p n x ∧ ∀ i < n, G.Adj x (p i) ↔ i = 0 ∨ i+1 = n

variable [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj]

omit [Nontrivial V] [DecidableRel G.Adj] in
lemma colorChain {p : ℕ → V} {n : ℕ} (h : Chain G p n) :
    ∃ A D : Finset V, Free G A ∧ Free G D ∧ D ⊆ Aᶜ ∧
      A.card + D.card = n ∧
      (∀ x ∈ A, ∃ i < n, p i = x ∧ Even i) ∧
      (∀ x ∈ D, ∃ i < n, p i = x ∧ ¬ Even i) := by
  let I := (range n).filter Even
  let J := (range n).filter (fun i => ¬ Even i)
  have noEdge {i j : ℕ} (hi : i < n) (hj : j < n) (he : Even i ↔ Even j) :
      ¬ G.Adj (p i) (p j) := by
    intro e
    rw [Nat.even_iff, Nat.even_iff] at he
    rcases lt_trichotomy i j with l | rfl | l
    · have := (h.adj i j l hj).mp e
      omega
    · exact e.ne rfl
    · have := (h.adj j i l hi).mp e.symm
      omega
  have inj (S : Finset ℕ) (hs : S ⊆ range n) : (S.image p).card = S.card := by
    apply card_image_iff.mpr
    intro i hi j hj
    exact h.inj i (mem_range.mp (hs hi)) j (mem_range.mp (hs hj))
  have evenMem : ∀ x ∈ I.image p, ∃ i < n, p i = x ∧ Even i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, rfl, he⟩
  have oddMem : ∀ x ∈ J.image p, ∃ i < n, p i = x ∧ ¬ Even i := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hi, he⟩ := mem_filter.mp hi
    exact ⟨i, mem_range.mp hi, rfl, he⟩
  refine ⟨I.image p, J.image p, ?_, ?_, ?_, ?_, evenMem, oddMem⟩
  · intro x hx y hy
    obtain ⟨i, hi, rfl, ei⟩ := evenMem x hx
    obtain ⟨j, hj, rfl, ej⟩ := evenMem y hy
    exact noEdge hi hj (iff_of_true ei ej)
  · intro x hx y hy
    obtain ⟨i, hi, rfl, ei⟩ := oddMem x hx
    obtain ⟨j, hj, rfl, ej⟩ := oddMem y hy
    exact noEdge hi hj (iff_of_false ei ej)
  · intro x hx
    apply mem_compl.mpr
    intro hy
    obtain ⟨i, hi, rfl, ei⟩ := oddMem x hx
    obtain ⟨j, hj, eq, ej⟩ := evenMem _ hy
    exact ei (h.inj j hj i hi eq ▸ ej)
  · rw [inj I (filter_subset _ _), inj J (filter_subset _ _)]
    exact (card_filter_add_card_filter_not (s := range n) Even).trans (card_range n)

omit [Nontrivial V] [DecidableRel G.Adj] in
lemma colorCycle {p : ℕ → V} {n : ℕ} (h : RingPath G p n) :
    ∃ A D : Finset V, Free G A ∧ Free G D ∧ D ⊆ Aᶜ ∧
      A.card + D.card = n-1 ∧ (∀ x ∈ A, Visits p n x) ∧ (∀ x ∈ D, Visits p n x) := by
  have c : Chain G p (n-1) := by
    constructor
    · intro i hi j hj
      exact h.inj i (by omega) j (by omega)
    · intro i j hij hj
      rw [h.adj i j hij (by omega)]
      omega
  obtain ⟨A, D, ha, hd, hs, hc, ea, ed⟩ := colorChain c
  refine ⟨A, D, ha, hd, hs, hc, ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, hi', _⟩ := ea x hx
    exact ⟨i, by omega, hi'⟩
  · intro x hx
    obtain ⟨i, hi, hi', _⟩ := ed x hx
    exact ⟨i, by omega, hi'⟩


omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma noSide {n : ℕ} {p : ℕ → V} (hn : 4 ≤ n) (h : Chain G p n)
    (maxi : ∀ q : ℕ → V, Chain G q (n+1) → (∀ i < n, Visits q (n+1) (p i)) → False)
    {x : V} (out : Outside p n x)
    (onlyEnds : ∀ i < n, G.Adj x (p i) → i = 0 ∨ i+1 = n)
    (touch : ∃ i < n, G.Adj x (p i)) :
    ∀ i < n, G.Adj x (p i) ↔ i = 0 ∨ i+1 = n := by
  have both : G.Adj x (p 0) ∧ G.Adj x (p (n-1)) := by
    obtain ⟨i,hi,e⟩ := touch
    have how := onlyEnds i hi e
    by_cases startEdge : G.Adj x (p 0)
    · refine ⟨startEdge, ?_⟩
      by_contra neg
      let q (j : ℕ) := if j = 0 then x else p (j-1)
      apply maxi q _ (fun j hj => ⟨j+1,by omega,by simp [q]⟩)
      constructor
      · intro a ha b hb eq
        unfold q at eq
        split at eq <;> split at eq
        · omega
        · exact (out (b-1) (by omega) eq).elim
        · exact (out (a-1) (by omega) eq.symm).elim
        · have := h.inj (a-1) (by omega) (b-1) (by omega) eq
          omega
      · intro a b hab hb
        have nz : b ≠ 0 := by omega
        by_cases az : a = 0
        · subst a
          simp only [q, ite_eq_left rfl, ite_eq_right nz]
          constructor
          · intro he
            rcases onlyEnds (b-1) (by omega) he with h₁ | h₂
            · omega
            · rw [show b-1 = n-1 by omega] at he
              exact (neg he).elim
          · intro eq
            rwa [show b-1 = 0 by omega]
        simp only [q, ite_eq_right az, ite_eq_right nz]
        rw [h.adj _ _ (by omega) (by omega)]
        omega
    · have last : G.Adj x (p (n-1)) := by
        rcases how with h₁ | h₂
        · subst i; contradiction
        rwa [show n-1 = i by omega]
      let q (j : ℕ) := if j = n then x else p j
      apply False.elim
      apply maxi q _ (fun j hj => ⟨j,by omega,by simp [q,hj.ne]⟩)
      constructor
      · intro a ha b hb eq
        unfold q at eq
        split at eq <;> split at eq
        · omega
        · exact (out b (by omega) eq).elim
        · exact (out a (by omega) eq.symm).elim
        · exact h.inj _ (by omega) _ (by omega) eq
      · intro a b hab hb
        have an : a ≠ n := by omega
        by_cases bn : b = n
        · subst b
          simp only [q, ite_eq_right an, ite_eq_left rfl]
          constructor
          · intro he
            exact (onlyEnds a hab he.symm).resolve_left (fun eq =>
              startEdge (by rwa [← eq, adj_comm]))
          · intro eq
            rw [show a = n-1 by omega]
            exact last.symm
        simp only [q, ite_eq_right an, ite_eq_right bn]
        exact h.adj _ _ hab (by omega)
  intro i hi
  refine ⟨onlyEnds i hi, ?_⟩
  rintro (eq | eq)
  · subst i; exact both.1
  rw [show i = n-1 by omega]
  exact both.2

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
lemma chainLinked {n : ℕ} {p : ℕ → V} (hn : 4 ≤ n) (h : Chain G p n) :
    Linked G ((Ico 1 (n-1)).image p) := by
  intro H hh x hx y hy
  have go : ∀ i, 1 ≤ i → i < n-1 → H.Reachable (p 1) (p i) := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base => exact fun _ => .refl _
    | succ i hi ih =>
      intro hi'
      exact (ih (by omega)).trans (hh _ (mem_image_of_mem p (mem_Ico.mpr ⟨hi,by omega⟩))
        _ (mem_image_of_mem p (mem_Ico.mpr ⟨by omega,hi'⟩))
        ((h.adj i (i+1) (by omega) (by omega)).mpr rfl)).reachable
  obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hy
  exact (go i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2).symm.trans
    (go j (mem_Ico.mp hj).1 (mem_Ico.mp hj).2)

/-- If no extra unit can be saved, every maximal induced path of order at
least four has even order and closes to an odd induced cycle. -/
lemma closure (hc : G.Connected) (bad : Ls G + b G < (Fintype.card V : ℝ) + 2) :
    Extension G := by
  intro p n hn h maxi
  obtain ⟨A,D,fa,fd,dis,sz,am,dm⟩ := colorChain h
  let S := (Ico 1 (n-1)).image p
  let W := S ∪ (univ.filter fun y => ∃ a ∈ S, G.Adj a y)
  have sw : S ⊆ W := subset_union_left
  have cov (x : V) (hx : x ∈ S) {y : V} (he : G.Adj x y) : y ∈ W :=
    mem_union_right _ (mem_filter.mpr ⟨mem_univ _, x,hx,he⟩)
  have grow : Grows G S W := by
    refine ⟨sw,chainLinked hn h,?_⟩
    intro x hx hn
    obtain ⟨y,hy,e⟩ := (mem_filter.mp ((mem_union.mp hx).resolve_left hn)).2
    exact ⟨y,hy,e.symm⟩
  have inside (i : ℕ) (lo : 1 ≤ i) (hi : i < n-1) : p i ∈ S :=
    mem_image_of_mem p (mem_Ico.mpr ⟨lo,hi⟩)
  have pathIn (i : ℕ) (hi : i < n) : p i ∈ W := by
    by_cases zero : i = 0
    · subst i
      exact cov _ (inside 1 le_rfl (by omega))
        ((h.adj 0 1 (by omega) (by omega)).mpr rfl).symm
    by_cases last : i+1 = n
    · exact cov _ (inside (i-1) (by omega) (by omega))
        ((h.adj (i-1) i (by omega) hi).mpr (by omega))
    exact sw (inside _ (by omega) (by omega))
  have asub : A ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl,_⟩ := am x hx
    exact pathIn _ hi
  have dsub : D ⊆ W := by
    intro x hx
    obtain ⟨i,hi,rfl,_⟩ := dm x hx
    exact pathIn _ hi
  have card : S.card ≤ n-2 := by
    have := card_image_le (s := Ico 1 (n-1)) (f := p)
    rw [Nat.card_Ico] at this
    exact this.trans (by omega)
  have out (x : V) (hx : x ∉ W) : Outside p n x := by
    intro i hi eq
    exact hx (eq.symm ▸ pathIn i hi)
  have ends (x : V) (hx : x ∉ W) :
      ∀ i < n, G.Adj x (p i) → i = 0 ∨ i+1 = n := by
    intro i hi he
    by_contra neg
    exact hx (cov _ (inside i (by omega) (by omega)) he.symm)
  have fresh : ∃ x ∉ W, ∃ i < n, G.Adj x (p i) := by
    by_contra neg
    have st : State G 2 W := by
      refine ⟨⟨p 0,pathIn _ (by omega)⟩,S,A,D,grow,fa,fd,asub,dsub,dis,by omega,?_,p 0,?_⟩
      · intro a ha y hy e
        obtain ⟨i,hi,rfl,_⟩ := am a ha
        exact neg ⟨y,hy,i,hi,e.symm⟩
      · intro a ha y hy e
        obtain ⟨i,hi,rfl,_⟩ := dm a ha
        exact (neg ⟨y,hy,i,hi,e.symm⟩).elim
    exact bad.not_ge (by simpa using bound hc st)
  obtain ⟨x,hx,touch⟩ := fresh
  have both := noSide hn h maxi (out x hx) (ends x hx) touch
  refine ⟨?_,x,out x hx,both⟩
  by_contra odd
  let R := W ∪ G.neighborFinset (p 0)
  have wr : W ⊆ R := subset_union_left
  have gr : Grows G (insert (p 0) S) R := by
    refine grow.expand (subset_insert _ _) (insert_subset (pathIn 0 (by omega)) sw) wr ?_
    intro z hz hzw
    exact ⟨_, mem_insert_self _ _, ((G.mem_neighborFinset _ _).mp
      ((mem_union.mp hz).resolve_left hzw)).symm⟩
  have dx (a : V) (ha : a ∈ D) : a ∈ S := by
    obtain ⟨i,hi,rfl,no⟩ := dm _ ha
    rw [Nat.even_iff] at no odd
    exact inside _ (by omega) (by omega)
  have xr : x ∈ R := mem_union_right _ ((G.mem_neighborFinset _ _).mpr
    ((both 0 (by omega)).mpr (.inl rfl)).symm)
  have st : State G 2 R := by
    refine ⟨⟨x,xr⟩,_,A,insert x D,gr,fa,fd.add (fun a ha e => hx (cov a (dx a ha) e)),
      asub.trans wr,insert_subset xr (dsub.trans wr),
      insert_subset (mem_compl.mpr (fun ha => hx (asub ha))) dis,?_,?_,x,?_⟩
    · have hsz := card_insert_le (p 0) S
      rw [card_insert_of_notMem (show x ∉ D from fun h => hx (dsub h))]
      omega
    · intro a ha y hy he
      obtain ⟨i,hi,rfl,_⟩ := am _ ha
      have hw : y ∉ W := fun hyw => hy (wr hyw)
      have adj := noSide hn h maxi (out y hw) (ends y hw) ⟨i,hi,he.symm⟩
      exact hy (mem_union_right _ ((G.mem_neighborFinset _ _).mpr
        ((adj 0 (by omega)).mpr (.inl rfl)).symm))
    · intro a ha y hy e
      exact (mem_insert.mp ha).resolve_right (fun had => hy (wr (cov a (dx a had) e)))
  exact bad.not_ge (by simpa using bound hc st)

section CycleConstruction
/- A cyclic change of origin, with either orientation. -/
def rho (n a : ℕ) (back : Bool) (i : ℕ) : ℕ :=
  if back then if i ≤ a then a-i else n+a-i
  else if a+i < n then a+i else a+i-n

lemma rho_lt {n a i : ℕ} (ha : a < n) (b : Bool) (hi : i < n) :
    rho n a b i < n := by
  cases b <;> simp only [rho, Bool.false_eq_true, ite_true, ite_false] <;> split <;> omega

lemma rho_zero {n a : ℕ} (ha : a < n) (b : Bool) : rho n a b 0 = a := by
  cases b <;> simp [rho, ha]

lemma rho_surj {n a i : ℕ} (ha : a < n) (b : Bool) (hi : i < n) :
    ∃ j < n, rho n a b j = i := by
  cases b
  · by_cases h : a ≤ i
    · exact ⟨i-a, by omega, by simp only [rho, Bool.false_eq_true, ite_false]; split <;> omega⟩
    exact ⟨n+i-a, by omega, by simp only [rho, Bool.false_eq_true, ite_false]; split <;> omega⟩
  · exact ⟨rho n a true i, rho_lt ha _ hi,
      by simp only [rho, ite_true]; split_ifs <;> omega⟩

lemma rho_inj {n a i j : ℕ} (_ha : a < n) (b : Bool) (hi : i < n) (hj : j < n)
    (e : rho n a b i = rho n a b j) : i = j := by
  cases b <;> simp only [rho, Bool.false_eq_true, ite_true, ite_false] at e <;>
    split_ifs at e <;> omega

def around (n i j : ℕ) : Prop :=
  i+1 = j ∨ j+1 = i ∨ (i = 0 ∧ j+1 = n) ∨ (j = 0 ∧ i+1 = n)

lemma rho_around {n a i j : ℕ} (ha : a < n) (b : Bool) (hi : i < n) (hj : j < n) :
    around n (rho n a b i) (rho n a b j) ↔ around n i j := by
  cases b <;> simp only [rho, Bool.false_eq_true, ite_true, ite_false] <;>
    split_ifs <;> unfold around <;> omega

variable {p : ℕ → V} {n a : ℕ} {v z : V}

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma RingPath.adj_around (cy : RingPath G p n) {i j : ℕ}
    (hi : i < n) (hj : j < n) (hne : i ≠ j) :
    G.Adj (p i) (p j) ↔ around n i j := by
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · rw [cy.adj i j h hj]
    unfold around
    omega
  · rw [G.adj_comm, cy.adj j i h hi]
    unfold around
    omega

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma RingPath.turn (cy : RingPath G p n) (ha : a < n) (b : Bool) :
    RingPath G (fun i => p (rho n a b i)) n := by
  constructor
  · intro i hi j hj he
    exact rho_inj ha b hi hj (cy.inj _ (rho_lt ha b hi) _ (rho_lt ha b hj) he)
  · intro i j hij hj
    have hi := hij.trans hj
    have hn : rho n a b i ≠ rho n a b j := fun h => hij.ne (rho_inj ha b hi hj h)
    rw [cy.adj_around (rho_lt ha b hi) (rho_lt ha b hj) hn, rho_around ha b hi hj]
    unfold around
    omega

omit [Fintype V] [DecidableEq V] [Nontrivial V] in
lemma turn_visits (ha : a < n) (b : Bool) (x : V) :
    Visits (fun i => p (rho n a b i)) n x ↔ Visits p n x := by
  constructor
  · rintro ⟨i,hi,rfl⟩
    exact ⟨_,rho_lt ha b hi,rfl⟩
  · rintro ⟨j,hj,rfl⟩
    obtain ⟨i,hi,e⟩ := rho_surj ha b hj
    exact ⟨i,hi, congrArg p e⟩

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma sq_close (path : Chain G p n) (x : V) (out : Outside p n x)
    (link : ∀ i < n, G.Adj x (p i) ↔ i = 0 ∨ i+1 = n) :
    ∃ q, RingPath G q (n+1) ∧ ∀ i < n, q i = p i := by
  let q (i : ℕ) := if i < n then p i else x
  have he (i : ℕ) (hi : i < n) : q i = p i := ite_eq_left hi
  refine ⟨q, ⟨?_, ?_⟩, he⟩
  · intro i hi j hj e
    unfold q at e
    split_ifs at e with ii jj jj
    · exact path.inj i ii j jj e
    · exact (out i ii e.symm).elim
    · exact (out j jj e).elim
    · omega
  · intro i j hij hj
    have hi : i < n := by omega
    rw [he i hi]
    by_cases h : j < n
    · rw [he j h, path.adj i j hij h]
      omega
    have je : j = n := by omega
    subst j
    rw [show q n = x from ite_eq_right (by omega), G.adj_comm, link i hi]
    omega

def Longest (G : SimpleGraph V) (v z : V) (n : ℕ) :=
  ∀ q : ℕ → V, Chain G q n → Visits q n v → Visits q n z → False

omit [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
/-- Maximize the number of vertices of an induced path containing
both distinguished vertices. Its endpoints close up to an odd hole. -/
lemma sq_longest (extn : Extension G)
    (startp : ∃ q : ℕ → V, Chain G q 4 ∧ Visits q 4 v ∧ Visits q 4 z) :
    ∃ p n, 5 ≤ n ∧ Odd n ∧ RingPath G p n ∧ Visits p n v ∧ Visits p n z ∧ Longest G v z n := by
  classical
  let P (k : ℕ) := ∃ q : ℕ → V, Chain G q k ∧ Visits q k v ∧ Visits q k z
  have small (k : ℕ) (hk : P k) : k ≤ Fintype.card V := by
    obtain ⟨q,cp,-⟩ := hk
    have inj : Function.Injective (fun i : Fin k => q i.val) := by
      exact fun i j he => Fin.ext (cp.inj _ i.isLt _ j.isLt he)
    simpa using Fintype.card_le_of_injective _ inj
  let L := (range (Fintype.card V + 1)).filter P
  have mem (k : ℕ) (hk : P k) : k ∈ L :=
    mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le (small k hk)), hk⟩
  have ne : L.Nonempty := ⟨4, mem _ startp⟩
  let k := L.max' ne
  obtain ⟨q, cp, hv, hz⟩ := (mem_filter.mp (L.max'_mem ne)).2
  have lo : 4 ≤ k := le_max' _ _ (mem _ startp)
  have no : Longest G v z (k+1) := by
    intro w hw h1 h2
    have bad : k+1 ≤ k := le_max' _ _ (mem _ ⟨w,hw,h1,h2⟩)
    omega
  have maxp : ∀ w : ℕ → V, Chain G w (k+1) → (∀ i < k, Visits w (k+1) (q i)) → False := by
    intro w hw hh
    obtain ⟨iv, hiv, hev⟩ := hv
    obtain ⟨iz, hiz, hez⟩ := hz
    exact no w hw (hev ▸ hh iv hiv) (hez ▸ hh iz hiz)
  obtain ⟨even,x,out,link⟩ := extn q k lo cp maxp
  obtain ⟨w,cy,he⟩ := sq_close cp x out link
  have keep (u : V) (h : Visits q k u) : Visits w (k+1) u := by
    obtain ⟨i,hi,eq⟩ := h
    exact ⟨i, by omega, (he i hi).trans eq⟩
  obtain ⟨a,ha⟩ := even
  exact ⟨w,k+1, by omega, ⟨a, by omega⟩,cy,keep _ hv,keep _ hz,no⟩

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
/-- Replace vertex zero by an outside neighbour of exactly zero and one.
The result is a path as long as the original cycle. -/
lemma sq_replace (_hn : 5 ≤ n) (cy : RingPath G p n) (hv : Visits p n v)
    (hz : Visits p n z) (no : Longest G v z n)
    (hv' : p 0 ≠ v) (hz' : p 0 ≠ z)
    (x : V) (out : Outside p n x)
    (link : ∀ i < n, G.Adj x (p i) ↔ i = 0 ∨ i = 1) : False := by
  let q (i : ℕ) := if i = 0 then x else p i
  have keep (u : V) (hu : Visits p n u) (h0 : p 0 ≠ u) : Visits q n u := by
    obtain ⟨i,hi,e⟩ := hu
    have ne : i ≠ 0 := by intro h; subst i; contradiction
    exact ⟨i,hi,by simpa [q,ne] using e⟩
  apply no q _ (keep v hv hv') (keep z hz hz')
  constructor
  · intro i hi j hj e
    unfold q at e
    split_ifs at e with ii jj jj
    · omega
    · exact (out j hj e).elim
    · exact (out i hi e.symm).elim
    · exact cy.inj _ hi _ hj e
  · intro i j hij hj
    have hj0 : j ≠ 0 := by omega
    rw [show q j = p j from ite_eq_right hj0]
    by_cases h : i = 0
    · rw [show q i = x from ite_eq_left h, link j hj]
      omega
    rw [show q i = p i from ite_eq_right h, cy.adj i j hij hj]
    omega

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma sq_pair_turn (hn : 5 ≤ n) (cy : RingPath G p n) (hv : Visits p n v)
    (hz : Visits p n z) (no : Longest G v z n) (a : ℕ) (ha : a < n)
    (hv' : p a ≠ v) (hz' : p a ≠ z) (b : Bool)
    (x : V) (out : Outside p n x)
    (link : ∀ i < n, G.Adj x (p i) ↔ i = a ∨ i = rho n a b 1) : False := by
  apply sq_replace hn (cy.turn ha b) ((turn_visits ha b v).mpr hv)
    ((turn_visits ha b z).mpr hz) no (by rwa [rho_zero ha]) (by rwa [rho_zero ha]) x
  · exact fun i hi => out _ (rho_lt ha b hi)
  · intro i hi
    rw [link _ (rho_lt ha b hi)]
    constructor
    · rintro (h | h)
      · exact Or.inl (rho_inj ha b hi (by omega) (h.trans (rho_zero ha b).symm))
      · exact Or.inr (rho_inj ha b hi (by omega) h)
    · rintro (rfl | rfl)
      · exact Or.inl (rho_zero ha b)
      · exact Or.inr rfl

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
/-- In a consecutive pair at least one vertex is neither v nor z.
Rotate and possibly reverse the cycle to put that vertex at index zero. -/
lemma sq_no_pair (hn : 5 ≤ n) (cy : RingPath G p n) (hv : Visits p n v)
    (hz : Visits p n z) (no : Longest G v z n) (nonadj : ¬ G.Adj v z) :
    NoPair G p n := by
  intro x out i hi link
  have he : G.Adj (p i) (p (i+1)) := (cy.adj _ _ (by omega) hi).mpr (Or.inl rfl)
  by_cases h : p i = v ∨ p i = z
  · have ne1 : p (i+1) ≠ v := by
      intro e
      rw [e] at he
      rcases h with h | h <;> rw [h] at he
      · exact he.ne rfl
      exact nonadj he.symm
    have ne2 : p (i+1) ≠ z := by
      intro e
      rw [e] at he
      rcases h with h | h <;> rw [h] at he
      · exact nonadj he
      exact he.ne rfl
    refine sq_pair_turn hn cy hv hz no (i+1) hi ne1 ne2 true x out ?_
    intro k hk
    rw [link k hk, show rho n (i+1) true 1 = i by simp [rho]]
    exact or_comm
  refine sq_pair_turn hn cy hv hz no i (by omega) (not_or.mp h).1 (not_or.mp h).2 false x out ?_
  intro k hk
  rw [link k hk, show rho n i false 1 = i+1 by simp [rho, hi]]

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma sq_spacing (hc : G.Connected) {d : ℕ} (cy : RingPath G p n)
    (hn : 5 ≤ n) (hd : d < n) (h0 : p 0 = v) (hdz : p d = z)
    (hz : G.dist v z = 3) : 3 ≤ d ∧ d+3 ≤ n := by
  have h : G.dist (p 0) (p d) = 3 := by rwa [h0,hdz]
  have hpos : d ≠ 0 := by intro e; rw [e,dist_self] at h; omega
  have hadj : ¬ G.Adj (p 0) (p d) := fun he => by
    rw [dist_eq_one_iff_adj.mpr he] at h; omega
  rw [cy.adj 0 d (by omega) hd] at hadj
  have far (i : ℕ) (hi : G.Adj (p 0) (p i)) (hi' : G.Adj (p i) (p d)) : False := by
    have := hc.dist_triangle (u := p 0) (v := p i) (w := p d)
    rw [dist_eq_one_iff_adj.mpr hi, dist_eq_one_iff_adj.mpr hi'] at this
    omega
  constructor
  · by_contra hlo
    apply far 1
    · rw [cy.adj 0 1 (by omega) (by omega)]; omega
    rw [cy.adj 1 d (by omega) hd]; omega
  · by_contra hhi
    apply far (n-1)
    · rw [cy.adj 0 (n-1) (by omega) (by omega)]; omega
    rw [G.adj_comm, cy.adj d (n-1) (by omega) (by omega)]
    omega

omit [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
/-- Orient the cycle so its return arc has at least four edges. -/
lemma getCycle (hc : G.Connected) (extn : Extension G) {v z : V}
    (hz : G.dist v z = 3)
    (startp : ∃ q : ℕ → V, Chain G q 4 ∧ Visits q 4 v ∧ Visits q 4 z) :
    ∃ (p : ℕ → V) (n d : ℕ), 3 ≤ d ∧ d+4 ≤ n ∧ p 0 = v ∧ p d = z ∧
      RingPath G p n ∧ NoPair G p n := by
  obtain ⟨q,m,hm,odd,cy,hv,hz',no⟩ := sq_longest extn startp
  obtain ⟨a,ha,ha'⟩ := hv
  let w (i : ℕ) := q (rho m a false i)
  have cw : RingPath G w m := cy.turn ha false
  have h0 : w 0 = v := by rw [show w 0 = q a from congrArg q (rho_zero ha false),ha']
  obtain ⟨d,hd,hd'⟩ := (turn_visits ha false z).mpr hz'
  change w d = z at hd'
  obtain ⟨lo,hi⟩ := sq_spacing hc cw hm hd h0 hd' hz
  have nonadj : ¬ G.Adj v z := fun e => by rw [dist_eq_one_iff_adj.mpr e] at hz; omega
  have nop (p : ℕ → V) (cp : RingPath G p m) (e0 : p 0 = v)
      (k : ℕ) (hk : k < m) (ek : p k = z) : NoPair G p m :=
    sq_no_pair hm cp ⟨0, by omega, e0⟩ ⟨k,hk,ek⟩ no nonadj
  by_cases e : d+4 ≤ m
  · exact ⟨w,m,d,lo,e,h0,hd',cw,nop _ cw h0 d hd hd'⟩
  obtain ⟨j,hj⟩ := odd
  let t (i : ℕ) := w (rho m 0 true i)
  have ct : RingPath G t m := cw.turn (by omega) true
  have ht0 : t 0 = v := by simpa [t, rho] using h0
  have ht' : t (m-d) = z := by
    have e' : rho m 0 true (m-d) = d := by simp only [rho, ite_true]; split <;> omega
    exact (congrArg w e').trans hd'
  exact ⟨t,m,m-d,by omega,by omega,ht0,ht',ct,nop _ ct ht0 (m-d) (by omega) ht'⟩

end CycleConstruction

namespace GapPair
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} {n i j a b : ℕ} {f : ℕ → V}

/-- Positions retained after omitting two nonoverlapping pairs. -/
def keep (n i j k : ℕ) : Prop :=
  k < n ∧ (k < i ∨ (i + 1 < k ∧ k < j) ∨ j + 1 < k)

omit [Fintype V] [DecidableEq V] in
lemma reach_interval (H : SimpleGraph V) (f : ℕ → V) {l r : ℕ}
    (step : ∀ k, l ≤ k → k + 1 ≤ r → H.Adj (f k) (f (k+1))) :
    ∀ x y, l ≤ x → x ≤ r → l ≤ y → y ≤ r → H.Reachable (f x) (f y) := by
  have from_l (z : ℕ) (hz : l ≤ z) (hu : z ≤ r) : H.Reachable (f l) (f z) := by
    induction z, hz using Nat.le_induction with
    | base => exact .rfl
    | succ k hk ih => exact (ih (by omega)).trans (step k hk hu).reachable
  exact fun x y hxl hxr hyl hyr => (from_l x hxl hxr).symm.trans (from_l y hyl hyr)

omit [Fintype V] [DecidableEq V] in
lemma reach_kept (H : SimpleGraph V) {t : V} (ha : i+1 < a) (ha' : a < j)
    (hb : b < i ∨ j+1 < b) (hb' : b < n) (hj : j+1 < n)
    (ta : H.Adj t (f a)) (tb : H.Adj t (f b))
    (near : ∀ x y, keep n i j x → keep n i j y →
      (x+1=y ∨ x+1=n ∧ y=0) → H.Adj (f x) (f y)) :
    ∀ x, keep n i j x → H.Reachable t (f x) := by
  have mid := reach_interval H f (l:=i+2) (r:=j-1) (fun k h1 h2 =>
    near _ _ (by unfold keep; omega) (by unfold keep; omega) (.inl rfl))
  have hi := reach_interval H f (l:=j+2) (r:=n-1) (fun k h1 h2 =>
    near _ _ (by unfold keep; omega) (by unfold keep; omega) (.inl rfl))
  have lo (p : 0 < i) := reach_interval H f (l:=0) (r:=i-1) (fun k h1 h2 =>
    near _ _ (by unfold keep; omega) (by unfold keep; omega) (.inl rfl))
  have bridge (x y : ℕ) (hx : x < i) (hy : j+1 < y) (hn : y < n) :
      H.Reachable (f x) (f y) := by
    have e : H.Adj (f (n-1)) (f 0) := near _ _ (by unfold keep; omega)
      (by unfold keep; omega) (.inr ⟨by omega,rfl⟩)
    exact (lo (by omega) x 0 (by omega) (by omega) (by omega) (by omega)).trans
      (e.symm.reachable.trans (hi (n-1) y (by omega) le_rfl (by omega) (by omega)))
  rintro x ⟨hxn, hxi | hxm | hxj⟩
  · rcases hb with l | r
    · exact tb.reachable.trans (lo (by omega) b x (by omega) (by omega) (by omega) (by omega))
    · exact tb.reachable.trans (bridge x b hxi r hb').symm
  · exact ta.reachable.trans (mid a x (by omega) (by omega) (by omega) (by omega))
  · rcases hb with l | r
    · exact tb.reachable.trans (bridge b x l hxj hxn)
    · exact tb.reachable.trans (hi b x (by omega) (by omega) (by omega) (by omega))

omit [Fintype V] [DecidableEq V] in
lemma near_kept (h0 : 7 ≤ n) (h1 : i+3 ≤ j) (h2 : j+3 ≤ n+i) (h3 : j+1 < n)
    (x : ℕ) (hx : x < n) (hn : ¬ keep n i j x) :
    ∃ y, keep n i j y ∧
      (x+1=y ∨ y+1=x ∨ (x=0 ∧ y+1=n) ∨ (y=0 ∧ x+1=n)) := by
  unfold keep at *
  by_cases e : x = i
  · by_cases s : i = 0
    · exact ⟨n-1, by omega⟩
    exact ⟨i-1, by omega⟩
  by_cases e' : x = i+1
  · exact ⟨i+2, by omega⟩
  by_cases e'' : x = j
  · exact ⟨j-1, by omega⟩
  by_cases s : j+2 = n
  · exact ⟨0, by omega⟩
  exact ⟨j+2, by omega⟩


omit [Fintype V] [DecidableEq V] in
lemma ring_adj (cy : RingPath G f n) {x y : ℕ} (hx : x < n) (hy : y < n) (hn : 7 ≤ n) :
    G.Adj (f x) (f y) ↔
      (x+1=y ∨ y+1=x ∨ (x=0 ∧ y+1=n) ∨ (y=0 ∧ x+1=n)) := by
  rcases lt_trichotomy x y with h | rfl | h
  · rw [cy.adj _ _ h hy]
    omega
  · simp only [G.irrefl, false_iff]
    omega
  · rw [adj_comm, cy.adj _ _ h hx]
    omega

variable [Nontrivial V] [DecidableRel G.Adj]

lemma force_pair (hc : G.Connected)
    (bad : Ls G + SimpleGraph.b G < (Fintype.card V : ℝ) + 2)
    (hn : 7 ≤ n) (cy : RingPath G f n)
    (hij : i+3 ≤ j) (hji : j+3 ≤ n+i) (hj : j+1 < n)
    {x : V} (out : Outside f n x)
    (miss : ∀ k, keep n i j k → ¬ G.Adj x (f k)) (k : ℕ) (hk : k=i ∨ k=j) :
    G.Adj x (f k) ↔ G.Adj x (f (k+1)) := by
  let l := if k = 0 then n-1 else k-1
  let r := if k+2 < n then k+2 else 0
  have kl : keep n i j l := by unfold keep l; split <;> omega
  have kr : keep n i j r := by unfold keep r; split <;> omega
  have k0 : k < n := by omega
  have k1 : k+1 < n := by omega
  have adj0 : G.Adj (f k) (f l) :=
    (ring_adj cy k0 kl.1 hn).mpr (by unfold l; split <;> omega)
  have adj1 : G.Adj (f (k+1)) (f r) :=
    (ring_adj cy k1 kr.1 hn).mpr (by unfold r; split <;> omega)
  have adj : G.Adj (f k) (f (k+1)) :=
    (ring_adj cy k0 k1 hn).mpr (.inl rfl)
  have n0 : ¬ G.Adj (f l) (f (k+1)) := by
    rw [ring_adj cy kl.1 k1 hn]
    unfold l; split <;> omega
  have n1 : ¬ G.Adj (f r) (f k) := by
    rw [ring_adj cy kr.1 k0 hn]
    unfold r; split <;> omega
  constructor
  · intro e
    by_contra ne
    exact bad.not_ge (claw_bound hc e.symm adj0 adj (out _ kl.1) (out _ k1)
      (fun q => (show l ≠ k+1 by unfold l; split <;> omega) (cy.inj _ kl.1 _ k1 q))
      (miss l kl) ne n0)
  · intro e
    by_contra ne
    exact bad.not_ge (claw_bound hc e.symm adj1 adj.symm (out _ kr.1) (out _ k0)
      (fun q => (show r ≠ k by unfold r; split <;> omega) (cy.inj _ kr.1 _ k0 q))
      (miss r kr) ne n1)

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
lemma core_card {t : V} (hij : i+3 ≤ j) (hj : j+1 < n) :
    (insert t (((range n) \ {i,i+1,j,j+1}).image f)).card + 2 ≤ n-1 := by
  have e : ({i,i+1,j,j+1} : Finset ℕ).card = 4 := by
    simp [show i ≠ j by omega, show i ≠ j+1 by omega, show i+1 ≠ j by omega]
  have sub : ({i,i+1,j,j+1} : Finset ℕ) ⊆ range n := by
    intro k hk
    simp only [mem_insert, mem_singleton] at hk
    rw [mem_range]
    omega
  have h := card_sdiff_add_card_eq_card sub
  rw [card_range,e] at h
  have lim : (((range n) \ {i,i+1,j,j+1}).image f).card ≤ ((range n) \ {i,i+1,j,j+1}).card :=
    card_image_le
  have := card_insert_le t (((range n) \ {i,i+1,j,j+1}).image f)
  omega

end GapPair

lemma gap (hc : G.Connected)
    (bad : Ls G + b G < (Fintype.card V : ℝ) + 2)
    {p : ℕ → V} {n i j a b' : ℕ} (hn : 7 ≤ n) (cy : RingPath G p n) (np : NoPair G p n)
    (hij : i+3 ≤ j) (hji : j+3 ≤ n+i) (hj : j+1 < n)
    (ha : i+1 < a) (ha' : a < j) (hb : b' < i ∨ j+1 < b') (hb' : b' < n)
    {t : V} (ht : Outside p n t) (hta : G.Adj t (p a)) (htb : G.Adj t (p b')) :
    ∃ x, Outside p n x ∧ ∀ k < n, G.Adj x (p k) ↔
      k = i ∨ k = i+1 ∨ k = j ∨ k = j+1 := by
  classical
  let K := (range n) \ {i,i+1,j,j+1}
  let S := insert t (K.image p)
  have kt (k : ℕ) : k ∈ K ↔ GapPair.keep n i j k := by
    simp only [K, mem_sdiff, mem_range, mem_insert, mem_singleton, GapPair.keep]
    omega
  have inside (k : ℕ) (hk : GapPair.keep n i j k) : p k ∈ S :=
    mem_insert_of_mem (mem_image_of_mem p ((kt k).mpr hk))
  have ts : t ∈ S := mem_insert_self _ _
  have around (k : ℕ) (hk : k < n) (no : p k ∉ S) : ∃ s ∈ S, G.Adj (p k) s := by
    obtain ⟨l,hl,e⟩ := GapPair.near_kept hn hij hji hj k hk (fun h => no (inside k h))
    exact ⟨p l,inside l hl,(GapPair.ring_adj cy hk hl.1 hn).mpr e⟩
  have link : Linked G S := by
    intro H inc
    have reach : ∀ x ∈ S, H.Reachable t x := by
      intro x hx
      rcases mem_insert.mp hx with rfl | hx
      · exact .rfl
      obtain ⟨k,hk,rfl⟩ := mem_image.mp hx
      apply GapPair.reach_kept (f := p) H ha ha' hb hb' hj
        (inc _ ts _ (inside a (by unfold GapPair.keep; omega)) hta)
        (inc _ ts _ (inside b' (by unfold GapPair.keep; omega)) htb) _ k ((kt k).mp hk)
      intro u v hu hv e
      exact inc _ (inside u hu) _ (inside v hv) ((GapPair.ring_adj cy hu.1 hv.1 hn).mpr (by omega))
    exact fun x hx y hy => (reach x hx).symm.trans (reach y hy)
  have witness : ∃ x, Outside p n x ∧ (∃ k < n, G.Adj x (p k)) ∧ ∀ s ∈ S, ¬ G.Adj x s := by
    by_contra! h
    let U := S ∪ (univ.filter fun x => ∃ k < n, G.Adj x (p k))
    have cover (x : V) (w : Visits p n x) : x ∈ U := by
      obtain ⟨k,hk,rfl⟩ := w
      by_cases good : p k ∈ S
      · exact mem_union_left _ good
      obtain ⟨l,hl,e⟩ := GapPair.near_kept hn hij hji hj k hk (fun h => good (inside k h))
      exact mem_union_right _ (mem_filter.mpr ⟨mem_univ _,l,hl.1,
        (GapPair.ring_adj cy hk hl.1 hn).mpr e⟩)
    have grow : Grows G S U := by
      refine ⟨subset_union_left, link, ?_⟩
      intro x hx xs
      by_cases out : Outside p n x
      · exact h x out (mem_filter.mp ((mem_union.mp hx).resolve_left xs)).2
      unfold Outside at out
      push Not at out
      obtain ⟨k,hk,rfl⟩ := out
      exact around k hk xs
    have stop (x : V) (w : Visits p n x) (y : V) (no : y ∉ U) : ¬ G.Adj x y := by
      obtain ⟨k,hk,rfl⟩ := w
      exact fun he => no (mem_union_right _ (mem_filter.mpr ⟨mem_univ _,k,hk,he.symm⟩))
    obtain ⟨A,D,fa,fd,dis,sz,wa,wd⟩ := colorCycle cy
    have st : State G 2 U := by
      refine ⟨⟨t,grow.sub ts⟩, S,A,D,grow,fa,fd,fun _ e => cover _ (wa _ e),
        fun _ e => cover _ (wd _ e),dis,?_,fun _ e => stop _ (wa _ e),t,?_⟩
      · rw [sz]
        exact GapPair.core_card (t := t) (f := p) hij hj
      · exact fun _ e _ no he => (stop _ (wd _ e) _ no he).elim
    exact bad.not_ge (by simpa using bound hc st)
  obtain ⟨x,out,⟨l,hl,el⟩,none⟩ := witness
  have miss (k : ℕ) (hk : GapPair.keep n i j k) : ¬ G.Adj x (p k) := none _ (inside k hk)
  have only (k : ℕ) (hk : k < n) (ex : G.Adj x (p k)) :
      k=i ∨ k=i+1 ∨ k=j ∨ k=j+1 := by
    have h : ¬ GapPair.keep n i j k := fun he => miss k he ex
    unfold GapPair.keep at h
    omega
  have fi := GapPair.force_pair hc bad hn cy hij hji hj out miss i (.inl rfl)
  have fj := GapPair.force_pair hc bad hn cy hij hji hj out miss j (.inr rfl)
  have some : G.Adj x (p i) ∨ G.Adj x (p j) := by
    rcases only l hl el with rfl | rfl | rfl | rfl
    · exact .inl el
    · exact .inl (fi.mpr el)
    · exact .inr el
    · exact .inr (fj.mpr el)
  have ei : G.Adj x (p i) := by
    by_contra no
    have ej := some.resolve_left no
    apply np x out j hj
    intro k hk
    constructor
    · intro e
      rcases only k hk e with rfl | rfl | h
      · exact (no e).elim
      · exact (no (fi.mpr e)).elim
      · exact h
    rintro (rfl | rfl)
    · exact ej
    · exact fj.mp ej
  have ej : G.Adj x (p j) := by
    by_contra no
    apply np x out i (by omega)
    intro k hk
    constructor
    · intro e
      rcases only k hk e with a | b | rfl | rfl
      · exact .inl a
      · exact .inr b
      · exact (no e).elim
      · exact (no (fj.mpr e)).elim
    rintro (rfl | rfl)
    · exact ei
    · exact fi.mp ei
  refine ⟨x,out,fun k hk => ⟨only k hk, ?_⟩⟩
  rintro (rfl | rfl | rfl | rfl)
  · exact ei
  · exact fi.mp ei
  · exact ej
  · exact fj.mp ej


omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma initial (hc : G.Connected) {v z : V} (hz : G.dist v z = 3) :
    ∃ q : ℕ → V, Chain G q 4 ∧ Visits q 4 v ∧ Visits q 4 z := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist v z
  have level (i : ℕ) (hi : i < 4) : G.dist v (p.getVert i) = i := by
    have h₁ := dist_le (p.take i)
    have h₂ := dist_le (p.drop i)
    rw [Walk.take_length] at h₁
    rw [Walk.drop_length] at h₂
    have := hc.dist_triangle (u := v) (v := p.getVert i) (w := z)
    omega
  refine ⟨p.getVert, ?_, ⟨0, by decide, p.getVert_zero⟩, ⟨p.length, by omega, p.getVert_length⟩⟩
  constructor
  · intro i hi j hj e
    exact (level i hi).symm.trans ((congrArg (G.dist v) e).trans (level j hj))
  · intro i j hij hj
    constructor
    · intro e
      have := e.diff_dist_adj (u := v)
      have := level i (by omega)
      have := level j hj
      omega
    · rintro rfl
      exact p.adj_getVert_succ (by omega)


/- The vertex in layer three cannot be unique in a tight graph. -/
open scoped Classical in
lemma noSingleton (hc : G.Connected) {v : V}
    (ecc : (G.eccent v).toNat = 3)
    (degree : (graphSquare G).degree v + 2 = Fintype.card V)
    (bad : Ls G + b G < (Fintype.card V : ℝ) + 2) : False := by
  obtain ⟨z,hz⟩ := G.exists_edist_eq_eccent_of_finite v
  have far : G.dist v z = 3 := by simp only [SimpleGraph.dist,hz,ecc]
  have noCommon (x : V) (hx : G.Adj x v) (hx' : G.Adj x z) : False := by
    have := hc.dist_triangle (u := v) (v := x) (w := z)
    rw [far,dist_eq_one_iff_adj.mpr hx.symm,dist_eq_one_iff_adj.mpr hx'] at this
    omega
  let H := graphSquare G
  let B := insert v (H.neighborFinset v)
  have size : B.card + 1 = Fintype.card V := by
    unfold B
    rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree]
    exact degree
  have outs : z ∉ B := by
    intro h
    rcases mem_insert.mp h with rfl | hn
    · simp at far
    have h' : G.edist v z ≤ 2 := ((H.mem_neighborFinset v z).mp hn).2
    rw [← (hc v z).coe_dist_eq_edist, far] at h'
    norm_num at h'
  have allv : insert z B = univ := eq_univ_of_card _
    (by rw [card_insert_of_notMem outs]; exact size)
  obtain ⟨p,n,d,hd,hd',e0,ed,cy,np⟩ := getCycle hc (closure hc bad) far (initial hc far)
  have hn : 7 ≤ n := by omega
  -- Follow the longer arc one step beyond z. This vertex y has distance
  -- two from v. A common neighbour t of v,y cannot lie on the cycle.
  let y := p (d+1)
  have nyz : y ≠ z := by
    intro he
    have := cy.inj (d+1) (by omega) d (by omega) (he.trans ed.symm)
    omega
  have nyv : y ≠ v := by
    intro he
    have := cy.inj (d+1) (by omega) 0 (by omega) (he.trans e0.symm)
    omega
  have nvy : ¬ G.Adj v y := by
    intro e
    rw [← e0] at e
    have := (cy.adj 0 (d+1) (by omega) (by omega)).mp e
    omega
  have yb : y ∈ B := (mem_insert.mp (allv.symm ▸ mem_univ y : y ∈ insert z B)).resolve_left nyz
  have le : G.edist v y ≤ 2 :=
    ((H.mem_neighborFinset v y).mp ((mem_insert.mp yb).resolve_left nyv)).2
  have dy : G.dist v y = 2 := by
    have lo := hc.one_lt_dist_of_ne_of_not_adj nyv.symm nvy
    rw [← (hc v y).coe_dist_eq_edist] at le
    have : G.dist v y ≤ 2 := by exact_mod_cast le
    omega
  have ee : G.edist v y = 2 := by rw [← (hc v y).coe_dist_eq_edist,dy]; norm_num
  obtain ⟨t,ht⟩ := (edist_eq_two_iff.mp ee).2.2
  obtain ⟨vt,yt⟩ := G.mem_commonNeighbors.mp ht
  have tv : G.Adj t (p 0) := e0.symm ▸ vt.symm
  have ty : G.Adj t (p (d+1)) := yt.symm
  have ot : Outside p n t := by
    intro i hi eq
    rw [eq] at tv ty
    have pos : 0 < i := Nat.pos_of_ne_zero (fun he => tv.ne (congrArg p he))
    have ans := (cy.adj 0 i pos hi).mp tv.symm
    rcases lt_trichotomy i (d+1) with l | equal | l
    · have := (cy.adj _ _ l (by omega)).mp ty
      omega
    · exact ty.ne (congrArg p equal)
    have := (cy.adj _ _ l hi).mp ty.symm
    omega
  -- The shortcut t first forces a second shortcut x. Applied to x,
  -- the two-gap lemma forces a common neighbour of v,z.
  obtain ⟨x,ox,ex⟩ := gap hc bad (i := d-1) (j := n-2) (a := d+1) (b' := 0)
    hn cy np (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ot ty tv
  have xa : G.Adj x (p (d-1)) := (ex _ (by omega)).mpr (by omega)
  have xb : G.Adj x (p (n-1)) := (ex _ (by omega)).mpr (by omega)
  obtain ⟨w,_,ew⟩ := gap hc bad (i := 0) (j := d) (a := d-1) (b' := n-1)
    hn cy np (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    ox xa xb
  exact noCommon w (by rw [← e0]; exact (ew 0 (by omega)).mpr (by omega))
    (by rw [← ed]; exact (ew d (by omega)).mpr (by omega))

end SquareBound

open scoped Classical in
theorem proof183 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  by_contra neg
  obtain ⟨v,hv,hd,_,bad⟩ := SquareBound.reduction183 G h neg
  exact SquareBound.noSingleton h hv hd bad

open scoped Classical in
theorem proof182 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) :
    let H := graphSquare G
    let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
    ((B.sup fun v => H.degree v : ℕ) : ℝ) + G.diam ≤ Ls G + b G := by
  by_contra neg
  obtain ⟨v,hv,hd,_,bad⟩ := SquareBound.reduction182 G hG neg
  exact SquareBound.noSingleton hG hv hd bad

#print axioms proof183
#print axioms proof182
