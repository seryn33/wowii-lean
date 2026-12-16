import FormalConjectures.WrittenOnTheWallII.GraphConjecture177

/-!
A proof of WOWII 177 using a growing connected dominating set.
The imported conjecture is used only for the definitions.

Let A be a maximum independent set, with r in A such that all other
members have degree at least the second-smallest degree σ. For any
independent set D outside A, we have b ≥ |A| + |D|. To bound Ls, grow
a connected set S dominating a visited set U. Each step adds a vertex
to U while promoting at most one old vertex to S. In particular |U|-|S|
never decreases.

If a vertex of A other than r has two nonadjacent neighbours, begin
with its closed neighbourhood and put those two neighbours in D.
Exhaust the complement of A, adding one new vertex to D whenever
crossing another vertex of A becomes necessary. Otherwise all of
A except r can be omitted from the traversal, since these vertices
have clique neighbourhoods. In both cases, leave σ-1 visited vertices
outside the final connected dominating set, taking care to dominate r.
-/
open SimpleGraph Finset
namespace FC177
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

omit [Fintype V] in
/-- Traversal outside an independent set requires at most one connector at a time. -/
lemma cross (hc : G.Connected) (ha : Free G A)
    (hi : ∃ x ∈ U, x ∉ A) (ho : ∃ y ∉ U, y ∉ A)
    (stop : ∀ x ∈ U, ∀ y ∉ U, y ∉ A → ¬ G.Adj x y) :
    ∃ x ∈ U, ∃ z ∈ A, z ∉ U ∧ G.Adj x z ∧ ∃ y ∉ U, y ∉ A ∧ G.Adj z y := by
  by_contra hn
  let p (x : V) := x ∈ U ∨ (x ∈ A ∧ ∃ w ∈ U, G.Adj w x)
  obtain ⟨v, hv, -⟩ := hi
  obtain ⟨u, hu, hua⟩ := ho
  have hp : p v := Or.inl hv
  suffices hh : p u from hh.elim hu (fun h => hua h.1)
  apply closed hc _ hp
  intro x y hx hxy
  by_cases hy : y ∈ U
  · exact Or.inl hy
  by_cases hxu : x ∈ U
  · by_cases hya : y ∈ A
    · exact Or.inr ⟨hya, x, hxu, hxy⟩
    exact (stop x hxu y hy hya hxy).elim
  obtain ⟨hxa, w, hw, hwx⟩ := Or.resolve_left hx hxu
  exact (hn ⟨w, hw, x, hxa, hxu, hwx, y, hy, fun hya => ha x hxa y hya hxy, hxy⟩).elim

omit [DecidableEq V] in
lemma enlarge {P : Finset V → Prop} (he : ∃ U, P U) :
    ∃ U, P U ∧ ∀ W, P W → W.card ≤ U.card := by
  classical
  obtain ⟨W, hw⟩ := he
  let z := univ.filter P
  obtain ⟨U, hu, hm⟩ := exists_max_image z card ⟨W, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

lemma fill (hc : G.Connected) (ha : Free G A)
    (cl : ∀ z ∈ A, ∀ x y, x ≠ y → G.Adj z x → G.Adj z y → G.Adj x y)
    (h : Grows G S U) (hu : U ⊆ Aᶜ) (hi : U.Nonempty) :
    ∃ T, Grows G T Aᶜ ∧ T.card + U.card ≤ Aᶜ.card + S.card := by
  let P (W : Finset V) := U ⊆ W ∧ W ⊆ Aᶜ ∧
    ∃ T, Grows G T W ∧ T.card + U.card ≤ W.card + S.card
  obtain ⟨W, ⟨huw, hw, T, ht, hsz⟩, hm⟩ :=
    enlarge (P := P) ⟨U, Subset.rfl, hu, S, h, by omega⟩
  suffices heq : Aᶜ ⊆ W by
    have := Subset.antisymm hw heq
    subst W
    exact ⟨T, ht, hsz⟩
  have stop : ∀ x ∈ W, ∀ y ∉ W, y ∉ A → ¬ G.Adj x y := by
    intro x hx y hy hya hxy
    have hy' := card_insert_of_notMem hy
    have hx' := card_insert_le x T
    have := hm (insert y W) ⟨huw.trans (subset_insert _ _),
      insert_subset (mem_compl.mpr hya) hw, insert x T, ht.step hx hxy, by omega⟩
    omega
  intro v hv
  by_contra hvw
  obtain ⟨u, hu'⟩ := hi
  obtain ⟨x, hx, z, hz, -, hxz, y, hy, hya, hzy⟩ := cross hc ha
    ⟨u, huw hu', mem_compl.mp (hu hu')⟩ ⟨v, hvw, mem_compl.mp hv⟩ stop
  exact stop x hx y hy hya (cl z hz x y (fun e => hy (e ▸ hx)) hxz.symm hzy)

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

/-- Each new connector from A earns one new vertex of D. -/
lemma build [DecidableRel G.Adj] (hc : G.Connected) (ha : Free G A)
    {a x y : V} (ha' : a ∈ A) (hx : G.Adj a x) (hy : G.Adj a y)
    (hxy : x ≠ y) (hn : ¬ G.Adj x y) :
    ∃ U S D, Grows G S U ∧ S.card + G.degree a ≤ U.card ∧
      Free G D ∧ D ⊆ Aᶜ ∧ D ⊆ U ∧ (U ∩ A).card + 1 ≤ D.card ∧ Aᶜ ⊆ U := by
  let P (W : Finset V) := ∃ T B, Grows G T W ∧ T.card + G.degree a ≤ W.card ∧
      Free G B ∧ B ⊆ Aᶜ ∧ B ⊆ W ∧ (W ∩ A).card + 1 ≤ B.card
  have init : P (insert a (G.neighborFinset a)) := by
    have nd : G.neighborFinset a ⊆ Aᶜ :=
      fun z hz => mem_compl.mpr (fun hm => ha a ha' z hm ((G.mem_neighborFinset _ _).mp hz))
    have hd : G.neighborFinset a ∩ A = ∅ := by
      exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ h h' => mem_compl.mp (nd h) h')
    have sub : ({x,y} : Finset V) ⊆ G.neighborFinset a :=
      insert_subset ((G.mem_neighborFinset _ _).mpr hx) (singleton_subset_iff.mpr ((G.mem_neighborFinset _ _).mpr hy))
    refine ⟨{a}, {x,y}, start (mem_insert_self _ _) ?_, ?_, Free.pair hn,
      sub.trans nd, sub.trans (subset_insert _ _), ?_⟩
    · intro u hu hne
      exact ((G.mem_neighborFinset _ _).mp ((mem_insert.mp hu).resolve_left hne)).symm
    · rw [card_insert_of_notMem (by simp), card_singleton, card_neighborFinset_eq_degree]
      omega
    · rw [insert_inter_of_mem ha', hd]
      simp [hxy]
  obtain ⟨W, ⟨T, B, ht, hsz, hb, hba, hbw, hcount⟩, hm⟩ := enlarge (P := P) ⟨_, init⟩
  refine ⟨W, T, B, ht, hsz, hb, hba, hbw, hcount, ?_⟩
  have stop : ∀ i ∈ W, ∀ j ∉ W, j ∉ A → ¬ G.Adj i j := by
    intro i hi j hj hja hij
    have hj' := card_insert_of_notMem hj
    have hi' := card_insert_le i T
    have := hm (insert j W) ⟨insert i T, B, ht.step hi hij, by omega, hb, hba,
      hbw.trans (subset_insert _ _), by rwa [insert_inter_of_notMem hja]⟩
    omega
  intro v hv
  by_contra hvw
  obtain ⟨u, hu⟩ := card_pos.mp (show 0 < B.card by omega)
  obtain ⟨i, hi, z, hz, hzw, hiz, j, hj, hja, hzj⟩ := cross hc ha
    ⟨u, hbw hu, mem_compl.mp (hba hu)⟩ ⟨v, hvw, mem_compl.mp hv⟩ stop
  have hjz : j ∉ insert z W := by simp [hzj.ne.symm, hj]
  have hjb : j ∉ B := fun h => hj (hbw h)
  have hj' := card_insert_of_notMem hjz
  have hz' := card_insert_of_notMem hzw
  have ht1 := card_insert_le i T
  have ht2 := card_insert_le z (insert i T)
  have hp : P (insert j (insert z W)) := by
    refine ⟨insert z (insert i T), insert j B,
      (ht.step hi hiz).step (mem_insert_self _ _) hzj, by omega,
      hb.add (fun w hw => stop w (hbw hw) j hj hja), insert_subset (mem_compl.mpr hja) hba,
      insert_subset (mem_insert_self _ _) ((hbw.trans (subset_insert _ _)).trans (subset_insert _ _)),
      ?_⟩
    rw [insert_inter_of_notMem hja, insert_inter_of_mem hz, card_insert_of_notMem hjb]
    have := card_insert_le z (W ∩ A)
    omega
  have := hm _ hp
  omega

lemma exception [DecidableRel G.Adj] [Nontrivial V] :
    ∃ r : V, ∀ x, x ≠ r → secondSmallestDegree G ≤ G.degree x := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a, b, t, e⟩ : ∃ a b t, ds = a :: b :: t := by
    cases ed : ds with
    | nil => simp [ed] at hlen
    | cons a t =>
      cases et : t with
      | nil => simp [ed, et] at hlen
      | cons b t => exact ⟨_, _, _, rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [e, List.pairwise_cons, List.pairwise_cons] at hs
  have ha : a ∈ univ.val.map (fun v => G.degree v) := by
    have := show a ∈ ds by rw [e]; simp
    simpa [ds, degreeSequence] using this
  obtain ⟨r, hr, her⟩ := Multiset.mem_map.mp ha
  refine ⟨r, ?_⟩
  intro x hx
  have co : (↑ds : Multiset ℕ) = univ.val.map (fun v => G.degree v) := by simp [ds, degreeSequence]
  have hm : G.degree x ∈ (univ.erase r).val.map (fun v => G.degree v) :=
    Multiset.mem_map_of_mem _ (mem_erase.mpr ⟨hx, mem_univ _⟩ : x ∈ univ.erase r)
  rw [erase_val, Multiset.map_erase_of_mem _ _ hr, ← co, e, her] at hm
  have hb : G.degree x = b ∨ G.degree x ∈ t := by simpa using hm
  have eq : secondSmallestDegree G = b := by change ds.getD 1 0 = b; rw [e]; rfl
  rw [eq]
  exact hb.elim (fun h => h.ge) (hs.2.1 _)


variable [Nontrivial V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [DecidableRel G.Adj] in
lemma neighbor (hc : G.Connected) (x : V) : ∃ y, G.Adj x y :=
  (mem_support G).mp (by rw [hc.preconnected.support_eq_univ]; trivial)

/-- Reserve a neighbour of r when needed. Every other member of A
is guaranteed to have a neighbour outside any σ-1 discarded vertices. -/
lemma trim (hc : G.Connected) (ha : Free G A)
    {r : V} (hr : r ∈ A) (hr' : ∀ a ∈ A, a ≠ r → G.secondSmallestDegree ≤ G.degree a)
    (hu : Aᶜ ⊆ U) (h : Grows G S U) (hs :
      S.card + G.secondSmallestDegree ≤ U.card ∨
      (S.card + G.secondSmallestDegree ≤ U.card + 1 ∧ (r ∈ U ∨ ∃ v ∈ S, G.Adj r v)))
    (hd : Free G D) (hda : D ⊆ Aᶜ) (hcount : (U ∩ A).card + 1 ≤ D.card) :
    2 * (A.card : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  have choice : ∃ T ⊆ U \ S, T.card = G.secondSmallestDegree - 1 ∧
      (r ∈ U ∨ ∃ v ∈ U \ T, G.Adj r v) := by
    rcases hs with hs | ⟨hs, hp⟩
    · obtain ⟨v, hv⟩ := neighbor hc r
      have hc' : G.secondSmallestDegree - 1 ≤ ((U \ S).erase v).card := by
        refine le_trans ?_ pred_card_le_card_erase
        rw [card_sdiff_of_subset h.sub]
        omega
      obtain ⟨T, ht, hsz⟩ := exists_subset_card_eq hc'
      exact ⟨T, ht.trans (erase_subset _ _), hsz, Or.inr ⟨v, mem_sdiff.mpr
        ⟨hu (mem_compl.mpr (fun hm => ha r hr v hm hv)), fun h' => (mem_erase.mp (ht h')).1 rfl⟩,
        hv⟩⟩
    · have hc' : G.secondSmallestDegree - 1 ≤ (U \ S).card := by
        rw [card_sdiff_of_subset h.sub]
        omega
      obtain ⟨T, ht, hsz⟩ := exists_subset_card_eq hc'
      refine ⟨T, ht, hsz, hp.imp_right ?_⟩
      rintro ⟨v, hv, he⟩
      exact ⟨v, mem_sdiff.mpr ⟨h.sub hv, fun h' => (mem_sdiff.mp (ht h')).2 hv⟩, he⟩
  obtain ⟨T, ht', hsz, hp⟩ := choice
  have out : ∀ x ∉ U, ∃ y ∈ U \ T, G.Adj x y := by
    intro x hx
    have hxa : x ∈ A := by by_contra hn; exact hx (hu (mem_compl.mpr hn))
    have go (y : V) (hy : G.Adj x y) (hy' : y ∉ T) : y ∈ U \ T :=
      mem_sdiff.mpr ⟨hu (mem_compl.mpr (fun hm => ha x hxa y hm hy)), hy'⟩
    by_cases hxr : x = r
    · subst x
      exact hp.resolve_left hx
    have hgt : T.card < (G.neighborFinset x).card := by
      rw [card_neighborFinset_eq_degree]
      have := hr' x hxa hxr
      have := hc.preconnected.degree_pos_of_nontrivial x
      omega
    obtain ⟨y, hy, hy'⟩ := exists_mem_notMem_of_card_lt_card hgt
    have hxy := (G.mem_neighborFinset _ _).mp hy
    exact ⟨y, go y hxy hy', hxy⟩
  refine le_trans ?_ (add_le_add (h.finish ht' out).leaves (bipartite ha hd hda))
  norm_cast
  have := card_union_add_card_inter U A
  have := (U ∪ A).card_le_univ
  rw [card_compl, card_sdiff_of_subset (ht'.trans sdiff_subset)]
  omega

/-- Split on whether some high-degree member of A is not simplicial. -/
lemma reduce (hc : G.Connected) (ha : Free G A)
    {r : V} (hr : r ∈ A) (hr' : ∀ a ∈ A, a ≠ r → G.secondSmallestDegree ≤ G.degree a)
    (hmax : A.card = G.indepNum) :
    2 * (A.card : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  let B := A.erase r
  have bsub : B ⊆ A := erase_subset _ _
  have near (a : V) (ha' : a ∈ A) : G.neighborFinset a ⊆ Aᶜ := by
    intro x hx
    exact mem_compl.mpr fun h => ha a ha' x h ((G.mem_neighborFinset _ _).mp hx)
  by_cases cl : ∀ z ∈ B, ∀ x y, x ≠ y → G.Adj z x → G.Adj z y → G.Adj x y
  case neg =>
    push Not at cl
    obtain ⟨a, hab, x, y, hxy, hx, hy, hn⟩ := cl
    obtain ⟨W, T, D, ht, hsz, hd, hda, -, hcount, hu⟩ :=
      build hc ha (bsub hab) hx hy hxy hn
    have := hr' a (bsub hab) (mem_erase.mp hab).1
    exact trim hc ha hr hr' hu ht (Or.inl (by omega)) hd hda hcount
  by_cases complete : ∀ x ∈ Aᶜ, ∀ y ∈ Aᶜ, x ≠ y → G.Adj x y
  · obtain ⟨v, hv⟩ := neighbor hc r
    have hvc : v ∈ Aᶜ := mem_compl.mpr fun hm => ha r hr v hm hv
    have ht := start hvc (fun x hx hne => complete x hx v hvc hne)
    have hsz : G.secondSmallestDegree ≤ Aᶜ.card := by
      by_cases h : B.Nonempty
      · obtain ⟨a, hab⟩ := h
        have he := card_le_card (near a (bsub hab))
        rw [card_neighborFinset_eq_degree] at he
        exact (hr' a (bsub hab) (mem_erase.mp hab).1).trans he
      · have hb : (A.erase r).card = 0 := by rw [show A.erase r = ∅ from not_nonempty_iff_eq_empty.mp h]; rfl
        have := card_erase_add_one hr
        obtain ⟨w, hw⟩ := exception (G := G)
        obtain ⟨x, hx⟩ := exists_ne w
        have := hw x hx
        have := degree_lt_card_verts (G := G) x
        rw [card_compl]
        omega
    refine trim hc ha hr hr' Subset.rfl ht
      (Or.inr ⟨by rw [card_singleton]; omega, Or.inr ⟨v, mem_singleton_self _, hv⟩⟩)
      (D := {v}) ?_ (singleton_subset_iff.mpr hvc) ?_
    · intro x hx y hy
      rw [mem_singleton.mp hx, mem_singleton.mp hy]
      exact G.irrefl
    · simp
      exact disjoint_iff_inter_eq_empty.mp (disjoint_left.mpr fun _ h h' => mem_compl.mp h h')
  push Not at complete
  obtain ⟨x, hx, y, hy, hxy, hne⟩ := complete
  have hd : Free G {x, y} := Free.pair hne
  have hdsub : ({x,y} : Finset V) ⊆ Aᶜ := insert_subset hx (singleton_subset_iff.mpr hy)
  have hc2 : ({x,y} : Finset V).card = 2 := by simp [hxy]
  have hi : B.Nonempty := by
    have hind : G.IsIndepSet (↑({x,y} : Finset V) : Set V) := fun {_} hx' {_} hy' _ => hd _ hx' _ hy'
    have hle := hind.card_le_indepNum
    have he := card_erase_add_one hr
    apply card_pos.mp
    unfold B
    omega
  obtain ⟨a, hab⟩ := hi
  obtain ⟨v, hv⟩ := neighbor hc a
  have hv' := (G.mem_neighborFinset _ _).mpr hv
  have hinit := start hv' (fun x hx hne => cl a hab x v hne ((G.mem_neighborFinset _ _).mp hx) hv)
  have hb : Free G B := fun i hi' j hj => ha i (bsub hi') j (bsub hj)
  have sub : Aᶜ ⊆ Bᶜ := fun _ h => mem_compl.mpr (fun hm => mem_compl.mp h (bsub hm))
  obtain ⟨T, ht, hsz⟩ := fill hc hb cl hinit ((near a (bsub hab)).trans sub) ⟨v, hv'⟩
  have hrb : r ∈ Bᶜ := mem_compl.mpr (by simp [B])
  have := hr' a (bsub hab) (mem_erase.mp hab).1
  rw [card_singleton, card_neighborFinset_eq_degree] at hsz
  refine trim hc ha hr hr' sub ht (Or.inr ⟨by omega, Or.inl hrb⟩) hd hdsub ?_
  have hsing : Bᶜ ∩ A ⊆ {r} := by
    intro i hi'
    obtain ⟨h1,h2⟩ := mem_inter.mp hi'
    exact mem_singleton.mpr (by by_contra hn; exact mem_compl.mp h1 (mem_erase.mpr ⟨hn,h2⟩))
  have := card_le_card hsing
  rw [card_singleton] at this
  omega

end FC177

open FC177 in
/-- WOWII 177. -/
theorem proof177 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  obtain ⟨A, hA⟩ := exists_isNIndepSet_indepNum (G := G)
  have ha : Free G A := fun _ hx _ hy he => hA.isIndepSet hx hy he.ne he
  obtain ⟨x, he⟩ := exception (G := G)
  have hp : ∃ r ∈ A, ∀ a ∈ A, a ≠ r → secondSmallestDegree G ≤ G.degree a := by
    by_cases hx : x ∈ A
    · exact ⟨x, hx, fun a _ => he a⟩
    have hs : G.IsIndepSet (↑({x} : Finset α) : Set α) := by simp [IsIndepSet]
    have hle := hs.card_le_indepNum
    rw [card_singleton, ← hA.card_eq] at hle
    obtain ⟨r, hr⟩ := card_pos.mp hle
    exact ⟨r, hr, fun a h' _ => he a (fun e => hx (e ▸ h'))⟩
  obtain ⟨r, hr, hr'⟩ := hp
  rw [← hA.card_eq]
  exact FC177.reduce h ha hr hr' hA.card_eq

#print axioms proof177
