import FormalConjectures.WrittenOnTheWallII.GraphConjecture157

/-!
WOWII 157. Grow a shortest-path tree from a center. Every edge inside the
last layer has both endpoints among the leaves of that tree which are not
pendant in the original graph. Count the two orientations of each edge.
-/
open SimpleGraph Finset
namespace FC157
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V} {S : Finset V}

-- Transfer a set of certified leaves to the supremum defining Ls, as for WOWII 177.
omit [DecidableEq V] in
private lemma from_tree [DecidableRel G.Adj] {T : SimpleGraph V} [DecidableRel T.Adj]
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

omit [Fintype V] [DecidableEq V] in
private lemma step (hc : G.Connected) {r x : V} (hne : x ≠ r) :
    ∃ y, G.Adj x y ∧ G.dist r y < G.dist r x := by
  obtain ⟨p, hp⟩ := hc.exists_walk_length_eq_dist x r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ y _ h q =>
    refine ⟨y, h, ?_⟩
    rw [dist_comm, dist_comm (u := r), ← hp, Walk.length_cons]
    exact Nat.lt_succ_of_le (dist_le q)

private lemma outer [DecidableRel G.Adj] (hc : G.Connected) (r : V) (R : Finset V)
    (bound : ∀ x ∈ R, ∀ y, G.dist r y ≤ G.dist r x) :
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * (internalEdges G R).card) ≤ Ls G := by
  classical
  have pred (x : V) : ∃ y, x = r ∨ (G.Adj x y ∧ G.dist r y < G.dist r x) := by
    by_cases h : x = r
    · exact ⟨r, Or.inl h⟩
    obtain ⟨z, hz⟩ := step hc h
    exact ⟨z, Or.inr hz⟩
  choose f hpred using pred
  have hf (x : V) (hne : x ≠ r) := (hpred x).resolve_left hne
  let H : SimpleGraph V := {
    Adj := fun x y => (x ≠ r ∧ f x = y) ∨ (y ≠ r ∧ f y = x)
    symm := ⟨fun _ _ h => h.symm⟩
    loopless := ⟨fun x h => by
      have hh := or_self_iff.mp h
      exact (hf x hh.1).1.ne hh.2.symm⟩ }
  have le : H ≤ G := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact (hf x hx).1
    · exact (hf y hy).1.symm
  have reach (x : V) : H.Reachable x r := by
    induction x using WellFounded.induction (measure (G.dist r)).wf with
    | h x ih =>
      by_cases hx : x = r
      · rw [hx]
      have hxf : H.Adj x (f x) := Or.inl ⟨hx, rfl⟩
      exact hxf.reachable.trans (ih (f x) (hf x hx).2)
  let : Nonempty V := ⟨r⟩
  have hc' : H.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  obtain ⟨T, ht, tree⟩ := hc'.exists_isTree_le
  let P := pendantVertices G
  let A := (R \ P).erase r
  have dis : Disjoint P A := disjoint_left.mpr fun x hx hx' =>
    (mem_sdiff.mp (mem_erase.mp hx').2).2 hx
  have leaf : ∀ x ∈ P ∪ A, T.degree x = 1 := by
    intro x hx
    have hu : ∃ u, G.Adj x u ∧ ∀ y, T.Adj x y → y = u := by
      rcases mem_union.mp hx with hp | ha
      · obtain ⟨u, hxu, huniq⟩ := degree_eq_one_iff_existsUnique_adj.mp (mem_filter.mp hp).2
        exact ⟨u, hxu, fun _ he => huniq _ (le (ht he))⟩
      · obtain ⟨hne, ha'⟩ := mem_erase.mp ha
        refine ⟨f x, (hf x hne).1, fun y he => ?_⟩
        rcases ht he with ⟨_, heq⟩ | ⟨hy, heq⟩
        · exact heq.symm
        · have hs := (hf y hy).2
          rw [heq] at hs
          exact (hs.not_ge (bound x (mem_sdiff.mp ha').1 y)).elim
    obtain ⟨u, hxu, huniq⟩ := hu
    let : Nontrivial V := ⟨x, u, hxu.ne⟩
    obtain ⟨z, hz⟩ := (mem_support T).mp
      (by rw [tree.connected.preconnected.support_eq_univ]; trivial : x ∈ T.support)
    exact degree_eq_one_iff_existsUnique_adj.mpr
      ⟨z, hz, fun y hxy => (huniq y hxy).trans (huniq z hz).symm⟩
  have ep (x y : V) (hx : x ∈ R) (hy : y ∈ R) (hxy : G.Adj x y) : x ∈ A := by
    have hne : x ≠ r := by
      rintro rfl
      have hl := bound x hx y
      rw [SimpleGraph.dist_self, dist_eq_one_iff_adj.mpr hxy] at hl
      omega
    refine mem_erase.mpr ⟨hne, mem_sdiff.mpr ⟨hx, fun hp => ?_⟩⟩
    have h1 := degree_eq_one_iff_existsUnique_adj.mp (mem_filter.mp hp).2
    have hs := (hf x hne).2
    rw [h1.unique (hf x hne).1 hxy] at hs
    exact hs.not_ge (bound y hy x)
  have sub : internalEdges G R ⊆ A.offDiag.image Sym2.mk.uncurry := by
    intro e
    induction e using Sym2.ind with
    | _ x y =>
      intro he
      obtain ⟨hm, he'⟩ := mem_filter.mp he
      have adj : G.Adj x y := mem_edgeFinset.mp hm
      have hx : x ∈ R := he' (by simp)
      have hy : y ∈ R := he' (by simp)
      exact mem_image.mpr ⟨(x, y), mem_offDiag.mpr
        ⟨ep x y hx hy adj, ep y x hy hx adj.symm, adj.ne⟩, rfl⟩
  have count : 2 * (internalEdges G R).card ≤ A.card * A.card := by
    have h := Nat.mul_le_mul_left 2 (card_le_card sub)
    rw [Sym2.two_mul_card_image_offDiag, offDiag_card] at h
    exact h.trans (Nat.sub_le _ _)
  have lb := from_tree (ht.trans le) tree leaf
  rw [card_union_of_disjoint dis, Nat.cast_add] at lb
  refine le_trans (add_le_add_right ?_ _) lb
  apply Real.sqrt_le_iff.mpr
  rw [sq]
  exact ⟨Nat.cast_nonneg _, by exact_mod_cast count⟩

theorem proof157 [Nonempty V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected) :
    let R (v : V) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
    let maxE := (Finset.univ.filter fun v => G.eccent v = G.radius).sup
      fun v => (internalEdges G (R v)).card
    ((pendantVertices G).card : ℝ) + Real.sqrt (2 * maxE) ≤ Ls G := by
  let R (v : V) := Finset.univ.filter fun w => (G.dist v w : ℕ∞) = G.radius
  let C := Finset.univ.filter fun v => G.eccent v = G.radius
  have nc : C.Nonempty := by
    obtain ⟨v, hv⟩ := G.exists_eccent_eq_radius
    exact ⟨v, mem_filter.mpr ⟨mem_univ _, hv⟩⟩
  obtain ⟨r, hr, hm⟩ := exists_mem_eq_sup C nc fun v => (internalEdges G (R v)).card
  dsimp only
  rw [hm]
  apply outer h r (R r)
  intro x hx y
  have hl : (G.dist r y : ℕ∞) ≤ G.dist r x := by
    rw [(mem_filter.mp hx).2, ← (mem_filter.mp hr).2]
    exact natCast_dist_le_edist.trans G.edist_le_eccent
  exact_mod_cast hl

#print axioms proof157
end FC157
