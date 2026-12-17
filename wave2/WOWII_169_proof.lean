import FormalConjectures.WrittenOnTheWallII.GraphConjecture169

/-!
WOWII 169. In a shortest-path tree, every nonleaf at even distance
has an odd child. Conversely every nonleaf at odd distance has an even
child distinct from the root. Apply the two bounds at the two extrema.
-/
open SimpleGraph Finset
namespace FC169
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

private lemma leaves [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected)
    (r : V) (A B : Finset V)
    (child : ∀ x ∈ A, ∀ y, y ≠ r → G.dist r y = G.dist r x + 1 → y ∈ B) :
    (A.card : ℝ) ≤ Ls G + B.card := by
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
  have hc' : H.Connected := ⟨fun x y => (reach x).trans (reach y).symm⟩
  obtain ⟨T, ht, tree⟩ := hc'.exists_isTree_le
  have leaf : ∀ x ∈ A \ B.image f, T.degree x = 1 := by
    intro x hx
    obtain ⟨ha, hn⟩ := mem_sdiff.mp hx
    have hu : ∀ y, T.Adj x y → y = f x := by
      intro y he
      rcases ht he with ⟨_, heq⟩ | ⟨hy, heq⟩
      · exact heq.symm
      · have step' := (hf y hy).2
        rw [heq] at step'
        have hd := (le (ht he)).diff_dist_adj (u := r)
        exact (hn (mem_image.mpr ⟨y, child x ha y hy (by omega), heq⟩)).elim
    obtain ⟨z, hz⟩ := (mem_support T).mp
      (by rw [tree.connected.preconnected.support_eq_univ]; trivial : x ∈ T.support)
    exact degree_eq_one_iff_existsUnique_adj.mpr
      ⟨z, hz, fun y hxy => (hu y hxy).trans (hu z hz).symm⟩
  have hc' : A.card ≤ (A \ B.image f).card + B.card := by
    have := card_sdiff_add_card_inter A (B.image f)
    have hm : (A ∩ B.image f).card ≤ B.card := (card_le_card inter_subset_right).trans card_image_le
    omega
  exact le_trans (by exact_mod_cast hc') (add_le_add_left (from_tree (ht.trans le) tree leaf) _)

private lemma compare [Nontrivial V] [DecidableRel G.Adj] (hc : G.Connected) (r s : V) :
    1 + (distEven G r : ℝ) - distEven G s ≤ Ls G := by
  let E (v : V) := univ.filter fun w => Even (G.dist v w)
  change 1 + ((E r).card : ℝ) - (E s).card ≤ Ls G
  by_cases h : ((E r)ᶜ).card < (E s).card
  · have hb := leaves hc r (E r) (E r)ᶜ (by
      intro x hx y _ hy
      simp only [E, mem_filter, mem_compl, mem_univ, true_and, Nat.even_iff] at hx ⊢
      omega)
    have h' : (((E r)ᶜ).card : ℝ) + 1 ≤ (E s).card := by exact_mod_cast h
    linarith
  · have hb := leaves hc s (E s)ᶜ ((E s).erase s) (by
      intro x hx y hs hy
      refine mem_erase.mpr ⟨hs, ?_⟩
      simp only [E, mem_filter, mem_compl, mem_univ, true_and, Nat.even_iff] at hx ⊢
      omega)
    have hl : ((E r).card : ℝ) ≤ ((E s)ᶜ).card := by
      have := card_compl_add_card (E r)
      have := card_compl_add_card (E s)
      exact_mod_cast (show (E r).card ≤ ((E s)ᶜ).card by omega)
    have he : (((E s).erase s).card : ℝ) + 1 = (E s).card := by
      exact_mod_cast card_erase_add_one (s := E s) (a := s)
        (by simp [E, SimpleGraph.dist_self])
    linarith

theorem proof169 [Nontrivial V] (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    let minDistEven := (Finset.univ.image (distEven G)).min' (by simp)
    1 + (maxDistEven : ℝ) - minDistEven ≤ Ls G := by
  let A := univ.image (distEven G)
  have he : A.Nonempty := by simp [A]
  obtain ⟨r, _, hr⟩ := mem_image.mp (max'_mem A he)
  obtain ⟨s, _, hs⟩ := mem_image.mp (min'_mem A he)
  dsimp only
  rw [← hr, ← hs]
  exact compare h r s

#print axioms proof169
end FC169
