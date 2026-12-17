import FormalConjectures.WrittenOnTheWallII.GraphConjecture399c

/-!
WOWII 399c. Delete a perfect matching from a six-vertex clique.
For each missing pair attach two new vertices having exactly that
pair as neighbours. Add a single leaf at vertex 0. Only this leaf
has local independence one. Each group of four costs two choices
in a 2-dominating set, and the leaf is forced. The proposed bound
is 2/3 * 7 + 2 = 20/3, strictly less than seven.
-/
open SimpleGraph Finset
namespace Counter399c
universe u

abbrev V := ULift.{u} (Fin 13)
abbrev p (i : Fin 13) : V.{u} := ⟨i⟩

def row : Fin 13 → Finset (Fin 13) :=
  ![{2,3,4,5,6,7,12}, {2,3,4,5,6,7},
    {0,1,4,5,8,9}, {0,1,4,5,8,9},
    {0,1,2,3,10,11}, {0,1,2,3,10,11},
    {0,1}, {0,1}, {2,3}, {2,3}, {4,5}, {4,5}, {0}]

def G : SimpleGraph V.{u} where
  Adj x y := y.down ∈ row x.down
  symm := by
    have hs : ∀ i j, j ∈ row i → i ∈ row j := by decide +kernel
    exact ⟨fun x y => hs x.down y.down⟩
  loopless := by
    have hi : ∀ i, i ∉ row i := by decide +kernel
    exact ⟨fun x => hi x.down⟩

instance : DecidableRel G.{u}.Adj :=
  fun x y => inferInstanceAs (Decidable (y.down ∈ row x.down))

private lemma connected : G.{u}.Connected := by
  have step : ∀ v, v = p 0 ∨ G.{u}.Adj (p 0) v ∨ ∃ w, G.Adj (p 0) w ∧ G.Adj w v := by
    decide +kernel
  refine (connected_iff_exists_forall_reachable G).mpr ⟨p 0, fun v => ?_⟩
  rcases step v with rfl | e | ⟨w, hw, hwv⟩
  · exact .refl _
  · exact e.reachable
  · exact hw.reachable.trans hwv.reachable

private lemma lower : 7 ≤ G.{u}.kDominationNumber 2 := by
  apply le_csInf
  · exact ⟨_, univ, by simp [IsKDominating], rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  let wt (v : V.{u}) : ℕ := if v ∈ D then 1 else 0
  have forced (x : V.{u}) (hx : x ∉ D) (A : Finset V.{u})
      (hs : ∀ y, G.Adj x y → y ∈ A) : 2 ≤ ∑ v ∈ A, wt v := by
    have sub : D.filter (G.Adj x) ⊆ A.filter (· ∈ D) := by
      intro v hv
      obtain ⟨hd, ha⟩ := mem_filter.mp hv
      exact mem_filter.mpr ⟨hs v ha, hd⟩
    exact (hD x hx).trans ((card_le_card sub).trans_eq (card_filter _ _))
  have group (a b x y : V.{u}) (hab : a ≠ b)
      (hx : ∀ z, G.Adj x z → z ∈ ({a,b} : Finset V.{u}))
      (hy : ∀ z, G.Adj y z → z ∈ ({a,b} : Finset V.{u})) :
      2 ≤ wt a + wt b + wt x + wt y := by
    by_cases h : x ∈ D
    · by_cases k : y ∈ D
      · simp [wt, h, k]
      · have hb := forced y k {a,b} hy
        rw [sum_insert (by simpa using hab), sum_singleton] at hb
        omega
    · have hb := forced x h {a,b} hx
      rw [sum_insert (by simpa using hab), sum_singleton] at hb
      omega
  have leaf : wt (p 12) = 1 := by
    by_cases hv : p 12 ∈ D
    · simp [wt, hv]
    have h := forced (p 12) hv {p 0} (by decide +kernel)
    rw [sum_singleton] at h
    unfold wt at h
    split at h <;> omega
  have ab := group (p 0) (p 1) (p 6) (p 7) (by decide) (by decide +kernel) (by decide +kernel)
  have cd := group (p 2) (p 3) (p 8) (p 9) (by decide) (by decide +kernel) (by decide +kernel)
  have ef := group (p 4) (p 5) (p 10) (p 11) (by decide) (by decide +kernel) (by decide +kernel)
  have hc : ∑ v, wt v = D.card := by simp [wt]
  have hu : (univ : Finset V.{u}) =
      {p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11, p 12} := by decide +kernel
  rw [hu] at hc
  norm_num [p] at hc leaf ab cd ef
  omega

private lemma wp :
    ((Finset.range (Fintype.card V.{u} + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G.{u}).getD (k - 1) 0 ≤ Fintype.card V.{u}).sup id = 7 := by
  have hd : degreeSequence G.{u} = [1,2,2,2,2,2,2,6,6,6,6,6,7] := by
    refine List.Perm.eq_of_pairwise' (r := (· ≤ ·)) (Multiset.pairwise_sort _ _) (by decide) ?_
    rw [← Multiset.coe_eq_coe, degreeSequence, Multiset.sort_eq]
    decide +kernel
  rw [hd]
  decide +kernel

private lemma localCount :
    (univ.filter fun v => ∀ w, indepNeighborsCard G.{u} v ≤ indepNeighborsCard G.{u} w).card ≤ 1 := by
  have hl : indepNeighborsCard G.{u} (p 12) ≤ 1 := by
    let H := G.{u}.induce (G.neighborSet (p 12))
    obtain ⟨I, _, hi⟩ := H.exists_isNIndepSet_indepNum
    have hb := I.card_le_univ
    rw [G.card_neighborSet_eq_degree, hi] at hb
    exact hb.trans (by decide +kernel)
  have hw : ∀ v, v ≠ p 12 → ∃ x y, G.{u}.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬ G.Adj x y := by
    decide +kernel
  have single (v : V.{u}) (hm : ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G.{u} w) :
      v = p 12 := by
    by_contra hv
    obtain ⟨x, y, hx, hy, hn, he⟩ := hw v hv
    let X : G.neighborSet v := ⟨x, hx⟩
    let Y : G.neighborSet v := ⟨y, hy⟩
    have hxy : X ≠ Y := fun h => hn (congrArg Subtype.val h)
    let H := G.induce (G.neighborSet v)
    have hi : H.IsIndepSet (↑({X,Y} : Finset _) : Set (G.neighborSet v)) := by
      intro a ha b hb hab
      simp only [mem_coe, mem_insert, mem_singleton] at ha hb
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact absurd rfl hab
      · exact he
      · exact fun h => he h.symm
      · exact absurd rfl hab
    have hb := hi.card_le_indepNum
    rw [card_pair hxy] at hb
    exact (by decide : ¬ (2 : ℕ) ≤ 1) (hb.trans ((hm _).trans hl))
  exact card_le_one.mpr (fun x hx y hy => (single x (mem_filter.mp hx).2).trans
    (single y (mem_filter.mp hy).2).symm)

theorem disproof : ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected)
    (_hn : 2 < Fintype.card α),
    let WP := ((Finset.range (Fintype.card α + 1)).filter fun k =>
      0 < k ∧ k + (degreeSequence G).getD (k - 1) 0 ≤ Fintype.card α).sup id
    let M := Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w
    (G.kDominationNumber 2 : ℝ) ≤ 2 / 3 * WP + 2 * M.card) := by
  intro h
  have bad := h G.{u} connected (by simp [V])
  dsimp only at bad
  rw [wp] at bad
  have hi : ((univ.filter fun v =>
      ∀ w, indepNeighborsCard G.{u} v ≤ indepNeighborsCard G.{u} w).card : ℝ) ≤ 1 :=
    by exact_mod_cast localCount.{u}
  have lo : (7 : ℝ) ≤ G.{u}.kDominationNumber 2 := by exact_mod_cast lower.{u}
  push_cast at bad
  linarith

#print axioms disproof
end Counter399c
