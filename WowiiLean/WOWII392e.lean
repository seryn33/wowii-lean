import FormalConjectures.WrittenOnTheWallII.GraphConjecture392e

/-!
Portions adapted from formal-conjectures, FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0); modified by S. De Queiroz, 2026.

A counterexample to Written on the Wall II, Conjecture 392e.

Two disjoint nine-vertex blocks meet a common hub through one bridge each.
The hub also has a pendant neighbour. Each block forces at least five choices
in any 2-dominating set. A matching uses at most four edges inside each
block, and at most one more at the hub. The neighbours of the degree-two
vertices form an independent set. The leaf is the only minimum-degree vertex.
ULift permits the same construction at every universe level.

The argument in 'inside' adapts matching_card_bound from the repository's
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/

open SimpleGraph Finset
universe u

namespace Counter392e

abbrev V := ULift.{u} (Fin 20)
abbrev p (i : Fin 20) : V.{u} := ⟨i⟩

def row : Fin 20 → Finset (Fin 20) :=
  ![{1, 2, 5},
    {0, 3, 4},
    {0, 3, 4},
    {1, 2, 5},
    {1, 2, 6},
    {0, 3, 7},
    {4, 8},
    {5, 8},
    {6, 7, 18},
    {10, 11, 14},
    {9, 12, 13},
    {9, 12, 13},
    {10, 11, 14},
    {10, 11, 15},
    {9, 12, 16},
    {13, 17},
    {14, 17},
    {15, 16, 18},
    {8, 17, 19},
    {18}]

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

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

def height : Fin 20 → ℕ :=
  ![4, 4, 4, 4, 3, 3, 2, 2, 1, 4, 4, 4, 4, 3, 3, 2, 2, 1, 0, 1]

lemma connected : G.{u}.Connected := by
  have step : ∀ v, v = p 18 ∨ ∃ w, G.{u}.Adj v w ∧ height w.down < height v.down := by
    decide +kernel
  refine (connected_iff_exists_forall_reachable G).mpr ⟨p 18, fun v => ?_⟩
  induction v using WellFounded.induction (measure (fun v : V => height v.down)).wf with
  | h v ih =>
    rcases step v with rfl | ⟨w, hw, hlt⟩
    · exact .refl _
    · exact (ih w hlt).trans hw.symm.reachable

def wt (D : Finset V.{u}) (v : V.{u}) : ℕ := if v ∈ D then 1 else 0

lemma wt_le (D : Finset V.{u}) (v : V.{u}) : wt D v ≤ 1 := by
  unfold wt
  split <;> omega

lemma need (D : Finset V.{u}) (hD : G.IsKDominating 2 D)
    (v : V.{u}) (S : Finset V.{u}) (hs : ∀ w, G.Adj v w → w ∈ S) :
    2 ≤ 2 * wt D v + ∑ w ∈ S, wt D w := by
  by_cases hv : v ∈ D
  · simp [wt, hv]
  · have sub : D.filter (G.Adj v) ⊆ S.filter (· ∈ D) := by
      intro w hw
      obtain ⟨hwD, ha⟩ := mem_filter.mp hw
      exact mem_filter.mpr ⟨hs w ha, hwD⟩
    have h := (hD v hv).trans (card_le_card sub)
    rw [card_filter (fun w => w ∈ D)] at h
    simpa [wt, hv] using h

/-- Only the constraints at the first eight vertices of a block are needed. -/
lemma five {x y z w a b c d e : ℕ}
    (h0 : 2 ≤ 2 * x + (y + (z + b))) (h1 : 2 ≤ 2 * y + (x + (w + a)))
    (h2 : 2 ≤ 2 * z + (x + (w + a))) (h3 : 2 ≤ 2 * w + (y + (z + b)))
    (h4 : 2 ≤ 2 * a + (y + (z + c))) (h5 : 2 ≤ 2 * b + (x + (w + d)))
    (h6 : 2 ≤ 2 * c + (a + e)) (h7 : 2 ≤ 2 * d + (b + e))
    (ha : a ≤ 1) (hb : b ≤ 1) (hc : c ≤ 1) (hd : d ≤ 1) (he1 : e ≤ 1) :
    5 ≤ x + y + z + w + a + b + c + d + e := by
  by_cases he : e = 0
  · have cc : c = 1 := by omega
    have dd : d = 1 := by omega
    omega
  · have ac : 1 ≤ a + c := by omega
    have bd : 1 ≤ b + d := by omega
    omega

lemma lower : 11 ≤ G.{u}.kDominationNumber 2 := by
  apply le_csInf
  · exact ⟨_, univ, by simp [IsKDominating], rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  have h0 := need D hD (p 0) {p 1, p 2, p 5} (by decide +kernel)
  have h1 := need D hD (p 1) {p 0, p 3, p 4} (by decide +kernel)
  have h2 := need D hD (p 2) {p 0, p 3, p 4} (by decide +kernel)
  have h3 := need D hD (p 3) {p 1, p 2, p 5} (by decide +kernel)
  have h4 := need D hD (p 4) {p 1, p 2, p 6} (by decide +kernel)
  have h5 := need D hD (p 5) {p 0, p 3, p 7} (by decide +kernel)
  have h6 := need D hD (p 6) {p 4, p 8} (by decide +kernel)
  have h7 := need D hD (p 7) {p 5, p 8} (by decide +kernel)
  have h9 := need D hD (p 9) {p 10, p 11, p 14} (by decide +kernel)
  have h10 := need D hD (p 10) {p 9, p 12, p 13} (by decide +kernel)
  have h11 := need D hD (p 11) {p 9, p 12, p 13} (by decide +kernel)
  have h12 := need D hD (p 12) {p 10, p 11, p 14} (by decide +kernel)
  have h13 := need D hD (p 13) {p 10, p 11, p 15} (by decide +kernel)
  have h14 := need D hD (p 14) {p 9, p 12, p 16} (by decide +kernel)
  have h15 := need D hD (p 15) {p 13, p 17} (by decide +kernel)
  have h16 := need D hD (p 16) {p 14, p 17} (by decide +kernel)
  have h19 := need D hD (p 19) {p 18} (by decide +kernel)
  norm_num [p] at h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16 h19
  have hc : ∑ v : V.{u}, wt D v = D.card := by
    simp [wt]
  have allv : (univ : Finset V.{u}) =
      {p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9,
        p 10, p 11, p 12, p 13, p 14, p 15, p 16, p 17, p 18, p 19} := by decide +kernel
  rw [allv] at hc
  norm_num [p] at hc
  have bound0 := five h0 h1 h2 h3 h4 h5 h6 h7
    (wt_le D (p 4)) (wt_le D (p 5)) (wt_le D (p 6)) (wt_le D (p 7)) (wt_le D (p 8))
  have bound9 := five h9 h10 h11 h12 h13 h14 h15 h16
    (wt_le D (p 13)) (wt_le D (p 14)) (wt_le D (p 15)) (wt_le D (p 16)) (wt_le D (p 17))
  have hl := wt_le D (p 18)
  omega

abbrev A : Finset V.{u} := {p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8}
abbrev B : Finset V.{u} := {p 9, p 10, p 11, p 12, p 13, p 14, p 15, p 16, p 17}

/-- Local form of the endpoint count in SimpleGraph.matching_card_bound. -/
lemma inside {M : Subgraph G.{u}} (hm : M.IsMatching)
    (E : Finset (Sym2 V.{u})) (S : Finset V.{u})
    (he : ∀ e ∈ E, e ∈ M.edgeSet ∧ e.toFinset ⊆ S) :
    2 * E.card ≤ S.card := by
  have hd : ∀ e ∈ E, ∀ f ∈ E, e ≠ f → Disjoint e.toFinset f.toFinset := by
    intro e he' f hf' hef
    have h₁ := (he e he').1
    have h₂ := (he f hf').1
    rw [Finset.disjoint_left]
    intro x hxe hxf
    rw [Sym2.mem_toFinset] at hxe hxf
    obtain ⟨y, rfl⟩ := Sym2.mem_iff_exists.mp hxe
    obtain ⟨z, rfl⟩ := Sym2.mem_iff_exists.mp hxf
    rw [Subgraph.mem_edgeSet] at h₁ h₂
    apply hef
    rw [hm.eq_of_adj_left h₁ h₂]
  have hcard : ∀ e ∈ E, e.toFinset.card = 2 := by
    intro e h
    exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeSet
      (M.edgeSet_subset (he e h).1))
  calc
    2 * E.card = ∑ e ∈ E, e.toFinset.card := by
      rw [sum_congr rfl hcard, sum_const, smul_eq_mul, mul_comm]
    _ = (E.biUnion Sym2.toFinset).card := (card_biUnion hd).symm
    _ ≤ S.card := by
      apply card_le_card
      intro x hx
      obtain ⟨e, he', hxe⟩ := mem_biUnion.mp hx
      exact (he e he').2 hxe

lemma splitEdge : ∀ v w, G.{u}.Adj v w →
    s(v,w).toFinset ⊆ A ∨ s(v,w).toFinset ⊆ B ∨ p 18 ∈ s(v,w) := by
  decide +kernel

lemma mu : G.{u}.matchingNumber ≤ 9 := by
  classical
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro _ ⟨M, hm, rfl⟩
  change M.IsMatching at hm
  let E := M.edgeSet.toFinset
  let X := E.filter (fun e => e.toFinset ⊆ A)
  let Y := E.filter (fun e => e.toFinset ⊆ B)
  let Z := E.filter (fun e => p 18 ∈ e)
  have hx := inside hm X A (by simp [X, E])
  have hy := inside hm Y B (by simp [Y, E])
  have hz : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he', hpe⟩ := mem_filter.mp he
    obtain ⟨hf', hpf⟩ := mem_filter.mp hf
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hpe
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hpf
    simp only [E, Set.mem_toFinset, Subgraph.mem_edgeSet] at he' hf'
    rw [hm.eq_of_adj_left he' hf']
  have sub : E ⊆ X ∪ Y ∪ Z := by
    rintro ⟨v,w⟩ he
    have e : M.Adj v w := Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
    simp only [mem_union, X, Y, Z, mem_filter, he, true_and, or_assoc]
    exact splitEdge _ _ (M.adj_sub e)
  have hA : A.{u}.card = 9 := by decide
  have hB : B.{u}.card = 9 := by decide
  have hcard : E.card ≤ 9 := by
    have := card_le_card sub
    have := card_union_le X Y
    have := card_union_le (X ∪ Y) Z
    omega
  change (E.card : ℝ) ≤ 9
  exact_mod_cast hcard

lemma noEdges {α : Type*} [Fintype α] [DecidableEq α] (H : SimpleGraph α)
    [DecidableRel H.Adj] (h : ∀ x y, ¬ H.Adj x y) : H.matchingNumber ≤ 0 := by
  classical
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro _ ⟨M, _, rfl⟩
  have h0 : M.edgeSet.toFinset = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    rintro ⟨v,w⟩ e
    exact h v w (M.adj_sub (Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp e)))
  simp [h0]

abbrev N2 : Finset V.{u} :=
  let A2 := Finset.univ.filter fun v => G.{u}.degree v = 2
  Finset.univ.filter fun v => ∃ u ∈ A2, G.Adj u v

lemma independent : ∀ x ∈ N2.{u}, ∀ y ∈ N2, ¬ G.Adj x y := by
  have hn : N2.{u} = {p 4, p 5, p 8, p 13, p 14, p 17} := by decide +kernel
  rw [hn]
  decide +kernel

lemma singleLeaf :
    (Finset.univ.filter fun v => G.{u}.degree v = G.minDegree).card = 1 := by
  decide +kernel

end Counter392e

open Counter392e

open scoped Classical in
set_option linter.unusedVariables false in
theorem disproof : ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 2 < Fintype.card α),
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + Ad.card) := by
  intro h
  have bad := h G.{u} connected (by simp [V])
  dsimp only at bad
  rw [singleLeaf] at bad
  have zero := noEdges (G.induce (↑N2.{u} : Set V))
    (fun x y => independent x.val x.property y.val y.property)
  have lo : (11 : ℝ) ≤ G.{u}.kDominationNumber 2 := by exact_mod_cast lower.{u}
  push_cast at bad
  linarith [mu.{u}]

#print axioms disproof
