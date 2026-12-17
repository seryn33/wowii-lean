import FormalConjectures.WrittenOnTheWallII.GraphConjecture395a

/-!
A counterexample to Written on the Wall II, Conjecture 395a.

Use two copies of the nine-vertex block from FC-1 (WOWII_392e_disproof.lean).
Their common hub now supports fourteen leaves. Degrees 1 and 3 occur fourteen
times each, so the smallest mode is 1. Every 2-dominating set contains all
the leaves and five vertices per block. Once the leaves are excluded, a
matching has at most nine edges. The neighbourhood of the degree-two
vertices is independent. This yields 24 > 14 + 9 + 0. ULift permits the
same construction at every universe level.
-/

open SimpleGraph Finset
universe u

namespace Counter395a

abbrev V := ULift.{u} (Fin 33)
abbrev p (i : Fin 33) : V.{u} := ⟨i⟩

def row : Fin 33 → Finset (Fin 33) :=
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
    {8, 17, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32},
    {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}, {18}]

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

def height : Fin 33 → ℕ :=
  ![4, 4, 4, 4, 3, 3, 2, 2, 1, 4, 4, 4, 4, 3, 3, 2, 2, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1]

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

lemma lower : 24 ≤ G.{u}.kDominationNumber 2 := by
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
  norm_num [p] at h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16
  let S : Finset V.{u} :=
    {p 0, p 1, p 2, p 3, p 4, p 5, p 6, p 7, p 8, p 9, p 10, p 11,
      p 12, p 13, p 14, p 15, p 16, p 17, p 18}
  have sub : Sᶜ ⊆ D := by
    have leaves : ∀ v ∈ Sᶜ, ∀ w, G.Adj v w → w ∈ ({p 18} : Finset V.{u}) := by
      unfold S
      decide +kernel
    intro v hv
    by_contra hn
    have hl := need D hD v {p 18} (leaves v hv)
    rw [sum_singleton, show wt D v = 0 by simp [wt, hn]] at hl
    have := wt_le D (p 18)
    omega
  have hc : (∑ v ∈ S, wt D v) + 14 = D.card := by
    have hout : ∑ v ∈ Sᶜ, wt D v = 14 := by
      have h : ∀ v ∈ Sᶜ, wt D v = 1 := fun v hv => by simp [wt, sub hv]
      have hcard : Sᶜ.card = 14 := by unfold S; decide +kernel
      rw [sum_congr rfl h, sum_const, smul_eq_mul, mul_one, hcard]
    rw [← hout, sum_add_sum_compl]
    simp [wt]
  norm_num [S, p] at hc
  have bound0 := five h0 h1 h2 h3 h4 h5 h6 h7
    (wt_le D (p 4)) (wt_le D (p 5)) (wt_le D (p 6)) (wt_le D (p 7)) (wt_le D (p 8))
  have bound9 := five h9 h10 h11 h12 h13 h14 h15 h16
    (wt_le D (p 13)) (wt_le D (p 14)) (wt_le D (p 15)) (wt_le D (p 16)) (wt_le D (p 17))
  clear h0 h1 h2 h3 h4 h5 h6 h7 h9 h10 h11 h12 h13 h14 h15 h16
  omega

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

def degreeTable : Fin 33 → ℕ :=
  ![3,3,3,3,3,3,2,2,3,3,3,3,3,3,3,2,2,3,16,1,1,1,1,1,1,1,1,1,1,1,1,1,1]

lemma degrees : ∀ v, G.{u}.degree v = degreeTable v.down := by decide +kernel

abbrev Ad : Finset V.{u} := univ.filter fun v => G.{u}.degree v = G.{u}.minDegree

lemma mu : (G.induce (↑Adᶜ : Set V.{u})).matchingNumber ≤ 9 := by
  classical
  have hc : Fintype.card (↑Adᶜ : Set V.{u}) = 19 := by
    have he : (Ad.{u}ᶜ).card = 19 := by decide +kernel
    simpa using he
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro _ ⟨M, hm, rfl⟩
  have h := matching_card_bound _ M hm
  rw [hc] at h
  change (M.edgeSet.toFinset.card : ℝ) ≤ 9
  exact_mod_cast (show M.edgeSet.toFinset.card ≤ 9 by omega)

lemma mode :
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.{u}.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.{u}.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    M.card = 14 := by
  dsimp only
  simp_rw [degrees]
  decide +kernel

theorem disproof : ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected)
    (_hn : 2 < Fintype.card α),
    let f : ℕ → ℕ := fun d => (Finset.univ.filter fun v => G.degree v = d).card
    let M := Finset.univ.filter fun v => ∀ u, f (G.degree u) ≤ f (G.degree v) ∧
      (f (G.degree u) = f (G.degree v) → G.degree v ≤ G.degree u)
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    (G.kDominationNumber 2 : ℝ) ≤
      M.card + (G.induce (↑Adᶜ : Set α)).matchingNumber +
        (G.induce (↑(N A2) : Set α)).matchingNumber) := by
  intro h
  have bad := h G.{u} connected (by simp [V])
  dsimp only at bad
  rw [mode] at bad
  have zero := noEdges (G.induce (↑N2.{u} : Set V))
    (fun x y => independent x.val x.property y.val y.property)
  have lo : (24 : ℝ) ≤ G.{u}.kDominationNumber 2 := by exact_mod_cast lower.{u}
  push_cast at bad
  linarith [mu.{u}]

#print axioms disproof
end Counter395a
