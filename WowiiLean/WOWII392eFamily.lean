import FormalConjectures.WrittenOnTheWallII.GraphConjecture392e

/-!
Portions adapted from formal-conjectures, FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0); modified by S. De Queiroz, 2026.

For any r ≥ 2, the graph has r disjoint copies of a block on nine vertices,
each attached to the same hub, and one leaf on that hub. The excess of the
left side of WOWII 392e over its right side is at least r − 1.

The local arguments about 2-domination and matchings follow the companion
WOWII_392e_disproof.lean. The endpoint count adapts matching_card_bound in
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/

open SimpleGraph Finset
namespace Family392e

abbrev V (r : ℕ) := Bool ⊕ Fin r × Fin 9
variable {r : ℕ}
abbrev hub : V r := .inl true
abbrev leaf : V r := .inl false
abbrev p (i : Fin r) (x : Fin 9) : V r := .inr (i, x)

def row : Fin 9 → Finset (Fin 9) :=
  ![{1, 2, 5}, {0, 3, 4}, {0, 3, 4}, {1, 2, 5}, {1, 2, 6}, {0, 3, 7}, {4, 8}, {5, 8}, {6, 7}]

def adj : V r → V r → Prop
  | .inl a, .inl b => a ≠ b
  | .inl a, .inr (_, x) => a = true ∧ x = 8
  | .inr (_, x), .inl a => a = true ∧ x = 8
  | .inr (i, x), .inr (j, y) => i = j ∧ y ∈ row x

def G (r : ℕ) : SimpleGraph (V r) where
  Adj := adj
  symm := by
    have hs : ∀ i j, j ∈ row i → i ∈ row j := by decide +kernel
    constructor
    rintro (a | ⟨i, x⟩) (b | ⟨j, y⟩) h
    · exact Ne.symm h
    · exact h
    · exact h
    · exact ⟨(And.left h).symm, hs x y (And.right h)⟩
  loopless := by
    have hi : ∀ i, i ∉ row i := by decide +kernel
    constructor
    rintro (a | ⟨i, x⟩) h
    · exact h rfl
    · exact hi x (And.right h)

instance (r : ℕ) : DecidableRel (G r).Adj :=
  fun x y => by
    change Decidable (adj x y)
    rcases x with (a | ⟨i, x⟩) <;> rcases y with (b | ⟨j, y⟩) <;>
      simp only [adj] <;> infer_instance

def height : Fin 9 → ℕ := ![4, 4, 4, 4, 3, 3, 2, 2, 1]

lemma connected (r : ℕ) : (G r).Connected := by
  have step : ∀ x, x = 8 ∨ ∃ y ∈ row x, height y < height x := by decide +kernel
  refine (connected_iff_exists_forall_reachable (G r)).mpr ⟨hub, ?_⟩
  rintro (b | ⟨i, x⟩)
  · cases b
    · exact (show (G r).Adj hub leaf from (show true ≠ false by decide)).reachable
    · exact .refl _
  · change (G r).Reachable hub (p i x)
    induction x using WellFounded.induction (measure height).wf with
    | h x ih =>
      rcases step x with rfl | ⟨y, hy, hl⟩
      · exact (show (G r).Adj hub (p i 8) from ⟨rfl, rfl⟩).reachable
      · have ha : (G r).Adj (p i x) (p i y) := ⟨rfl, hy⟩
        exact (ih y hl).trans ha.symm.reachable

def embed (i : Fin r) : Fin 9 ↪ V r where
  toFun := p i
  inj' := by simp [Function.Injective, p]

def roots (r : ℕ) : Fin r ↪ V r where
  toFun i := p i 8
  inj' := by simp [Function.Injective, p]

@[simp] lemma embed_apply (i : Fin r) (x : Fin 9) : embed i x = p i x := rfl
@[simp] lemma roots_apply (i : Fin r) : roots r i = p i 8 := rfl

lemma degreeHub (r : ℕ) : (G r).degree hub = r + 1 := by
  have h : (G r).neighborFinset hub = insert leaf (univ.map (roots r)) := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (b | ⟨i, x⟩)
    · cases b <;> simp [G, adj, p, hub, leaf]
    · simp [G, adj, p, hub, leaf, eq_comm]
  rw [← card_neighborFinset_eq_degree, h, card_insert_of_notMem, card_map]
  · simp
  · simp [leaf, p]

lemma degreeLeaf (r : ℕ) : (G r).degree leaf = 1 := by
  have h : (G r).neighborFinset leaf = {hub} := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (b | ⟨i, x⟩)
    · cases b <;> simp [G, adj, hub, leaf]
    · simp [G, adj, hub, leaf]
  rw [← card_neighborFinset_eq_degree, h, card_singleton]

lemma degreeBlock (i : Fin r) (x : Fin 9) :
    (G r).degree (p i x) = if x = 6 ∨ x = 7 then 2 else 3 := by
  let S := (row x).map (embed i)
  have h : (G r).neighborFinset (p i x) = if x = 8 then insert hub S else S := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (b | ⟨j, y⟩)
    · cases b <;> by_cases he : x = 8 <;> simp [G, adj, S, p, hub, he]
    · by_cases he : x = 8 <;> simp [G, adj, S, p, hub, he, and_comm]
  have hx : ∀ x, (row x).card + (if x = 8 then 1 else 0) =
      if x = 6 ∨ x = 7 then 2 else 3 := by decide +kernel
  have hu : hub ∉ S := by simp [S, hub, p]
  rw [← card_neighborFinset_eq_degree, h, ← hx]
  by_cases he : x = 8
  · rw [ite_eq_left he, ite_eq_left he, card_insert_of_notMem hu]
    simp [S]
  · rw [ite_eq_right he, ite_eq_right he, add_zero]
    exact card_map _

lemma onlyLeaf (hr : 2 ≤ r) :
    (univ.filter fun v => (G r).degree v = (G r).minDegree).card = 1 := by
  have all : ∀ v, v ≠ leaf → 2 ≤ (G r).degree v := by
    rintro (b | ⟨i, x⟩) h
    · cases b
      · exact False.elim (h rfl)
      · change 2 ≤ (G r).degree hub
        rw [degreeHub]
        omega
    · change 2 ≤ (G r).degree (p i x)
      rw [degreeBlock]
      split <;> omega
  have hmin : (G r).minDegree = 1 := by
    apply le_antisymm ((minDegree_le_degree (G r) leaf).trans (degreeLeaf r).le)
    apply le_minDegree_of_forall_le_degree
    intro v
    by_cases h : v = leaf
    · rw [h, degreeLeaf]
    · exact le_trans (by decide : 1 ≤ 2) (all v h)
  have hs : (univ.filter fun v => (G r).degree v = (G r).minDegree) = {leaf} := by
    ext v
    rw [mem_filter, mem_singleton, hmin]
    by_cases h : v = leaf
    · subst v; simp [degreeLeaf]
    · have hne := ne_of_gt (show 1 < (G r).degree v from all v h)
      simp [h, hne]
  rw [hs, card_singleton]

abbrev N2 (r : ℕ) : Finset (V r) :=
  let A2 := univ.filter fun v => (G r).degree v = 2
  univ.filter fun v => ∃ u ∈ A2, (G r).Adj u v

lemma memN2 (hr : 2 ≤ r) {v : V r} (h : v ∈ N2 r) :
    ∃ i x, v = p i x ∧ x ∈ ({4, 5, 8} : Finset (Fin 9)) := by
  obtain ⟨u, hu, ha⟩ := (mem_filter.mp h).2
  have hd := (mem_filter.mp hu).2
  rcases u with (b | ⟨i, x⟩)
  · cases b
    · change (G r).degree leaf = 2 at hd
      rw [degreeLeaf] at hd
      omega
    · change (G r).degree hub = 2 at hd
      rw [degreeHub] at hd
      omega
  · change (G r).degree (p i x) = 2 at hd
    rw [degreeBlock] at hd
    have hx : x = 6 ∨ x = 7 := by split at hd <;> first | assumption | omega
    rcases v with (b | ⟨j, y⟩)
    · change b = true ∧ x = 8 at ha
      omega
    · change i = j ∧ y ∈ row x at ha
      have hrow : ∀ x y, (x = 6 ∨ x = 7) → y ∈ row x →
          y ∈ ({4, 5, 8} : Finset (Fin 9)) := by decide +kernel
      exact ⟨j, y, rfl, hrow x y hx ha.2⟩

lemma independent (hr : 2 ≤ r) : ∀ x ∈ N2 r, ∀ y ∈ N2 r, ¬ (G r).Adj x y := by
  intro x hx y hy
  obtain ⟨i, a, rfl, ha⟩ := memN2 hr hx
  obtain ⟨j, b, rfl, hb⟩ := memN2 hr hy
  have hn : ∀ x ∈ ({4, 5, 8} : Finset (Fin 9)), ∀ y ∈ ({4, 5, 8} : Finset (Fin 9)),
      y ∉ row x := by decide +kernel
  exact fun h => hn a ha b hb (And.right h)


def wt (D : Finset (V r)) (v : (V r)) : ℕ := if v ∈ D then 1 else 0

lemma wt_le (D : Finset (V r)) (v : (V r)) : wt D v ≤ 1 := by
  unfold wt
  split <;> omega

lemma need (D : Finset (V r)) (hD : (G r).IsKDominating 2 D)
    (v : (V r)) (S : Finset (V r)) (hs : ∀ w, (G r).Adj v w → w ∈ S) :
    2 ≤ 2 * wt D v + ∑ w ∈ S, wt D w := by
  by_cases hv : v ∈ D
  · simp [wt, hv]
  · have sub : D.filter ((G r).Adj v) ⊆ S.filter (· ∈ D) := by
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

lemma blockLower (i : Fin r) {D : Finset (V r)} (hD : (G r).IsKDominating 2 D) :
    5 ≤ ∑ j : Fin 9, wt D (p i j) := by
  have req (x : Fin 9) (hx : x ≠ 8) :
      2 ≤ 2 * wt D (p i x) + ∑ y ∈ row x, wt D (p i y) := by
    have hs : ∀ w, (G r).Adj (p i x) w → w ∈ (row x).map (embed i) := by
      rintro (b | ⟨j, y⟩) h
      · exact False.elim (hx (And.right h))
      · change i = j ∧ y ∈ row x at h
        obtain ⟨rfl, hy⟩ := h
        exact mem_map.mpr ⟨y, hy, rfl⟩
    have hh := need D hD (p i x) _ hs
    rw [sum_map] at hh
    exact hh
  have h0 := req 0 (by decide)
  have h1 := req 1 (by decide)
  have h2 := req 2 (by decide)
  have h3 := req 3 (by decide)
  have h4 := req 4 (by decide)
  have h5 := req 5 (by decide)
  have h6 := req 6 (by decide)
  have h7 := req 7 (by decide)
  norm_num [row] at h0 h1 h2 h3 h4 h5 h6 h7
  have h := five h0 h1 h2 h3 h4 h5 h6 h7 (wt_le D (p i 4)) (wt_le D (p i 5))
    (wt_le D (p i 6)) (wt_le D (p i 7)) (wt_le D (p i 8))
  have hs : (univ : Finset (Fin 9)) = {0, 1, 2, 3, 4, 5, 6, 7, 8} := by decide
  rw [hs]
  norm_num
  omega

lemma lower (r : ℕ) : 5 * r + 1 ≤ (G r).kDominationNumber 2 := by
  apply le_csInf
  · exact ⟨_, univ, by simp [IsKDominating], rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  have leafReq : 2 ≤ 2 * wt D leaf + wt D hub := by
    have h : ∀ w, (G r).Adj leaf w → w ∈ ({hub} : Finset (V r)) := by
      rintro (b | ⟨j, y⟩)
      · cases b <;> simp [G, adj, leaf, hub]
      · simp [G, adj, leaf, hub]
    simpa using need D hD leaf _ h
  have hubWt := wt_le D hub
  have blockSum : 5 * r ≤ ∑ i : Fin r, ∑ j : Fin 9, wt D (p i j) := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => blockLower i hD)
    simpa [mul_comm] using h
  have allv : ∑ v : V r, wt D v = D.card := by simp [wt]
  rw [Fintype.sum_sum_type, Fintype.sum_bool, Fintype.sum_prod_type] at allv
  change wt D hub + wt D leaf + (∑ i : Fin r, ∑ j : Fin 9, wt D (p i j)) = D.card at allv
  omega


/-- Local form of the endpoint count in SimpleGraph.matching_card_bound. -/
lemma inside {M : Subgraph (G r)} (hm : M.IsMatching)
    (E : Finset (Sym2 (V r))) (S : Finset (V r))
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
    exact Sym2.card_toFinset_of_not_isDiag e ((G r).not_isDiag_of_mem_edgeSet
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

def block (i : Fin r) : Finset (V r) := univ.map (embed i)

lemma splitEdge (v w : V r) (ha : (G r).Adj v w) :
    (∃ i : Fin r, s(v,w).toFinset ⊆ block i) ∨ hub ∈ s(v,w) := by
  rcases v with (a | ⟨i, x⟩) <;> rcases w with (b | ⟨j, y⟩)
  · right
    change a ≠ b at ha
    cases a <;> cases b <;> simp_all [hub]
  · right
    change a = true ∧ y = 8 at ha
    simp [hub, ha.1]
  · right
    change b = true ∧ x = 8 at ha
    simp [hub, ha.1]
  · change i = j ∧ y ∈ row x at ha
    obtain ⟨rfl, _⟩ := ha
    left
    refine ⟨i, ?_⟩
    intro z hz
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
    · exact mem_map.mpr ⟨y, mem_univ _, rfl⟩

lemma mu (r : ℕ) : (G r).matchingNumber ≤ 4 * (r : ℝ) + 1 := by
  classical
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro _ ⟨M, hm, rfl⟩
  change M.IsMatching at hm
  let E := M.edgeSet.toFinset
  let X (i : Fin r) := E.filter (fun e => e.toFinset ⊆ block i)
  let Z := E.filter (fun e => hub ∈ e)
  have hx : (univ.biUnion X).card ≤ r * 4 := by
    have hu : (univ : Finset (Fin r)).card = r := by simp
    conv_rhs => rw [← hu]
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro i _
    have h := inside hm (X i) (block i) (by simp [X, E])
    have hc : (block i).card = 9 := by simp [block]
    omega
  have hz : Z.card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he', hpe⟩ := mem_filter.mp he
    obtain ⟨hf', hpf⟩ := mem_filter.mp hf
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hpe
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hpf
    simp only [E, Set.mem_toFinset, Subgraph.mem_edgeSet] at he' hf'
    rw [hm.eq_of_adj_left he' hf']
  have sub : E ⊆ univ.biUnion X ∪ Z := by
    rintro ⟨v,w⟩ he
    have e : M.Adj v w := Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
    rcases splitEdge _ _ (M.adj_sub e) with ⟨i, hi⟩ | he'
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨he, hi⟩⟩))
    · exact mem_union.mpr (.inr (mem_filter.mpr ⟨he, he'⟩))
  have hcard : E.card ≤ 4 * r + 1 := by
    have := card_le_card sub
    have := card_union_le (univ.biUnion X) Z
    omega
  change (E.card : ℝ) ≤ 4 * (r : ℝ) + 1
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

open scoped Classical in
/-- The gap in Conjecture 392e is unbounded on connected graphs. -/
theorem family (r : ℕ) (hr : 2 ≤ r) :
    (G r).Connected ∧ Fintype.card (V r) = 9 * r + 2 ∧
    let H := G r
    let Ad := Finset.univ.filter fun v => H.degree v = H.minDegree
    let A2 := Finset.univ.filter fun v => H.degree v = 2
    let N : Finset (V r) → Finset (V r) := fun S => Finset.univ.filter fun v => ∃ u ∈ S, H.Adj u v
    H.matchingNumber + (H.induce (↑(N A2) : Set (V r))).matchingNumber + Ad.card +
      ((r : ℝ) - 1) ≤ H.kDominationNumber 2 := by
  refine ⟨connected r, by simp [V, mul_comm, add_comm], ?_⟩
  dsimp only
  rw [onlyLeaf hr]
  have zero := noEdges ((G r).induce (↑(N2 r) : Set (V r)))
    (fun x y => independent hr x.val x.property y.val y.property)
  have lo : 5 * (r : ℝ) + 1 ≤ (G r).kDominationNumber 2 := by exact_mod_cast lower r
  push_cast
  linarith [mu r]

end Family392e

#print axioms Family392e.family
