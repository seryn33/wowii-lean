import FormalConjectures.WrittenOnTheWallII.GraphConjecture392f

/-!
A counterexample family to WOWII 392f, with unbounded excess.
Each of r nine-vertex blocks has its last vertex adjacent to both hubs.
Each hub has one private leaf. Thus the vertices with a unique neighbour
in the neighbourhood of the minimum-degree vertices are just the leaves.
Unlike the single-hub family for 392e, no attachment vertex contributes.
For r = 3 this is a graph on 31 vertices with 17 > 14 + 0 + 2.

The local arguments about 2-domination and matchings use the nine-vertex
block and proofs from FC-1, WOWII_392e_family.lean. The endpoint count
adapts matching_card_bound in
FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Matching.lean
(Copyright 2025 The Formal Conjectures Authors, Apache License 2.0).
-/

open SimpleGraph Finset
namespace Family392f
universe u

abbrev V (r : ℕ) := ULift.{u} (Bool × Bool) ⊕ Fin r × Fin 9
variable {r : ℕ}
abbrev hub (i : Bool) : V.{u} r := .inl ⟨i, true⟩
abbrev leaf (i : Bool) : V.{u} r := .inl ⟨i, false⟩
abbrev p (i : Fin r) (x : Fin 9) : V.{u} r := .inr (i, x)

def row : Fin 9 → Finset (Fin 9) :=
  ![{1, 2, 5}, {0, 3, 4}, {0, 3, 4}, {1, 2, 5}, {1, 2, 6}, {0, 3, 7}, {4, 8}, {5, 8}, {6, 7}]

def adj : V.{u} r → V.{u} r → Prop
  | .inl ⟨(i, a)⟩, .inl ⟨(j, b)⟩ => i = j ∧ a ≠ b
  | .inl ⟨(_, a)⟩, .inr (_, x) => a = true ∧ x = 8
  | .inr (_, x), .inl ⟨(_, a)⟩ => a = true ∧ x = 8
  | .inr (i, x), .inr (j, y) => i = j ∧ y ∈ row x

def G (r : ℕ) : SimpleGraph (V.{u} r) where
  Adj := adj
  symm := by
    have hs : ∀ i j, j ∈ row i → i ∈ row j := by decide +kernel
    constructor
    rintro (⟨⟨c, a⟩⟩ | ⟨i, x⟩) (⟨⟨d, b⟩⟩ | ⟨j, y⟩) h
    · exact ⟨(And.left h).symm, Ne.symm (And.right h)⟩
    · exact h
    · exact h
    · exact ⟨(And.left h).symm, hs x y (And.right h)⟩
  loopless := by
    have hi : ∀ i, i ∉ row i := by decide +kernel
    constructor
    rintro (⟨⟨c, a⟩⟩ | ⟨i, x⟩) h
    · exact (And.right h) rfl
    · exact hi x (And.right h)

instance (r : ℕ) : DecidableRel (G.{u} r).Adj :=
  fun x y => by
    change Decidable (adj x y)
    rcases x with (⟨⟨c, a⟩⟩ | ⟨i, x⟩) <;> rcases y with (⟨⟨d, b⟩⟩ | ⟨j, y⟩) <;>
      simp only [adj] <;> infer_instance

def height : Fin 9 → ℕ := ![4, 4, 4, 4, 3, 3, 2, 2, 1]

lemma connected (hr : 2 ≤ r) : (G.{u} r).Connected := by
  have step : ∀ x, x = 8 ∨ ∃ y ∈ row x, height y < height x := by decide +kernel
  refine (connected_iff_exists_forall_reachable (G.{u} r)).mpr ⟨hub true, ?_⟩
  rintro (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
  · let i : Fin r := ⟨0, by omega⟩
    have link (a : Bool) : (G.{u} r).Adj (hub a) (p i 8) := ⟨rfl, rfl⟩
    have hh := (link true).reachable.trans (link d).symm.reachable
    cases b
    · exact hh.trans (show (G.{u} r).Adj (hub d) (leaf d) from ⟨rfl, by decide⟩).reachable
    · exact hh
  · change (G.{u} r).Reachable (hub true) (p i x)
    induction x using WellFounded.induction (measure height).wf with
    | h x ih =>
      rcases step x with rfl | ⟨y, hy, hl⟩
      · exact (show (G.{u} r).Adj (hub true) (p i 8) from ⟨rfl, rfl⟩).reachable
      · have ha : (G.{u} r).Adj (p i x) (p i y) := ⟨rfl, hy⟩
        exact (ih y hl).trans ha.symm.reachable

def embed (i : Fin r) : Fin 9 ↪ V.{u} r where
  toFun := p i
  inj' := by simp [Function.Injective, p]

def roots (r : ℕ) : Fin r ↪ V.{u} r where
  toFun i := p i 8
  inj' := by simp [Function.Injective, p]

@[simp] lemma embed_apply (i : Fin r) (x : Fin 9) : embed i x = p i x := rfl
@[simp] lemma roots_apply (i : Fin r) : roots.{u} r i = p i 8 := rfl

lemma degreeHub (r : ℕ) (k : Bool) : (G.{u} r).degree (hub k) = r + 1 := by
  have h : (G.{u} r).neighborFinset (hub k) = insert (leaf k) (univ.map (roots.{u} r)) := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
    · cases k <;> cases b <;> cases d <;> simp [G, adj, hub, leaf]
    · simp [G, adj, p, hub, leaf, eq_comm]
  rw [← card_neighborFinset_eq_degree, h, card_insert_of_notMem, card_map]
  · simp
  · simp [leaf, p]

lemma degreeLeaf (r : ℕ) (k : Bool) : (G.{u} r).degree (leaf k) = 1 := by
  have h : (G.{u} r).neighborFinset (leaf k) = {hub k} := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
    · cases k <;> cases b <;> cases d <;> simp [G, adj, hub, leaf]
    · simp [G, adj, hub, leaf]
  rw [← card_neighborFinset_eq_degree, h, card_singleton]

lemma degreeBlock (i : Fin r) (x : Fin 9) :
    (G.{u} r).degree (p i x) = if x = 6 ∨ x = 7 then 2 else if x = 8 then 4 else 3 := by
  let S := (row x).map (embed i)
  have h : (G.{u} r).neighborFinset (p i x) = if x = 8 then insert (hub true) (insert (hub false) S) else S := by
    ext v
    rw [mem_neighborFinset]
    rcases v with (⟨⟨d, b⟩⟩ | ⟨j, y⟩)
    · cases d <;> cases b <;> by_cases he : x = 8 <;> simp [G, adj, S, p, hub, he]
    · by_cases he : x = 8 <;> simp [G, adj, S, p, hub, he, and_comm]
  have hx : ∀ x, (row x).card + (if x = 8 then 2 else 0) =
      if x = 6 ∨ x = 7 then 2 else if x = 8 then 4 else 3 := by decide +kernel
  have hu : hub true ∉ insert (hub false) S := by simp [S, hub, p]
  have hv : hub false ∉ S := by simp [S, hub, p]
  rw [← card_neighborFinset_eq_degree, h, ← hx]
  by_cases he : x = 8
  · rw [ite_eq_left he, ite_eq_left he, card_insert_of_notMem hu, card_insert_of_notMem hv]
    simp [S]
  · rw [ite_eq_right he, ite_eq_right he, add_zero]
    exact card_map _

abbrev least (r : ℕ) : Finset (V.{u} r) :=
  univ.filter fun v => (G.{u} r).degree v = (G.{u} r).minDegree

lemma least_eq (hr : 2 ≤ r) : least.{u} r = {leaf true, leaf false} := by
  have hmin : (G.{u} r).minDegree = 1 := by
    apply le_antisymm ((minDegree_le_degree (G.{u} r) (leaf true)).trans (degreeLeaf r true).le)
    apply le_minDegree_of_forall_le_degree
    rintro (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
    · cases b
      · exact (degreeLeaf r d).ge
      · change 1 ≤ (G.{u} r).degree (hub d)
        rw [degreeHub]
        omega
    · change 1 ≤ (G.{u} r).degree (p i x)
      rw [degreeBlock]
      split_ifs <;> omega
  ext v
  rw [least, mem_filter, hmin]
  rcases v with (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
  · cases b
    · change _ ∧ (G.{u} r).degree (leaf d) = 1 ↔ leaf d ∈ _
      rw [degreeLeaf]
      cases d <;> simp
    · change _ ∧ (G.{u} r).degree (hub d) = 1 ↔ hub d ∈ _
      rw [degreeHub]
      simp [hub, leaf, show r ≠ 0 by omega]
  · change _ ∧ (G.{u} r).degree (p i x) = 1 ↔ p i x ∈ _
    rw [degreeBlock]
    split_ifs <;> simp [p, leaf]

abbrev N (S : Finset (V.{u} r)) : Finset (V.{u} r) :=
  univ.filter fun v => ∃ u ∈ S, (G.{u} r).Adj u v

lemma hub_pair (hr : 2 ≤ r) : N (least.{u} r) = {hub true, hub false} := by
  rw [least_eq hr]
  ext v
  rw [N, mem_filter]
  rcases v with (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
  · cases b <;> cases d <;> simp [G, adj, hub, leaf]
  · simp [G, adj, hub, leaf]

lemma countX (hr : 2 ≤ r) :
    (univ.filter fun v => ((G.{u} r).neighborFinset v ∩ N (least.{u} r)).card = 1).card ≤ 2 := by
  rw [hub_pair hr]
  have sub : (univ.filter fun v =>
      ((G.{u} r).neighborFinset v ∩ {hub true, hub false}).card = 1) ⊆ {leaf true, leaf false} := by
    rintro (⟨⟨d, b⟩⟩ | ⟨i, x⟩) hv
    · cases b
      · cases d <;> simp [leaf]
      · have he : (G.{u} r).neighborFinset (hub d) ∩ {hub true, hub false} = ∅ := by
          ext v
          rw [mem_inter, mem_neighborFinset, mem_insert, mem_singleton]
          simp only [notMem_empty, iff_false]
          rintro ⟨he, rfl | rfl⟩ <;> simp [G, hub, adj] at he
        have hbad : ((G.{u} r).neighborFinset (hub d) ∩ {hub true, hub false}).card = 1 :=
          (mem_filter.mp hv).2
        rw [he, card_empty] at hbad
        omega
    · have he : (G.{u} r).neighborFinset (p i x) ∩ {hub true, hub false} =
          if x = 8 then {hub true, hub false} else ∅ := by
        ext v
        rw [mem_inter, mem_neighborFinset]
        by_cases hx : x = 8
        · rw [ite_eq_left hx, and_iff_right_iff_imp]
          rintro hv'
          rcases mem_insert.mp hv' with rfl | h
          · exact ⟨rfl, hx⟩
          · rw [mem_singleton.mp h]
            exact ⟨rfl, hx⟩
        · rw [ite_eq_right hx]
          simp only [notMem_empty, iff_false]
          rintro ⟨ha, hb⟩
          rcases mem_insert.mp hb with rfl | h
          · exact hx (And.right ha)
          · rw [mem_singleton.mp h] at ha
            exact hx (And.right ha)
      have hbad : ((G.{u} r).neighborFinset (p i x) ∩ {hub true, hub false}).card = 1 :=
        (mem_filter.mp hv).2
      rw [he] at hbad
      split at hbad <;> simp [hub] at hbad
  exact (card_le_card sub).trans (by simp [leaf])

abbrev N2 (r : ℕ) : Finset (V.{u} r) :=
  let A2 := univ.filter fun v => (G.{u} r).degree v = 2
  univ.filter fun v => ∃ u ∈ A2, (G.{u} r).Adj u v

lemma memN2 (hr : 2 ≤ r) {v : V.{u} r} (h : v ∈ N2.{u} r) :
    ∃ i x, v = p i x ∧ x ∈ ({4, 5, 8} : Finset (Fin 9)) := by
  obtain ⟨u, hu, ha⟩ := (mem_filter.mp h).2
  have hd := (mem_filter.mp hu).2
  rcases u with (⟨⟨d, b⟩⟩ | ⟨i, x⟩)
  · cases b
    · change (G.{u} r).degree (leaf d) = 2 at hd
      rw [degreeLeaf] at hd
      omega
    · change (G.{u} r).degree (hub d) = 2 at hd
      rw [degreeHub] at hd
      omega
  · change (G.{u} r).degree (p i x) = 2 at hd
    rw [degreeBlock] at hd
    have hx : x = 6 ∨ x = 7 := by split_ifs at hd <;> first | assumption | omega
    rcases v with (⟨⟨d, b⟩⟩ | ⟨j, y⟩)
    · change b = true ∧ x = 8 at ha
      omega
    · change i = j ∧ y ∈ row x at ha
      have hrow : ∀ x y, (x = 6 ∨ x = 7) → y ∈ row x →
          y ∈ ({4, 5, 8} : Finset (Fin 9)) := by decide +kernel
      exact ⟨j, y, rfl, hrow x y hx ha.2⟩

lemma independent (hr : 2 ≤ r) : ∀ x ∈ N2.{u} r, ∀ y ∈ N2.{u} r, ¬ (G.{u} r).Adj x y := by
  intro x hx y hy
  obtain ⟨i, a, rfl, ha⟩ := memN2 hr hx
  obtain ⟨j, b, rfl, hb⟩ := memN2 hr hy
  have hn : ∀ x ∈ ({4, 5, 8} : Finset (Fin 9)), ∀ y ∈ ({4, 5, 8} : Finset (Fin 9)),
      y ∉ row x := by decide +kernel
  exact fun h => hn a ha b hb (And.right h)


def wt (D : Finset (V.{u} r)) (v : (V.{u} r)) : ℕ := if v ∈ D then 1 else 0

lemma wt_le (D : Finset (V.{u} r)) (v : (V.{u} r)) : wt D v ≤ 1 := by
  unfold wt
  split <;> omega

lemma need (D : Finset (V.{u} r)) (hD : (G.{u} r).IsKDominating 2 D)
    (v : (V.{u} r)) (S : Finset (V.{u} r)) (hs : ∀ w, (G.{u} r).Adj v w → w ∈ S) :
    2 ≤ 2 * wt D v + ∑ w ∈ S, wt D w := by
  by_cases hv : v ∈ D
  · simp [wt, hv]
  · have sub : D.filter ((G.{u} r).Adj v) ⊆ S.filter (· ∈ D) := by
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

lemma blockLower (i : Fin r) {D : Finset (V.{u} r)} (hD : (G.{u} r).IsKDominating 2 D) :
    5 ≤ ∑ j : Fin 9, wt D (p i j) := by
  have req (x : Fin 9) (hx : x ≠ 8) :
      2 ≤ 2 * wt D (p i x) + ∑ y ∈ row x, wt D (p i y) := by
    have hs : ∀ w, (G.{u} r).Adj (p i x) w → w ∈ (row x).map (embed i) := by
      rintro (⟨⟨d, b⟩⟩ | ⟨j, y⟩) h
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

lemma lower (r : ℕ) : 5 * r + 2 ≤ (G.{u} r).kDominationNumber 2 := by
  apply le_csInf
  · exact ⟨_, univ, by simp [IsKDominating], rfl⟩
  rintro _ ⟨D, hD, rfl⟩
  have leafReq (k : Bool) : wt D (leaf k) = 1 := by
    have h : ∀ w, (G.{u} r).Adj (leaf k) w → w ∈ ({hub k} : Finset (V.{u} r)) := by
      rintro (⟨⟨d, b⟩⟩ | ⟨j, y⟩)
      · cases k <;> cases b <;> cases d <;> simp [G, adj, leaf, hub]
      · simp [G, adj, leaf, hub]
    have needLeaf : 2 ≤ 2 * wt D (leaf k) + wt D (hub k) := by
      simpa using need D hD (leaf k) _ h
    have := wt_le D (hub k)
    have := wt_le D (leaf k)
    omega
  have blockSum : 5 * r ≤ ∑ i : Fin r, ∑ j : Fin 9, wt D (p i j) := by
    have h := Finset.sum_le_sum (s := (univ : Finset (Fin r))) (fun i _ => blockLower i hD)
    simpa [mul_comm] using h
  have allv : ∑ v : V.{u} r, wt D v = D.card := by simp [wt]
  have hu : (univ : Finset (ULift.{u} (Bool × Bool))) =
      {⟨true, true⟩, ⟨true, false⟩, ⟨false, true⟩, ⟨false, false⟩} := by decide
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, hu] at allv
  simp only [sum_insert (by decide : (⟨true, true⟩ : ULift.{u} (Bool × Bool)) ∉
    {⟨true, false⟩, ⟨false, true⟩, ⟨false, false⟩}),
    sum_insert (by decide : (⟨true, false⟩ : ULift.{u} (Bool × Bool)) ∉
    {⟨false, true⟩, ⟨false, false⟩}),
    sum_insert (by decide : (⟨false, true⟩ : ULift.{u} (Bool × Bool)) ∉ {⟨false, false⟩}),
    sum_singleton] at allv
  change wt D (hub true) + (wt D (leaf true) + (wt D (hub false) + wt D (leaf false))) +
    (∑ i : Fin r, ∑ j : Fin 9, wt D (p i j)) = D.card at allv
  rw [leafReq, leafReq] at allv
  omega

/-- Local form of the endpoint count in SimpleGraph.matching_card_bound. -/
lemma inside {M : Subgraph (G.{u} r)} (hm : M.IsMatching)
    (E : Finset (Sym2 (V.{u} r))) (S : Finset (V.{u} r))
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
    exact Sym2.card_toFinset_of_not_isDiag e ((G.{u} r).not_isDiag_of_mem_edgeSet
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

def block (i : Fin r) : Finset (V.{u} r) := univ.map (embed i)

lemma splitEdge (v w : V.{u} r) (ha : (G.{u} r).Adj v w) :
    (∃ i : Fin r, s(v,w).toFinset ⊆ block i) ∨ ∃ k, hub k ∈ s(v,w) := by
  rcases v with (⟨⟨c, a⟩⟩ | ⟨i, x⟩) <;> rcases w with (⟨⟨d, b⟩⟩ | ⟨j, y⟩)
  · right
    change c = d ∧ a ≠ b at ha
    obtain ⟨rfl, hn⟩ := ha
    exact ⟨c, by cases a <;> cases b <;> simp_all [hub]⟩
  · right
    change a = true ∧ y = 8 at ha
    exact ⟨c, by simp [hub, ha.1]⟩
  · right
    change b = true ∧ x = 8 at ha
    exact ⟨d, by simp [hub, ha.1]⟩
  · change i = j ∧ y ∈ row x at ha
    obtain ⟨rfl, _⟩ := ha
    left
    refine ⟨i, ?_⟩
    intro z hz
    rw [Sym2.mem_toFinset, Sym2.mem_iff] at hz
    rcases hz with rfl | rfl
    · exact mem_map.mpr ⟨x, mem_univ _, rfl⟩
    · exact mem_map.mpr ⟨y, mem_univ _, rfl⟩

lemma mu (r : ℕ) : (G.{u} r).matchingNumber ≤ 4 * (r : ℝ) + 2 := by
  classical
  unfold matchingNumber
  apply csSup_le (Set.Nonempty.image _ ⟨⊥, by simp [Subgraph.IsMatching]⟩)
  rintro _ ⟨M, hm, rfl⟩
  change M.IsMatching at hm
  let E := M.edgeSet.toFinset
  let X (i : Fin r) := E.filter (fun e => e.toFinset ⊆ block i)
  let Z (k : Bool) := E.filter (fun e => hub k ∈ e)
  have hx : (univ.biUnion X).card ≤ r * 4 := by
    have hu : (univ : Finset (Fin r)).card = r := by simp
    conv_rhs => rw [← hu]
    refine card_biUnion_le_card_mul _ _ _ ?_
    intro i _
    have h := inside hm (X i) (block i) (by simp [X, E])
    have hc : (block i).card = 9 := by simp [block]
    omega
  have hz (k : Bool) : (Z k).card ≤ 1 := by
    apply card_le_one.mpr
    intro e he f hf
    obtain ⟨he', hpe⟩ := mem_filter.mp he
    obtain ⟨hf', hpf⟩ := mem_filter.mp hf
    obtain ⟨v, rfl⟩ := Sym2.mem_iff_exists.mp hpe
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.mp hpf
    simp only [E, Set.mem_toFinset, Subgraph.mem_edgeSet] at he' hf'
    rw [hm.eq_of_adj_left he' hf']
  have sub : E ⊆ univ.biUnion X ∪ univ.biUnion Z := by
    rintro ⟨v,w⟩ he
    have e : M.Adj v w := Subgraph.mem_edgeSet.mp (Set.mem_toFinset.mp he)
    rcases splitEdge _ _ (M.adj_sub e) with ⟨i, hi⟩ | he'
    · exact mem_union.mpr (.inl (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨he, hi⟩⟩))
    · obtain ⟨k, hk⟩ := he'
      exact mem_union.mpr (.inr (mem_biUnion.mpr ⟨k, mem_univ _, mem_filter.mpr ⟨he, hk⟩⟩))
  have hcard : E.card ≤ 4 * r + 2 := by
    have := card_le_card sub
    have := card_union_le (univ.biUnion X) (univ.biUnion Z)
    have hzz : (univ.biUnion Z).card ≤ 2 := by
      have hh := card_biUnion_le_card_mul (univ : Finset Bool) Z 1 (fun k _ => hz k)
      simpa using hh
    omega
  change (E.card : ℝ) ≤ 4 * (r : ℝ) + 2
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
/-- Each extra block increases the guaranteed gap by one. -/
theorem family (r : ℕ) (hr : 2 ≤ r) :
    (G.{u} r).Connected ∧ Fintype.card (V.{u} r) = 9 * r + 4 ∧
    let H := G.{u} r
    let X := univ.filter fun v => (H.neighborFinset v ∩ N (least.{u} r)).card = 1
    H.matchingNumber + (H.induce (↑(N2.{u} r) : Set (V.{u} r))).matchingNumber + X.card +
      ((r : ℝ) - 2) ≤ H.kDominationNumber 2 := by
  refine ⟨connected hr, by simp [V, mul_comm, add_comm], ?_⟩
  dsimp only
  have zero := noEdges ((G.{u} r).induce (↑(N2.{u} r) : Set (V.{u} r)))
    (fun x y => independent hr x.val x.property y.val y.property)
  have lo : 5 * (r : ℝ) + 2 ≤ (G.{u} r).kDominationNumber 2 := by exact_mod_cast lower r
  have hh : ((univ.filter fun v =>
      ((G.{u} r).neighborFinset v ∩ N (least.{u} r)).card = 1).card : ℝ) ≤ 2 := by exact_mod_cast countX hr
  linarith [mu r]

open scoped Classical in
theorem disproof : ¬ (∀ {α : Type u} [Fintype α] [DecidableEq α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected)
    (_hn : 2 < Fintype.card α),
    let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
    let A2 := Finset.univ.filter fun v => G.degree v = 2
    let N : Finset α → Finset α := fun S => Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v
    let X := Finset.univ.filter fun v => (G.neighborFinset v ∩ N Ad).card = 1
    (G.kDominationNumber 2 : ℝ) ≤
      G.matchingNumber + (G.induce (↑(N A2) : Set α)).matchingNumber + X.card) := by
  intro h
  obtain ⟨hc, hn, hgap⟩ := family.{u} 3 (by decide)
  have bad := h (G.{u} 3) hc (by omega)
  dsimp only at bad hgap
  have hbad := hgap.trans bad
  exact (not_le_of_gt (lt_add_of_pos_right _ (by norm_num : (0 : ℝ) < (↑(3 : ℕ) - 2)))) hbad

#print axioms family
#print axioms disproof
end Family392f
