/-
Copyright 2026 Samuel De Queiroz (Prompt ID)

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import FormalConjectures.Arxiv.«0911.2384».HoneycombArrays

/-!
# Honeycomb arrays: the radius bound $r \le 41$ and a finite reduction

This file works with the statement `Arxiv.«0911.2384».honeycomb_array_conjecture` of
google-deepmind/formal-conjectures (commit `e7cc25ef`), which formalises Conjecture 1 of
S. R. Blackburn, A. Panoui, M. B. Paterson and D. R. Stinson,
[Honeycomb arrays](https://arxiv.org/abs/0911.2384): there are exactly twelve honeycomb arrays
up to symmetry. The conjecture remains open; this file does not settle it.

Main results, all about the definitions `IsHoneycomb` and `orbit` of formal-conjectures:

* `FC3Honey.tight_bound`: every honeycomb array has radius $r \le 41$ (at most $83$ dots).
  The previously published bound is $r \le 643$.
* `FC3Honey.finite_family` and `FC3Honey.lower_bound`: there are finitely many orbits, and
  at least twelve of them.
* `FC3Honey.early_classification`: the radii $0$ to $3$ are classified.
* `FC3Honey.reduction`: the conjecture is equivalent to a finite check over the radii
  $4 \le r \le 41$.

Method. A finite radius bound via additive energy: the translates use the whole smaller hexagon,
the forbidden axial differences are debited, and escaping sums are counted by slicing in each of
the three directions; Cauchy–Schwarz gives extra weight to the original hexagon
(`coarse_bound`, $r \le 145$). The radii $42$ to $145$ are then excluded one by one by integer
certificates checked by `decide +kernel` (dual weights on rows, then a discrete bound for integer
multiplicities). The long hexadecimal literals are these certificates (encoded discrete
primitives of the weights); a numeric literal cannot be split across lines. Certificates for the
twelve known orbits give the lower bound.

Build notes. Some declarations raise `maxHeartbeats` (up to $3000000$) and `maxRecDepth`
($8192$). The file takes about 290 s to elaborate with `LEAN_NUM_THREADS=1`. The proofs were
produced with substantial assistance from AI models, under the supervision of the author.
-/

@[expose] public section


open Finset Arxiv.«0911.2384»
open scoped Pointwise

namespace FC3Honey

abbrev Point := Fin 3 → ℤ

def axis (s : ℕ) := Icc (-(s : ℤ)) (s : ℤ)

def disk (s : ℕ) : Finset Point :=
  ((axis s ×ˢ axis s).image (fun t => ![t.1, t.2, -t.1 - t.2])).filter
    (fun p => p 2 ∈ axis s)

theorem mem_disk {s : ℕ} {p : Point} :
    p ∈ disk s ↔ p 0 + p 1 + p 2 = 0 ∧ ∀ i, p i ∈ axis s := by
  simp only [disk, mem_filter, mem_image, mem_product]
  constructor
  · rintro ⟨⟨⟨x, y⟩, ⟨hx, hy⟩, rfl⟩, hz⟩
    refine ⟨?_, ?_⟩
    · change x + y + (-x - y) = 0
      omega
    · intro i
      fin_cases i
      · exact hx
      · exact hy
      · exact hz
  · rintro ⟨h, hp⟩
    refine ⟨⟨(p 0, p 1), ⟨hp 0, hp 1⟩, ?_⟩, hp 2⟩
    funext i
    fin_cases i
    · rfl
    · rfl
    · change -p 0 - p 1 = p 2
      omega

theorem slice (s : ℕ) (i : Fin 3) {x : ℤ} (hx : x ∈ axis s) :
    #{p ∈ disk s | p i = x} + x.natAbs = 2*s+1 := by
  let row := Icc (max (-(s : ℤ)) (-s-x)) (min (s : ℤ) ((s : ℤ)-x))
  have hr : #row + x.natAbs = 2*s+1 := by
    simp only [row, Int.card_Icc]
    simp only [axis, mem_Icc] at hx
    omega
  suffices #{p ∈ disk s | p i = x} = #row by rw [this, hr]
  have aux (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hs : ∀ p : Point, p 0 + p 1 + p 2 = p a + p b + p c)
      (ht : ∀ j, j = a ∨ j = b ∨ j = c) :
      #{p ∈ disk s | p a = x} = #row := by
    apply card_bij (fun p _ => p b)
    · intro p hp
      obtain ⟨⟨h, H⟩, he⟩ := (mem_filter.trans (and_congr_left' mem_disk)).mp hp
      rw [hs] at h
      have hb := H b
      have hc := H c
      simp only [axis, row, mem_Icc] at hb hc ⊢
      omega
    · intro p hp q hq he
      simp only [mem_filter, mem_disk, hs] at hp hq
      funext j
      rcases ht j with rfl | rfl | rfl <;> omega
    · intro y hy
      let p : Point := fun j => if j = a then x else if j = b then y else -x-y
      have ha : p a = x := by simp [p]
      have hb : p b = y := by simp [p, Ne.symm hab]
      have hc : p c = -x-y := by simp [p, Ne.symm hac, Ne.symm hbc]
      refine ⟨p, mem_filter.mpr ⟨mem_disk.mpr ⟨?_, ?_⟩, ha⟩, hb⟩
      · rw [hs, ha, hb, hc]
        omega
      · intro j
        simp only [row, mem_Icc] at hy
        simp only [axis, mem_Icc] at hx ⊢
        rcases ht j with rfl | rfl | rfl <;> omega
  fin_cases i
  · exact aux 0 1 2 (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
  · exact aux 1 2 0 (by decide) (by decide) (by decide) (fun p => by omega) (by decide)
  · exact aux 2 0 1 (by decide) (by decide) (by decide) (fun p => by omega) (by decide)

theorem axis_card (s : ℕ) : #(axis s) = 2*s+1 := by
  rw [axis, Int.card_Icc]
  omega

theorem moments (s : ℕ) :
    (∑ x ∈ axis s, x.natAbs) = s*(s+1) ∧
    3*(∑ x ∈ axis s, x.natAbs^2) = s*(s+1)*(2*s+1) := by
  induction s with
  | zero => simp [axis]
  | succ s ih =>
    have h : axis (s+1) = insert ((s : ℤ)+1) (insert (-((s : ℤ)+1)) (axis s)) := by
      ext x
      simp only [axis, mem_Icc, mem_insert, Nat.cast_add, Nat.cast_one]
      omega
    have h₁ : (s : ℤ)+1 ∉ insert (-((s : ℤ)+1)) (axis s) := by
      simp only [mem_insert, axis, mem_Icc]
      omega
    have h₂ : -((s : ℤ)+1) ∉ axis s := by simp [axis]
    have h₃ : ((s : ℤ)+1).natAbs = s+1 := by omega
    simp only [h, sum_insert h₁, sum_insert h₂, Int.natAbs_neg, h₃, ih.1]
    constructor
    · ring
    · rw [mul_add, mul_add, ih.2]
      ring

def area (s : ℕ) := 3*s*(s+1)+1
def moment (s : ℕ) := s*(s+1)*(2*s+1)

theorem disk_card (s : ℕ) : #(disk s) = area s := by
  have H := sum_congr (s₁ := axis s) rfl (fun x hx => slice s 0 hx)
  rw [sum_add_distrib, (moments s).1, sum_const, smul_eq_mul, axis_card,
    ← card_eq_sum_card_fiberwise (f := fun p : Point => p 0) (s := disk s)
      (t := axis s) (fun p hp => (mem_disk.mp hp).2 0)] at H
  unfold area
  nlinarith

theorem disk_moment (s : ℕ) :
    ∑ i : Fin 3, ∑ b ∈ disk s, (b i).natAbs = 2*moment s := by
  have each (i : Fin 3) : 3*(∑ b ∈ disk s, (b i).natAbs) = 2*moment s := by
    rw [← sum_fiberwise_of_maps_to (g := fun b : Point => b i)
      (t := axis s) (fun b hb => (mem_disk.mp hb).2 i)]
    have H (x : ℤ) (hx : x ∈ axis s) :
        (∑ b ∈ disk s with b i = x, (b i).natAbs) + x.natAbs^2 = (2*s+1)*x.natAbs := by
      rw [sum_congr rfl (g := fun _ => x.natAbs)
        (fun b hb => congrArg Int.natAbs (mem_filter.mp hb).2), sum_const, smul_eq_mul,
        sq, ← add_mul, slice s i hx]
    have hh := sum_congr rfl H
    rw [sum_add_distrib, ← mul_sum, (moments s).1] at hh
    unfold moment
    nlinarith [(moments s).2]
  rw [Fin.sum_univ_three]
  have h₀ := each 0
  have h₁ := each 1
  have h₂ := each 2
  omega

variable {A : Finset Point} {r : ℕ}

theorem proj_inj (ha : IsHoneycomb r A) (i : Fin 3) :
    Set.InjOn (fun p : Point => p i) A := by
  apply card_image_iff.mp
  rw [ha.2.2.1 i, ha.1]
  exact axis_card r

theorem in_disk (ha : IsHoneycomb r A) {p : Point} (hp : p ∈ A) : p ∈ disk r := by
  refine mem_disk.mpr ⟨ha.2.1 p hp, fun i => ?_⟩
  rw [axis, ← ha.2.2.1 i]
  exact mem_image_of_mem (fun q : Point => q i) hp

def fibre (A : Finset Point) (b c : Point) :=
  (A ×ˢ A).filter (fun pq => pq.1 + b = pq.2 + c)

theorem collision (ha : IsHoneycomb r A) {s : ℕ} (b c : Point)
    (hb : b ∈ disk s) (hc : c ∈ disk s) :
    #(fibre A b c) + (∑ i : Fin 3, if b i = c i then 1 else 0) ≤
      1 + if c = b then 2*r+3 else 0 := by
  by_cases he : c = b
  · subst c
    have hu : #(fibre A b b) ≤ #A := by
      apply card_le_card_of_injOn Prod.fst
      · intro x hx
        exact (mem_product.mp (mem_filter.mp hx).1).1
      · rintro ⟨p, q⟩ hp ⟨u, v⟩ hu h
        simp only [SetLike.mem_coe, fibre, mem_filter, mem_product, add_left_inj] at hp hu
        exact Prod.ext h (hp.2.symm.trans (h.trans hu.2))
    simp only [Fin.sum_univ_three, ite_true]
    rw [ha.1] at hu
    omega
  simp only [he, ite_false]
  by_cases hi : ∃ i, b i = c i
  · obtain ⟨i, hi⟩ := hi
    have hz : fibre A b c = ∅ := by
      apply eq_empty_of_forall_notMem
      rintro ⟨p,q⟩ h
      obtain ⟨hpq, heq⟩ := mem_filter.mp h
      have hp := mem_product.mp hpq
      change p + b = q + c at heq
      have h := congrFun heq i
      simp only [Pi.add_apply, hi, add_left_inj] at h
      have hpq' : p = q := proj_inj ha i hp.1 hp.2 h
      rw [hpq'] at heq
      exact he (add_left_cancel heq).symm
    rw [hz, card_empty, zero_add]
    -- For two different translates in the plane, at most one coordinate agrees.
    suffices ∀ i j : Fin 3, b i = c i → b j = c j → i = j by
      rw [← card_filter]
      apply card_le_one.mpr
      intro i hi j hj
      exact this i j (mem_filter.mp hi).2 (mem_filter.mp hj).2
    intro i j hi hj
    by_contra hij
    apply he
    funext k
    have hb' := (mem_disk.mp hb).1
    have hc' := (mem_disk.mp hc).1
    by_cases hki : k = i
    · exact hki.symm ▸ hi.symm
    by_cases hkj : k = j
    · exact hkj.symm ▸ hj.symm
    have H (p : Point) : p 0 + p 1 + p 2 = p i + p j + p k := by
      have ha : ({i, j, k} : Finset (Fin 3)) = univ := by
        apply eq_univ_of_card
        simp [hij, Ne.symm hki, Ne.symm hkj]
      rw [← Fin.sum_univ_three, ← ha, sum_insert (by simp [hij, Ne.symm hki]),
        sum_insert (by simp [Ne.symm hkj]), sum_singleton, add_assoc]
    rw [H, hi, hj] at hb'
    rw [H] at hc'
    omega
  · push Not at hi
    simp only [hi, ite_false, sum_const_zero, add_zero]
    apply card_le_one.mpr
    rintro ⟨p,q⟩ hp ⟨u,v⟩ hu
    simp only [fibre, mem_filter, mem_product] at hp hu
    have pq : p ≠ q := by
      intro h
      exact he (add_left_cancel (show q + b = q + c from h ▸ hp.2)).symm
    have uv : u ≠ v := by
      intro h
      exact he (add_left_cancel (show v + b = v + c from h ▸ hu.2)).symm
    have key : p - q = u - v := by
      have h₁ : p - q = c - b := sub_eq_sub_iff_add_eq_add.mpr
        (hp.2.trans (add_comm _ _))
      have h₂ : u - v = c - b := sub_eq_sub_iff_add_eq_add.mpr
        (hu.2.trans (add_comm _ _))
      exact h₁.trans h₂.symm
    obtain ⟨h, h'⟩ := ha.2.2.2 p hp.1.1 q hp.1.2 u hu.1.1 v hu.1.2 pq uv key
    exact Prod.ext h h'

theorem energy (ha : IsHoneycomb r A) (s : ℕ) :
    A.addEnergy (disk s) + 6*s*area s ≤ (2*r + area s)*area s + 2*moment s := by
  let B := disk s
  have E : A.addEnergy B = ∑ b ∈ B, ∑ c ∈ B, #(fibre A b c) := by
    simp only [addEnergy, fibre, card_filter, sum_product]
    simp_rw [sum_comm (s := A) (t := B)]
  have C : (∑ b ∈ B, ∑ c ∈ B, ∑ i : Fin 3, if b i = c i then 1 else 0) +
      2*moment s = 3*(2*s+1)*area s := by
    rw [← disk_moment, sum_comm (s := univ)]
    change _ + (∑ b ∈ B, ∑ i : Fin 3, (b i).natAbs) = _
    rw [← sum_add_distrib]
    trans ∑ _b ∈ B, ∑ _i : Fin 3, (2*s+1)
    · apply sum_congr rfl
      intro b hb
      rw [sum_comm, ← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp_rw [eq_comm (a := b i), ← card_filter]
      exact slice s i ((mem_disk.mp hb).2 i)
    · simp [B, disk_card]
      ring
  have H := sum_le_sum (s := B) (fun b hb =>
    sum_le_sum (s := B) (fun c hc => collision ha b c hb hc))
  simp only [sum_add_distrib] at H
  have J : (∑ b ∈ B, ∑ c ∈ B, if c = b then 2*r+3 else 0) = #B*(2*r+3) := by
    simp [sum_ite_eq', sum_const]
  rw [← E, J] at H
  simp only [sum_const, smul_eq_mul, mul_one, B, disk_card] at H C
  nlinarith

theorem escapes (ha : IsHoneycomb r A) (b : Point) (i : Fin 3) :
    #{p ∈ A | p i + b i ∉ axis r} ≤ (b i).natAbs := by
  by_cases h : 0 ≤ b i
  · have hh : #{p ∈ A | p i + b i ∉ axis r} ≤ #(Ioc ((r : ℤ)-b i) (r : ℤ)) := by
      apply card_le_card_of_injOn (fun p => p i)
      · intro p hp
        obtain ⟨hp, h'⟩ := mem_filter.mp hp
        have hx := (mem_disk.mp (in_disk ha hp)).2 i
        simp only [axis, mem_Icc, mem_coe, mem_Ioc] at h' hx ⊢
        omega
      · exact (proj_inj ha i).mono (filter_subset _ _)
    rw [Int.card_Ioc] at hh
    omega
  · have hh : #{p ∈ A | p i + b i ∉ axis r} ≤ #(Ico (-(r : ℤ)) (-(r : ℤ)-b i)) := by
      apply card_le_card_of_injOn (fun p => p i)
      · intro p hp
        obtain ⟨hp, h'⟩ := mem_filter.mp hp
        have hx := (mem_disk.mp (in_disk ha hp)).2 i
        simp only [axis, mem_Icc, mem_coe, mem_Ico] at h' hx ⊢
        omega
      · exact (proj_inj ha i).mono (filter_subset _ _)
    rw [Int.card_Ico] at hh
    omega

theorem retained (ha : IsHoneycomb r A) (s : ℕ) :
    (2*r+1)*area s ≤ #{x ∈ A ×ˢ disk s | x.1 + x.2 ∈ disk r} + 2*moment s := by
  have E (b : Point) (hb : b ∈ disk s) :
      #A ≤ #{p ∈ A | p+b ∈ disk r} + ∑ i : Fin 3, (b i).natAbs := by
    let bad := fun i : Fin 3 => A.filter (fun p => p i + b i ∉ axis r)
    have h : A ⊆ {p ∈ A | p+b ∈ disk r} ∪ univ.biUnion bad := by
      intro p hp
      by_cases hh : ∀ i, p i + b i ∈ axis r
      · refine mem_union_left _ (mem_filter.mpr ⟨hp, mem_disk.mpr ⟨?_, hh⟩⟩)
        have h₁ := ha.2.1 p hp
        have h₂ := (mem_disk.mp hb).1
        simp only [Pi.add_apply]
        omega
      · push Not at hh
        obtain ⟨i, hi⟩ := hh
        exact mem_union_right _ (mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨hp, hi⟩⟩)
    exact (card_le_card h).trans ((card_union_le _ _).trans
      (Nat.add_le_add_left (card_biUnion_le.trans (sum_le_sum (fun i _ => escapes ha b i))) _))
  have he := sum_le_sum E
  rw [sum_const, smul_eq_mul, ha.1, disk_card, mul_comm, sum_add_distrib,
    sum_comm (s := disk s) (t := univ), disk_moment] at he
  rw [card_filter, sum_product, sum_comm]
  simpa only [card_filter] using he

theorem weighted (ha : IsHoneycomb r A) (s : ℕ) :
    ((2*r+1)*area s + 2*#{x ∈ A ×ˢ disk s | x.1 + x.2 ∈ disk r})^2 ≤
      (area (r+s)+8*area r)*A.addEnergy (disk s) := by
  let D := A + disk s
  let f := fun p : Point => #{x ∈ A ×ˢ disk s | x.1 + x.2 = p}
  let w := fun p : Point => 1 + if p ∈ disk r then 2 else 0
  have hD : D ⊆ disk (r+s) := by
    intro p hp
    obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.mp hp
    obtain ⟨e, he⟩ := mem_disk.mp (in_disk ha ha')
    obtain ⟨g, hg⟩ := mem_disk.mp hb
    refine mem_disk.mpr ⟨?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      omega
    · have h₁ := he i
      have h₂ := hg i
      simp only [Pi.add_apply, axis, mem_Icc, Nat.cast_add] at h₁ h₂ ⊢
      omega
  have hw : (∑ p ∈ D, w p ^ 2) ≤ area (r+s)+8*area r := by
    have hh (p : Point) : w p ^ 2 = 1 + 8*(if p ∈ disk r then 1 else 0) := by
      unfold w
      split <;> decide
    simp_rw [hh]
    rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul, mul_one]
    rw [← disk_card, ← disk_card]
    exact Nat.add_le_add (card_le_card hD)
      (Nat.mul_le_mul_left _ (card_le_card (fun p h => (mem_filter.mp h).2)))
  have ht : (∑ p ∈ D, w p * f p) =
      (2*r+1)*area s + 2*#{x ∈ A ×ˢ disk s | x.1 + x.2 ∈ disk r} := by
    have maps : ∀ x ∈ A ×ˢ disk s, x.1+x.2 ∈ D := by
      intro x hx
      exact add_mem_add (mem_product.mp hx).1 (mem_product.mp hx).2
    trans ∑ x ∈ A ×ˢ disk s, w (x.1+x.2)
    · rw [← sum_fiberwise_of_maps_to maps]
      refine sum_congr rfl fun p _ => ?_
      rw [sum_congr rfl (g := fun _ => w p)
        (fun x hx => congrArg w (mem_filter.mp hx).2), sum_const, smul_eq_mul, mul_comm]
    · have hh (x : Point × Point) : w (x.1+x.2) =
          1 + 2*(if x.1+x.2 ∈ disk r then 1 else 0) := by
        unfold w
        split <;> decide
      simp_rw [hh]
      rw [sum_add_distrib, ← mul_sum, ← card_filter, sum_const, smul_eq_mul, mul_one,
        card_product, ha.1, disk_card]
  rw [← ht, addEnergy_eq_sum_sq']
  exact (sum_mul_sq_le_sq_mul_sq D w f).trans (Nat.mul_le_mul_right _ hw)

theorem polynomial (r s : ℕ) (ha : IsHoneycomb r A) :
    (3*(2*r+1)*area s - 4*moment s)^2 + (area (r+s)+8*area r)*(6*s*area s) ≤
      (area (r+s)+8*area r)*((2*r + area s)*area s + 2*moment s) := by
  have hw := weighted ha s
  have he := Nat.mul_le_mul_left (area (r+s)+8*area r) (energy ha s)
  rw [mul_add] at he
  refine le_trans (Nat.add_le_add_right (le_trans ?_ hw) _) he
  apply Nat.pow_le_pow_left
  have hh := retained ha s
  rw [Nat.sub_le_iff_le_add]
  linarith only [hh]

set_option maxHeartbeats 1500000 in
theorem obstruction (t d : ℕ) (hd : d < 6) :
    let r := 146 + d + 6*t
    let s := 25 + t
    4*moment s ≤ 3*(2*r+1)*area s ∧
    (area (r+s)+8*area r)*((2*r + area s)*area s + 2*moment s) +
        2*(3*(2*r+1)*area s)*(4*moment s) <
      (3*(2*r+1)*area s)^2 + (4*moment s)^2 + (area (r+s)+8*area r)*(6*s*area s) := by
  dsimp only [area, moment]
  by_cases ht : t = 0
  · subst t
    interval_cases d <;> decide
  have ht' : 0 < t := Nat.pos_of_ne_zero ht
  interval_cases d <;> constructor <;> ring_nf <;> gcongr <;> first | positivity | norm_num

/-- Every honeycomb array (in the centred form of formal-conjectures) has radius at most $145$.
Additive-energy argument with a two-valued weight; the six polynomial inequalities are proved
symbolically in `obstruction`. -/
theorem coarse_bound (ha : IsHoneycomb r A) : r ≤ 145 := by
  by_contra! h
  let t := (r-146)/6
  let d := (r-146)%6
  have hd : d < 6 := Nat.mod_lt _ (by decide)
  have he : 146+d+6*t = r := by dsimp [t,d]; omega
  have hh := obstruction t d hd
  dsimp only at hh
  rw [he] at hh
  have hh' := polynomial r (25+t) ha
  have heq := Nat.sub_add_cancel hh.1
  have hs := congrArg (fun x : ℕ => x^2) heq
  have hm := congrArg (fun x : ℕ => 2*x*(4*moment (25+t))) heq
  nlinarith only [hh.2, hh', hs, hm]


/- Sharpen the estimate using all three one-dimensional marginals of the sumset.
   F is a discrete primitive. Only its values on [-r-s,r+s+1] are needed. -/

def delta (F : ℤ → ℤ) (x : ℤ) := F (x+1) - F x

def rowSize (s : ℕ) (x : ℤ) : ℤ := 2*(s : ℤ)+1-x.natAbs

def crossTerm (D : ℕ) (F : ℤ → ℤ) : ℤ :=
  ∑ x ∈ axis D, delta F x * (F (min (D : ℤ) (D-x)+1) - F (max (-(D : ℤ)) (-D-x)))

def selfTerm (D : ℕ) (F : ℤ → ℤ) : ℤ :=
  ∑ x ∈ axis D, rowSize D x * (delta F x)^2

def pairing (r s : ℕ) (F : ℤ → ℤ) : ℤ :=
  ∑ y ∈ axis s, rowSize s y * (F ((r : ℤ)+y+1)-F (-(r : ℤ)+y))

def liftWeight (F : ℤ → ℤ) (p : Point) := delta F (p 0) + delta F (p 1) + delta F (p 2)

theorem telescope (F : ℤ → ℤ) (a b : ℤ) (h : a ≤ b) :
    ∑ y ∈ Icc a b, delta F y = F (b+1)-F a := by
  let m := (b+1-a).toNat
  trans ∑ i ∈ range m, (F (a+(↑(i+1 : ℕ) : ℤ))-F (a+i))
  · symm
    refine sum_bij (fun i _ => a+i) ?_ ?_ ?_ ?_
    · intro i hi
      simp only [m, mem_range, mem_Icc] at hi ⊢
      omega
    · intro i _ j _ he
      omega
    · intro y hy
      rw [mem_Icc] at hy
      refine ⟨(y-a).toNat, mem_range.mpr ?_, ?_⟩
      · dsimp [m]
        omega
      · omega
    · intro i _
      simp [delta, add_assoc]
  · rw [sum_range_sub (fun i => F (a+i))]
    rw [show a+(m : ℤ) = b+1 by dsimp [m]; omega]
    simp

theorem marginal (s : ℕ) (i : Fin 3) (f : ℤ → ℤ) :
    (∑ p ∈ disk s, f (p i)) = ∑ x ∈ axis s, rowSize s x * f x := by
  rw [← sum_fiberwise_of_maps_to (g := fun b : Point => b i)
    (t := axis s) (fun b hb => (mem_disk.mp hb).2 i)]
  refine sum_congr rfl fun x hx => ?_
  rw [sum_congr rfl (g := fun _ => f x) (fun _ hp => congrArg f (mem_filter.mp hp).2),
    sum_const, nsmul_eq_mul]
  have h := slice s i hx
  unfold rowSize
  congr 1
  omega

theorem mixed (s : ℕ) (F : ℤ → ℤ) (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hs : ∀ p : Point, p 0 + p 1 + p 2 = p a + p b + p c)
    (ht : ∀ j, j = a ∨ j = b ∨ j = c) :
    (∑ p ∈ disk s, delta F (p a) * delta F (p b)) = crossTerm s F := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : Point => p a)
    (t := axis s) (fun p hp => (mem_disk.mp hp).2 a)]
  refine sum_congr rfl fun x hx => ?_
  have hle : max (-(s : ℤ)) (-s-x) ≤ min (s : ℤ) (s-x) := by
    simp only [axis, mem_Icc] at hx
    omega
  rw [← telescope F _ _ hle, mul_sum]
  apply sum_bij (fun p _ => p b)
  · intro p hp
    obtain ⟨⟨h, H⟩, he⟩ := (mem_filter.trans (and_congr_left' mem_disk)).mp hp
    rw [hs] at h
    have hb := H b
    have hc := H c
    simp only [axis, mem_Icc] at hb hc ⊢
    omega
  · intro p hp q hq he
    simp only [mem_filter, mem_disk, hs] at hp hq
    funext j
    rcases ht j with rfl | rfl | rfl <;> omega
  · intro y hy
    let p : Point := fun j => if j = a then x else if j = b then y else -x-y
    have ha : p a = x := by simp [p]
    have hb : p b = y := by simp [p, Ne.symm hab]
    have hc : p c = -x-y := by simp [p, Ne.symm hac, Ne.symm hbc]
    refine ⟨p, mem_filter.mpr ⟨mem_disk.mpr ⟨?_, ?_⟩, ha⟩, hb⟩
    · rw [hs, ha, hb, hc]
      omega
    · intro j
      simp only [mem_Icc] at hy
      simp only [axis, mem_Icc] at hx ⊢
      rcases ht j with rfl | rfl | rfl <;> omega
  · intro p hp
    rw [(mem_filter.mp hp).2]

theorem norm_formula (s : ℕ) (F : ℤ → ℤ) :
    ∑ p ∈ disk s, (liftWeight F p)^2 = 3*selfTerm s F + 6*crossTerm s F := by
  have sqr (i : Fin 3) : (∑ p ∈ disk s, delta F (p i)^2) = selfTerm s F :=
    marginal s i (fun x => delta F x ^ 2)
  have he (p : Point) : (liftWeight F p)^2 =
      (delta F (p 0))^2 + (delta F (p 1))^2 + (delta F (p 2))^2 +
      2*(delta F (p 0)*delta F (p 1) + delta F (p 1)*delta F (p 2) +
         delta F (p 2)*delta F (p 0)) := by unfold liftWeight; ring
  simp_rw [he, sum_add_distrib, ← mul_sum, sqr]
  rw [sum_add_distrib, sum_add_distrib, mixed s F 0 1 2 (by decide) (by decide) (by decide) (fun _ => rfl) (by decide),
    mixed s F 1 2 0 (by decide) (by decide) (by decide) (fun p => by omega) (by decide),
    mixed s F 2 0 1 (by decide) (by decide) (by decide) (fun p => by omega) (by decide)]
  ring

theorem pair_formula (ha : IsHoneycomb r A) (s : ℕ) (F : ℤ → ℤ) :
    (∑ x ∈ A ×ˢ disk s, liftWeight F (x.1+x.2)) = 3*pairing r s F := by
  have single (i : Fin 3) :
      (∑ x ∈ A ×ˢ disk s, delta F ((x.1+x.2) i)) = pairing r s F := by
    rw [sum_product, sum_comm]
    simp only [Pi.add_apply]
    rw [marginal s i (fun y => ∑ p ∈ A, delta F (p i + y))]
    refine sum_congr rfl fun y _ => ?_
    congr 1
    rw [← sum_image (f := fun t => delta F (t+y)) (proj_inj ha i), ha.2.2.1 i]
    have eq (z : ℤ) : delta F (z+y) = delta (fun x => F (x+y)) z := by
      unfold delta
      rw [show z+y+1 = z+1+y by omega]
    simp_rw [eq]
    rw [telescope (fun x => F (x+y)) _ _ (by omega)]
    rw [show (r : ℤ)+1+y = r+y+1 by omega]
  unfold liftWeight
  rw [sum_add_distrib, sum_add_distrib, single, single, single]
  ring

def budget (r s : ℕ) : ℤ :=
  (2*(r : ℤ)+area s)*area s + 2*moment s - 6*s*area s

theorem projection (ha : IsHoneycomb r A) (s : ℕ) (F : ℤ → ℤ) :
    (3*pairing r s F)^2 ≤
      (3*selfTerm (r+s) F + 6*crossTerm (r+s) F)*budget r s := by
  let D := A + disk s
  let f := fun p : Point => (#{x ∈ A ×ˢ disk s | x.1+x.2 = p} : ℤ)
  have hD : D ⊆ disk (r+s) := by
    intro p hp
    obtain ⟨a, ha', b, hb, rfl⟩ := mem_add.mp hp
    obtain ⟨e, he⟩ := mem_disk.mp (in_disk ha ha')
    obtain ⟨g, hg⟩ := mem_disk.mp hb
    refine mem_disk.mpr ⟨?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      omega
    · have h₁ := he i
      have h₂ := hg i
      simp only [Pi.add_apply, axis, mem_Icc, Nat.cast_add] at h₁ h₂ ⊢
      omega
  have ht : (∑ p ∈ D, liftWeight F p * f p) = 3*pairing r s F := by
    rw [← pair_formula ha s F]
    have maps : ∀ x ∈ A ×ˢ disk s, x.1+x.2 ∈ D :=
      fun x hx => add_mem_add (mem_product.mp hx).1 (mem_product.mp hx).2
    rw [← sum_fiberwise_of_maps_to maps]
    refine sum_congr rfl fun p _ => ?_
    rw [sum_congr rfl (g := fun _ => liftWeight F p)
      (fun x hx => congrArg (liftWeight F) (mem_filter.mp hx).2), sum_const, nsmul_eq_mul, mul_comm]
  have he : (∑ p ∈ D, f p^2) ≤ budget r s := by
    have H : (A.addEnergy (disk s) : ℤ) ≤ budget r s := by
      unfold budget
      rw [le_sub_iff_add_le]
      exact_mod_cast energy ha s
    rw [addEnergy_eq_sum_sq', Nat.cast_sum] at H
    simpa only [Nat.cast_pow] using H
  rw [← ht, ← norm_formula]
  refine (sum_mul_sq_le_sq_mul_sq D (liftWeight F) f).trans ?_
  exact mul_le_mul (sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg _))
    he (sum_nonneg (fun _ _ => sq_nonneg _)) (sum_nonneg (fun _ _ => sq_nonneg _))

/-- The j-th 20-bit digit records a value of the discrete primitive, translated by a
constant. The proof checks the inequality directly, without requiring any fit quality. -/
def decode (d data : ℕ) (x : ℤ) : ℤ := ((data >>> (20*(x+d).toNat)) % 1048576 : ℕ)

def excludes (r s data : ℕ) : Prop :=
  let F := decode (r+s) data
  (3*selfTerm (r+s) F + 6*crossTerm (r+s) F)*budget r s < (3*pairing r s F)^2

instance (r s data : ℕ) : Decidable (excludes r s data) := by
  unfold excludes
  dsimp only
  infer_instance

theorem eliminated (ha : IsHoneycomb r A) (s data : ℕ) (hc : excludes r s data) : False :=
  (projection ha s (decode (r+s) data)).not_gt hc

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem reject64 (ha : IsHoneycomb 64 A) : False :=
  eliminated ha 14 0xe7e60ea750ecd10eef70f0e60f29c0f4170f5550f6550f7150f7930f7cf0f7c70f7790f6e50f6090f4ea0f38b0f1f10f0200ee1c0ebe90e98b0e7050e45a0e18f0dea60dba30d8890d55b0d23d0cf2f0cc320c9450c6680c39b0c0df0be330bb970b90c0b6910b4260b1cb0af810ad470ab1d0a9040a6fb0a5020a3190a14109f7909dc109c1809a7d098f009770095fd0949509338091e50909b08f5a08e2008cec08bbd08a930896c0884708723085ff084db083b50828d081620803307f0007dc807c8a07b4507a07078cf0779c0766d075420741a072f4071d0070ac06f8806e6306d3c06c1206ae3069af0687506734065ea064970633a061d20605f05edf05d5205bb705a0e058560568e054b6052cd050d404ecb04cb204a880484e04604043a90413e03ec303c380399c036f0034340316702e8a02b9d028a0025920227401f4601c2c019290164001375010ca00e4400be6009b3007af005de00444002e5001c6000ea0005600008000000003c000ba0017a0027a003b800533006e9008d800afe00d5a00fe9 (by decide +kernel)

theorem reject65 (ha : IsHoneycomb 65 A) : False :=
  eliminated ha 14 0xe8ee0eb790edd10eff40f1e00f3930f50c0f6480f7470f8060f8850f8c10f8ba0f86e0f7dc0f7030f5e70f48c0f2f70f12b0ef2c0ecfe0eaa50e8240e57f0e2b90dfd60dcd90d9c40d69b0d3820d0790cd800ca970c7be0c4f50c23b0bf910bcf70ba6d0b7f30b5890b32f0b0e40aea90ac7e0aa630a8580a65d0a4710a2950a0c909f0d09d6009bc209a32098b00973a095d1094730931f091d50909408f5b08e2908cfd08bd608ab30899308875087580863c0851f08400082df081bb0809307f6707e3607cff07bc207a8b0795a0782e07706075e2074c1073a207285071690704c06f2e06e0e06ceb06bc406a98069660682d066ec065a20644e062f0061870601105e8f05cff05b61059b4057f80562c05450052640506904e5e04c4304a18047dd0459204338040ce03e5403bca0393003686033cc0310302e2a02b41028480253f0222601efd01be8018eb01608013420109d00e1c00bc30099500796005ca00435002da001be000e50005300007000000003c000bb0017a00279003b50052e006e1008cd00af000d4800fd3 (by decide +kernel)

theorem reject66 (ha : IsHoneycomb 66 A) : False :=
  eliminated ha 14 0xe9dc0ec620eeb50f0d40f2bd0f46d0f5e40f71f0f81d0f8dc0f95b0f9980f9920f9480f8b80f7e20f6ca0f5730f3e20f21b0f0210edf90eba60e92b0e68c0e3cc0e0ef0ddf70dae80d7c50d4b10d1ad0ceb80cbd30c8fd0c6370c3800c0d90be410bbb80b93f0b6d50b47b0b2300aff50adc90abad0a9a00a7a20a5b40a3d50a2060a04609e9609cf509b62099dd09865096f90959909444092f9091b80907f08f4e08e2408d0008be108ac6089ad08896087800866b085550843d0832308206080e507fc007e9607d6707c3107b02079d8078b307792076750755b074430732d072180710206feb06ed206db706c9806b7406a4a06919067e00669f06554063ff0629f0613305fbb05e3605ca305b020595205792055c3053e4051f604ff804deb04bcf049a3047680451d042c30405903de003b57038bf03618033610309b02dc502ae0027eb024e7021d301eb001ba1018a9015cc0130c0106d00df200b9f009770077d005b600425002ce001b6000e00005000006000000003d000bc0017b00279003b40052b006db008c400ae300d3600fbc (by decide +kernel)

theorem reject67 (ha : IsHoneycomb 67 A) : False :=
  eliminated ha 15 0x1074010a0610c9810ef51111a11305114b5116291175e118531190711979119a711990119331188e117a11166f114fd1134f1116810f4d10d0110a87107e3105191022c0ff1f0fbf50f8b10f5570f1e90ee8c0eb400e8050e4db0e1c10deb80dbc00d8d90d6030d33e0d08a0cde70cb550c8d30c6620c4020c1b30bf750bd480bb2c0b9210b7260b53c0b3620b1970afda0ae2b0ac890aaf40a96b0a7ec0a6780a50d0a3aa0a24e0a0f909fa909e5e09d1609bd109a8d0994a09806096c10957b09432092e6091960904108ee708d8708c2008ac00896608811086c1085750842c082e6081a10805d07f1a07dd607c9107b49079fe078ae07759075fd0749a0732f071bb0703c06eb306d1e06b7c069cd06810066450646b062810608605e7b05c5f05a32057f4055a505345050d404e5204bc00491d04669043a4040ce03de703aef037e6034cc031a202e6702b1b027be02450020f601db201a880177b0148e011c400f2000ca600a5a0083f00658004aa0033800206001190007400017000000002e000a000154002490037e004f2006a20088d00ab200d0f00fa101267 (by decide +kernel)

theorem reject68 (ha : IsHoneycomb 68 A) : False :=
  eliminated ha 15 0x1085b10b1c10daa11003112241140d115bb1172d118611195611a0a11a7c11aab11a9511a3a11998118ae117801161211468112861107010e2910bb510917106531036c100650fd410fa030f6ae0f3460efee0eca70e9700e6490e3330e02d0dd380da530d77f0d4bb0d2080cf650ccd30ca510c7e00c57f0c32e0c0ee0bebe0bc9f0ba900b8920b6a40b4c60b2f80b1380af860ade20ac4b0aac00a9400a7cb0a6600a4fe0a3a40a2510a10409fbd09e7a09d3a09bfc09ac009984098480970b095cc0948b09346091fd090b008f5d08e0508ca608b4e089fb088ae0876508620084df083a0082630812707feb07eaf07d7107c3107aee079a70785a07707075ad0744b072e00716b06feb06e6006cc906b2506973067b3065e506407062190601b05e0c05bed059bd0577d0552c052cb0505a04dd804b46048a3045f00432c0405803d7303a7e03778034620313b02e0402abd02765023fd020a801d6a01a460173f014580119400ef600c8200a3b0082500643004990032b001fd001130007100016000000002f000a1001550024a0037e004f00069e0088700aa800d0100f8f01250 (by decide +kernel)

theorem reject69 (ha : IsHoneycomb 69 A) : False :=
  eliminated ha 15 0x1097710c3310ebd111121133011516116c2118321196511a5911b0d11b7f11baf11b9b11b4111aa1119ba1188f1172511580113a31119210f5010ce110a491078a104a8101a60fe880fb500f8010f49e0f14b0ee080ead50e7b20e49f0e19d0deab0dbc90d8f70d6350d3830d0e10ce4f0cbcd0c95b0c6f90c4a70c2650c0330be110bbff0b9fd0b80b0b6290b4570b2940b0df0af380ad9e0ac110aa900a91a0a7ae0a64c0a4f20a3a00a2550a11009fd009e9509d5d09c2709af2099be0988a097540961d094e3093a6092650911f08fd408e8308d2c08bdb08a900894a08809086cc085920845b08325081f1080bd07f8807e5207d1a07bdf07a9f0795a0780f076bd0756307401072950711f06f9e06e1106c7706ad00691b0675806586063a4061b205fb005d9e05b7c0594a05708054b60525404fe204d6004ace0482c0457a042b803fe603d0403a1203710033fd030da02da702a6402711023ae0205f01d2701a0901707014250116600ece00c5f00a1d0080c0062f0048a00320001f50010e0006e000140000000030000a2001560024a0037d004ed006990087f00a9d00cf200f7c01238 (by decide +kernel)

theorem reject70 (ha : IsHoneycomb 70 A) : False :=
  eliminated ha 16 0x1288d12b8a12e53130e6133411356213748138f113a5c13b8713c7113d1913d7e13d9e13d7813d0b13c5613b5813a141388f136cd134d11329f1303a12da612ae6127fe124f1121c111e7211b0711783113e91103b10c9f109141059b102330fedd0fb980f8640f5420f2310ef320ec440e9680e69d0e3e40e13c0dea50dc200d9ac0d74a0d4f90d2ba0d08c0ce6f0cc620ca650c8770c6980c4c70c3030c14b0bf9f0bdfe0bc670bada0b9550b7d70b6600b4ef0b3820b2190b0b30af4f0adec0ac890ab250a9bf0a8570a6ec0a57e0a40b0a2940a11709f9409e0a09c8709b0a0999309820096b209547093df092790911508fb208e4f08ceb08b8508a1c088af0873e085c708449082c40813707fa007dff07c5307a9b078d70770607527073390713c06f2f06d1206ae4068a506654063f20617e05ef905c62059ba05701054360515a04e6c04b6d0485c0453a0420603ec103b6b038030348a030ff02d63029b50261b0229701f2c01bdd018ad015a0012b800ff800d6400aff008cd006d10050f0038a002460014800093000260000000020000850012d0021700342004ad006560083c00a5d00cb800f4b0121401511 (by decide +kernel)

theorem reject71 (ha : IsHoneycomb 71 A) : False :=
  eliminated ha 16 0x129d012cc812f8c1321b13472136901387413a1b13b8513caf13d9913e4113ea613ec713ea213e3713d8413c8913b49139c81380a13613133e61318612ef712c3d1295a126521232811fdf11c7a118fc11567111bf10e2810aa21072d103c9100760fd340fa030f6e30f3d40f0d60ede90eb0d0e8420e5880e2df0e0470ddc00db4a0d8e50d6910d44e0d21c0cffb0cdeb0cbeb0c9fa0c8180c6440c47e0c2c50c1180bf760bddf0bc520bace0b9520b7dd0b66f0b5060b3a20b2410b0e30af870ae2c0acd10ab750aa170a8b70a7540a5ee0a4830a3140a19f0a02409ea309d2809bb309a44098d90977309610094b009352091f60909b08f4008de408c8608b25089c108858086ea08575083f908275080e807f5107daf07c0207a4907883076af074cd072dc070dc06ecc06cab06a7906836065e20637d0610705e8005be80593f05685053ba050de04df104af3047e4044c40419303e5103afe0379a034250309f02d0802960025cb0224d01ee801b9f018750156d0128a00fd000d4100ae1008b4006bd004ff0037e0023e0014300090000250000000021000860012e0021800342004ac006530083700a5500cac00f3b011ff014f7 (by decide +kernel)

theorem reject72 (ha : IsHoneycomb 72 A) : False :=
  eliminated ha 16 0x12af612de9130a91333413588137a31398413b2913c9113dba13ea313f4b13fb113fd313fb013f4713e9713d9f13c6213ae51392b1373813510132b61302d12d7812a9b12799124751213211dd311a5b116cc1132910f9710c16108a510545101f60feb70fb890f86b0f55e0f2620ef760ec9b0e9d00e7160e46d0e1d40df4c0dcd50da6e0d8180d5d20d39d0d1790cf650cd610cb6d0c9880c7b20c5e90c42e0c27f0c0dc0bf440bdb70bc330bab80b9450b7d90b6730b5130b3b70b25e0b1080afb40ae600ad0c0abb80aa620a90a0a7af0a6510a4ee0a3860a2190a0a609f2d09dba09c4d09ae50998209824096c9095710941b092c7091730901f08ecb08d7508c1c08ac008960087fa0868e0851b083a00821c0808f07ef707d5407ba5079ea078210764b07466072720706e06e5a06c3606a01067bb06565062fe0608705dff05b66058bd05603053380505d04d7104a75047680444a0411c03ddd03a8e0372e033bd0303c02caa02907025780220001ea101b5e0183a015380125b00fa600d1d00ac30089b006a8004ee00371002340013c0008c00023000000002200088001300021900342004aa0064f0083000a4b00c9f00f2a011ea014dd (by decide +kernel)

theorem reject73 (ha : IsHoneycomb 73 A) : False :=
  eliminated ha 17 0x14bc914efd151fd154c615757159ae15bca15da915f4a160ac161cd162ac163471639e163af16379162fc162361612615fd015e3815c6215a51158081558b152de1500314cfe149d2146811430f13f7f13bd413810134361304912c6e128a5124ee1214911db611a35116c5113671101b10ce1109b9106a31039f100ad0fdcd0faff0f8430f5990f3010f07b0ee070eba50e9540e7140e4e40e2c40e0b30deb10dcbd0dad60d8fc0d72d0d5690d3af0d1ff0d0570ceb70cd1e0cb8b0c9fc0c8710c6e90c5630c3df0c25b0c0d70bf520bdcb0bc410bab40b9230b78e0b5f40b4540b2ae0b1010af5b0adbb0ac210aa8c0a8fb0a76e0a5e40a45d0a2d80a15409fd009e4c09cc609b3e099b30982409691094f809358091b00900008e4608c8208ab3088d9086f2084fe082fc080eb07ecb07c9b07a5b0780a075a807334070ae06e1606b6c068b0065e2063020601005d0c059f6056ce053940504804cea0497a045f90426603ec103b0a037410336602f7902b9f027db02430020a001d2e019dd016b1013ac010d100e2400ba70095e0074d00577003df0028900179000b30003600000000110006800103001e2003030046500606007e500a0100c5800ee9011b2014b2017e6 (by decide +kernel)

theorem reject74 (ha : IsHoneycomb 74 A) : False :=
  eliminated ha 17 0x14d161504515340156051589215ae615cff15edc1607c161dc162fc163da16476164ce164e0164ac164311636e162611610f15f7b15da915b9d15959156e1154391516414e6414b3d147f214486140fc13d5613998135c4131dc12e0612a411268e122ec11f5c11bde1187111516111cc10e9410b6d1085810554102620ff810fcb20f9f40f7480f4ae0f2250efae0ed480eaf40e8b10e67e0e45b0e2480e0440de4e0dc650da890d8b90d6f50d53c0d38c0d1e60d0480ceb10cd210cb970ca110c88f0c7100c5930c4170c29c0c1200bfa30be240bca30bb1e0b9960b8090b6770b4e00b3420b19e0b0000ae690acd70ab4a0a9c20a83d0a6bc0a53d0a3c00a2440a0c909f4d09dd009c5109acf09949097bf0962f09498092fa0915408fa408deb08c2708a570887b086920849c082980808507e6207c2f079ec0779807532072bb0703206d9806aec0682e0655f0627e05f8c05c88059730564c0531404fca04c6f0490204584041f403e5203a9f036da0330402f1c02b480278a023e40205a01cee019a30167c0137c010a700dff00b87009430073700565003d10027f00172000af0003400000000120006a00106001e4003040046400604007e1009fa00c4e00edb011a00149b017ca (by decide +kernel)

theorem reject75 (ha : IsHoneycomb 75 A) : False :=
  eliminated ha 17 0x14e5f151891547f15740159ca15c1b15e321600d161ab1630a1642916507165a3165fb1660e165dc16563164a2163991624b160bb15eed15ce515aa61583415591152c114fc714ca614961145fb1427713ed713b1e1374f1336d12f9c12bdc1282d1248f1210311d8811a1e116c51137d1104610d2010a0c1070910417101360fe660fba70f8f90f65d0f3d20f1580eeef0ec970ea500e81a0e5f40e3de0e1d70dfde0ddf30dc150da440d87f0d6c50d5150d36f0d1d20d03d0ceaf0cd280cba60ca290c8b00c7390c5c40c4500c2dd0c1690bff40be7d0bd040bb880ba080b8830b6f90b56a0b3d50b2390b0a40af150ad8b0ac060aa860a90a0a7910a61a0a4a50a3310a1be0a04a09ed509d5e09be509a68098e60975f095d10943c0929f090f908f4908d8f08bca089f90881b0863008437082300801a07df407bbe079770771f074b60723c06fb106d1506a67067a8064d8061f705f0505c02058ee055c80529104f4904bf0048860450b0417f03de103a3203672032a102ebf02af002737023970201301cad01968016470134d0107d00dda00b68009290072100553003c3002750016c000ab0003200000000130006b00107001e5003040046300601007dc009f300c4400ece0118f01485017af (by decide +kernel)

theorem reject76 (ha : IsHoneycomb 76 A) : False :=
  eliminated ha 17 0x14fa5152ca155bc1587915aff15d4d15f611613a162d6164341655216630166cc167251673a1670916692165d4164ce16383161f71602e15e2b15bf115984156e61541b1512714e0c14acd1476d143ee1405413ca1138d8134fb1312f12d74129ca12630122a711f2f11bc8118711152b111f610ed210bbe108bb105c9102e8100170fd570faa80f80a0f57c0f2ff0f0930ee380ebee0e9b40e78b0e5710e3670e16b0df7d0dd9d0dbca0da030d8480d6980d4f20d3560d1c20d0360ceb10cd320cbb90ca440c8d30c7640c5f70c48b0c3200c1b40c0470bed80bd670bbf20ba7a0b8fd0b77b0b5f40b4670b2d30b1460afbf0ae3d0acc00ab480a9d30a8620a6f30a5860a41a0a2af0a14309fd609e6709cf609b8109a08098890970409578093e409248090a208ef208d3708b700899d087bd085cf083d3081c907faf07d8607b4c07902076a70743b071be06f3006c92069e306723064520617105e7f05b7c05868055440520f04ec904b720480b044930410a03d70039c60360b0323f02e6202a99026e60234c01fcd01c6d0192e016130131f0105400db600b490090f0070c00543003b70026c00166000a80003100000000150006e0010a001e8003060046400600007d9009ed00c3b00ec10117e0147001795 (by decide +kernel)

theorem reject77 (ha : IsHoneycomb 77 A) : False :=
  eliminated ha 18 0x1724f175b5178e717be217ea6181301838018593187691890018a5618b6b18c3d18ccc18d1618d1a18cd718c4c18b7818a5a188f6187501856b1834a180f017e6117ba0178b0175941725016ee616b58167aa163df15ff915bfb157e7153c014fab14ba8147b7143d81400b13c50138a7135101318b12e1812ab7127681242b1210011de711ae0117eb115081123710f7810ccb10a30107a710530102ca100740fe2e0fbf80f9d10f7b80f5ac0f3ad0f1ba0efd30edf70ec250ea5c0e89b0e6e20e5300e3830e1db0e0370de960dcf80db5b0d9bf0d8230d6860d4e80d3470d1a40cffd0ce520cca20caed0c9320c7710c5a90c3e80c22d0c0780bec80bd1d0bb760b9d30b8320b6940b4f70b35b0b1bf0b0220ae840ace30ab3f0a9970a7ea0a6380a47f0a2be0a0f509f2309d4709b600996d0976e09562093490912208eec08ca608a50087ea08573082ea0804f07da207ae3078120752f0723a06f3306c1a068ef065b20626305f0205b8f0580a05473050ca04d0f04942045630417203d6f0395a035330311f02d210293b02570021c201e3401aca017860146a0117a00eb900c2a009d0007af005ca00424002c0001a2000ce0004300000000040004e000dd001af002c40041a005b1007870099a00bea00e7401138014330176501acb (by decide +kernel)

theorem reject78 (ha : IsHoneycomb 78 A) : False :=
  eliminated ha 18 0x173bb1771c17a4917d401800018287184d4186e5188b918a4e18ba318cb718d8918e1818e6218e6718e2518d9c18ccb18bb018a50188ae186cd184b01825b17fd117d1517a2b17715173d61707116ce9169411657b1619a15da115992155701516014d611497414599141cf13e1713a71136dc1335912fe812c881293a125fd122d211fb911cb1119bb116d7114041114310e9310bf510969106ee104851022c0ffe30fdaa0fb800f9650f7570f5570f3630f17b0ef9e0edcc0ec040ea450e88e0e6de0e5350e3910e1f20e0570debf0dd290db950da010d86d0d6d90d5430d3ab0d2100d0720ced00cd290cb7d0c9cb0c8130c6540c49c0c2ea0c13e0bf970bdf50bc570babc0b9240b78e0b5fa0b4660b2d20b13e0afa80ae100ac750aad60a9320a7890a5d90a4220a2630a09b09ec909cec09b04099100971009502092e7090bd08e8408c3b089e208779084fe0827207fd407d2407a6307790074ac071b606eae06b950686a0652d061df05e7f05b0e0578b053f60505004c98048ce044f30410603d07038f7034d5030c602ccd028ec025260217e01df601a91017520143c0115200e9600c0c009b70079a005b900417002b70019c000cb0004200000000050004f000de001b0002c400419005ae007820099300be000e67011270141e0174b01aac (by decide +kernel)

theorem reject79 (ha : IsHoneycomb 79 A) : False :=
  eliminated ha 18 0x175191787517b9d17e901814c183d01861a18828189fa18b8e18ce218df618ec818f5718fa218fa818f6818ee118e1218cfa18b9d189fe1882118609183b91813417e7e17b99178881754f171f016e6e16acc1670c1633115f3e15b35157191530e14f1414b2b147541438e13fd913c35138a313522131b212e5312b06127ca1249f1218511e7d11b86118a0115cb113081105610db510b25108a71063a103de101920ff560fd290fb0b0f8fb0f6f90f5040f31b0f13e0ef6c0eda40ebe50ea2f0e8810e6da0e53a0e39f0e2090e0770dee80dd5b0dbcf0da440d8b90d72d0d59f0d40f0d27c0d0e60cf4c0cdad0cc090ca5f0c8af0c6f90c5490c39f0c1fb0c05c0bec20bd2c0bb990ba090b87b0b6ef0b5640b3d90b24d0b0c00af310ad9f0ac090aa6e0a8ce0a7270a5790a3c30a2040a03c09e6a09c8d09aa4098af096ad0949d0927f0905208e1608bca0896e0870108483081f307f5207ca0079dd07708074220712b06e2306b09067de064a20615505df605a86057050537304fcf04c1a048540447d0409403c9a0388f034730306a02c770289c024dc0213a01db801a59017200140f0112a00e7400bef0099f00787005aa0040b002ae00196000c700040000000000600051000e0001b2002c60041a005ae007800098e00bd800e5c011180140b0173301a8f (by decide +kernel)

theorem reject80 (ha : IsHoneycomb 80 A) : False :=
  eliminated ha 19 0x1998219d1f1a0871a3b91a6b31a9741abfa1ae441b0501b21d1b3aa1b4f61b5ff1b6c51b7461b7811b7761b7231b6881b5a31b4741b2fe1b1451af4c1ad161aaa71a8011a5281a21f19ee819b87197fe194501908018c91188851845e1802017bcc177651731116ecf16aa0166831627915e8115a9c156c91530914f5b14bbf14836144bf1415b13e0913aca1379d134831317b12e8612ba3128d31261512369120cf11e4611bcd119641170b114c0112831105410e3210c1c10a12108121061c104301024c100700fe9b0fccc0fb020f93c0f7790f5b90f3fb0f23e0f0810eec40ed050eb450e9820e7bc0e5f20e4240e2510e0790de9b0dcb60dacb0d8e60d7080d5300d35d0d18f0cfc50cdff0cc3c0ca7c0c8bd0c7000c5430c3860c1c80c0080be450bc7f0bab50b8e60b7110b5350b3510b1650af6f0ad6f0ab650a94f0a72d0a4fe0a2c10a07609e1d09bb40993b096b2094180916c08eae08bde088fb08606082fe07fe407cb70797807626072c206f4b06bc20682606478060b805ce50590005508050fe04ce1048b2044700401c03bb5037610332302efc02af0027010233101f8301bfa01899015620125900f8000cda00a6b008350063c004830030d001de000f90005e0000b000000003b000bc001820028b003d700564007310093d00b8700e0d010ce013c8016fa01a6201dff (by decide +kernel)

theorem reject81 (ha : IsHoneycomb 81 A) : False :=
  eliminated ha 19 0x19b0519e9d1a2011a52f1a8251aae21ad651afac1b1b61b3811b50d1b6581b7611b8271b8a81b8e41b8da1b8891b7f01b70e1b5e21b4701b2bb1b0c61ae951ac2b1a98a1a6b61a3b21a08119d25199a2195fa1923018e4618a3f1861e181e517d9717936174e7170aa16c7f168661645f1606a15c87158b6154f71514b14db114a29146b31434f13ffd13cbd1398f13673133691307112d8b12ab8127f712548122aa1201e11da211b36118da1168d1144f1121e10ffb10de410bd9109d9107e4105f9104171023d1006b0fe9f0fcd90fb180f95b0f7a10f5ea0f4350f2810f0cd0ef180ed620ebaa0e9f00e8330e6720e4ad0e2e30e1140df3f0dd630db810d9a50d7d00d6010d4370d2720d0b10cef40cd3a0cb820c9cc0c8170c6630c4af0c2fa0c1430bf890bdcc0bc0b0ba450b8790b6a70b4cd0b2eb0b1000af0b0ad0b0ab000a8e90a6c60a4950a2570a00a09dae09b42098c60963a0939c090ed08e2c08b59088730857b0827107f5507c27078e7075950723106ebb06b3306799063ed0602e05c5d0587a054850507e04c650483a043fd03fae03b4d036ff032c602ea502a9e026b4022ea01f4201bbf01863015320122e00f5a00cb900a4f0081e006290047400302001d6000f40005b0000a000000003c000bd001830028c003d7005630072e0093800b7f00e02010bf013b5016e301a4701ddf (by decide +kernel)

theorem reject82 (ha : IsHoneycomb 82 A) : False :=
  eliminated ha 19 0x19c861a0191a3781a6a11a9931ac4d1aecd1b1111b3191b4e31b66d1b7b71b8bf1b9851ba071ba441ba3b1b9ec1b9551b8761b74d1b5de1b42d1b23c1b00f1ada91ab0d1a83e1a53f1a21319ebd19b3f1979d193d918ff518bf4187d9183a617f5d17b01176b71727f16e5816a43166401624e15e6e15aa0156e41533914fa014c19148a31453f141ed13ead13b7e13861135561325c12f7412c9e129da1272712486121f611f7711d0811aa91185911618113e5111c010fa810d9c10b9c109a7107bc105db10403102331006a0fea80fceb0fb330f97f0f7ce0f6200f4730f2c70f11b0ef6f0edc20ec130ea610e8ac0e6f40e5370e3760e1af0dfe20de0f0dc350da620d8950d6ce0d50d0d3500d1980cfe30ce310cc820cad50c9290c77d0c5d10c4240c2760c0c50bf110bd590bb9c0b9da0b8110b6410b4690b2880b09d0aea80aca80aa9c0a8840a65f0a42c0a1eb09f9b09d3c09acd0984e095be0931d0906a08da608ad0087e8084ee081e307ec607b970785707505071a106e2b06aa40670b0636005fa405bd6057f6054040500104bec047c50438d03f4303ae70369e0326b02e5002a4f0266b022a701f0501b8701831015050120600f3700c9b00a35008080061700466002f7001ce000ef0005800009000000003d000bf001850028d003d7005610072b0093300b7700df7010b1013a3016cc01a2b01dbe (by decide +kernel)

theorem reject83 (ha : IsHoneycomb 83 A) : False :=
  eliminated ha 19 0x19dea1a1781a4d21a7f71aae51ad9b1b0181b25a1b45f1b6271b7b01b8f91ba011bac71bb491bb871bb801bb321ba9d1b9c01b89a1b72f1b5821b3961b16e1af0d1ac761a9ad1a6b41a38e1a03e19cc6199291956a1918c18d911897b1854d1810a17cb41786f1743b1701916c08168081641a1603d15c71158b71550e1517614df014a7b14718143c61408513d5613a381372b134301314612e6d12ba6128f01264b123b81213611ec411c6211a10117cd11598113711115710f4a10d4910b531096810787105b0103e11021a1005a0fea10fced0fb3e0f9930f7eb0f6450f4a10f2fe0f15b0efb70ee120ec6b0eac20e9150e7650e5b10e3f80e23a0e0760deac0dcdb0db110d94d0d78f0d5d60d4220d2720d0c50cf1c0cd750cbd00ca2c0c8890c6e60c5420c39c0c1f40c0490be9a0bce60bb2d0b96d0b7a60b5d70b4000b21f0b0340ae3e0ac3d0aa300a8160a5ef0a3ba0a17709f2509cc309a51097cf0953c0929708fe108d1a08a41087570845c0814f07e3107b02077c10746f0710c06d9706a1106679062d005f1605b4a0576d0537f04f7f04b6e0474c0431803ed303a7d0363a0320c02df6029fb0261d0225e01ec101b49017f9014d3011da00f1100c7a00a19007f10060500458002ed001c7000ea0005500007000000003e000c0001860028e003d700560007280092d00b6f00dec010a201390016b501a0f01d9d (by decide +kernel)

theorem reject84 (ha : IsHoneycomb 84 A) : False :=
  eliminated ha 20 0x1c43e1c80d1cba81cf0c1d2391d52d1d7e61da631dca31dea51e0671e1e81e3281e4251e4de1e5521e5801e5671e5061e45d1e36a1e22d1e0a91dee21dcda1da951d8151d55e1d2731cf561cc0a1c8931c4f21c12b1bd401b9341b5091b0c21ac611a7e81a35a19eb919a2b195af1914618cef188ab184791805a17c4d178531746b1709616cd31692316585161fa15e8115b1b157c7154861515714e3b14b321483b145571428513fc413d1413a75137e613567132f71309512e4112bfa129c0127921256f123571214911f4411d4711b52119631177a11597113b8111dc1100310e2c10c5610a81108ac106d6104fe10324101470ff670fd830fb9b0f9ae0f7bb0f5c20f3c30f1bd0efbe0edc50ebd20e9e50e7fd0e6190e4390e25c0e0820deaa0dcd40daff0d92a0d7540d57d0d3a40d1c80cfe90ce060cc1d0ca2e0c8390c63c0c4370c2290c0110bdee0bbc00b9860b73f0b4eb0b2890b0190ad9a0ab0b0a86c0a5bc0a2fb0a02909d4509a4e0974509429090fa08db908a65086ff0838607ffb07c5d078ad074ea0711506d2d06933065260610705cd5058910543a04fd104b55046c70422603d980391f034be0307702c4c02840024550208e01ced019760162a0130d0102200d6b00aeb008a60069e004d70035300216001230007a00019000000002e000a20015b002580039800519006db008dd00b1d00d9a010530134701674019d801d7302142 (by decide +kernel)

theorem reject85 (ha : IsHoneycomb 85 A) : False :=
  eliminated ha 20 0x1c5d41c99e1cd341d0941d3bd1d6ad1d9631dbdd1de1b1e01b1e1dc1e35c1e49b1e5971e6501e6c41e6f31e6db1e67c1e5d51e4e51e3ab1e22b1e0671de631dc221d9a71d6f51d40f1d0f71cdb11ca3f1c6a41c2e31befe1baf71b6d21b2901ae341a9c11a5391a09e19c151979e1933918ee618aa5186771825b17e5117a59176731729f16edd16b2e16791164061608d15d26159d11568e1535e1504014d3414a3a147521447c141b813f0513c63139d11374f134dc132781302212dda12b9f129701274d12535123271212311f2811d3511b491196411785115ab113d5112031103310e6510c9810acc108ff107321056310392101be0ffe70fe0c0fc2c0fa480f85e0f66e0f4780f27b0f0850ee950ecab0eac70e8e70e70c0e5350e3610e1900dfc10ddf40dc270da5b0d88e0d6c00d4f00d31e0d1480cf6e0cd8f0cbaa0c9be0c7cb0c5d00c3cc0c1be0bfa60bd830bb540b9190b6d10b47b0b2170afa40ad220aa900a7ee0a53b0a27709fa109cb9099bf096b3093950906508d22089cd08666082ed07f6207bc507816074540708006c9a068a2064980607c05c4e0580d053ba04f5504ade04655041ba03d32038bf034630302102bfc027f5024100204f01cb401942015fc012e400ffe00d4c00ad1008900068c004c8003480020e0011e0007700018000000002f000a30015c002580039700517006d8008d800b1600d9001046013360165f019bf01d550211f (by decide +kernel)

theorem reject86 (ha : IsHoneycomb 86 A) : False :=
  eliminated ha 20 0x1c7631cb281ceb91d2151d53a1d8261dad91dd511df8c1e18a1e3491e4c81e6061e7021e7bb1e8301e8601e84a1e7ed1e7481e65b1e5241e3a71e1e71dfe71ddab1db351d8881d5a71d2951cf541cbe81c8531c4971c0b71bcb61b8961b45a1b0041ab961a7131a27d19df91998719526190d718c9a1886f184561804e17c5817874174a2170e216d33169961660b1629215f2a15bd4158901555e1523e14f2f14c32149471466e143a7140f113e4c13bb713932136bd13457131ff12fb512d7812b48129241270c124fe122fb1210111f1011d2711b451196911793115c2113f51122b1106410e9f10cdb10b17109531078e105c8103ff10234100650fe920fcbb0fadf0f8fe0f7170f52a0f3360f1490ef620ed810eba50e9ce0e7fb0e62c0e4610e2980e0d20df0d0dd490db850d9c10d7fc0d6350d46b0d29e0d0cd0cef70cd1b0cb390c9500c75f0c5650c3620c1540bf3c0bd180bae80b8ab0b6610b4090b1a30af2e0aca90aa140a76f0a4b90a1f209f1909c2e09931096220930208fd008c8c08936085ce0825507eca07b2d0777e073be06fec06c08068120640a05ff105bc6057890533a04ed904a67045e30414d03cca0385c0340602fca02baa027a9023c90200d01c780190c015cb012b900fd800d2b00ab50087900679004b90033c002050011800073000160000000030000a50015e0025a0039800517006d6008d400b0f00d870103a013260164b019a701d38020fd (by decide +kernel)

theorem reject87 (ha : IsHoneycomb 87 A) : False :=
  eliminated ha 20 0x1c8ef1ccaf1d03b1d3921d6b31d99c1dc4c1dec11e0fa1e2f61e4b41e6321e7701e86c1e9251e99b1e9cc1e9b71e95c1e8b91e7ce1e69a1e5211e3651e1691df311dcbf1da171d73b1d42e1d0f31cd8c1c9fc1c6461c26c1be711ba571b6211b1d11ad691a8ec1a45c19fdd19b6f19713192c818e8f18a67186511824c17e5817a76176a5172e616f3816b9c16811164981613015dd915a94157601543e1512d14e2e14b401486414599142df1403613d9e13b161389e13635133db1318f12f5012d1e12af9128e0126d2124cf122d5120e511efd11d1d11b4411972117a5115dd11419112581109910edc10d2010b65109a9107ec1062e1046e102ab100e50ff1b0fd4c0fb790f9a00f7c10f5dc0f3f00f20b0f02c0ee530ec800eab10e8e70e7210e55e0e39e0e1e00e0230de670dcac0daf00d9330d7740d5b30d3ef0d2270d05a0ce880ccaf0cacf0c8e70c6f70c4fd0c2fa0c0ec0bed30bcae0ba7c0b83d0b5f10b3970b12e0aeb60ac2e0a9960a6ed0a4330a16809e8c09b9e0989f0958e0926c08f3808bf30889c08534081bb07e3007a94076e60732706f5606b74067800637b05f6505b3d05704052b904e5d049ef04570040e003c63037fb033ab02f7502b5b027600238601fd001c40018d90159e0129100fb500d0d00a9b0086300667004ab00332001fe0011300070000150000000031000a7001600025c0039a00518006d6008d200b0b00d8001030013190163a0199101d1d020dd (by decide +kernel)

theorem reject88 (ha : IsHoneycomb 88 A) : False :=
  eliminated ha 21 0x1f11c1f51d1f8ea1fc811ffe020306205f2208a320b1720d4d20f44210fb21271213a42149421540215a7215c7215a0215312147a213792122e2109c20ec620caf20a5a207ca20502202051fed51fb751f7e81f4301f0501ec4b1e8231e3da1df731daf11d6551d1a21ccda1c7ff1c3371be811b9de1b54d1b0cf1ac641a80b1a3c519f9119b70197611936518f7b18ba4187df1842d1808e17d01179871761f172ca16f8716c57169391662e163351604e15d7815ab3157fe15559152c31503c14dc314b57148f8146a6144601422513ff413dcd13baf139991378a13582133801318312f8b12d9612ba4129b4127c6125d8123eb121fd1200e11e1d11c2911a32118381163a114371122f1102210e0e10bf4109d3107b9105a510398101900ff8d0fd8f0fb950f99e0f7aa0f5b90f3ca0f1dc0efef0ee010ec130ea230e8310e63c0e4440e2470e0450de3d0dc2e0da180d7fa0d5d30d3a20d1670cf210cccf0ca700c8040c58b0c3040c06e0bdc90bb140b84f0b5790b2920af990ac8e0a9700a6400a2fd09fa809c40098c6095390919a08de808a230864c0826207e6607a57076360720206dbc06963064f80607a05be9057460529004dc8048ed0442503f7203ad603654031ed02da40297c025770219701ddf01a52016f2013c2010c500dfd00b6d00918007010052b003990024e0014d0009600027000000002000087001330022300356004cc006830087a00ab000d2400fd5012c1015e70194601cdd020aa024ab (by decide +kernel)

theorem reject89 (ha : IsHoneycomb 89 A) : False :=
  eliminated ha 21 0x1f2c61f6c21fa8a1fe1c201772049a2078320a3120ca320ed7210cc21282213f72152a2161a216c62172d2174e21729216bc2160721509213c1212322106020e4d20bfc20971206ae203b62008b1fd311f9a91f5f71f21d1ee1e1e9fc1e5b91e1581dcdb1d8451d3971ced41c9ff1c53c1c08b1bbec1b75f1b2e51ae7d1aa271a5e31a1b119d92199851958a191a118dca18a0618654182b417f2617baa17841174ea171a516e7216b5116843165471625c15f8315cbb15a031575b154c31523a14fbf14d5214af21489f146581441c141eb13fc413da713b931398713782135841338c1319912faa12dbe12bd5129ee12809126241243f1225a1207411e8c11ca111ab3118c2116cd114d3112d4110cf10ec410cb310a9b1088a1067f1047a1027b100810fe8c0fc9b0faad0f8c20f6da0f4f40f30f0f12a0ef450ed600eb790e9900e7a40e5b50e3c20e1ca0dfcc0ddc70dbbb0d9a70d78a0d5630d3320d0f60ceaf0cc5c0c9fc0c78f0c5140c28b0bff30bd4b0ba930b7cb0b4f20b2070af0b0abfd0a8dc0a5a90a26409f0d09ba4098280949a090fa08d4808984085ad081c407dc9079bc0759d0716b06d27068d10646905fef05b62056c30521204d4f0487a043b703f0903a73035f60319502d5202930025310215701da501a1d016c301398010a000ddd00b5200901006ee0051c0038d00245001470009200025000000002100088001340022400357004cc006820087700aab00d1d00fcb012b4015d70193201cc40208c02488 (by decide +kernel)

theorem reject90 (ha : IsHoneycomb 90 A) : False :=
  eliminated ha 21 0x1f4661f85d1fc201ffae20305206242090a20bb520e24210562124a213fe21572216a42179421840218a8218cb218a72183c217892168e21549213be211f020fe120d9520b0e208502055d202371fee21fb601f7b41f3e01efe61ebc91e78c1e3311deba1da291d5811d0c41cbf41c7361c28a1bdf01b9671b4f01b08b1ac381a7f71a3c819fab19b9f197a5193bd18fe718c2318871184d11814217dc517a5a17701173ba1708516d6216a5016750164621618615ebb15c0015955156ba1542e151b114f4214ce114a8d1484514609143d8141b213f9613d8313b79139771377c1358713398131ae12fc812de512c0512a271284a1266e12492122b5120d711ef711d1511b30119471175a11569113731117710f7510d6d10b5e10956107541055810362101710ff840fd9b0fbb60f9d40f7f40f6160f4390f25d0f0810eea40ecc60eae60e9030e71d0e5330e3440e14f0df540dd520db480d9350d7190d4f30d2c20d0860ce3e0cbea0c9890c71a0c49d0c2110bf760bccb0ba100b7450b4690b17b0ae7b0ab690a8460a5110a1ca09e7109b0609789093fa0905a08ca8088e40850e0812607d2c0792007503070d406c9306840063db05f6405adb056410519504cd7048070434a03ea203a110359a0313f02d02028e5024eb0211701d6b019e9016940136e0107b00dbd00b36008ea006db0050d003820023d001420008f0002400000000230008b001370022700359004cd006810087500aa700d1600fc1012a7015c60191d01cab0206e02465 (by decide +kernel)

theorem reject91 (ha : IsHoneycomb 91 A) : False :=
  eliminated ha 22 0x21e48222802268422a5122de723144234672374e239f923c6623e94240822422f24399244c0245a32464124699246ab24675245f72452f2441e242c22411e23f3623d0c23aa3237fe235202320c22ec422b4b227a4223d121fd421bb021768212fe20e74209cc205092002d1fb3a1f6321f1181ec111e71d1e23c1dd6e1d8b21d4091cf731caf01c6801c2231bdd91b9a21b57e1b16d1ad6f1a9841a5ac1a1e719e3519a95197081938e1902718cd31899218664183481803d17d4417a5b17783174ba1720016f5516cb816a29167a716531162c71606815e1315bc8159861574c1551a152ef150ca14eaa14c8f14a78148641465214442142331402413e1513c05139f3137df135c9133af1319212f7012d4a12b1e128ed126b6124781223311ff511dbe11b8d119611173b11519112fc110e210ecc10cb810aa610896106871047810269100590fe470fc330fa1c0f8010f5e10f3bc0f1910ef5f0ed250eae30e8980e6430e3e40e17a0df040dc820d9f30d7560d4ab0d1f10cf280cc500c9670c66e0c3630c0470bd190b9d80b6840b31d0afa30ac160a8760a4c40a0ff09d270993c0953e0912d08d09088d2084880802b07bbb07738072a206df90693d0646f05f8e05a9a055930507904b710467e041a203cdf03837033ad02f4302afb026d7022da01f0701b60017e70149f0118b00ead00c080099f007750058d003e90028d0017c000b40003600000000120006a00108001eb003120047c006290081700a4500cb200f5d0124401567018c401c5a020270242b02863 (by decide +kernel)

theorem reject92 (ha : IsHoneycomb 92 A) : False :=
  eliminated ha 22 0x220092243c2283b22c0422f96232ef2360e238f223b9a23e04240302421c243c724531246582473b247da24833248462481224796246d1245c224469242c9240e523ebf23c5b239bb236e2233d32309022d1c2297a225ac221b521d9721954214ef2106a20bc82070b202351fd481f8461f3311ee2f1e93f1e4621df971dadf1d63a1d1a71cd271c8b91c45e1c0161bbe01b7bd1b3ac1afae1abc21a7e91a4231a06f19cce1993f195c31925a18f0318bbf1888d1856e1826017f6417c781799d176d2174161716916ecb16c3a169b716740164d6162771602315dd915b9915962157331550b152ea150cf14eb914ca814a9a1488f14687144801427a1407413e6e13c6713a5f138541364713437132231300b12dee12bcc129a4127761254112305120d011ea211c7a11a581183b116231140f111ff10ff210de710bdf109d8107d2105cc103c6101bf0ffb70fdac0fb9e0f98d0f7770f55c0f33b0f1130eee40ecad0ea6d0e8230e5cf0e3700e1060de8f0dc0c0d97b0d6dd0d4300d1740cea90cbce0c8e20c5e60c2d80bfb90bc870b9430b5ec0b2830af070ab780a7d70a4230a05d09c84098980949a0908908c6608830083e807f8d07b1f0769f0720c06d67068af063e405f0705a17055150500004afe046110413b03c7e037dc0335702ef202aaf026910229a01ecc01b2a017b6014730116400e8b00beb00987007610057d003dd0028400175000b00003400000000130006c0010b001ee003150047f0062a0081600a4200cac00f540123801557018b001c420200b0240a0283d (by decide +kernel)

theorem reject93 (ha : IsHoneycomb 93 A) : False :=
  eliminated ha 22 0x221d222600229fa22dbe2314c234a1237bd23a9e23d4323fab241d5243c02456a246d3247fa248dd2497c249d6249ea249b72493d2487a2476e246182447b2429a2407823e1823b7d238a92359f2326122ef322b562278e2239c21f8421b47216e82126920dcd20915204441ff5c1fa5f1f5501f0531eb681e68f1e1c91dd151d8731d3e31cf651cafa1c6a11c25a1be251ba031b5f31b1f51ae091aa301a6691a2b419f1119b8119803194971913d18df618ac11879e1848d1818d17e9e17bc0178f21763417385170e516e5316bce16956166eb1648c1623815fef15db015b7a1594d157281550a152f3150e114ed514ccd14ac8148c6146c7144c9142cc140cf13ed213cd413ad4138d2136ce134c6132bb130ab12e9712c7e12a5f1283a1260e123dc121b011f8b11d6c11b531193f1172f115241131c1111810f1610d1610b181091b1071e1052110323101240ff220fd1d0fb150f9090f6f70f4e00f2c20f09d0ee700ec3a0e9fb0e7b20e55e0e2ff0e0940de1c0db970d9050d6650d3b60d0f80ce2a0cb4c0c85d0c55d0c24c0bf290bbf40b8ad0b5530b1e70ae690aad90a7360a38109fba09be1097f5093f708fe708bc5087900834907ef007a85076070717706cd5068210635b05e82059970549a04f8b04a8e045a6040d503c1d037810330202ea302a660264e0225c01e9401af7017890144b0114100e6d00bd200972007500056f003d20027c00170000ad0003300000000140006e0010d001f000317004800062a0081500a3f00ca700f4c0122d015490189e01c2c01ff0023ea02818 (by decide +kernel)

theorem reject94 (ha : IsHoneycomb 94 A) : False :=
  eliminated ha 22 0x22386227af22ba422f64232ed2363f2395723c3523ed82413e243662454f246f8248602498624a6924b0824b6324b7824b4724ace24a0d24904247b1246182443b2421d23fc123d2a23a5b237562341e230b522d1e2295b2256f2215c21d25218cc2145320fbc20b0a2063f2015d1fc661f75c1f2641ed7e1e8aa1e3e81df381da991d60c1d1911cd281c8d11c48c1c0591bc381b8291b42c1b0411ac681a8a01a4ea1a14619db419a34196c61936a1902018ce8189c2186ae183ab180b917dd817b071784617594172f11705d16dd716b5e168f2166921643e161f515fb615d8115b55159321571615502152f4150ec14ee914cea14aee148f5146fe14509143151412113f2d13d3813b41139481374c1354d1334a1314312f3712d2612b10128f4126d1124a7122841206811e5211c4111a351182e1162b1142c112301103710e4010c4b10a57108631066f1047a102831008a0fe8e0fc8f0fa8c0f8840f6760f4620f2460f0230edf70ebc20e9830e73a0e4e60e2860e01a0dda10db1b0d8870d5e40d3320d0710cda00cabf0c7cd0c4ca0c1b60be900bb580b80e0b4b20b1440adc40aa320a68e0a2d809f1009b370974c0934f08f4008b1f086ec082a707e50079e70756c070df06c4006790062ce05dfa059140541c04f1204a1b045390406e03bbc03725032ac02e5302a1c026090221d01e5a01ac30175a014220111d00e4e00bb70095b0073d00560003c7002740016b000aa000310000000015000700010f001f20031800480006290081200a3a00ca000f4301221015390188b01c1401fd4023c9027f2 (by decide +kernel)

theorem reject95 (ha : IsHoneycomb 95 A) : False :=
  eliminated ha 23 0x24f40253ab257e125be125fa9263392668f269aa26c8826f292718b273ae27590277312788f279aa27a8027b1127b5c27b6027b1c27a90279ba2789b277312757f273882714f26ed726c232693526610262b625f2a25b6e257852537124f3524ad32464e241a723ce1237fe2330022de9228bc2237a21e26218e5213b720e9c209942049f1ffbc1faec1f62f1f1851ecee1e86a1e3f91df9b1db501d7181d2f31cee11cae21c6f61c31d1bf571bba41b8041b4771b0fc1ad941aa3f1a6fc1a3cb1a0ab19d9c19a9d197ae194cf191ff18f3d18c89189e218748184ba1823717fbf17d5217aee1789317640173f5171b116f7316d3a16b06168d6166a91647e162551602d15e0615bdf159b71578e15563153361510614ed214c9a14a5e1481d145d71438b1413913ee013c8013a27137d513589133431310212ec612c8e12a5a1282a125fd123d2121a911f8111d5a11b331190b116e2114b71128a1105a10e2610bed109af1076b10520102cd100720fe0e0fba10f9290f6a60f4180f17e0eed70ec230e9610e6910e3b20e0c30ddc40dab50d7950d4640d1210cdcc0ca640c6e90c35c0bfbc0bc090b8430b46a0b07e0ac7f0a86d0a4480a01009bc509767092f608e72089db085310807407ba4076c1071cc06cc4067a90627b05d3a057e6052a404d77048600436203e7f039b9035120308d02c2b027ef023db01ff201c36018aa015500122b00f3d00c8900a11007d8005e10042f002c5001a6000d00004400000000040004f000e0001b6002d10042f005d0007b2009d500c3700ed8011b6014d10182701bb701f7f0237f027b502c20 (by decide +kernel)

theorem reject96 (ha : IsHoneycomb 96 A) : False :=
  eliminated ha 23 0x2512425589259ba25db526179265052685726b6e26e49270e7273472756827749278e927a4627b6027c3627cc727d1327d1827cd627c4c27b7927a5c278f527747275542731f270ab26dfb26b11267f02649b2611425d5e2597b2556d2513724cdb2485b243ba23efa23a1d235252301422aec225b02206121b25215fb210e420be0206ee2020f1fd421f8881f3e11ef4c1eaca1e65a1e1fd1ddb31d97b1d5561d1441cd441c9571c57c1c1b41bdff1ba5c1b6cc1b34e1afe31ac8b1a9451a6111a2ee19fdc19cdb199ea19708194361917218ebc18c1418979186ea18467181f017f8317d2017ac7178761762e173ed171b316f7f16d5016b25168fe166da164b9162991607b15e5d15c3f15a2015800155de153ba1519314f6814d3a14b07148cf146921444f1420613fb713d6113b12138c913686134491321112fde12db012b851295e1273a12518122f8120d911ebb11c9d11a7f1185f1163e1141a111f310fc810d9910b651092b106ea104a2102510fff80fd950fb280f8b10f62e0f39f0f1040ee5c0eba60e8e20e6100e32e0e03d0dd3c0da2a0d7070d3d30d08d0cd350c9ca0c64c0c2bc0bf190bb640b79c0b3c10afd40abd40a7c20a39d09f6509b1b096be0924e08dcc089370849007fd607b090762a0713806c340671d061f305cb7057680522c04d04047f3042fb03e1e0395e034bd0303d02be1027ab0239d01fba01c040187d015280120700f1d00c6d009f9007c4005d100423002bc0019f000cc00042000000000500051000e2001b8002d20042f005cf007b0009d100c3100ecf011aa014c10181301b9f01f630235e0278f02bf4 (by decide +kernel)

theorem reject97 (ha : IsHoneycomb 97 A) : False :=
  eliminated ha 23 0x252fe2575e25b8a25f8126341266c926a1826d2c27005272a1274ff2771e278fe27a9d27bfa27d1427dea27e7c27ec927ecf27e8e27e0627d3527c1b27ab72790c2771d274ec2727d26fd226ced269d126681262ff25f4e25b70257682533724ee124a67245cc2411123c39237462323b22d19227e22229821d612183c2132920e292093b2045f1ff951fade1f6391f1a61ed261e8b81e45c1e0131dbdc1d7b71d3a41cfa41cbb61c7da1c4111c05a1bcb51b9221b5a21b2341aed81ab8f1a8581a5321a21d19f1919c25199411966c193a6190ee18e4418ba818918186951841d181b017f4e17cf617aa71786117623173ec171bb16f9016d6a16b491692b16710164f8162e1160cc15eb715ca215a8c158751565c15441152231500114ddb14bb1149821474e14514142d41408e13e4113bfb139bb137811354d1331e130f412ece12cac12a8e128731265a124431222d1201811e0311bee119d7117bf115a4113861116510f3f10d1410ae3108ac1066e10428101d90ff810fd1f0fab20f83a0f5b70f3270f08b0ede10eb290e8630e58e0e2aa0dfb60dcb20d99d0d6770d3400cff70cc9b0c92d0c5ad0c21a0be750babe0b6f50b3190af2b0ab2b0a7180a2f309ebc09a7309617091a908d2908896083f107f3a07a7007594070a606ba6066930616e05c37056ed051b604c94047890429603dbe039030346802fee02b98027670235f01f8101bd00184e014fe011e200efd00c52009e3007b2005c300418002b40019a000c900041000000000600053000e5001bb002d500432005d1007b1009d000c2e00eca011a3014b70180601b8e01f4e023450277102bd1 (by decide +kernel)

theorem reject98 (ha : IsHoneycomb 98 A) : False :=
  eliminated ha 23 0x254c82592325d4a2613c264f82687c26bc726ed8271ae27448276a4278c227aa027c3e27d9a27eb427f8b2801d2806a280722803327fad27edf27dc827c6727abf278d4276a72743c2719526eb526b9e26853264d72612b25d532595025525250d424c60247ca2431523e43239562345022f3322a02224be21f8c21a6c2155e2106220b78206a0201da1fd261f8841f3f41ef761eb0a1e6b01e2671de301da0b1d5f81d1f71ce081ca2b1c6601c2a71bf001bb6b1b7e81b4771b1181adcb1aa901a7671a44f1a14819e5119b6a19893195cb193111906518dc718b36188b21863a183cd1816b17f1317cc517a80178441760f173e1171ba16f9916d7d16b65169501673e1652f163211611415f0815cfc15aef158e1156d1154be152a81508f14e7214c5114a2b14800145cf143981415b13f1713cda13aa31387213647134211320012fe312dca12bb4129a11279112583123761216a11f5e11d5111b4311934117221150d112f5110d910eb810c9110a631082e105f2103ad1015f0ff070fca50fa380f7c00f53c0f2ab0f00d0ed610eaa70e7df0e5080e2210df2a0dc230d90b0d5e20d2a70cf5a0cbfb0c88a0c5070c1720bdcb0ba120b6470b26a0ae7b0aa7a0a6670a24209e0b099c209568090fc08c7e087ee0834c07e98079d2074fa0701006b1406606060e605bb4056700513f04c220471c0422f03d5d038a80341202f9e02b4d027220231f01f4701b9b0181f014d4011bd00edd00c36009cb0079e005b30040b002aa00193000c50003f000000000800055000e7001be002d800434005d2007b0009ce00c2a00ec40119a014ab017f601b7a01f36023280274f02baa (by decide +kernel)

theorem reject99 (ha : IsHoneycomb 99 A) : False :=
  eliminated ha 24 0x28262286ff28b6728f99293942975629adf29e2d2a13f2a4142a6ab2a9032ab1b2acf22ae872afd92b0e72b1b02b2342b2712b2672b2152b17b2b0972af6a2adf22ac322aa2d2a7e62a55f2a29b29f9c29c65298f92955a2918a28d8c289622850f2809427bf4277322724f26d4d2682f262f625da52583e252c224d34247b92425123cfc237ba2328b22d6f228662236f21e8b219ba214fc2105120bb920734202c21fe631fa171f5de1f1b81eda51e9a51e5b81e1de1de171da631d6c21d3341cfb81cc4f1c8f71c5b11c27c1bf571bc421b93d1b6471b3601b0871adbb1aafc1a84a1a5a41a3091a07919df319b76199021969619432191d418f7c18d2a18adc188921864c18408181c617f8617d4717b08178c817687174451720116fba16d7016b22168d01667a1641f161be15f5715cea15a76157fb155871531a150b314e5214bf7149a11474f14501142b71407013e2c13bea139a9137691352a132eb130ab12e6912c25129df1279512547122f51209d11e3f11bdb1196f116fb1147e111f810f6810ccd10a2710775104b6101ea0ff110fc2a0f9340f62f0f31a0eff50ecc00e97a0e6220e2b90df3d0dbaf0d80e0d45a0d0930ccb90c8cc0c4cc0c0b90bc930b85a0b40e0afaf0ab3d0a6b80a22009d75098b7093e608f0208a0b0850207fe607ab7075750702006ab80653d05faf05a33054cc04f7b04a42045240402203b3f0367d031dd02d620290f024e5020e701d17019780160c012d500fd600d1200a8b008440063f0047f00307001da000f60005c0000a000000003d000c10018a00298003ea0057f007560096e00bc600e5d01132014440179201b1b01edd022d80270a02b720300f (by decide +kernel)

theorem reject100 (ha : IsHoneycomb 100 A) : False :=
  eliminated ha 24 0x28457288ee28d512917e295742993229cb72a0022a3112a5e32a8782aace2ace42aeb92b04d2b19e2b2ac2b3752b3f92b4372b42e2b3de2b3462b2652b13a2afc52ae082ac072a9c42a7412a4812a18729e5529aee297542938a28f9228b6e28720282ab27e11279542747726f7b26a622652f25fe425a822550c24f8324a0d244a923f5823a1a234ee22fd522acf225db220fa21c2c21770212c720e30209ac2053b200dc1fc901f8571f4301f01c1ec1b1e82c1e4501e0871dcd01d92c1d59a1d21b1ceae1cb531c80a1c4d21c1ab1be941bb8d1b8951b5ac1b2d11b0041ad441aa911a7ea1a54f1a2bf1a03a19dbe19b4c198e21968019426191d218f8418d3c18af8188b81867b184411820917fd217d9c17b661792f176f7174be172831704516e0416bbf1697616729164d71627f1602215dbe15b54158e31567915415151b814f6014d0e14ac11487814633143f2141b413f7913d4013b08138d11369b134651322e12ff612dbc12b7f1293f126fb124b3122651201111db711b55118eb11679113fd1117810ee810c4d109a6106f310433101660fe8b0fba20f8aa0f5a30f28c0ef650ec2d0e8e40e5890e21c0de9d0db0b0d7670d3b00cfe70cc0b0c81c0c41b0c0070bbe00b7a70b35b0aefc0aa8b0a6070a17009cc70980b0933d08e5c089680846207f4907a1d074df06f8e06a2a064b405f2b059b50545304f08049d5044bc03fc003ae3036260318c02d17028c9024a5020ad01ce301949015e2012b000fb600cf600a73008300062f00472002fd001d2000f10005900009000000003e000c20018b00299003ea0057e007530096900bbf00e5401126014350178001b0501ec3022b9026e602b4902fe0 (by decide +kernel)

theorem reject101 (ha : IsHoneycomb 101 A) : False :=
  eliminated ha 24 0x2864428ad628f342935d2974f29b0929e8a2a1d12a4dd2a7ad2aa3f2ac932aea82b07c2b20f2b3602b46e2b5382b5bd2b5fc2b5f52b5a72b5112b4322b30a2b1982afdf2ade12aba22a9232a6682a3732a04629ce42994f2958a2919728d7828930284c12802d27b762769e271a826c95267682622225cc625755251d124c6024701241b423c7a237522323c22d39228482236921e9d219e32153b210a620c23207b2203541ff081face1f6a71f2921ee8f1ea9f1e6c11e2f51df3c1db951d8001d47e1d10e1cdb01ca641c7291c3ff1c0e51bddb1bae01b7f51b5181b2491af881acd41aa2c1a7901a5001a27b1a00019d8f19b27198c81967019420191d618f9218d5318b19188e2186ae1847d1824e1802017df317bc617998177691753917307170d216e9a16c5e16a1e167da1659116342160ee15e9315c32159ca157691550e152ba1506b14e2214bde1499e147621452a142f5140c313e9313c6413a3613809135dc133ae1317f12f4e12d1a12ae3128a91266a12426121dc11f8c11d3411ad51186d115fc11381110fc10e6c10bd01092810674103b3100e40fe070fb1c0f8210f5170f1fd0eed30eb980e84c0e4ee0e17e0ddfc0da670d6c00d3070cf3b0cb5d0c76d0c36a0bf550bb2e0b6f40b2a80ae4a0a9d90a5560a0c109c190975f0929308db4088c3083c007eaa079820744806efb0699c0642b05ea705936053da04e94049670445403f5e03a86035cf0313b02ccc02884024650207201cad01918015b60128900f9400cd900a5a0081b0061d00464002f2001ca000eb0005500007000000003f000c40018e0029c003ed00580007540096900bbd00e4f0111f0142b0177201af301ead0229f026c802b2602fb8 (by decide +kernel)

theorem reject102 (ha : IsHoneycomb 102 A) : False :=
  eliminated ha 25 0x2b5932ba672bf062c36f2c7a02cb992cf582d2dc2d6242d92f2dbfc2de8a2e0d82e2e62e4b22e63b2e7802e8812e93d2e9b22e9e12e9c82e9672e8bd2e7c92e68b2e5022e3312e11a2dec02dc262d94e2d63b2d2ef2cf6c2cbb52c7cd2c3b52bf702bb012b6692b1ab2acc82a7c32a29e29d5b297fc2928328cf22874b2819027bc2276082706126acd2654d25fe025a86255402500d24aed245e0240e723c012372e2326f22dc32292a224a42203221bd3217872134f20f2a20b182071a2032f1ff571fb921f7e01f4411f0b41ed391e9cf1e6761e32d1dff41dccb1d9b11d6a61d3a91d0b91cdd61cb001c8361c5771c2c31c0191bd781bae01b8501b5c81b3471b0cc1ae571abe61a9791a7101a4aa1a24619fe419d8319b22198c11965f193fc1919718f3018cc618a59187e818572182f81807917df417b69178d817640173a11710916e7816bed16968166e91646f161f915f8815d1b15ab11584a155e5153821512014ebf14c5e149fd1479b14537142d11406813dfb13b8a139151369a134191319112f0112c69129c81271e1246a121ab11ee111c0b11928116381133b1103010d16109ed106b41036b100120fca80f92d0f5a00f2010ee4f0ea8a0e6b20e2c70dec90dab70d6920d25a0ce0e0c9af0c53d0c0b70bc1e0b7720b2b30ade00a8fa0a40109ef4099d4094a108f5b08a010849407f1407980073d906e1f068510629605cef0575e051e504c86047430421e03d19038360337802ee002a710262c0221401e2c01a75016f2013a60109300dbb00b21008c7006b0004df0035600218001240007a00019000000002f000a40016000261003a60052f006fb0090900b5700de5010b2013bd0170501a8901e48022410267202adb02f7a0344e (by decide +kernel)

theorem reject103 (ha : IsHoneycomb 103 A) : False :=
  eliminated ha 25 0x2b7ae2bc7d2c1172c57b2c9a82cd9d2d1592d4da2d81f2db282ddf32e07f2e2cc2e4d82e6a32e82b2e9702ea712eb2d2eba32ebd32ebbb2eb5b2eab32e9c12e8852e6ff2e5312e31e2e0c82de322db5e2d84f2d5082d18a2cdd92c9f62c5e42c1a52bd3b2b8a92b3f02af132aa142a4f529fb829a5f294ec28f61289bf2840927e412788c272ea26d5b267df2627625d20257dd252ad24d90248862438e23ea9239d7235182306c22bd32274d222da21e7a21a2d215f3211cc20db8209b7205c9201ee1fe261fa711f6cf1f33f1efc11ec541e8f81e5ad1e2721df471dc2b1d91e1d61f1d32e1d04a1cd731caa81c7e91c5351c28c1bfed1bd571baca1b8451b5c71b3501b0df1ae741ac0d1a9aa1a74b1a4ee1a2941a03b19de319b8b19933196da194801922418fc618d6518b01188991862d183bc1814617ecb17c4a179c2177341749f1721116f8916d0816a8d16817165a61633a160d215e6e15c0d159af15753154f9152a01504814df014b981493f146e5144881422913fc613d5f13af4138831360c1338e1310912e7c12be6129471269e123ea1212b11e6011b89118a5115b4112b510fa810c8c1096110626102db0ff7f0fc120f8940f5040f1620edad0e9e50e60a0e21c0de1b0da070d5e00d1a60cd590c8f90c4860c0000bb670b6bb0b1fc0ad2a0a8450a34d09e4309926093f608eb30895d083f407e78078e90734706d92067ca0621405c72056e70517404c1b046de041bf03cc0037e30332a02e9802a2e025ef021dd01dfa01a49016cb013840107500da100b0b008b5006a2004d40034e002120012000078000180000000030000a60016200263003a800530006fb0090700b5400de0010ab013b4016f901a7a01e360222b0265802abc02f5603425 (by decide +kernel)

theorem reject104 (ha : IsHoneycomb 104 A) : False :=
  eliminated ha 25 0x2b9bb2be842c3192c7792cba22cf932d34b2d6c92da0b2dd112dfda2e2642e4af2e6ba2e8842ea0c2eb512ec522ed0e2ed852edb62eda02ed422ec9c2ebad2ea742e8f12e7262e5162e2c42e0322dd632da592d7162d39d2cff12cc132c8062c3cc2bf682badb2b6282b1512ac582a73e2a20629cb229744291be28c2228672280af27aff2756126fd626a5e264f825fa525a65255372501c24b142461e2413b23c6b237ad2330222e6a229e4225712211121cc321888214602104a20c472085720479200ae1fcf61f9501f5bd1f23c1eecc1eb6d1e81f1e4e21e1b51de971db881d8881d5961d2b11cfd91cd0e1ca4f1c79b1c4f21c2541bfbf1bd341bab11b8361b5c21b3551b0ee1ae8c1ac2f1a9d61a7801a52d1a2dc1a08c19e3d19bef199a01975119500192ad1905818e0018ba518946186e31847b1820e17f9c17d2417aa61782117595173101709216e1a16ba81693b166d3164701621115fb615d5e15b09158b61566515416151c714f7914d2a14ada1488914636143e01418713f2a13cc813a61137f413580133051308212df712b62128c41261b12367120a811ddd11b05118201152e1122e10f1f10c01108d410597102490feea0fb7a0f7f90f4660f0c00ed080e93d0e55f0e16f0dd6c0d9560d52e0d0f30cca50c8450c3d20bf4c0bab40b6090b14b0ac7b0a7980a2a209d9a0987f0935108e11088be0835807de007855072b706d07067440619405bf8056720510404bb0046780415e03c650378e032db02e4e029ea025b0021a301dc501a19016a00135d0105300d8400af2008a000690004c500342002090011a00074000160000000031000a80016400265003aa00532006fc0090700b5200ddc010a5013ab016ed01a6b01e23022140263d02a9d02f32033fb (by decide +kernel)

theorem reject105 (ha : IsHoneycomb 105 A) : False :=
  eliminated ha 25 0x2bbbc2c0802c5102c96b2cd902d17d2d5312d8ab2dbea2deed2e1b32e43b2e6842e88d2ea562ebdd2ed212ee222eedf2ef572ef892ef742ef182ee742ed872ec512ead12e90a2e6fe2e4b02e2222df572dc522d9142d5a02d1f92ce212ca1a2c5e62c1872bd002b8532b3812ae8d2a9792a44729ef9299912941128e7a288cf2831127d66277cd2724626cd2267702622125ce4257b9252a124d9b248a7243c623ef723a3b23591230f922c7422801223a021f5221b16216ec212d520ed020ade206fe203301ff751fbcc1f8351f4b01f13d1eddb1ea8a1e74a1e41a1e0fa1dde91dae71d7f31d50d1d2341cf681cca81c9f41c74b1c4ad1c2191bf8f1bd0e1ba951b8241b5ba1b3571b0fa1aea21ac4e1a9fe1a7b11a5671a31f1a0d819e9219c4d19a07197c1195791932f190e318e9418c42189ec1879218533182cf1806617df717b821790617683174071719216f2316cba16a56167f71659d16347160f515ea615c5a15a10157c8155821533c150f714eb114c6a14a22147d81458b1433b140e713e8f13c32139cf13765134f41327b12ffa12d7012adc1283e12595122e11202111d5511a7c11796114a2111a010e8f10b6f1083f104ff101ae0fe4c0fad90f7540f3bd0f0140ec590e88b0e4ab0e0b90dcb40d89d0d4730d0370cbe90c7880c3150be900b9f80b54e0b0920abc30a6e20a1ee09ce8097d0092a508d6808819082b707d43077bc0722306c78066ba0610f05b78055f80509004b4204610040fc03c08037360328902e02029a30256f0216801d90019e901675013370103200d6700ad90088b0067f004b800338002020011500071000150000000032000aa0016700268003ac00533006fc0090500b4e00dd60109c0139f016de01a5801e0c021f90261e02a7902f09033cd (by decide +kernel)

theorem reject106 (ha : IsHoneycomb 106 A) : False :=
  eliminated ha 26 0x2ece52f1eb2f6bc2fb572ffbb303e7307d930b9130f0d3124c3154e3181131a9531cd831eda32099322153234d32441324ef325573257832551324e23242a32328321dc3204531e6531c40319d73172e314463112330dc630a32306693026e2fe422f9e82f5632f0b42ebdd2e6e12e1c12dc802d71f2d1a12cc072c6532c0882baa72b4b22aeaa2a8b62a2d529d072974d291a628c12286922812527bcb276842715126c31267242622b25d4525872253b224f0624a6d245e72417523d16238ca234922306d22c5b2285c224712209921cd32191f2157d211ed20e6e20aff207a020451201111fde01fabd1f7a81f4a11f1a61eeb71ebd41e8fc1e62f1e36c1e0b21de011db581d8b71d61d1d3891d0fa1ce701cbea1c9681c6e91c46c1c1f11bf771bcfe1ba851b80b1b5901b3141b0961ae151ab911a9091a67d1a3ed1a15819ebe19c1e19978196cc194191915f18eac18c001895a186ba184201818b17efb17c6f179e717763174e21726416fe816d6d16af31687a16601163871610c15e8f15c101598e157081547e151ef14f5b14cc114a2014777144c61420c13f4913c7c139a4136c1133d2130d712dd012abb12798124671212711dd811a791170a1138b10ffb10c59108a5104df101070fd1c0f91d0f50b0f0e60ecae0e8620e4030df910db0b0d6720d1c60cd060c8330c34d0be540b9470b4270aef40a9ad0a45309ee609966093d208e2b08871082a307cc2076ce070c606ad1064f005f2505971053d704e59048f8043b703e970399b034c40301502b90027360230a01f0f01b46017b2014550113200e4a00ba10093800713005330039c002500014e0009600027000000002100089001370022b00363004df0069e008a000ae300d670102a0132c0166b019e701d9f02191025bd02a2102ebc0338d03893 (by decide +kernel)

theorem reject107 (ha : IsHoneycomb 107 A) : False :=
  eliminated ha 26 0x2eef82f3f92f8c52fd5b301bb305e3309d130d85310fe3143b3173a319fb31c7d31ebf320bf3227e323fa3253232626326d53273e327603273b326ce3261832518323ce3223a3205e31e3c31bd7319323164f3133030fd830c49308853048f300692fc152f7952f2eb2ee1a2e9232e4092decd2d9722d3f92ce652c8b72c2f12bd152b7252b1232ab342a55829f8f299d92943628ea628929283bf27e6827924273f326ed5269ca264d225fed25b1b2565c251b024d17248912441e23fbe23b70237352330d22ef822af6227072232b21f6221bab2180621473210f120d8020a1f206ce2038c200591fd351fa1f1f7171f41c1f12d1ee4a1eb731e8a71e5e51e32d1e07e1ddd81db3a1d8a31d6131d3891d1041ce841cc081c9901c71a1c4a71c2351bfc51bd551bae51b8751b6031b3901b11b1aea31ac281a9aa1a7281a4a11a21619f8519cef19a53197b1195081925818faf18d0d18a71187db1854a182bf1803817db617b38178bd17645173d01715d16eeb16c7b16a0b1679b1652b162b91604615dd015b58158dc1565c153d71514d14ebd14c2614988146e2144331417b13eb913bed1391613633133441304912d4112a2b12707123d41209211d41119e01166f112ed10f5a10bb5107fe10435100590fc6a0f8680f4530f02b0ebf00e7a20e3420decf0da490d5b00d1040cc450c7730c28e0bd960b88b0b36d0ae3c0a8f80a3a109e37098ba0932a08d87087d10820807c2c0763d0703b06a4b0646f05ea9058fb0536704dee048930435703e3d039460347502fcb02b4b026f7022d101edb01b1701788014300111100e2e00b89009240070200526003920024800148000920002500000000220008b0013a0022e00366004e2006a1008a100ae300d65010260132501662019db01d8f0217d025a502a0502e9b0336703868 (by decide +kernel)

theorem reject108 (ha : IsHoneycomb 108 A) : False :=
  eliminated ha 26 0x2f1262f6212fae82ff7a303d5307f830be330f943130a316443194131c0031e80320c0322bf3247d325f83273032824328d33293c3295f3293b328cf3281b3271e325d7324463226d3204f31dee31b4d3186e315543120130e7730ab8306c7302a62fe572f9dd2f5392f06d2eb7c2e6672e1312dbdc2d6692d0da2cb322c5722bf9c2b9b12b3b42adca2a7f22a22d29c7b296db2914e28bd42866d2811827bd6276a72718a26c8026789262a425dd2259132546624fcc24b45246d12426f23e20239e4235ba231a322d9f229ad225ce2220221e4821aa02170a213852101120cad2095a20616202e11ffbb1fca31f9991f69d1f3ad1f0ca1edf31eb271e8661e5af1e3021e05e1ddc21db2e1d8a11d61b1d39b1d1201ceaa1cc381c9c91c75d1c4f31c28b1c0241bdbd1bb561b8ef1b6871b41d1b1b11af421acd01aa5b1a7e21a5651a2e31a05c19dcf19b3c198a3196031935c190bc18e2318b90189031867c183fa1817d17f0417c8f17a1d177ae17542172d81707016e0916ba21693b166d41646c1620215f9615d2715ab51583f155c415344150be14e3114b9d149011465d143b0140f913e3813b6c13895135b2132c212fc612cbc129a41267e123491200511cb21194e115da1125510ebf10b171075d103910ffb20fbc00f7bc0f3a50ef7b0eb3f0e6f00e28e0de1a0d9930d4f90d04c0cb8d0c6bb0c1d60bcdf0b7d50b2b80ad890a8470a2f209d8b098110928408ce4087320816d07b95075ab06fae069c3063ed05e2d05885052f604d830482e042f803de3038f20342602f8202b08026b90229801ea701ae80175e0140b010f100e1200b7100910006f200519003880024100144000900002400000000230008c0013b0022f00367004e2006a00089f00adf00d5f0101e0131b01655019cb01d7c021670258a029e502e770333e03839 (by decide +kernel)

theorem reject109 (ha : IsHoneycomb 109 A) : False :=
  eliminated ha 26 0x2f3362f82c2fcee3017b305d2309f130dd831185314f83182f31b2931de632064322a3324a13265e327d93291132a0532ab532b1f32b4332b2132ab732a053290a327c632638324633224931fec31d4f31a753175f314103108b30cd2308e6304ca300812fc0c2f76d2f2a72edbc2e8ad2e37d2de2d2d8c02d3372cd942c7d92c2082bc232b62b2b0462aa732a4b329f0529969293e028e6928905283b327e73279462742b26f2326a2d265492607825bb92570d2527324deb2497624513240c323c8523859234402303922c452286322493220d621d2b219922160a2129320f2d20bd7208912055a202321ff191fc0e1f9101f61f1f33b1f0631ed971ead61e8201e5741e2d11e0371dda51db1b1d8981d61c1d3a51d1341cec71cc5e1c9f81c7951c5341c2d51c0771be191bbbb1b95d1b6fe1b49d1b23a1afd41ad6b1aaff1a88f1a61b1a3a21a12419ea019c1619986196f019453191bd18f2d18ca318a1f187a118528182b41804417dd817b6f17909176a617445171e616f8816d2a16acc1686e1660f163ae1614b15ee515c7c15a0f1579e15527152ab1502814d9e14b0c14872145cf143231406d13dac13ae013808135241323312f3512c2a12911125e9122b211f6c11c16118b011539111b110e1810a6d106b0102e00fefe0fb0a0f7030f2ea0eebe0ea800e6300e1cd0dd580d8d00d4360cf8a0cacb0c5fa0c1160bc200b7180b1fd0acd00a7900a23e09cda09763091da08c3e08690080d007afd0751806f200693b0636a05daf0580c0528304d16047c60429603d870389c033d602f3702ac2026790225d01e7101ab801733013e4010ce00df400b57008fa006e00050b0037d002390013e0008c0002200000000240008e0013e002320036a004e5006a2008a000adf00d5d0101a013140164b019be01d6b0215202571029c802e55033170380d (by decide +kernel)

theorem reject110 (ha : IsHoneycomb 110 A) : False :=
  eliminated ha 27 0x3265032b883308b33558339ee33e4c342713465c34a0b34d7e350b4353ac35664358dc35b1335d0935ebc3602c361573623d362de363383634b3631636299361d3360c335f6935dc435bd6359a23572b354733517c34e4934adc347373435c33f4e33b0f336a13320632d40328513233c31e02318a53132730d8a307d0301fb2fc0d2f6072efec2e9bd2e37b2dd4d2d7322d12a2cb362c5552bf872b9cc2b4252ae912a9102a3a329e4929902293cf28eaf289a2284a827fc227aef2762f2718326cea26864263f225f9325b472570e252e924ed724ad8246ec2431223f4a23b93237ed23458230d322d5e229f9226a32235b2202121cf5219d6216c3213bc210c120dd120aeb2080f2053c202721ffb01fcf51fa411f7931f4eb1f2481efa91ed0e1ea761e7e01e54c1e2b91e0271dd951db031d8701d5dc1d3461d0ae1ce131cb751c8d31c62d1c3831c0d41be1f1bb651b8a51b5de1b3101b03b1ad6d1aaa61a7e61a52c1a27719fc819d1e19a78197d6195381929d1900518d6f18adb18848185b6183241809217dff17b6b178d51763d173a21710316e6016bb81690a166561639b160d915e0f15b3c158601557a1528a14f8f14c8814975146561432a13ff013ca813952135ed1327812ef312b5e127b8124011203911c5f11873114741106210c3d10804103b80ff590fae70f6610f1c80ed1c0e85c0e3890dea30d9a90d49c0cf7c0ca490c5020bfa80ba3b0b4ba0af260a97f0a3c409df6098150922108c19085fe07fd00798e0735f06d440673e0615005b7b055c10502404aa6045490400f03afa0360b0314502caa0283c023fd01fef01c140186f01502011cf00ed800c20009a90077500587003e20028800178000b20003500000000130006d0010e001f40031f0048f006420083800a6f00ce700f9f01297015cd0194001cef020da024ff0295d02df3032c0037c303cfb (by decide +kernel)

theorem reject111 (ha : IsHoneycomb 111 A) : False :=
  eliminated ha 27 0x3287432da7332a53376e33c003405a3447b3486234c0e34f7e352b1355a63585c35ad335d0935efe360b03621f3634a36431364d23652d365413650e36493363cf362c13616935fc735ddd35bad3593a35686353943506534cfd3495d345873417e33d44338db3344532f8532a9c3258c3205831b013158930ff230a3e3046f2fe862f8862f2702ec462e60a2dfe12d9cb2d3c82cdd82c7fb2c2312bc7a2b6d62b1452abc72a65c2a10429bbf2968d2916e28c62287692828327db0278f02744326fa926b22266ae2624d25dff259c42559c2518724d8524995245b8241ed23e3323a8b236f32336c22ff522c8d22935225eb222b021f8321c6321950216492134e2105e20d7920a9e207cd20505202451ff8d1fcdd1fa331f78f1f4f11f2581efc31ed311eaa21e8161e58c1e3031e07b1ddf31db6b1d8e21d6571d3cb1d13c1ceaa1cc151c97d1c6e11c4401c19a1beef1bc3e1b9871b6ca1b4061b13b1ae771abba1a9031a6521a3a71a10119e6019bc41992c19697194051917618eea18c5f189d61874e184c61823e17fb517d2b17a9f178101757e172e91705016db216b0e16864165b4162fc1603c15d7415aa3157c8154e3151f314ef814bf1148de145be1429113f5613c0c138b41354c131d512e4e12ab61270e1235411f8911bac117bc113ba10fa510b7d10742102f40fe930fa1f0f5980f0fe0ec510e7910e2be0ddd80d8df0d3d30ceb40c9820c43d0bee50b97a0b3fc0ae6b0a8c70a31009d46097690917908b760856007f37078fb072d106cbb066bb060d205b030554f04fb804a40044e903fb503aa5035bc030fc02c66027fd023c301fba01be401844014dc011ad00ebb00c0700994007640057a003d80028000172000ae0003300000000140006f00110001f70032200491006430083800a6e00ce500f9b01290015c30193301cdf020c6024e70294102dd30329c0379a03ccd (by decide +kernel)

theorem reject112 (ha : IsHoneycomb 112 A) : False :=
  eliminated ha 27 0x32aab32fd8334d13399533e23342793469634a7a34e2335190354c1357b435a6835cdd35f1236106362b8364273655236639366db367373674d3671b366a2365e0364d536380361e135ffa35dce35b5f358af355c13529734f3334b98347c8343c433f9033b2d3369d331e232cff327f5322c631d75318033127230cc4306fa301172fb1c2f50b2eee62e8af2e28b2dc792d67a2d08e2cab52c4ee2bf3a2b9992b40a2ae8e2a9252a3cf29e8b2995a2943c28f3028a37285512807e27bbd2770f2727426deb2697526512260c225c8425859254412503b24c48248682449a240dd23d32239982360e2329422f2a22bd022885225482221921ef821be4218dc215e1212f12100c20d3220a622079c204df2022a1ff7d1fcd71fa371f79d1f5091f2791efee1ed661eae11e85e1e5dd1e35d1e0de1de5f1dbe01d9601d6df1d45c1d1d61cf4e1ccc21ca331c7a01c5081c26b1bfc91bd221ba751b7c11b5071b2461af8c1acd81aa2b1a7841a4e21a24519fad19d1a19a8b197ff19577192f11906e18ded18b6d188ee1866f183f01817017eef17c6c179e71775f174d41724416fb016d1616a76167d0165231626e15fb115ceb15a1b157411545c1516c14e7114b6914855145341420513ec813b7d13823134b91313f12db512a1b12670122b311ee511b05117121130c10ef410ac91068b1023b0fdd80f9620f4d90f03e0eb900e6cf0e1fc0dd160d81d0d3110cdf30c8c20c37e0be280b8bf0b3430adb40a8130a25f09c98096bf090d308ad4084c207e9e078670724206c31066360605305a89054db04f4a049d80448703f5803a4e0356b030b002c20027bd0238901f8501bb50181a014b60118c00e9e00bee0097f007530056c003cd002780016d000ab0003200000000160007200114001fb0032600495006470083b00a7000ce500f990128c015bd0192a01cd3020b7024d40292a02db80327c0377503ca2 (by decide +kernel)

theorem reject113 (ha : IsHoneycomb 113 A) : False :=
  eliminated ha 27 0x32ce63320e3370233bc13404a3449c348b634c963503c353a6356d4359c535c7835eeb3611e36311364c2366303675b36842368e4369413695836928368b0367f0366e736595363f93621535fec35d8135ad5357eb354c53516634dd034a0534607341d833d7a338ef3343a32f5c32a583252f31fe331a76314ea30f413097d303a02fdab2f7a02f1812eb4f2e5302df232d9292d3412cd6b2c7a82c1f72bc592b6cd2b1542abed2a6992a15729c272970a291ff28d07288212834e27e8d279de27542270b826c41267dc2638a25f4a25b1d25702252f924f0324b1f2474d2438d23fdf23c42238b523539231cd22e7022b22227e3224b22218f21e7a21b722187621586212a120fc720cf820a3320777204c4202191ff761fcda1fa441f7b41f5291f2a31f0211eda21eb261e8ac1e6341e3bd1e1471ded11dc5b1d9e41d76b1d4f11d2741cff51cd721caec1c8621c5d31c33f1c0a61be081bb641b8b91b6081b3501b09f1adf41ab501a8b21a6191a3851a0f619e6c19be619963196e419467191ed18f7418cfd18a87188111859b18324180ac17e3217bb617937176b51742f171a416f1416c7e169e21673f16494161e115f2515c6015991156b7153d2150e214de614ade147c9144a61417513e3613ae81378b1341f130a312d1612979125cb1220b11e3911a551165f1125610e3b10a0e105ce1017c0fd170f8a00f4160ef7a0eacb0e60a0e1370dc510d7590d24e0cd310c8010c2bf0bd6b0b8040b28b0acff0a7610a1b009bed096170902f08a350842807e09077d7071b806bad065b805fdb05a170546e04ee2049750442903f00039fc0351e0306902bde027800235101f5301b88017f2014930116d00e8300bd70096c007430055f003c30027100168000a80003000000000170007400116001fd0032800496006470083a00a6d00ce000f9301284015b20191c01cc2020a2024bc0290e02d97032560374a03c72 (by decide +kernel)

theorem reject114 (ha : IsHoneycomb 114 A) : False :=
  eliminated ha 27 0x32f04334273391633dd134256346a434aba34e973523a355a2358cd35bbb35e6c360de3631036502366b2368203694b36a3236ad536b3336b4b36b1c36aa6369e8368e236793365fa3641a361f535f8d35ce535a00356df3538534ff334c2d348343440a33fb133b2c3367c331a432ca5327823223c31cd53174f311ac30bee30616300262fa202f4062edda2e7c02e1b82dbc22d5de2d00c2ca4d2c4a02bf052b97c2b4052aea02a94e2a40e29ee0299c4294ba28fc228add2860a2814927c9a277fd2737226efa26a9426640261fe25dce259b0255a5251ac24dc5249f02462d2427b23edb23b4b237cc2345d230fe22dae22a6d2273a22415220fe21df421af721806215212124720f7820cb3209f8207462049d201fc1ff631fcd11fa451f7bf1f53e1f2c11f0481edd31eb601e8ef1e6801e4121e1a51df381dccb1da5d1d7ed1d57b1d3071d0901ce161cb991c9181c6921c4071c1771bee21bc471b9a51b6fd1b44e1b1a61af041ac691a9d41a7441a4b91a23319fb219d3519abb19844195d01935e190ee18e8018c13189a618739184cb1825c17feb17d7817b031788a1760d1738c1710616e7a16be81694f166ae164051615315e9815bd3159041562a153451505414d5714a4d1473614411140de13d9d13a4d136ee1337f1300012c70128d01251e1215b11d861199f115a61119b10d7d1094d1050b100b70fc510f7d90f34e0eeb10ea020e5410e06e0db890d6910d1870cc6b0c73d0c1fd0bcab0b7460b1cf0ac460a6ab0a0fe09b3f0956d08f89089930838b07d71077450712b06b250653505f5d0599f053fc04e760490f043c903ea6039a7034cf0301f02b9a027410231701f1e01b58017c60146c0114b00e6600bbe009560073100551003b80026900163000a50002f00000000180007600119002000032b00499006490083b00a6d00cdf00f900127e015a90191101cb402091024a7028f502d7a032350372403c47 (by decide +kernel)

theorem reject115 (ha : IsHoneycomb 115 A) : False :=
  eliminated ha 27 0x331263364433b2f33fe534465348af34cc13509a354393579e35ac735db336062362d236503366f3368a236a1036b3b36c2336cc636d2536d3e36d1136c9d36be136add36990367fa3661d363fc3619835ef435c13358f6355a03521334e5234a5e34639341e633d66338bc333e932ef0329d23249231f31319b13141430e5b308893029f2fc9f2f68b2f0642ea4f2e44c2de5b2d87c2d2ae2ccf22c7482c1b02bc2a2b6b62b1542ac042a6c62a19a29c7f297762927f28d9a288c72840627f5727aba2762f271b626d4e268f8264b42608225c6225854254582506e24c96248cf2451a2417623de323a61236ef2338d2303a22cf6229c12269a223812207621d7821a86217a0214c6211f720f3320c79209c82072020481201ea1ff5a1fcd11fa4e1f7d11f5591f2e51f0751ee081eb9e1e9361e6d01e46b1e2071dfa31dd3e1dad81d8711d6081d39d1d12f1cebe1cc491c9d01c7531c4d11c24a1bfbd1bd2a1ba911b7f21b54c1b2ad1b0141ad811aaf41a86d1a5eb1a36e1a0f519e8019c0f199a119736194cd192661900018d9b18b37188d31866e18408181a017f3617cc917a59177e51756d172f01706d16de416b54168bd1661e16376160c515e0b15b47158781559e152b814fc614cc8149bd146a41437d1404813d04139b11364f132dd12f5b12bc8128241246f120a811cd0118e6114ea110dc10cbc1088a104460fff00fb880f70f0f2840ede70e9380e4770dfa40dabf0d5c80d0bf0cba40c6780c13a0bbea0b6880b1140ab8e0a5f60a04c09a90094c208ee3088f2082ef07cda076b30709f06a9f064b505ee30592a0538d04e0d048ac0436c03e4e039550348202fd802b5802705022e001eec01b2b0179e014480112b00e4a00ba6009420072100544003ae002610015d000a10002d0000000019000780011b002030032e0049c0064b0083b00a6c00cdc00f8b01277015a00190501ca40207d0248f028d902d590320f036fa03c18 (by decide +kernel)

theorem reject116 (ha : IsHoneycomb 116 A) : False :=
  eliminated ha 27 0x3333a3385333d39341ea3466634aac34eba352903562c3598e35cb435f9e3624b364b9366e8368d736a8636bf336d1e36e0636eaa36f0936f2336ef736e8536dcb36cca36b80369ed36813365f536395360f535e1835b00357af354273506b34c7c3485d3440f33f9533af0336233313032c18326dd3218231c0831670310bd30af03050c2ff122f9032f2e12ecd12e6d32e0e62db0b2d5422cf8a2c9e42c44f2becc2b95b2b3fb2aead2a9712a44629f2d29a26295302904c28b79286b82820927d6b278df2746526ffc26ba5267602632c25f0a25af9256fa2530d24f3124b67247af244082407223ced2397823613232be22f7822c4122918225fd222f021ff021cfd21a162173b2146b211a620eec20c3c20995206f720462201d41ff4e1fcce1fa541f7e01f5711f3061f09f1ee3b1ebda1e97b1e71e1e4c21e2661e00a1ddae1db511d8f21d6911d42e1d1c81cf5f1ccf31ca831c80e1c5941c3151c0911be071bb771b8e01b6431b3ac1b11c1ae921ac0e1a98f1a7151a4a01a23019fc419d5b19af51989219631193d21917518f1918cbd18a6118805185a818349180e817e8417c1d179b217743174cf1725516fd516d4f16ac11682c1658e162e71603715d7d15ab8157e81550d1522614f3314c33149261460b142e213fab13c6513910135ab1323612eb112b1b12774123bc11ff211c16118291142a1101910bf7107c31037e0ff270fabe0f6440f1b80ed1a0e86b0e3aa0ded70d9f30d4fd0cff60cadd0c5b20c0760bb280b5c80b0570aad40a53f09f99099e10941808e3d088500825207c42076200701106a170643305e66058b30531b04da1048460430b03df3039000343302f8e02b14026c6022a701eb801afc01774014230110b00e2e00b8e0092e0071000536003a300259001580009e0002c000000001a000790011d00205003300049d0064c0083b00a6a00cd800f850126f01595018f701c930206902477028bd02d39031ea036d003be9 (by decide +kernel)

theorem reject117 (ha : IsHoneycomb 117 A) : False :=
  eliminated ha 27 0x3354333a5733f38343e53485d34c9f350aa3547c3581535b7435e98361803642b36698368c636ab436c6236dcf36efa36fe237086370e637101370d73706636fae36eaf36d6836bd836a02367e83658c362f03601735d03359b7356343527c34e9234a783462f341ba33d1b338543336632e543291f323c931e54318c23131530d4e3076f3017a2fb712f5552ef4a2e9512e3692dd922d7cd2d2192cc762c6e52c1652bbf72b69a2b14e2ac142a6eb2a1d329ccd297d8292f528e2328962284b32801527b892770e272a426e4c26a05265cf261ab25d9825997255a7251c824dfb24a3f24694242fb23f7223bfa238922353a231f122eb722b8c2286f225602225e21f6921c81219a5216d5214102115620ea620c0020963206cf20443201bf1ff421fccb1fa5a1f7ef1f5891f3271f0c91ee6e1ec151e9be1e7691e5151e2c11e06d1de191dbc41d96e1d7161d4bb1d25e1cffd1cd991cb311c8c51c6541c3de1c1621bee11bc591b9cb1b7361b4a81b2201af9f1ad231aaad1a83c1a5d01a3681a10419ea319c46199eb197931953d192e81909418e4018bec1899818743184ec182931803817dda17b7817912176a717436171bf16f4216cbe16a321679e165011625b15fab15cf115a2c1575c154801519814ea314ba114892145751424a13f1013bc71386f135071318f12e0612a6d126c21230611f3911b5a1176a1136910f5610b32106fc102b50fe5d0f9f30f5780f0ec0ec4e0e79f0e2de0de0c0d9290d4340cf2e0ca160c4ed0bfb30ba670b50a0af9c0aa1c0a48b09ee8099340936f08d98087b0081b707bac0759006f8706992063b305dec0583f052ad04d38047e2042ad03d9b038ad033e602f4702ad2026890226f01e8501acd0174a013fe010ea00e1100b7500919006ff005290039900252001530009b0002a000000001b0007b0011f00207003320049f0064d0083b00a6900cd600f81012690158d018ec01c850205702462028a402d1c031c9036aa03bbe (by decide +kernel)

theorem reject118 (ha : IsHoneycomb 118 A) : False :=
  eliminated ha 27 0x3375333c623413e345e634a5a34e983529f3566e35a0435d6036081363663660f3687a36aa736c9436e4136fad370d8371c037265372c6372e2372b93724a371953709836f5336dc636bf3369dc36784364ec3621835f0935bc13584335490350ab34c9634853343e433f4a33a88335a03309332b6432614320a531b193157130fb0309d7303e82fde42f7cd2f1c72ebd22e5ef2e01d2da5c2d4ac2cf0d2c97f2c4022be972b93d2b3f42aebc2a9952a47f29f7a29a86295a4290d328c1328764282c627e39279bd27552270f926cb12687a264542603f25c3b25848254662509624cd7249292458c2420023e8423b19237bd234712313422e0622ae6227d4224d0221d921eef21c112193f21679213be2110e20e6820bcb20938206ad2042a201af1ff3b1fccd1fa651f8031f5a51f34c1f0f61eea31ec531ea051e7b81e56c1e3211e0d61de8a1dc3d1d9ef1d79f1d54c1d2f71d09f1ce431cbe31c97f1c7161c4a81c2351bfbc1bd3d1bab71b82b1b5a51b3261b0ad1ae3a1abcc1a9631a6ff1a49f1a24319feb19d9619b43198f3196a5194581920c18fc118d7618b2a188dd1868f1843f181ec17f9617d3d17adf1787d17615173a71713316eb816c35169aa167171647a161d415f2415c69159a3156d1153f31510914e1214b0e147fc144dc141ae13e7113b25137c91345e130e212d56129b91260b1224c11e7c11a9a116a7112a310e8e10a6810631101e90fd900f9250f4a90f01c0eb7e0e6cf0e20f0dd3e0d85c0d3680ce630c94d0c4260beee0b9a50b44b0aee00a9630a3d509e3609886092c508cf3087100811b07b15074fe06efa0690b0633205d71057c90523d04cce0477e0424f03d420385a0339802efe02a8f0264c0223701e5201a9f01721013d9010ca00df600b5e00906006ef0051c0038f0024a0014d0009800029000000001c0007d001220020a00335004a10064e0083b00a6800cd300f7c0126101582018de01c74020430244a0288802cfc031a40368003b8f (by decide +kernel)

theorem reject119 (ha : IsHoneycomb 119 A) : False :=
  eliminated ha 27 0x3395033e5a34331347d534c443507e354813584d35be035f39362583653b367e236a4c36c7736e63370103717c372a73738f3743437496374b43748d374203736d372733713136fa736dd736bc43696f366db3640b3610035dbd35a4335695352b534ea534a67345fd3416933cad337ca332c332d993284f322e631d60317be3120230c2f30645300472fa362f4362ee462e8672e2992dcdc2d7302d1952cc0b2c6922c12a2bbd22b68b2b1552ac302a71c2a21929d27298462937528eb528a0628568280db27c5f277f42739a26f5126b18266f0262d925ed325ade256fa2532724f6524bb424813244832410423d9523a36236e7233a72307622d5422a402273a224412215521e7621ba3218dc216202136f210c820e2b20b982090e2068c20412201a01ff351fcd01fa711f8171f5c21f3711f1231eed81ec901ea4a1e8051e5c11e37e1e13b1def71dcb21da6c1d8241d5d91d38c1d13b1cee71cc8f1ca331c7d21c56c1c3011c0901be191bb9c1b9181b69b1b4241b1b31af481ace21aa811a8251a5cd1a3791a12819edb19c9019a4819802195bd193791913618ef318caf18a6a18824185dc183911814317ef217c9d17a43177e41757f17314170a216e2816ba61691c16689163ec1614515e9415bd8159111563e1535f1507314d7a14a74147601443e1410d13dcd13a7e1371f133b01303112ca1129001254f1218d11dba119d6115e1111db10dc41099c105631011a0fcc00f8550f3d90ef4c0eaae0e5ff0e13f0dc6e0d78d0d29b0cd980c8840c35f0be290b8e20b38a0ae220a8a90a31f09d84097d80921b08c4d0866e0807e07a7e0746d06e6f06885062b205cf605754051ce04c650471b041f103cea038070334b02eb702a4d0260f021ff01e1f01a71016f7013b4010a900dd900b45008f0006dd0050d0038300241001470009400027000000001e00080001250020d00338004a4006510083d00a6800cd200f790125c0157b018d401c6702033024360287002cdf031830365a03b64 (by decide +kernel)

theorem reject120 (ha : IsHoneycomb 120 A) : False :=
  eliminated ha 27 0x33b54340593452c349cb34e363526c3566c35a3435dc43611a3643636717369bc36c2436e4e37039371e5373513747b375643760a3766d3768c37666375fb3754a37452373133718c36fbf36daf36b5e368ce36602362fc35fbd35c483589f354c4350b934c803481b3438c33ed5339f8334f732fd332a8e3252a31fa931a0d3145730e89308a5302ac2fca02f6a52f0ba2eae02e5172df5e2d9b62d41f2ce982c9222c3bd2be682b9242b3f12aece2a9bc2a4ba29fc929ae9296192915a28cac2880e2838127f0527a992763e271f426dba26991265782617025d7925992255bc251f724e4224a9e2470b243882401623cb4239612361e232ea22fc522cae229a5226aa223bc220db21e0621b3d21880215ce213272108a20df720b6d208ec2067320402201991ff361fcda1fa831f8321f5e51f39c1f1571ef151ecd51ea971e85a1e61e1e3e21e1a61df6a1dd2d1daee1d8ad1d66a1d4241d1db1cf8f1cd3f1caeb1c8921c6341c3d11c1681bef91bc841ba081b7931b5241b2bb1b0581adfa1aba11a94d1a6fd1a4b11a2681a02219ddf19b9e1995f19722194e6192aa1906e18e3218bf5189b71877718535182f0180a717e5a17c09179b217756174f31728a1701916da016b1f168951660216365160be15e0c15b4f15886155b1152d014fe214ce7149de146c7143a21406e13d2b139d8136761330412f8112bee1284a12495120d011cfa119131151c1111410cfb108d2104981004e0fbf30f7870f30b0ee7e0e9e00e5320e0730dba30d6c30d1d20ccd00c7be0c29b0bd680b8240b2cf0ad6a0a7f40a26d09cd60972e0917508bac085d207fe7079ec073e006de7068030623505c7f056e30516204bfe046b90419503c94037b70330002e7102a0c025d3021c801ded01a44016cf013900108a00dbe00b2e008dd006cd00500003790023a001420009100026000000001f0008200128002110033b004a7006530083e00a6800cd000f750125601572018c801c5802020024200285602cc1031600363303b38 (by decide +kernel)

theorem reject121 (ha : IsHoneycomb 121 A) : False :=
  eliminated ha 27 0x33d4b3424b3471934bb43501b3544d3584935c0e35f9b362ef36609368e836b8b36df13701a37204373af3751a376443772d377d3378363785637831377c73771837622374e5373613719836f8c36d3f36ab3367eb364e9361af35e3f35a9b356c5352bf34e8c34a2d345a4340f333c1b3371f3320132cc232764321e931c53316a3310db30afc305092ff032f90d2f3272ed522e78d2e1d92dc352d6a22d11f2cbac2c64a2c0f82bbb72b6862b1652ac552a7552a26629d87298b8293fa28f4c28aaf28622281a527d39278dd274922705726c2d26813264092601025c272584f25487250cf24d28249912460b2429523f2f23bd9238922355b2323222f1822c0c2290e2261d223392206221d9721ad8218252157d212df2104b20dc120b40208c820658203f02018f1ff351fce11fa931f84a1f6051f3c41f1871ef4c1ed141eade1e8a91e6751e4411e20d1dfd81dda21db6b1d9321d6f71d4b91d2781d0331cdea1cb9d1c94c1c6f61c49a1c2391bfd21bd651baf11b8841b61d1b3bc1b1601af0a1acb91aa6c1a8231a5de1a39d1a15f19f2419ceb19ab41987e1964919415191e118fad18d7818b421890a186cf18492182511800c17dc317b7517921176c717466171fe16f8e16d1616a951680b16577162d91603115d7e15abf157f41551d1523914f4814c4a1493e14624142fb13fc413c7d13927135c11324b12ec512b2e12787123cf1200711c2f118461144d1104310c29107ff103c40ff790fb1d0f6b10f2340eda70e90a0e45c0df9e0dacf0d5f00d1010cc010c6f10c1d00bc9f0b75e0b20c0acaa0a7370a1b409c210967d090c908b040852f07f49079530734d06d5a0677b061b305c030566d050f204b94046550413703c3b03763032b202e29029ca025970219101dbb01a17016a70136d0106b00da300b17008ca006be004f500371002340013e0008f0002500000000200008300129002120033c004a7006520083c00a6500ccb00f6e0124d01567018bb01c480200d024090283b02ca20313d0360b03b0b (by decide +kernel)

theorem reject122 (ha : IsHoneycomb 122 A) : False :=
  eliminated ha 27 0x33f45344403490934d9f352023563035a2835de936173364c4367db36ab836d5936fbe371e5373ce37578376e33780d378f63799d37a0137a22379ff37997378ea377f7376bd3753c373763716d36f2436c9c369d8366da363a43603935c9a358c9354c83509a34c40347bc3431033e3e339483342f32ef63299e3242931e98318ed3132a30d5130763301622fb712f5912efc12ea012e4512deb12d9212d3a22ce332c8d42c3852be462b9172b3f92aeeb2a9ed2a4ff2a02129b5429697291ea28d4d288c02844327fd727b7b2772f272f326ec726aab266a0262a525eba25adf257142535a24fb024c162488c24512241a823e4e23b04237c92349d2318022e7122b702287d22597222be21ff121d3021a7b217d1215322129e2101420d9320b1b208ac20645203e62018e1ff3c1fcf01faaa1f8691f62c1f3f31f1bd1ef8a1ed591eb2a1e8fd1e6d01e4a41e2781e04b1de1d1dbed1d9bb1d7871d5501d3161d0d91ce981cc531ca091c7ba1c5661c30c1c0ad1be471bbdb1b9751b7161b4bc1b2681b0191adcf1ab8a1a9491a70c1a4d21a29b1a06719e3519c05199d7197aa1957e193521912518ef818cc918a98188651862f183f6181b917f7817d3217ae6178941763c173dd1717616f0716c8f16a0e16784164f01625115fa715cf215a31157641548b151a514eb214bb1148a2145851425913f1e13bd41387a135101319612e0c12a72126c81230e11f4311b681177d1138210f7710b5b1072f102f30fea70fa4b0f5df0f1620ecd50e8380e38b0dece0da010d5230d0350cb370c6290c10b0bbdc0b69d0b14e0abef0a6800a10109b71095d10902108a610849107eb1078c0072bf06cd1066f80613505b8a055f90508404b2c045f3040da03be4037120326602de2029880255a0215901d88019e90167e013480104a00d8600afe008b5006ac004e6003650022b001380008b000230000000021000850012c002150033f004aa006540083d00a6400cc900f6a012470155e018af01c3901ffa023f20282002c8303119035e203add (by decide +kernel)

theorem reject123 (ha : IsHoneycomb 123 A) : False :=
  eliminated ha 27 0x341213461734adb34f6d353cc357f635beb35fa9363303667e3699336c6d36f0c3716f373953757d3772737891379bb37aa437b4b37bb037bd237bb037b4a37a9f379ae37876376f7375343732e370e836e6436ba4368ab3657a3621335e7935aad356b23528934e34349b6345103404433b53336403310c32bb932649320be31b193155c30f89309a1303a62fdbb2f7e02f2152ec5a2e6ae2e1122db862d60a2d09e2cb422c5f62c0ba2bb8e2b6722b1662ac6a2a77e2a2a229dd62991a2946e28fd228b46286ca2825d27e00279b3275762714926d2c2691f265222613525d582598b255ce2522124e8424af72477a2440d240b023d6223a24236f5233d5230c322dbf22ac9227e0225042223521f7221cbb21a1021770214db2125020fcf20d5720ae82088120622203cb2017b1ff311fced1faaf1f8761f6411f4101f1e21efb71ed8e1eb671e9411e71c1e4f71e2d21e0ac1de851dc5d1da331d8071d5d81d3a61d1701cf361ccf81cab61c86f1c6231c3d11c1791bf1b1bcb71ba591b8011b5af1b3631b11c1aeda1ac9c1aa621a82c1a5fa1a3cb1a19f19f7519d4d19b2619900196db194b6192911906b18e4418c1b189f0187c2185911835c1812317ee517ca117a5717807175b017351170ea16e7b16c0316982166f716462161c215f1715c601599d156ce153f21510914e1314b0f147fd144dd141ae13e7013b22137c513458130db12d4e129b1126041224711e7a11a9d116b0112b310ea610a891065c1021f0fdd20f9750f5080f08c0ec000e7640e2b80ddfc0d9300d4540cf680ca6c0c5600c0440bb180b5dc0b0900ab340a5c80a04c09ac00952408f78089bd083f207e170782c0723106c4906676060b905b14055890501904ac6045920407f03b8e036c20321c02d9e02949025200212501d59019bf01658013270102e00d6e00aea008a40069e004db0035c002240013300088000220000000022000870012e0021700341004ab006550083d00a6300cc600f650123f01554018a201c2901fe7023dc0280602c65030f7035bb03ab1 (by decide +kernel)

theorem reject124 (ha : IsHoneycomb 124 A) : False :=
  eliminated ha 27 0x343103480134cc13514f355a9359cf35dc03617b364ff3684a36b5c36e34370d137332375573773e378e737a5137b7b37c6437d0c37d7237d9537d7437d0f37c6537b7637a41378c53770537503372c13704136d8536a9036763364013606b35ca4358ae3548a3503b34bc2347213425a33d6f338623333432de73287d322f831d59317a2311d430bf1305fb300152fa3f2f4782eec12e91a2e3832ddfb2d8832d31b2cdc32c87a2c3412be182b8fe2b3f42aefa2aa102a5352a06a29baf297042926828ddc28960284f32809627c492780c273de26fc026bb2267b4263c525fe625c1725858254a82510824d78249f7246862432523fd423c922395f2363b233262301f22d2622a3a2275c2248a221c521f0c21c5f219bd217262149a2121820fa020d3120acb2086d20617203c8201801ff3e1fd021facc1f89a1f66d1f4431f21d1eff91edd71ebb71e9981e77a1e55c1e33e1e11f1deff1dcde1dabb1d8961d66e1d4431d2141cfe21cdab1cb701c9301c6eb1c4a01c2501bff91bd9c1bb451b8f51b6aa1b4651b2251afea1adb31ab811a9521a7271a4ff1a2da1a0b719e9619c7619a57198391961b193fd191de18fbe18d9c18b781895218728184fb182c91809317e5717c15179cd1777e17528172ca1706416df516b7d168fb1666f163d81613615e8915bd01590b156391535b1506f14d7614a6f1475a144361410313dc113a701370f1339e1301d12c8d128ed1253d1217e11daf119d0115e1111e310dd5109b7105891014c0fcff0f8a20f4350efb90eb2d0e6910e1e60dd2b0d8600d3850ce9b0c9a10c4970bf7d0ba540b51b0afd20aa7a0a51209f9a09a120947b08ed40891d0835607d800779a071a406bc1065f30603c05a9d0551804fae04a61045330402603b3b03674031d302d5a0290b024e7020f101d2a0199401632013050101000d5400ad40089200690004d0003540021f001300008600021000000002300089001310021a00344004ae006570083e00a6300cc400f61012390154b0189601c1a01fd5023c6027ec02c46030d40359403a85 (by decide +kernel)

theorem reject125 (ha : IsHoneycomb 125 A) : False :=
  eliminated ha 27 0x344ec349d834e933531c3577235b9435f8136338366b936a0236d1236fe837283374e337706378ec37a9437bfd37d2737e1037eb837f1f37f4337f2437ec137e1937d2c37bfa37a81378c4376c5374863720a36f5236c6136939365db3624a35e8835a97356783522e34dba3491e3445d33f7733a6f335473300032a9c3251c31f83319d13140930e2c3083c3025b2fc8a2f6c82f1162eb732e5e02e05c2dae82d5832d02e2cae82c5b22c08b2bb742b66c2b1742ac8b2a7b22a2e929e2f29985294ea2905f28be3287772831a27ecd27a8f276612724226e3326a33266432626225e9125acf2571d2537a24fe724c63248ef2458a2423523eef23bb923892235792326f22f7322c84229a3226cf224072214c21e9d21bf921960216d22144f211d620f6620cff20aa12084b205fd203b6201761ff3c1fd081fad91f8af1f6891f4671f2481f02c1ee121ebf91e9e11e7ca1e5b31e39c1e1851df6c1dd521db361d9181d6f71d4d31d2ac1d0811ce521cc1e1c9e51c7a71c5641c31b1c0cc1be771bc281b9df1b79c1b55e1b3251b0f11aec21ac971aa701a84c1a62b1a40d1a1f119fd719dbe19ba71999019779195621934a1913118f1718cfb18adc188ba186941846a1823b1800717dcd17b8d17946176f8174a21724416fdd16d6d16af416871165e31634a160a615df715b3c15874155a0152bf14fd014cd4149ca146b11438a1405413d0e139b913654132e012f5c12bc91282612474120b211ce111900115101111010d01108e2104b4100760fc290f7cc0f3600eee40ea590e5be0e1140dc5a0d7910d2b80cdcf0c8d70c3cf0beb80b9910b45b0af150a9c00a45b09ee709963093d008e2d0887b082b907ce8077070711706b3a0657205fc005a27054a704f43049fc044d403fcc03ae6036250318902d15028cb024ac020bb01cf9019680160a012e200ff100d3900abd0087e0067f004c200349002170012a000820001f00000000240008b001330021c00346004af006570083d00a6000cc000f5b01231015410188a01c0b01fc2023af027d102c27030b00356b03a57 (by decide +kernel)

theorem reject126 (ha : IsHoneycomb 126 A) : False :=
  eliminated ha 27 0x346c334baa35060354e53593735d5636140364f43687236bb836ec5371993743237690378b237a9737c3e37da737ed137fbb38064380cb380f0380d23807137fcb37ee037db037c3a37a803788437649373d13711d36e3036b0c367b3364273606a35c7e358643541f34fb134b1b3465f3417f33c7d3375a3321832cb93273f321ab31bff3163d3106630a7b304a02fed42f9172f36a2edcc2e83d2e2bd2dd4d2d7ec2d29a2cd582c8252c3012bded2b8e82b3f22af0b2aa342a56c2a0b329c0a29770292e528e6a289fe285a12815327d15278e6274c6270b626cb5268c3264e12610e25d4a25995255f02525a24ed324b5c247f42449b2415223e1823aed237d1234c3231c322ed122bed229162264c2238e220dc21e3621b9c2190d216882140d2119c20f3520cd720a8120833205ed203ae201761ff441fd181faf11f8ce1f6af1f4941f27c1f0671ee541ec421ea311e8211e6111e4011e1f01dfde1ddcb1dbb61d99f1d7851d5681d3471d1231cefb1ccce1ca9c1c8651c6291c3e71c19f1bf511bd091bac71b88b1b6541b4221b1f51afcd1ada91ab881a96b1a7511a53a1a3251a11219f0019cef19adf198cf196bf194ae1929c1908918e7418c5c18a4118822185ff183d8181ac17f7a17d4217b03178bd1766f17419171bb16f5416ce316a68167e316554162ba1601415d6215aa4157da155031521f14f2d14c2d1491f14603142d813f9e13c55138fc135941321d12e9612b001275b123a611fe211c0f1182d1143b1103a10c2a1080a103db0ff9d0fb4f0f6f20f2860ee0b0e9800e4e60e03d0db840d6bc0d1e50ccfe0c8080c3030bdef0b8cb0b3980ae560a9040a3a309e33098b30932408d86087d90821c07c50076750708a06ab3064f105f45059b10543704ed8049960447303f7103a91035d50313f02cd10288c024720208601cc90193d015e4012c000fd300d1f00aa70086c00670004b60034000210001250007f0001e00000000250008c001350021f00349004b2006590083e00a6000cbe00f570122b015380187e01bfc01fb00239a027b902c0b030900354603a2d (by decide +kernel)

theorem reject127 (ha : IsHoneycomb 127 A) : False :=
  eliminated ha 27 0x3489234d7435226356a735af535f10362f6366a736a2236d653707037342375da3783737a5837c3c37de337f4b380743815e382073826f382953827838218381743808c37f5f37dec37c3537a3d3780637591372e136ff836cd936985365fe3624635e5f35a4b3560b351a234d113485b3438133e84339673342b32ed23295e323d031e2a3186d3129b30cb6306e0301192fb612f5b82f01e2ea932e5172dfab2da4e2d5002cfc12ca912c5702c05e2bb5b2b6672b1822acac2a7e62a32f29e87299ee29564290e928c7d28820283d227f9327b64277442733326f3126b3e2675a2638525fbf25c0825860254c72513e24dc424a59246fd243b02407223d4323a23237112340e2311922e3122b572288a225c9223152206d21dd021b3f218b82163c213ca2116220f0320cad20a5f20819205db203a4201731ff481fd231fb031f8e81f6d11f4bd1f2ac1f09e1ee921ec871ea7d1e8741e66b1e4621e2581e04d1de411dc331da221d80f1d5f91d3df1d1c21cfa01cd7a1cb4f1c91f1c6ea1c4af1c26e1c0271bde61bbab1b9761b7461b51b1b2f51b0d31aeb61ac9c1aa861a8731a6621a4541a2481a03d19e3319c2a19a21198181960e19403191f718fe918dd818bc4189ad18792185721834d1812217ef117cba17a7c17836175e8173921713316ecb16c59169dd16756164c51622815f8015ccc15a0b1573e154641517c14e8714b8414872145521422313ee513b981383c134d11315712dce12a351268d122d611f1011b3b117571136410f6210b5110731103020fec30fa750f6180f1ac0ed310e8a70e40e0df660daaf0d5e90d1130cc2e0c73a0c2370bd250b8040b2d40ad950a8470a2ea09d7e098020927708cdd087340817c07bb5075df06ffa06a280646b05ec505937053c304e6a0492e0441103f1403a3a03584030f302c8a0284a024360204f01c9701910015bc0129d00fb400d0400a8f0085800660004a90033600209001210007d0001d00000000260008e00137002210034a004b2006590083d00a5e00cbb00f5301225015300187301bee01f9f02385027a002bee0306f0352103a03 (by decide +kernel)

theorem reject128 (ha : IsHoneycomb 128 A) : False :=
  eliminated ha 27 0x34a7034f4d353fa3587635cc0360d7364ba3686836be036f2037228374f83778e379e937c0837deb37f91380f9382223830c383b63841f384463842b383cd3832b382453811a37fa937df537c00379cc3775b374af371cb36eb036b60367dd3642a3604835c39357fe3539a34f0f34a5e345893409233b7a33644330f132b82325f93205831aa1314d530ef530924303622fdaf2f80b2f2762ecf02e7792e2102dcb62d76b2d22f2cd022c7e42c2d52bdd52b8e42b4012af2d2aa682a5b22a10b29c73297ea2937028f0528aa82865a2821b27deb279ca275b8271b526dc1269dc266052623d25e8425ada2573f253b32503624cc82496924618242d623fa323c7f2396a236632336a2307f22da122ad12280d22556222ab2200c21d7821aef21871215fd213932113320edc20c8e20a482080a205d3203a32017a1ff571fd391fb201f90c1f6fc1f4ef1f2e51f0de1eed91ecd51ead21e8d01e6ce1e4cc1e2c91e0c51debf1dcb71daad1d8a01d6901d47d1d2661d04b1ce2c1cc081c9df1c7b11c57d1c3431c1031bec91bc951ba671b83e1b61a1b3fb1b1e01afc91adb61aba61a9991a78f1a5871a3811a17d19f7a19d7819b7619974197711956d193681916118f5718d4a18b3a189261870d184ef182cc180a317e7317c3c179fe177b81756a17313170b316e4916bd516957166ce1643a1619b15ef015c3915975156a5153c7150dc14de314adc147c7144a31417013e2e13add1377e134101309312d071296c125c21220911e4111a6a116851129110e8e10a7c1065b1022b0fdec0f99e0f5410f0d60ec5c0e7d30e33b0de940d9de0d5190d0450cb620c6710c1710bc620b7440b2170acdb0a7900a23609ccd09756091d008c3b08697080e407b220755106f71069a5063ee05e4d058c40535504e02048cc043b403ebd039e803537030ac02c480280d023fe0201c01c69018e6015960127b00f9700ceb00a7a00846006510049d0032c002010011b000790001b0000000027000900013a002240034d004b50065b0083e00a5d00cb800f4e0121e015260186601bde01f8c0236f0278602bd00304c034f9039d6 (by decide +kernel)

theorem reject129 (ha : IsHoneycomb 129 A) : False :=
  eliminated ha 27 0x34c3a35112355bb35a3335e793628c3666b36a1536d8a370c8373ce3769b3792f37b8837da637f883812d38295383be384a838552385bb385e3385c93856c384cc383e8382bf3815137fa037dae37b7e3791137669373893707236d27369a9365fa3621d35e13359de3557f350f934c4d3477e3428c33d7a33849332fb32d923280f3227431cc2316fb3112130b56305992ffeb2fa4c2f4bb2ef392e9c62e4612df0b2d9c42d48b2cf612ca462c53a2c03c2bb4d2b66d2b19b2acd82a8242a37e29ee729a5f295e52917a28d1e288d0284912806127c402782d274292703426c4d26875264ac260f125d45259a8256192529924f2824bc5248712452c241f623ece23bb5238aa235ad232be22fdd22d0922a4222788224da2223821fa221d1721a9721822215b721356210fe20eaf20c6920a2b207f5205c62039e2017c1ff601fd491fb371f92a1f7211f51b1f3181f1171ef181ed1b1eb1f1e9231e7271e52b1e32e1e1301df311dd301db2d1d9271d71e1d5121d3021d0ee1ced51ccb81ca961c86e1c6411c40e1c1d51bfa21bd751bb4d1b92b1b70e1b4f51b2e11b0d11aec51acbc1aab61a8b31a6b21a4b31a2b51a0b819ebc19cc019ac4198c8196cb194cc192cb190c818ec218cb918aac1889a1868318467182451801d17dee17bb81797a17734174e51728d1702c16dc116b4c168cc16641163ab1610915e5b15ba1158da15606153251503614d3914a2e14715143ed140b713d7213a1e136bb1334a12fca12c3b1289e124f21213711d6e11996115af111ba10db6109a310582101520fd130f8c50f4690effe0eb840e6fc0e2650ddbf0d90b0d4480cf760ca960c5a70c0a90bb9d0b6820b1580ac1f0a6d80a18209c1d096aa0912808b97085f80804a07a8d074c206ee8069210636f05dd405851052e804d9a048690435703e6503996034ea0306402c05027d0023c601fe901c3a018bc015710125a00f7a00cd200a6500835006430049200324001fb00117000770001a0000000028000910013b002250034e004b60065b0083d00a5b00cb400f48012150151b0185901bce01f78023570276a02bb003028034d1039a9 (by decide +kernel)

theorem reject130 (ha : IsHoneycomb 130 A) : False :=
  eliminated ha 27 0x34df4352c83576c35be036022364313680d36bb436f2637261375653783037ac237d1a37f3738118382bd384243854d38637386e13874b387743875b3870038662385803845a382ef3814137f5337d2637abd378193753d3722b36ee436b6b367c1363e835fe335bb33575a352d934e33349693447d33f7133a46334fe32f9a32a1d3248831edc3191b3134630d80307c83021f2fc842f6f82f17a2ec0b2e6aa2e1582dc142d6df2d1b82cca02c7962c29b2bdae2b8d02b4002af3f2aa8c2a5e82a15229ccb29852293e828f8c28b3f28700282d027eae27a9b27696272a026eb826adf267142635825faa25c0b2587a254f82518424e1f24ac824780244462411b23dfe23af0237f0234fe2321922f4222c78229bb2270a22465221cc21f3f21cbd21a46217d9215762131d210cd20e8620c4720a10207e1205b9203982017d1ff681fd581fb4d1f9471f7441f5451f3491f14f1ef571ed601eb6a1e9751e7801e58b1e3951e19e1dfa51ddaa1dbad1d9ad1d7aa1d5a41d39a1d18c1cf7a1cd631cb471c9261c6ff1c4d31c2a11c0751be4e1bc2d1ba111b7fa1b5e81b3da1b1d01afca1adc71abc71a9ca1a7cf1a5d61a3df1a1e919ff419dff19c0a19a141981d196251942b1922f1903018e2d18c2718a1c1880c185f7183dc181bb17f9317d6417b2d178ee176a717457171fe16f9b16d2e16ab716835165a81630f1606a15db915afc158321555b1527614f8414c8414976146591432e13ff413cac13955135f01327c12efa12b69127ca1241c1206011c95118bc114d4110de10cd9108c6104a4100740fc350f7e80f38c0ef220eaa90e6220e18c0dce80d8350d3740cea40c9c60c4d90bfde0bad40b5bc0b0950ab600a61c0a0ca09b69095fa0907c08af00855507fac079f40742e06e5906898062ec05d57057da0527604d2e04803042f703e0b039410349b0301a02bc1027910238c01fb301c0901890015490123700f5b00cb700a4e0082100633004850031a001f40011200074000190000000029000930013d0022700350004b70065c0083d00a5a00cb200f440120f015130184e01bc001f67023430275202b9403008034ac03980 (by decide +kernel)

theorem reject131 (ha : IsHoneycomb 131 A) : False :=
  eliminated ha 27 0x34fbd3548c3592c35d9b361d9365e5369bd36d61370d03740837709379d237c6237eb8380d4382b438458385bf386e8387d23887d388e838912388fb388a138805387253860138499382ee3810337eda37c74379d4376fc373ee370ac36d3736992365be361be35d933593f354c43502334b5e346773417033c4a33707331a932c31326a1320fb31b403157130fb0309fe3045a2fec42f93c2f3c32ee582e8fb2e3ad2de6d2d93b2d4182cf032c9fc2c5032c0192bb3d2b66f2b1b02acff2a85c2a3c829f4229aca296602920528db828979285492812727d132790e275172712e26d5326987265c92621925e7825ae525760253ea2508224d28249dc2469f243702404f23d3d23a39237432345b2318022eb222bf12293d22695223f92216921ee421c6a219fb217962153b212ea210a220e6320c2c209fd207d5205b42039a201861ff781fd6f1fb6b1f96b1f76f1f5761f3801f18c1ef9a1edaa1ebbb1e9cc1e7dd1e5ee1e3fe1e20d1e01a1de261dc2f1da361d83a1d63a1d4371d2301d0241ce141cbff1c9e51c7c51c59f1c3731c14d1bf2d1bd131bafe1b8ee1b6e21b4db1b2d81b0d81aedc1ace31aaec1a8f81a7051a5141a3241a13519f4619d5719b681997819786195921939c191a318fa718da718ba31899a1878c185781835e1813d17f1517ce617aaf1787017628173d71717c16f1716ca816a2e167a9165191627d15fd515d2115a6015792154b7151cf14ed914bd5148c3145a21427313f3613bea1389013528131b212e2d12a9a126f91234911f8b11bbf117e4113fb1100410bff107eb103c90ff990fb5a0f70d0f2b20ee480e9d00e54a0e0b60dc130d7620d2a30cdd50c8f90c40f0bf160ba0f0b4fa0afd70aaa50a5650a01709aba0954f08fd608a4e084b807f1407962073a106dd2068170627105ce1057690520b04cc8047a20429b03db4038ef0344e02fd302b7f027540235401f8001bdb01866015240121600f3e00c9e00a380080f006240047900311001ed0010d0007100017000000002a00095001400022a00353004ba0065e0083e00a5a00cb000f40012090150a0184201bb101f550232d0273902b7702fe60348603955 (by decide +kernel)

theorem reject132 (ha : IsHoneycomb 132 A) : False :=
  eliminated ha 27 0x351643562e35ac935f343636e3677636b4b36eec372583758e3788d37b5437de2380373825138430385d338739388623894c389f738a6238a8d38a7738a1f38984388a6387853861f384773828f3806937e0737b6b378973758d3724f36edf36b3f367703637535f4f35b003568a351ef34d303484f3434e33e2e338f13339932e273289d322fc31d463177d311c230c1530676300e52fb622f5ed2f0862eb2d2e5e32e0a72db792d6592d1472cc432c74d2c2652bd8b2b8bf2b4022af532aab22a61f2a19a29d23298ba2945f2901228bd4287a42838227f6e27b68277702738626faa26bdc2681d2646c260c925d34259ad25634252c924f6c24c1d248dd245ab2428723f7123c692396f23683233a5230d422e1022b59228ae2260f2237c220f521e7921c08219a121744214f1212a82106820e3020c00209d8207b82059f2038c2017f1ff781fd761fb791f9801f78b1f5991f3aa1f1bd1efd21ede81ebff1ea161e82d1e6441e45a1e26f1e0831de951dca41dab11d8bb1d6c21d4c51d2c41d0bf1ceb51cca61ca921c8781c6591c4341c2151bffb1bde71bbd81b9ce1b7c91b5c81b3cb1b1d21afdc1ade91abf81aa0a1a81e1a6331a4491a2601a07719e8e19ca519abb198d0196e3194f4193021910d18f1418d1718b151890e18701184ee182d5180b517e8d17c5d17a25177e51759c17349170ec16e8516c1416998167111647e161df15f3415c7d159b9156e81540a1511e14e2414b1c14806144e2141b013e7013b21137c413459130e012d59129c4126211227011eb111ae3117071131d10f2510b1f1070b102e90feb90fa7b0f62e0f1d30ed6a0e8f30e46e0dfdb0db3a0d68b0d1ce0cd020c8280c3400be4a0b9460b4340af140a9e60a4aa09f6009a07094a008f2b089a80841707e78078cb0731006d4706791061f005c66056f40519c04c5f0473f0423e03d5d0389e0340302f8d02b3e027180231d01f4e01bae0183e01500011f600f2200c8600a24007fe006160046e00308001e7001090006e00016000000002b00096001410022b00354004ba0065d0083c00a5600cab00f3901200014ff0183501ba101f42023170271f02b5902fc40345f03929 (by decide +kernel)

theorem reject133 (ha : IsHoneycomb 133 A) : False :=
  eliminated ha 27 0x35329357ef35c86360ed365233692736cf837096373ff3773237a2e37cf337f7f381d2383eb385c93876b388d1389f938ae338b8f38bfb38c2738c1238bbb38b2238a4638927387c43861f3843a3821737fb937d2137a513774b37411370a536d093693f365493612835cde3586d353d734f1d34a41345453402b33af4335a13303432aaf3251431f64319a0313ea30e42308a83031c2fd9e2f82e2f2cc2ed772e8302e2f72ddcc2d8af2d3a02ce9f2c9ac2c4c72bff02bb272b66c2b1bf2ad1f2a88d2a40929f9329b2b296d12928528e4728a17285f5281e127ddb279e3275f82721b26e4c26a8b266d82633325f9c25c13258982552b251cc24e7b24b3824802244da241c023eb423bb6238c6235e42330f2304722d8c22ade2283c225a62231c2209d21e2921bc0219612170c214c12127f2104620e1620bee209cd207b4205a220396201901ff901fd951fb9e1f9ab1f7bc1f5d01f3e71f2001f01b1ee371ec541ea711e88f1e6ac1e4c81e2e31e0fd1df151dd2b1db3e1d94e1d75b1d5641d3691d16a1cf661cd5d1cb4f1c93c1c7231c5041c2eb1c0d81beca1bcc11babd1b8be1b6c31b4cc1b2d91b0e91aefc1ad121ab2a1a9441a75f1a57b1a3981a1b619fd319df019c0c19a2719840196571946b1927c1908918e9218c9718a971889118685184731825a1803917e1117be1179a8177661751b172c61706716dfe16b8a1690b16681163eb1614915e9b15be01591815643153611507114d7314a671474d14425140ef13dac13a5b136fc1338f1301412c8b128f41254f1219c11ddb11a0c1162f1124410e4c10a4610632102100fde00f9a20f5560f0fc0ec940e81e0e39a0df080da680d5bb0d1000cc370c7600c27b0bd880b8870b3780ae5b0a9300a3f709eb00995b093f908e890890b0837f07de50783d0728706cc3067130617805bf3056860513304bfc046e2041e603d0a03850033ba02f4902aff026de022e801f1e01b8201816014dc011d600f0600c6e00a10007ed006080046300300001e1001050006c00015000000002c00098001440022e00356004bc0065e0083c00a5500ca800f34011f9014f50182801b9101f2f023000270402b3a02fa103438038fe (by decide +kernel)

theorem reject134 (ha : IsHoneycomb 134 A) : False :=
  eliminated ha 27 0x354da3599b35e2d36290366c236ac336e913722b37591378c137bbb37e7e381093835b3857338750388f238a5738b7f38c6938d1538d8238daf38d9b38d4638caf38bd538ab838958387b6385d4383b53815a37ec637bfa378f8375c33725c36ec536b003670f362f335eae35a42355b1350fd34c27347313421c33cea3379d3323632cb7327213217631bb8316073106430acf305482ffce2fa622f5042efb32ea702e53b2e0142dafa2d5ee2d0f02cc002c71d2c2482bd812b8c82b41c2af7e2aaee2a66c2a1f729d9029937294ec290ae28c7e2885c284482804127c482785d27480270b026cee2693a26594261fb25e7025af32578325421250cd24d8724a4e2472324406240f723df523b012381b235422327722fb922d0722a62227c92253c222ba2204321dd721b762191f216d22148f212552102320dfa20bd9209bf207ad205a12039c2019d1ffa31fdae1fbbe1f9d21f7e91f6031f4201f23f1f0601ee821eca51eac81e8eb1e70e1e5301e3511e1711df8f1ddaa1dbc31d9d91d7ec1d5fb1d4061d20d1d00f1ce0c1cc041c9f71c7e41c5cb1c3b81c1ab1bfa31bda01bba21b9a91b7b41b5c31b3d61b1ec1b0051ae201ac3e1aa5e1a87f1a6a11a4c41a2e71a10a19f2d19d4f19b701998f197ac195c6193dd191f11900118e0c18c1218a131880e18602183f0181d617fb517d8c17b5a17920176dd174901723916fd816d6c16af516873165e61634d160a815df615b381586d15594152ae14fba14cb8149a91468c143611402813ce21398e1362c132bc12f3f12bb41281b12475120c111cff1192f115521116710d6e1096710553101310fd010f8c30f4780f01f0ebb80e7430e2c10de310d9930d4e70d02e0cb670c6920c1af0bcbf0b7c10b2b50ad9b0a8740a33f09dfc098ab0934d08de108867082e007d4b077a8071f706c390668e060f805b7905612050c504b930467e0418803cb2037fe0336d02f0102abc026a0022af01eea01b53017ec014b7011b500ee900c55009fa007db005f900457002f7001da001000006900014000000002d0009a001460023000358004bd0065f0083c00a5400ca600f31011f4014ee0181e01b8401f1e022ec026ed02b1f02f8203414038d5 (by decide +kernel)

theorem reject135 (ha : IsHoneycomb 135 A) : False :=
  eliminated ha 27 0x3568535b4135fcf3642e3685c36c5937024373bb3771e37a4c37d44380053828e384de386f4388d038a7138bd638cfe38de938e9538f0238f3038f1d38ec938e3438d5d38c4338ae538946387673854b382f43806337d9b37a9e3776d3740a3707836cb8368cb364b43607435c0e35782352d334e02349113440233ed63398e3342d32eb3329233237e31dc53181a3127c30cec30769301f42fc8c2f7322f1e62eca72e7762e2522dd3c2d8332d3382ce4b2c96b2c4992bfd42bb1d2b6732b1d72ad482a8c72a45429fee29b962974b2930e28ede28abc286a8282a127ea827abc276de2730d26f4a26b94267ec26452260c525d46259d4256702531924fd024c952496724647243342402f23d3723a4d23771234a2231e022f2b22c82229e622755224d02225721fe921d8521b2c218dd216982145c2122920fff20ddd20bc3209b0207a42059f203a0201a71ffb41fdc51fbdb1f9f51f8121f6321f4551f27a1f0a11eec91ecf21eb1b1e9441e76d1e5951e3bc1e1e11e0051de261dc451da611d8791d68e1d49f1d2ac1d0b41ceb71ccb51caae1c8a11c68f1c4821c27b1c0791be7c1bc841ba911b8a21b6b71b4cf1b2eb1b10a1af2b1ad4f1ab741a99b1a7c31a5ec1a4151a23e1a06719e8f19cb619adb198fe1971e1953b193551916b18f7c18d8918b90189911878c185801836d1815317f3117d0717ad4178981765317404171ab16f4716cd916a60167db1654a162ae1600515d5015a8e157bf154e3151f914f0114bfc148e9145c91429b13f6013c17138c01355c131ea12e6b12ade127441239c11fe611c2311852114741108810c8f1088810474100520fc220f7e50f39a0ef420eadc0e6690e1e80dd590d8bd0d4130cf5c0ca970c5c50c0e50bbf80b6fd0b1f40acde0a7ba0a28909d4a097fe092a408d3c087c70824407cb4077160716b06bb20660d0607d05b03055a20505a04b2e0461f0412e03c5d037ae0332202ebc02a7c026650227801eb801b26017c3014920119500ecd00c3c009e5007c9005ea0044b002ed001d3000fc0006700013000000002e0009b00147002320035a004bf006600083c00a5200ca200f2b011ec014e40181201b7501f0c022d7026d402b0202f61033ef038ab (by decide +kernel)

theorem reject136 (ha : IsHoneycomb 136 A) : False :=
  eliminated ha 27 0x3582435cdc36166365c1369eb36de4371ab3753f3789f37bca37ebf3817e38405386533886838a4338be338d4738e6f38f5a3900739075390a4390933904138fae38ed938dc138c6638aca388ee386d538481381f437f3037c373790a375ac3721e36e6236a7a366683622e35dcd359473549d34fd234ae6345dc340b533b7333617330a332b183257831fc531a1f3148630efb3097d3040c2fea92f9532f40b2eed02e9a22e4822df6f2da6a2d5722d0872cbaa2c6da2c2182bd632b8bb2b4212af942ab152a6a32a23e29de72999d295602913128d0f288fb284f4280fa27d0e2792f2755e2719a26de326a3a2669e2631025f8f25c1b258b52555c2521024ed224ba12487e245682425f23f6423c7623996236c3233fd2314422e9822bf822964226dc2245f221ee21f8821d2c21adb218932165521420211f420fd120db620ba32099720792205942039c201aa1ffbd1fdd51fbf11fa111f8341f65a1f4831f2ae1f0db1ef091ed381eb671e9961e7c51e5f31e4201e24b1e0741de9b1dcbf1dae11d8ff1d71a1d5311d3441d1521cf5b1cd5f1cb5e1c9581c74c1c5461c3451c1491bf521bd601bb731b98a1b7a51b5c31b3e51b2091b0301ae591ac841aab11a8df1a70e1a53d1a36c1a19b19fc919df619c2119a4a1987019693194b3192cf190e718efa18d0818b10189121870d18501182ee180d317eb017c8417a4f17811175c9173781711c16eb616c45169c816740164ac1620c15f6015ca7159e11570e1542e1514014e4514b3c1482614503141d213e9413b48137ef134891311512d9412a061266a122c111f0a11b46117751139610faa10bb0107a9103950ff730fb440f7070f2bd0ee660ea010e58f0e1100dc830d7e90d3410ce8c0c9ca0c4fa0c01d0bb320b63a0b1350ac220a7020a1d409c9909751091fb08c9808727081a907c1e07685070df06b2c0658c0600105a8d0553104fef04ac8045be040d203c070375d032d702e7602a3c0262a0224201e8601af80179a0146d0117400eb000c23009cf007b6005da0043e002e3001cb000f60006300011000000002f0009d0014a002350035d004c1006610083c00a5100c9f00f26011e5014da0180501b6501ef9022c0026b902ae302f3e033c803880 (by decide +kernel)

theorem reject137 (ha : IsHoneycomb 137 A) : False :=
  eliminated ha 27 0x359c435e77362fc3675336b7a36f7037334376c537a2237d4b3803e382fa3857f387cc389e038bba38d5938ebd38fe5390d03917d391ec3921c3920c391bb391293905638f4038de738c4d38a75388603861038387380c737dd237aaa37750373c73701036c2d36820363eb35f8f35b0e3566a351a434cbe347b93429833d5b338053329632d1132777321c931c28316943110e30b9530629300ca2fb792f6352f0fe2ebd42e6b72e1a82dca62d7b12d2c92cdef2c9222c4622bfaf2bb092b6712b1e62ad682a8f72a4932a03d29bf4297b82938928f6828b542874d2835327f6627b87277b5273f02703826c8e268f126561261de25e6825b00257a5254572511624de224abc247a3244972419823ea723bc3238ec2362223365230b522e1122b7a228ef2266f223fb2219221f3321cdf21a95218552161e213f1211cc20fb020d9c20b8f2098a2078c20594203a2201b61ffcf1fded1fc0f1fa351f85e1f68a1f4b91f2ea1f11d1ef511ed851ebba1e9ef1e8231e6571e4891e2ba1e0e91df161dd401db671d98b1d7ab1d5c81d3e01d1f41d0031ce0d1cc121ca111c80b1c60a1c40f1c2191c0281be3c1bc541ba711b8911b6b51b4dc1b3061b1331af621ad931abc51a9f91a82d1a6621a4971a2cb1a0ff19f3219d6319b92199be197e71960d1942f1924d1906618e7a18c8818a90188921868d184801826c1805017e2b17bfe179c7177871753d172e91708a16e2116bad1692d166a21640b1616715eb715bfa1593015659153751508414d8514a79147601443a1410613dc513a771371c133b41303e12cbb1292b1258e121e411e2c11a6711695112b610ec910acf106c8102b40fe930fa640f6280f1df0ed890e9250e4b40e0360dbab0d7130d26d0cdba0c8fa0c42d0bf530ba6b0b5760b0740ab650a6480a11e09be7096a30915208bf3086870810e07b88075f40705306aa50650b05f8605a17054c104f8404a630455e0407803bb20370e0328d02e31029fc025ef0220c01e5501acc017720144a0115500e9500c0c009bc007a7005cf00435002dc001c6000f3000610001000000000300009f0014c002370035f004c3006620083c00a5000c9d00f22011de014d1017fa01b5701ee8022ac026a202ac902f20033a503858 (by decide +kernel)

theorem reject138 (ha : IsHoneycomb 138 A) : False :=
  eliminated ha 27 0x35b613601036491368e336d06370f8374b93784737ba137ec7381b838472386f53894038b5338d2c38ecb3902e3915539240392ed3935c3938c3937d3932e3929e391cd390b938f6338dcc38bf7389e538798385133825737f6637c42378ed37568371b636dd8369d0365a03614935ccd3582e3536d34e8c3498d3447133f3a339e93348032f003296b323c231e27318993131830da43083d302e32fd962f8562f3232edfd2e8e42e3d82ded92d9e72d5022d02a2cb5f2c6a12c1f02bd4c2b8b62b42d2afb12ab422a6e02a28b29e4329a08295da291b928da52899e285a4281b727dd727a042763e2728526ed926b3a267a926425260ae25d44259e725697253542501e24cf5249d9246ca243c8240d323deb23b102384223581232cd2302622d8b22afc2287922601223952213421edd21c9121a4f21816215e7213c1211a320f8e20d8120b7b2097c2078420592203a6201c01ffdf1fe031fc2b1fa571f8861f6b81f4ed1f3241f15c1ef951edcf1ec091ea431e87d1e6b61e4ee1e3241e1581df8a1ddba1dbe71da111d8371d6591d4771d2911d0a61ceb61ccc11cac61c8c61c6cb1c4d61c2e61c0fb1bf151bd331bb551b97b1b7a51b5d21b4021b2341b0681ae9e1acd61ab0f1a9491a7831a5bd1a3f71a2301a06819e9f19cd419b06199351976119589193ad191cc18fe618dfa18c0818a10188111860b183fe181e917fcb17da517b761793d176fb174af1725816ff716d8b16b13168901660116366160bf15e0b15b4a1587c155a1152b914fc414cc2149b3146971436e1403813cf5139a513648132de12f6712be312852124b31210711d4e11988115b5111d510de8109ee105e7101d30fdb20f9840f5490f1010ecac0e84a0e3db0df5f0dad60d6400d19c0cceb0c82d0c3620be8a0b9a50b4b30afb40aaa80a58f0a06909b36095f6090a908b4f085e80807407af30756506fca06a210648c05f0c059a30545204f1b049ff045000401f03b5e036bf0324302dec029bc025b4021d601e2401a9f0174a014260113500e7900bf4009a700795005c000429002d3001bf000ee0005e0000f00000000300009f0014c002370035e004c1006600083900a4c00c9700f1a011d4014c5017eb01b4501ed3022940268602aa902efb0337c0382b (by decide +kernel)

theorem reject139 (ha : IsHoneycomb 139 A) : False :=
  eliminated ha 27 0x35cfb361a53662236a7036e8f3727e3763b379c637d1e380413832f385e73886838ab238cc338e9b390393919c392c3393ae3945c394cc394fd394ef394a1394133934339232390de38f4a38d7838b69389203869e383e6380f937dd937a88377083735a36f8136b7e367533630135e8a359f0355343505934b5f346483411633bcb33667330ed32b5e325bb3202531a9c3152030fb030a4d304f72ffae2fa722f5432f0212eb0c2e6042e1082dc192d7372d2622cd9a2c8df2c4312bf902bafc2b6742b1f92ad8b2a92a2a4d62a08f29c55298282940728ff328bec287f2284052802527c522788c274d32712626d86269f32666d262f425f8825c29258d7255922525924f2d24c0e248fc245f7242ff2401423d3623a642379f234e72323c22f9d22d0a22a83228082259822333220d921e8a21c4521a0a217d8215b0213912117a20f6b20d6420b652096d2077b20590203ab201cb1fff01fe1a1fc481fa7a1f8af1f6e71f5211f35d1f19b1efda1ee1a1ec5a1ea9a1e8d91e7181e5551e3911e1cb1e0031de381dc6a1da991d8c51d6ed1d5111d3301d14b1cf611cd711cb7c1c9811c78c1c59c1c3b21c1cd1bfec1be101bc381ba641b8931b6c51b4fa1b3321b16c1afa81ade51ac241aa631a8a31a6e31a5231a3621a1a019fdc19e1619c4e19a83198b5196e31950d193321915218f6d18d8218b90189981879918592183831816c17f4d17d2517af3178b81767317424171ca16f6516cf516a7a167f316560162c11601615d5e15a99157c7154e9151fe14f0614c01148ef145d0142a413f6b13c26138d4135751320912e9012b0a12777123d71202a11c71118ab114d8110f810d0b109111050a100f60fcd50f8a80f46e0f0270ebd30e7720e3040de890da010d56d0d0cc0cc1e0c7630c29b0bdc60b8e40b3f50aef90a9f10a4dc09fba09a8b0954f0900608ab00854d07fdd07a61074d806f420699f0641005e9605932053e704eb50499e044a403fc903b0d03673031fc02daa0297f0257c021a301df501a7501724014040111700e5f00bdd0099400785005b30041f002cb001ba000ea0005c0000e0000000031000a10014f0023a00361004c4006620083a00a4b00c9500f16011ce014bc017df01b3701ec20227f0266e02a8d02edb0335803802 (by decide +kernel)

theorem reject140 (ha : IsHoneycomb 140 A) : False :=
  eliminated ha 27 0x35e8f36335367ad36bf737012373fd377b737b3f37e94381b5384a138757389d738c1f38e2f39006391a3393053942c39517395c539635396673965a3960e39581394b3393a439253390c238ef338ce738aa1388233856e3828537f6937c1c378a0374f73712236d24368fe364b13603f35baa356f43521e34d2a34819342ed33da733849332d432d4a327ac3221b31c9731720311b530c5730706301c12fc892f75e2f2402ed2e2e8292e3312de462d9672d4952cfd02cb172c66b2c1cc2bd3a2b8b42b43b2afcf2ab6f2a71c2a2d629e9d29a70296502923d28e3728a3d286502827027e9c27ad52771b2736e26fcd26c39268b226537261c925e6825b14257cc254912516324e4224b2d248252452a2423b23f5923c84239bc2370023451231ae22f1822c8e22a102279d22535222d82208621e3e21c00219cc217a121580213672115720f4f20d4f20b56209642077920594203b5201db200061fe361fc6a1faa11f8dc1f7191f5591f39b1f1de1f0221ee671ecac1eaf11e9361e77a1e5bd1e3fe1e23d1e07a1deb41dcec1db201d9511d77e1d5a71d3cc1d1ec1d0071ce1d1cc2e1ca391c84a1c6601c47b1c29b1c0c01bee91bd161bb471b97b1b7b31b5ed1b42a1b2691b0aa1aeed1ad311ab761a9bb1a8001a6451a4891a2cc1a10e19f4e19d8b19bc6199fd19831196611948c192b2190d318eee18d0318b1118918187181851018300180e717ec617c9b17a6717829175e11738f1713216eca16c57169d91674f164b91621615f6715cab159e31570e1542c1513d14e4214b3a1482514504141d613e9b13b53137ff1349e1313012db512a2e1269a122f911f4c11b92117cb113f71101710c2a108301042a100170fbf70f7ca0f3910ef4b0eaf80e6980e22c0ddb30d92d0d49b0cffc0cb500c6970c1d20bd000b8210b3360ae3e0a9390a42709f09099de094a608f6108a10084b207f47079d00744c06ebb0691d0639305e1e058c00537a04e4e0493d0444903f7303abd03628031b602d6902943025450217001dc701a4b016fe013e2010f900e4400bc60098000774005a500414002c3001b4000e6000590000d0000000032000a2001500023b00362004c4006610083800a4800c9000f10011c6014b2017d301b2801eb00226a0265502a7002eba03332037d8 (by decide +kernel)

theorem reject141 (ha : IsHoneycomb 141 A) : False :=
  eliminated ha 27 0x36026364c73693b36d81371983757f3793637cbb3800d3832b38615388c938b4738d8e38f9d391733930f39471395983968339731397a2397d5397c93977e396f3396273951a393cb3923c3907038e6838c26389ac386fb38416380fe37db637a3f3769b372cb36ed136aaf36667361fa35d6a358b9353e834ef9349ed344c633f8533a2c334bd32f39329a13241531e9631924313be30e6530918303d82fea42f97d2f4622ef542ea532e55e2e0762db9a2d6cb2d2082cd522c8a92c40c2bf7c2baf82b6812b2162adb82a9662a5212a0e929cbd2989e2948b2908528c8b2889e284be280ea27d2327968275ba2721826e8326afa2677e2640f260ac25d5625a0c256cf2539e2507a24d6324a582475a244682418323eaa23bde2391e2366b233c52312b22e9d22c1b229a422739224d9222842203921df821bc1219942177021555213432113920f3720d3d20b4a2095e207792059a203c1201ed2001e1fe531fc8c1fac91f9091f74c1f5911f3d81f2211f06b1eeb51ed001eb4a1e9941e7dd1e6251e46b1e2b01e0f21df321dd6f1dba91d9df1d8111d63f1d4691d28f1d0b01cecc1cce21caf31c9091c7251c5461c36c1c1961bfc41bdf61bc2c1ba661b8a31b6e31b5251b36a1b1b01aff81ae411ac8b1aad51a9201a76a1a5b41a3fd1a2441a08919ecc19d0c19b4919982197b7195e8194141923b1905c18e7718c8b18a981889e1869c18492182801806517e4117c14179dd1779c17551172fc1709c16e3116bba16938166aa164101616a15eb715bf71592b156521536d1507b14d7d14a721475b144371410613dc913a7f13729133c61305712cdb12952125bd1221b11e6d11ab2116eb1131710f3710b4a107501034a0ff370fb180f6ec0f2b40ee6f0ea1d0e5bf0e1540dcdd0d8590d3c90cf2c0ca830c5cd0c10a0bc3b0b75f0b2770ad820a8810a37309e5809931093fd08ebd089700841707eb10793f073c006e340689c0631805da9058500530f04de8048dc043ed03f1c03a6b035db0316e02d26029040250a0213a01d9601a1f016d7013bf010da00e2900baf0096d00765005990040a002bb001ae000e2000570000c0000000033000a4001520023d00364004c6006620083800a4700c8e00f0c011c0014aa017c801b1a01e9f022560263d02a5402e9a0330e037af (by decide +kernel)

theorem reject142 (ha : IsHoneycomb 142 A) : False :=
  eliminated ha 27 0x361ad3664a36aba36efc37310376f437aa737e2938178384943877b38a2d38ca938eee390fb392d03946c395cd396f4397df3988e399003993439929398df398563978c3968139535393a9391df38fda38d9b38b2438877385963828337f3f37bcc3782c374613706c36c4f3680c363a535f1b35a6f355a3350b934bb3346913415633c03336993311a32b87326013208731b19315b83106330b1b305df300af2fb8c2f6752f16b2ec6d2e77c2e2972ddbe2d8f22d4322cf7f2cad82c63d2c1af2bd2d2b8b82b44f2aff22aba22a75e2a32729efc29add296cb292c528ecc28adf286fe2832a27f6227ba7277f827455270bf26d35269b826647262e325f8b25c3f25900255cd252a724f8d24c7f2497e24689243a1240c523df523b322387b235d123333230a122e1b22ba122932226cf224762222821fe521dac21b7c2195621739215252131a2111720f1c20d2820b3b20955207762059d203c9201fb200311fe6c1fcab1faed1f9331f77b1f5c61f4121f2601f0af1eefe1ed4e1eb9e1e9ed1e83b1e6881e4d41e31e1e1651dfaa1ddec1dc2b1da661d89e1d6d21d5011d32c1d1521cf731cd8f1cba51c9c11c7e21c6081c4331c2621c0961bece1bd091bb481b98a1b7cf1b6161b4601b2ac1b0f91af471ad961abe61aa361a8851a6d41a5221a36e1a1b91a00119e4719c8919ac819903197391956b19397191be18fdf18df918c0c18a181881d1861a1840f181fb17fde17db817b881794f1770c174be172651700216d9316b19168931660116363160b915e0215b3f1586f15593152ab14fb614cb5149a71468d143671403413cf5139a913651132ed12f7c12bff12875124df1213c11d8d119d21160a1123610e5510a681066f102690fe570fa380f60d0f1d60ed920e9420e4e50e07c0dc070d7850d2f70ce5c0c9b50c5020c0420bb760b69d0b1b80acc70a7c90a2bf09da8098850935508e19088d10837c07e1b078ad0733306dad0681a0629b05d31057de052a304d810487b0439103ec503a190358f0312802ce5028c8024d30210801d68019f5016b10139e010bd00e1000b990095a007550058b003ff002b3001a8000de000550000b0000000034000a6001550024000367004c8006640083900a4600c8b00f07011b9014a0017bc01b0b01e8d022400262402a3802e7a032ea03787 (by decide +kernel)

theorem reject143 (ha : IsHoneycomb 143 A) : False :=
  eliminated ha 27 0x3632e367c636c3237070374803786037c1037f8f382db385f4388d938b8938e03390473925339427395c2397233984939934399e339a5539a8a39a8139a39399b1398e9397e0396963950d393463914438f0838c95389ec3870f38400380c037d52379b7375f13720136de9369ab36549360c435c1d357573527334d72348563432033dd23386e332f432d67327e63227131d08317ac3125c30d18307e0302b52fd962f8832f37c2ee822e9942e4b22dfdc2db132d6562d1a52cd002c8682c3dc2bf5c2bae82b6812b2262add72a9942a55e2a13429d1629904294ff2910628d1928938285642819c27de027a312768e272f726f6c26bee2687c26516261bc25e6f25b2e257f9254d0251b424ea424ba0248a8245bd242de2400b23d4423a8a237dc2353a232a42301a22d9c22b2a228c32266722416221cf21f9321d6121b382191921703214f6212f1210f420eff20d1120b2a2094a207702059c203ce20205200411fe811fcc51fb0d1f9581f7a61f5f61f4481f29b1f0ef1ef441ed991ebee1ea421e8951e6e71e5381e3871e1d41e01e1de651dca91daea1d9271d7601d5951d3c51d1f01d0161ce371cc531ca741c89a1c6c51c4f51c32a1c1631bfa01bde11bc251ba6c1b8b61b7031b5521b3a31b1f51b0481ae9c1acf11ab461a99b1a7ef1a6421a4941a2e41a13219f7d19dc519c0919a4919885196bc194ee1931a1914018f6018d7918b8b189961879918594183871817117f5217d2917af7178bb1767417423171c716f6016cee16a70167e616550162ae1600015d4615a7f157ac154cd151e214eea14be6148d6145ba1429113f5c13c1b138ce135741320e12e9c12b1e12793123fc1205911caa118ee115261115210d71109841058b101860fd740f9560f52c0f0f60ecb30e8640e4090dfa20db2e0d6ae0d2220cd8a0c8e50c4340bf770baae0b5d80b0f60ac080a70e0a20709cf4097d5092aa08d720882e082de07d8207819072a406d23067960621c05cb80576a0523404d18048170433303e6d039c603541030df02ca10288902499020d301d38019ca0168a0137b0109e00df500b8200946007440057d003f4002aa001a1000d900051000090000000035000a7001560024100367004c8006630083700a4300c8700f01011b101496017af01afb01e7a0222a0260a02a1a02e58032c40375c (by decide +kernel)

theorem reject144 (ha : IsHoneycomb 144 A) : False :=
  eliminated ha 27 0x364ac3694036da8371e2375ee379cb37d78380f43843e3875538a3838ce638f5f391a1393ac3957f39719398793999f39a8a39b3939bac39be139bd939b9239b0c39a4639940397f939672394ae392af3907738e0738b62388893857e3824237ed837b413777f3739436f8136b48366eb3626b35dca359093542a34f2e34a17344e733f9f33a40334cc32f44329c83245831ef43199c3145130f12309df304b82ff9d2fa8e2f58b2f0942eba92e6ca2e1f82dd322d8782d3ca2cf282ca922c6082c18a2bd182b8b22b4592b00c2abcb2a7962a36d29f5029b3f2973a2934128f5428b74287a0283d82801c27c6c278c827530271a426e2426ab12674a263ef260a025d5d25a26256fb253dc250c924dc224ac8247da244f82422223f5823c9a239e823742234a82321a22f9822d2222ab72285822604223ba2217b21f4621d1b21af9218e0216d0214c9212ca210d320ee420cfc20b1b209412076d2059f203d720214200551fe9b1fce51fb321f9821f7d51f62a1f4811f2d91f1321ef8c1ede61ec401ea991e8f11e7481e59e1e3f21e2441e0931dedf1dd281db6e1d9b01d7ee1d6281d45d1d28e1d0ba1cee01cd011cb271c9531c7841c5b91c3f31c2311c0731beb91bd021bb4e1b99d1b7ef1b6431b4991b2f01b1481afa11adfb1ac551aaaf1a9081a7601a5b71a40c1a25f1a0af19efc19d4619b8c199cd1980a1964219474192a0190c618ee518cfd18b0e18917187181851118301180e817ec617c9b17a6617827175dd173891712a16ebf16c49169c7167391649f161f915f4715c89159bf156e9154071511914e1f14b1814805144e6141bb13e8413b41137f2134971313012dbd12a3d126b11231911f7511bc511809114411106d10c8d108a0104a7100a20fc910f8740f44b0f0160ebd50e7880e32f0dec90da570d5d90d14f0ccb90c8170c3690beaf0b9e90b5170b0380ab4d0a6560a15309c44097290920208ccf087900824507ced077890721906c9d06715061a105c42056fa051ca04cb3047b7042d803e1703976034f60309902c600284d02462020a001d090199f01663013580107f00dda00b6a00932007330056f003e8002a10019b000d50004f000080000000035000a8001570024200368004c8006620083500a4000c8200efb011a90148c017a301aed01e6902216025f3029ff02e39032a103735 (by decide +kernel)

theorem reject145 (ha : IsHoneycomb 145 A) : False :=
  eliminated ha 27 0x3662536ab536f19373503775937b3337edd382563859d388b138b9238e3e390b5392f639500396d23986b399cb39af139bdc39c8b39cfe39d3439d2d39ce739c6239b9e39a9a39955397d13961039414391df38f7338cd1389fc386f5383be3805837cc637909375223711436ce0368883640d35f7135ab5355db350e534bd4346a93416633c0c3369d3311a32ba332638320d931b863163f3110430bd5306b23019b2fc902f7912f29e2edb72e8dc2e40d2df4a2da932d5e82d1492ccb52c82d2c3b12bf412badd2b6852b2392adf92a9c52a59d2a18129d712996d295752918928da9289d52860d2825127ea127afd27765273d82705726ce2269792661c262cb25f8625c4d25920255ff252ea24fe124ce4249f32470e244352416823ea723bf223949236ac2341b2319522f1b22cad22a4a227f2225a5223622212a21efc21cd721abc218aa216a1214a0212a8210b720ece20cec20b112093d2076f205a7203e4202262006d1feb81fd071fb591f9ae1f8061f6601f4bc1f3191f1771efd61ee351ec941eaf21e94f1e7ab1e6051e45e1e2b41e1081df591dda71dbf21da391d87c1d6bb1d4f51d32b1d15c1cf871cdad1cbd81ca091c83f1c6791c4b81c2fb1c1421bf8d1bddb1bc2c1ba801b8d61b72f1b5891b3e51b2421b0a01aeff1ad5e1abbd1aa1b1a8781a6d41a52e1a3861a1db1a02d19e7c19cc719b0e199501978d195c5193f7192231904818e6618c7d18a8c18894186931848a182781805d17e3817c0a179d21778f17542172ea1708716e1916b9f1691916688163eb1614215e8d15bcc158ff15626153411505014d5314a4a1473514414140e713dae13a6913718133bb1305212cdd1295c125cf1223711e9311ae3117271135f10f8b10bab107bf103c70ffc30fbb30f7970f36f0ef3b0eafb0e6af0e2570ddf30d9830d5070d07f0cbeb0c74c0c2a10bdea0b9270b4580af7d0aa960a5a30a0a409b99096820915f08c30086f5081ae07c5b076fc0719106c1a066970612805bce0568b0516004c4f047590427f03dc303927034ac0305402c20028120242b0206e01cdc019760163f013380106300dc100b55009200072400563003df0029a00196000d20004d000070000000036000a9001580024300369004c9006620083400a3e00c7f00ef6011a2014830179701ade01e5702201025db029e402e1b0327f0370f (by decide +kernel)


/- Weight several concentric disks. Multiplicities use integer scalars throughout. -/
def mult (A : Finset Point) (j : ℕ) (x : Point) : ℤ :=
  ∑ b ∈ disk j, ∑ a ∈ A, if a+b = x then 1 else 0

theorem mult_sum {D j : ℕ} (ha : IsHoneycomb r A) (hj : r+j ≤ D) (G : Point → ℤ) :
    (∑ x ∈ disk D, mult A j x * G x) = ∑ b ∈ disk j, ∑ a ∈ A, G (a+b) := by
  simp only [mult, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [sum_comm]
  refine sum_congr rfl fun a ha' => ?_
  have h : a+b ∈ disk D := by
    obtain ⟨e, he⟩ := mem_disk.mp (in_disk ha ha')
    obtain ⟨g, hg⟩ := mem_disk.mp hb
    refine mem_disk.mpr ⟨?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      omega
    · have h₁ := he i
      have h₂ := hg i
      simp only [Pi.add_apply, axis, mem_Icc] at h₁ h₂ ⊢
      omega
  simp [ite_mul, h]

theorem mult_cross {D j : ℕ} (ha : IsHoneycomb r A) (hj : r+j ≤ D) (t : ℕ) :
    (∑ x ∈ disk D, mult A j x * mult A t x) =
      ∑ b ∈ disk j, ∑ c ∈ disk t, (#(fibre A b c) : ℤ) := by
  rw [mult_sum ha hj]
  refine sum_congr rfl fun b _ => ?_
  unfold mult
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [fibre, card_filter, sum_product]
  push_cast
  exact sum_congr rfl fun a _ => sum_congr rfl fun p _ => by
    simp only [eq_comm (a := p+c)]

def blend (A : Finset Point) (S : ℕ) (w : ℕ → ℕ) (x : Point) : ℤ :=
  ∑ j ∈ range (S+1), (w j : ℤ) * mult A j x

theorem blend_sum (ha : IsHoneycomb r A) (S : ℕ) (w : ℕ → ℕ) (G : Point → ℤ) :
    (∑ x ∈ disk (r+S), blend A S w x * G x) =
      ∑ j ∈ range (S+1), (w j : ℤ) * ∑ b ∈ disk j, ∑ a ∈ A, G (a+b) := by
  simp only [blend, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun j hj => ?_
  rw [← mul_sum, mult_sum ha (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hj)) _)]

theorem blend_pair (ha : IsHoneycomb r A) (S : ℕ) (w : ℕ → ℕ) (F : ℤ → ℤ) :
    (∑ x ∈ disk (r+S), blend A S w x * liftWeight F x) =
      ∑ j ∈ range (S+1), (w j : ℤ) * (3*pairing r j F) := by
  rw [blend_sum ha]
  refine sum_congr rfl fun j _ => ?_
  rw [← pair_formula ha, sum_product, sum_comm]




def crossBudget (r s t : ℕ) : ℤ :=
  (2*(r : ℤ)+area (max s t)-6*(max s t : ℕ))*area (min s t)+2*moment (min s t)

theorem crossBound {r : ℕ} {A : Finset Point} (ha : IsHoneycomb r A) (s t : ℕ) :
    (∑ b ∈ disk s, ∑ c ∈ disk t, (#(fibre A b c) : ℤ)) ≤ crossBudget r s t := by
  have sub {u v : ℕ} (h : u ≤ v) : disk u ⊆ disk v := by
    intro b hb
    obtain ⟨hb₀, hb⟩ := mem_disk.mp hb
    refine mem_disk.mpr ⟨hb₀, fun i => ?_⟩
    have := hb i
    simp only [axis, mem_Icc] at this ⊢
    omega
  have ordered (u v : ℕ) (h : u ≤ v) (G : Point → Point → ℕ)
      (hg : ∀ b ∈ disk u, ∀ c ∈ disk v,
        G b c + (∑ i : Fin 3, if b i = c i then 1 else 0) ≤
          1 + if c = b then 2*r+3 else 0) :
      (∑ b ∈ disk u, ∑ c ∈ disk v, (G b c : ℤ)) ≤ crossBudget r u v := by
    have C : (∑ b ∈ disk u, ∑ c ∈ disk v, ∑ i : Fin 3, if b i = c i then 1 else 0) +
        2*moment u = 3*(2*v+1)*area u := by
      rw [← disk_moment, sum_comm (s := univ), ← sum_add_distrib]
      trans ∑ _b ∈ disk u, ∑ _i : Fin 3, (2*v+1)
      · apply sum_congr rfl
        intro b hb
        rw [sum_comm, ← sum_add_distrib]
        apply sum_congr rfl
        intro i _
        simp_rw [eq_comm (a := b i), ← card_filter]
        exact slice v i ((mem_disk.mp (sub h hb)).2 i)
      · simp [disk_card]
        ring
    have H := sum_le_sum (s := disk u) (fun b hb => sum_le_sum (hg b hb))
    simp only [sum_add_distrib] at H
    have J : (∑ b ∈ disk u, ∑ c ∈ disk v, if c = b then 2*r+3 else 0) =
        area u*(2*r+3) := by
      rw [sum_congr rfl (g := fun _ => 2*r+3)
        (fun b hb => by simp [sum_ite_eq', sub h hb]), sum_const, smul_eq_mul, disk_card]
    rw [J] at H
    simp only [sum_const, smul_eq_mul, mul_one, disk_card] at H
    have H' : (∑ b ∈ disk u, ∑ c ∈ disk v, G b c) + 6*v*area u ≤
        (2*r + area v)*area u + 2*moment u := by nlinarith
    rw [crossBudget, max_eq_right h, min_eq_left h, sub_mul, sub_add_eq_add_sub,
      le_sub_iff_add_le]
    exact_mod_cast H'
  rcases le_total s t with h | h
  · exact ordered s t h (fun b c => #(fibre A b c))
      (fun b hb c hc => collision ha b c (sub h hb) hc)
  · rw [sum_comm, show crossBudget r s t = crossBudget r t s by
      rw [crossBudget, crossBudget, max_comm s t, min_comm s t]]
    apply ordered t s h (fun b c => #(fibre A c b))
    intro b hb c hc
    simpa only [eq_comm] using collision ha c b hc (sub h hb)



/- An integral improvement. The multiplicity at each site is a nonnegative integer.
   Subtract the exact local maximum of the linear functional minus the energy. -/

def offsetCost (k w : ℤ) : ℤ :=
  let j := max 0 ((2*w+k)/(2*k))
  (2*w-k*j)*j

theorem cost_bound (k w n : ℤ) (hk : 0 < k) (hn : 0 ≤ n) :
    2*w*n ≤ k*n^2 + offsetCost k w := by
  let z := (2*w+k)/(2*k)
  have hlo : z*(2*k) ≤ 2*w+k := Int.ediv_mul_le _ (by omega)
  have hhi : 2*w+k < (z+1)*(2*k) := (Int.ediv_lt_iff_lt_mul (by omega)).mp
    (show z < z+1 by omega)
  let j := max 0 z
  change _ ≤ k*n^2+(2*w-k*j)*j
  rcases lt_trichotomy n j with hl | he | hg
  · have hj : j = z := by dsimp [j] at *; omega
    rw [← hj] at hlo
    have hu : k*(j+n) ≤ 2*w := by
      nlinarith only [hlo, mul_nonneg hk.le (show 0 ≤ j-n-1 by omega)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr hl.le)]
  · rw [he]
    exact le_of_eq (by ring)
  · have hj : z ≤ j := le_max_right _ _
    have hl : 2*w ≤ k*(j+n) := by
      nlinarith only [hhi, mul_nonneg hk.le (show 0 ≤ j+n-2*z-1 by omega)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hg.le)]

def rowCost (D : ℕ) (k : ℤ) (F : ℤ → ℤ) : ℤ :=
  ∑ x ∈ axis D, ∑ y ∈ Icc (max (-(D : ℤ)) (-D-x)) (min (D : ℤ) (D-x)),
    offsetCost k (delta F x + delta F y + delta F (-x-y))

theorem row_formula (D : ℕ) (k : ℤ) (F : ℤ → ℤ) :
    (∑ p ∈ disk D, offsetCost k (liftWeight F p)) = rowCost D k F := by
  rw [← sum_fiberwise_of_maps_to (g := fun p : Point => p 0)
    (t := axis D) (fun p hp => (mem_disk.mp hp).2 0)]
  refine sum_congr rfl fun x hx => ?_
  apply sum_bij (fun p _ => p 1)
  · intro p hp
    obtain ⟨⟨he, h⟩, hp'⟩ := (mem_filter.trans (and_congr_left' mem_disk)).mp hp
    have h₁ := h 1
    have h₂ := h 2
    simp only [axis, mem_Icc] at h₁ h₂ ⊢
    omega
  · intro p hp q hq he
    simp only [mem_filter, mem_disk] at hp hq
    funext j
    fin_cases j
    · exact hp.2.trans hq.2.symm
    · exact he
    · change p 2 = q 2
      omega
  · intro y hy
    refine ⟨![x,y,-x-y], mem_filter.mpr ⟨mem_disk.mpr ⟨?_, ?_⟩, rfl⟩, rfl⟩
    · change x+y+(-x-y) = 0
      omega
    · intro i
      simp only [axis, mem_Icc] at hx hy ⊢
      fin_cases i <;> simp <;> omega
  · intro p hp
    simp only [mem_filter, mem_disk] at hp
    have h₂ : p 2 = -x-p 1 := by omega
    rw [liftWeight, hp.2, h₂]


def mixBudget (r S : ℕ) (w : ℕ → ℕ) : ℤ :=
  ∑ j ∈ range (S+1), (w j : ℤ) * ∑ t ∈ range (S+1), (w t : ℤ)*crossBudget r j t

theorem mix_bound (ha : IsHoneycomb r A) (S : ℕ) (w : ℕ → ℕ) :
    (∑ x ∈ disk (r+S), (blend A S w x)^2) ≤ mixBudget r S w := by
  have H (j : ℕ) (hj : j ∈ range (S+1)) :
      (∑ x ∈ disk (r+S), mult A j x * blend A S w x) ≤
        ∑ t ∈ range (S+1), (w t : ℤ)*crossBudget r j t := by
    have H₀ (x : Point) : mult A j x * blend A S w x =
        ∑ t ∈ range (S+1), (w t : ℤ) * (mult A j x * mult A t x) := by
      simp only [blend, mul_sum, mul_left_comm (mult A j x)]
    simp_rw [H₀]
    rw [sum_comm]
    refine sum_le_sum fun t _ => ?_
    rw [← mul_sum, mult_cross ha (Nat.add_le_add_left (Nat.le_of_lt_succ (mem_range.mp hj)) _)]
    exact mul_le_mul_of_nonneg_left (crossBound ha _ _) (by positivity)
  have ex (x : Point) : (blend A S w x)^2 =
      ∑ j ∈ range (S+1), (w j : ℤ) * (mult A j x * blend A S w x) := by
    rw [sq]
    simp only [blend, sum_mul, mul_assoc]
  simp_rw [ex]
  rw [sum_comm]
  refine sum_le_sum fun j hj => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (H j hj) (by positivity)

def mixPair (r S : ℕ) (w : ℕ → ℕ) (F : ℤ → ℤ) : ℤ :=
  ∑ j ∈ range (S+1), (w j : ℤ)*(3*pairing r j F)

theorem integer_mix (ha : IsHoneycomb r A) (S : ℕ) (w : ℕ → ℕ) (F : ℤ → ℤ)
    {k : ℤ} (hk : 0 < k) :
    2*mixPair r S w F ≤ k*mixBudget r S w + rowCost (r+S) k F := by
  have h := sum_le_sum (s := disk (r+S)) fun p _ =>
    cost_bound k (liftWeight F p) (blend A S w p) hk (by
      unfold blend
      refine sum_nonneg fun j _ => mul_nonneg (by positivity) ?_
      unfold mult
      exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => by split <;> norm_num)
  simp only [mul_assoc, sum_add_distrib, ← mul_sum] at h
  simp_rw [mul_comm (liftWeight F _) (blend A S w _)] at h
  rw [blend_pair ha, row_formula] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (mix_bound ha S w) hk.le) _)

/-- Low byte first in the encoded sequence of weights. -/
def weights (v j : ℕ) : ℕ := (v >>> (8*j)) % 256

def read32 (d data : ℕ) (x : ℤ) : ℤ := ((data >>> (32*(x+d).toNat)) % 4294967296 : ℕ)

def mixGap (r S v k data : ℕ) : Prop :=
  let F := read32 (r+S) data
  (k : ℤ)*mixBudget r S (weights v) + rowCost (r+S) k F < 2*mixPair r S (weights v) F

instance (r S v k data : ℕ) : Decidable (mixGap r S v k data) := by
  unfold mixGap
  dsimp only
  infer_instance

theorem mix_elim (ha : IsHoneycomb r A) (S v k data : ℕ) (hk : 0 < (k : ℤ))
    (h : mixGap r S v k data) : False :=
  (integer_mix ha S (weights v) (read32 (r+S) data) hk).not_gt h

set_option maxHeartbeats 3000000

theorem reject44 (ha : IsHoneycomb 44 A) : False :=
  mix_elim ha 12 0x1000001000001000000000000 1048576 0x123b6a8012c939eb134ab18713c3b801142b4f671484a85614d230da150f80d7153ad3761554f2a71561672c1561368c15507387152fc3cc1502b7e614cc0d0a148b1a851440f1e613f04b5d1399afdc1340888812e3eb2912850b171225bf6211c5b2141166e027110ab7a410b1d875105b00df10073d7c0fb651d40f688d1c0f1d49850ed5dbd40e9187af0e4fb91f0e104b890dd45f6b0d9ac5fa0d633a380d2eab950cfbaa620ccbb1d90c9d36c10c70fe0f0c46b8810c1d80bc0bf5b0620bd041140bac26750b87e3720b64ea4c0b4331cf0b220d3b0b0168c00ae118230ac0d1960aa095960a804f090a5ffe6c0a3f59f10a1e355d09fc7ce009d983ba09b540b709912618096bb6ca0943e670091aaeab08f0691d08c4306b0895b5530865bcca0832bb9707fe2cf407c6a132078d07c107511ba30711ae0d06cfdf7d068b8b5806441da705f8da1005ab1558055a29b00506664d04af8eb70456af8803fa8705039bb518033ba7ca02dc5c15027d7c030220dea401c7b75001711bcf0120754600d64ca700955a22005eaf460031a3600010f3a5000030a000000000000c7485002693b60051e655008f365200dcbed6013617c5019daf2b0216b5a502982d410325fcac (by decide) (by decide +kernel)

theorem reject45 (ha : IsHoneycomb 45 A) : False :=
  mix_elim ha 12 0x1000100000001000000000000 1048576 0x13d28d6414577c1914d3cceb15435cbd15a404e415f86be6163e91201673f5e9169b6bcd16b6a0e116c0108316ba4ec216a828d7168763a1165a011f1621912c15df38511594bce01543ad1d14ecc5d41491b45f14326dac13d090c0136d08981309f77912a7564b1246869e11e8b580118e9fc511379f2610e33ee610922ff5104408030ff82a960faf32030f6a2c5f0f27c27b0ee80b730eab4dd90e717bd60e3a76980e0504010dd14c300d9feaeb0d7024530d41f2400d152c760cea023b0cc07ccb0c9844d70c70f2870c4b965b0c2655280c0148a20bdd21b80bb931740b9536e40b71f5570b4e1b2c0b2ad99f0b06df0f0ae2eecb0abec7e10a99bb5b0a747a280a4f1dfc0a27cbac09ff93b809d60e4809aae40d097e1e43094fec300920259808eec45308bb0c82088599eb084e94ad0814c2aa07d8051007984e080755e4240710de8006c7e5ed067c0880062de08e05dcd19d0588715d053170be04d75b03047989e50418ba3803b6190a035307eb02ef7fc3028da2d7022e5c2401d34aaf017c6366012b53a300e0d832009e7f5700660f640038ace20017e7ac0005c1c10000000000096fa20024a4b6004c1a9a00817f6300c7a49d011c0b9f017cb3c601ec43980268946a02ed831f (by decide) (by decide +kernel)

theorem reject46 (ha : IsHoneycomb 46 A) : False :=
  mix_elim ha 12 0x1000000010000000000000000 1048576 0xebc7b0c0f2078010f7a59730fcc1ad110169dcb1053baad1085e65a10adff0410c8a9ff10dc106910e0cc7610df55a310d0387210baa9751098f9da1070e5991042061e100c48db0fd1f2560f92c8d30f5071060f0aa2770ec4025e0e7ca47b0e33e9cd0deb16490da40d830d5de8ba0d1b429b0cdabc9d0c9be8260c5f8a1c0c25f2760beeb6e30bb8e6980b8506f50b5384300b241c4c0af685420aca9b340aa061a30a77bdf80a50e4b60a2bd2370a08b22309e7084e09c6a6b209a6e5fe09884d96096b5d53094eaa050932f55d0917cc8a08fc977708e21f8f08c7e7f608ae763c089588f9087ced980863dede084b437d0832563a0818e48007feace707e434ff07c8ffec07add7190792227107756f2307587ee00739e678071a25c406f9c42806d81a5306b4fa3f068fe7c006690e7e06406ad30616314205ea473405bcb02a058d4846055bc5810527e5de04f2159304bada000481425a0444e45004060fd903c589db0382e3bc033cbef302f5b62d02ace2a9026427fb021cca1801d629ff01905b70014e03a3010eda2000d4839b009ec658006fe6dd0047d29c0026230100109404000176d3000000000004bc0d001822770032cd72005ae61c008d11c900ca2eab0114b1a50166730301c054750224516a (by decide) (by decide +kernel)

theorem reject47 (ha : IsHoneycomb 47 A) : False :=
  mix_elim ha 12 0x1000000010000000000000000 1048576 0xefaf8770f4fc6fe0f9d95790fe3ad821023f56d105b2d0810872b1910ab57a910c33fae10d2d4b110d7c2a510d32d6910c59fd710ada66e108e5fb01066e3b510396d731006ee580fcf06420f93552f0f5278650f0e28310ec839bf0e81ef890e3b6bfd0df46d0d0daf67700d6cb4a80d2c088d0cecce100cafd6690c755adc0c3ce0e50c0643630bd12a060b9da1860b6c487a0b3d82b10b10752c0ae4ca960abaedd30a9336ac0a6d83790a4963a10a26ae840a04effe09e3e80209c3ec2a09a595c40987aefe096ad554094ef1ac09337539091901c708fe470808e4527508c917f108af14f608945cd9087957f5085e6ab0084365cc0828adaf080eaab407f3703007d97b9d07bec0de07a44d6c0788d0f9076ced51075013a707322ce10713d67b06f3daa306d2d2a706b11421068e5f04066a3f2c06448bf9061cd4d205f2f80f05c74d79059a3ff4056b7a2b053a211f0506989f04d17f42049ae1c0046267c90427ec3c03eaf49503abba18036b0dfd03285b3502e35598029c56a80255d31c020f88e601c99a7401854a4001446d760108bc6300d0d44d009e55320070def0004962f5002a1c37001222ce0004953c000000000004edf4001482f7002c6afc0050978c007c959d00b3cd3800f41523013a2d2c0187fba701dcca2e (by decide) (by decide +kernel)

theorem reject48 (ha : IsHoneycomb 48 A) : False :=
  mix_elim ha 12 0x1000000010000000000000000 1048576 0xf20c8110f6effa60fb6efb10ff89e101033e45010669648108f002610b0ae2810c7548410d5bd1910db8cba10d58bfe10c9b33810b204d41093ff3e106e57f110425c2f1010c8960fd9d3320f9f91b70f6090a40f1de21f0ed9a32a0e949a790e4f48e60e08efcb0dc504cf0d82d1040d42d3810d04970b0cc8b42f0c8e82350c56341d0c1efa3a0be9f3100bb719350b86a5f00b58b1970b2c0a7f0b010c800ad7d4c50ab090510a8b8e390a679a580a450d880a246a8a0a04b9a309e56a6309c7218909a92838098bebc8096ee1d809527b0f09367685091bd6ba0900d9fd08e6b9bb08cbb1f508b19d6c0895ffee087b4ca00860401a08458ccc0829ef4e080fdac507f4d2ff07dab2bd07bfb60007a51635078911ab076caae2074fa0f20732648207146b3106f6225706d6d31706b7223006967f320673f262064ffe81062afc690603b7f505da803a05af823b0582db230554e6ca0524738504f199aa04bc92800485589d044d0a850412d88b03d6f5af0398b9390358bbb6031687eb02d29cef028c43d40246f2410201e99001bdaa9b017afc16013bfb030101b98800cac4240099308b006d34c900478d7c002987e60011d982000600bc000000000005cfa100143836002ade92004c8c940074f67200a7a86a00e2eeaa01249d09016c8d1401bac4a9 (by decide) (by decide +kernel)

theorem reject49 (ha : IsHoneycomb 49 A) : False :=
  mix_elim ha 12 0x1000000010000000000000000 1048576 0xf49d5620f8f65410fcfbf7e100aa32b1040d2f2106e558a109242f310b060f010c4fe2610d092fe10d59cbd10d01e3c10c3046a10ad2f6f108ed676106be43f104147131010c4160fdb81930fa17c1b0f650c350f24c62f0ee301060e9fe0240e5bc6dd0e1758070dd47f5d0d937d910d54d6e90d1809b90cdcd7a40ca304600c6b2d770c354f8f0c0168ad0bcf78350b9ff6750b71f6460b4595090b1ac8bb0af1846c0aca2a0c0aa4e0530a8153100a5f37670a3e39460a1e576a09ff066909e0f20509c3ff1509a73276098ac9f5096ea1550952ba760936f713091bc2fe0900f22e08e669be08cb3e7b08b03d0608947b8508790035085c9c880841213808255fb7080a5e4207ef32ff07d4aa8f07b9d9bf079ea5aa0782e2470766fb68074ad2c8072e6a4707119da806f4aab806d6965406b745530697637706766556065449ad0630bc6a060b72b105e4185105bad402059007b40563a6770535a6480506248804d4341004a04d2e046a6f460432985d03f8c51903bd93040380c5d403421f2c03011d6002be44b60279d5e00235bc9901f29bb701b0d68e01709088013420a200fa1b2a00c4d8a7009455aa0069b87e0046c64700286d4e0012985300057e8100000000000509bf00109e9700253bcd004359ca006747330094c9cb00caf9920105dd3f0146377c018bc75b (by decide) (by decide +kernel)

theorem reject50 (ha : IsHoneycomb 50 A) : False :=
  mix_elim ha 13 0x100000001000000000000000000 1048576 0x11d12d8f12276b6b1278dd1a12c3d937130853fd1343ba9e13772e75139eddc513bf41f713d55b8113e08e9b13e4f37813dd3c1213ce50f413b3f24b1393630b136a29a1133a96a41304cec512c95edb128aeebf124768aa11fecaeb11b35ffd11671fe4111982e810cbf5d8107e716110329cb50fe817b00f9ffe6f0f59c9ee0f162a830ed584010e96e5300e5953560e1e46240de4f1520dad8d7c0d78a5450d455a9a0d1403120ce5260e0cb85b5c0c8d9df00c643b250c3c57eb0c15d2f40bf0118e0bcb0a780ba6b80d0b82fb540b60bc4d0b3e7f0e0b1d6e8e0afd2ebe0addbd670abdd5270a9e97e90a7ef7900a5ff2b90a4086c70a219d4e0a027cc409e276b409c3562a09a46cb1098500bf0965fbe809465b8f09271e510907361108e7c4ba08c784ea08a6746a0884372b0861f824083e3b6b0819e90007f4e1ea07cf208407a89b8d0780b85307575588072c981c06ffcd6a06d0f066069f98de066c4e33063765fc0600022605c6ad54058ba022054e0e48050f6f7704cec8f5048b298a0444f50903fcdbc803b256c3036682170318fda002cb7090027dd3940231937b01e6288d019d8ace015a04b9011b949d00e024b300aa5cd4007ac9d70051906d0031012d0016a2840007b76600000000000464dd000f97f70025b181004615b3006dc50300a138da00dc9f7b01211a41016c165e01bd880d0213c5e9 (by decide) (by decide +kernel)

theorem reject51 (ha : IsHoneycomb 51 A) : False :=
  mix_elim ha 13 0x100000001000000000000000000 1048576 0x1204bb541251f85e129982ec12dc1d6b1318e34c134faf53137dfcbd13a1fcb313bf924a13d3e22513ddd89913e110a313d9c3fc13ca222313b1fdae1391421a1369fa08133b7d0c1308917812ce7ec312904104124e7aac12089f7211be6baa1173aa2b112836e010dc6e9f108fee671044b63f0ffbe0f20fb4f2830f70a45a0f2e7a8b0eee18140eaf07ed0e71c22e0e37307e0dfea4790dc8582a0d93bb930d6131240d30ad260d0222760cd54f640caa81630c81672e0c5980230c3300fd0c0d8f690be9128d0bc5ca5b0ba3944c0b81b16e0b608e200b3f71310b1e8da50afe84e60adef8270abfed770aa0eac70a813aae0a61d0680a41267a0a2131ad0a00fb6c09e0153709bfdef6099fea29097f403b095fd5f5094025dc0921232c0902187c08e28bbd08c282fe08a19f7208808283085f5f35083d7c57081b464807f7fe1607d3813a07ae0fa607879080075fa97507368f40070bc13f06deee2d06b0637d067fdf7f064d55100618b87905e26c2a05a9e025056f4e75053208b604f2f88f04b2961804706c49042c1e2003e52fb1039c5a640351223c0304a20402b8d9c3026d66780222a4f901d87131019295f70150cf9f011291e000d87f2b00a593970077169b004fce89002f12f50016ee8000074ca7000000000003380a000d2e7e00217e59003f13f0006313e60091615000c82d570104f33801478db7018f184501dc554f (by decide) (by decide +kernel)

theorem reject52 (ha : IsHoneycomb 52 A) : False :=
  mix_elim ha 12 0x1000000000000000000000000 1048576 0xa694dd50aad3ae60ae153300b12e2bd0b3e4a440b5ea47f0b7c2a810b935e400ba049270baae6820bb114c50babc59d0ba3a9890b992a640b85f3cc0b6d88d00b52d7bb0b34276b0b1417ad0af17def0acbea480aa021be0a7344830a4571e50a168b4309e7457809b92e69098c61160960a9700935b080090bcbfe08e2a8b808ba64f708934f77086e87db084b20430829167c08082f2207e7abd007c8756e07aa9e40078df6f307727e6107586526073fac8007283fc70711cbad06fb473d06e5a32706d097ee06bc6b9506a9001c06961272068403da06728e86066223890651747d06415dc10631e0df0622ab7c06148af706072aab05f9da9f05ec8aea05df3ab805d1da0d05c489db05b73a2605a9ea1a059c89ce058e6949057f33e6056fb704055fa048054ef13c053e863f052d10eb051b0253050814a904f4a93004e07cd704cb719e04b5cd88049f49180488d4fe047168450458af9f043e966404231dd20406768503e89f5703c968f503a8e5a30387fe490365f48203428cea031dc54e02f6afce02ce6c0d02a548c7027b644502506b550224b3af01f7e65c01c9cf4d019a8982016ba2e0013dd0420110f30700e52a7d00bf96d6009cfd18007ced5a005e3d0a00438bf5002b20f90017ea61000d6b3c00054f280000000000062e430010cb9e001db6850034ea44005270460072ca81009e320800cfc1950103d9df0147c6f0 (by decide) (by decide +kernel)

theorem reject53 (ha : IsHoneycomb 53 A) : False :=
  mix_elim ha 12 0x1000000000000000000000000 1048576 0xa947f880ac7ea1e0af5b5130b1c37440b3da27a0b5a3dd50b72ef500b845bff0b8e13a00b962da40b99a0790b9688770b8ca3a40b7f39750b6f5c650b59762c0b3e4ca90b20f5230b008ea50adda61a0ab8f6760a9204370a68de460a3dbca40a119b6309e458c009b81e21098c909509618bc109375da3090e671a08e6ea4008c0bb22089bc2210878ab370856f17e0835d540081544a907f6094b07d792b107ba0e0d079ddb9d0782f2ae07697b480751031e0739bf75072394d8070ddca706f8bb5206e4e30006d150da06bdf4cd06ab7d2c0699c5460687ff530676ef3c066625840655b98d064534420634ebdd0624b8e00614d44d0604b82405f4c56905e4f81b05d4ca0805c4d67105b4a85e05a4db100594e8550584cc2c0574e7990564b49c05546c370543e6ec05337af50522b13d0511a12604ffdb3304ee234d04dbabac04c84f9f04b4bd7904a0e527048bc3d204760ba1045fe10404489d5b043025310416adcb03fbc4dc03df926c03c20dc803a3972e03845bd00363cb390342aefb0320f54202fdde5802d8e55702b2b639028b395f026242d6023814b8020d0fe401e1825801b547b901880516015be3d50130c23301079c4200e0aa0300bbfa5f009911d40078ab56005b53d000402a4d002a4414001a6704000cfcd50003180200000000000372d5000b8cd90015447a0026b129003f62a4005bfdff007d693500a3eb6600d1b65b010520f1 (by decide) (by decide +kernel)

theorem reject54 (ha : IsHoneycomb 54 A) : False :=
  mix_elim ha 12 0x1000000000000000000000000 1048576 0xaa33b820ad3bcd30afddc760b21dd820b4201940b5e80690b75c3b00b8654c80b902ad80b9757e80b9afa310b97ffa30b8e573d0b80e3120b7141d20b5cab830b42e43b0b254bb70b056ba10ae2a0510abe18ca0a97e36f0a6fba0a0a463ad00a1ae45709ee84df09c2f1f509974b16096c47230942cab7091adf6108f4410808ceb93108aa82b50887cac508660dc208449044082420eb080493d007e64f9307c95a4d07ad4f57079285b10778f66f076041b907488ecb07321d6a071bd1280706e1ef06f2b9f506df4d6706cc35fa06b9acc706a77ecb0695b3c3068478da0673e67f0663a70e0653aeb5064389b60634118606241d7a0614eee70605674c05f585b405e58bfc05d58a4305c56fee05b56e3505a5747d059592e505860b4a0576dcb70566e8ab0557707b05474b7c05375323052713b2051681570505466e04f37b6604e14d6a04cec43704bbacca04a8403c04941842047f29090468dcc704526b66043ab878042203c20408748003edaada03d19fe403b4aa9e039666610376d946035669ed0334ec6f03132f6c02f0777c02cc410002a6b92902801ad002582f7a022eb30e0203af1b01d8083c01ac7552018015da0154bf61012b4027010316c200dce16700b859e000958e900075ae7a005815f6003e4eae0029b85f001a171f000ca2f40002fa8e000000000003a249000acf590014a56900253681003c79c80058f89d00791caf009d1dbb00c73d5e00f7beaf (by decide) (by decide +kernel)

theorem reject55 (ha : IsHoneycomb 55 A) : False :=
  mix_elim ha 12 0x1000000000000000000000000 1048576 0xac37b510aedf5770b13bd310b34912f0b537e920b6d684e0b825cf70b91d3a10b9b93840ba0980b0ba368400ba0dd9a0b987cea0b8a16cd0b7934f70b656c120b4d657f0b31071e0b118aac0aef99f60acb57b00aa525c00a7d23ba0a536e300a285dc709fcc7e609d1232409a5f09a097be666095341e5092bc7380905af2408e132e108bddba4089be0760879afef08584c620837b7800818626c07f9e19c07dca1d807c0d8e707a5b2e9078bcb5f0772e89e075b039c074392da072cf144071776e80702e4b406ef5d8e06dc711706ca0f4c06b7f38c06a698ea0695920c068501dd0674cd97066509ba0655cc3d06465583063746b7062802330618cb6206090b5c05f9b56905e9bdee05d9bf9605c9a8aa05b9aa5205a9b2d7059a5ce4058a9cde057b660d056c2189055d12bd054d9c03053e5e86052e9aa9051e6663050dd63404fccf5604eb74b404d958f404c6f72904b40ab204a0838c048bf158047676fc045fd566044864a404307fa204179ce103fdb55703e28f5903c6c66803a986a4038b05d4036bb0c0034b1bde0329b851030787ca02e58c9c02c2355f029db91c0277a1080250265b022781da01fd77a601d2451c01a6a05a017b0a79014ffa100126448600fe428000d8109000b3ce4a0091dd9400726122005602c1003dfc2e002a334900195173000aeb5600028aa6000000000002d0350007d4bc0011949f00210b490035fff2004fe9ae006ed711008fab0f00b572c900dfecef (by decide) (by decide +kernel)

theorem reject56 (ha : IsHoneycomb 56 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xc4b04450c793dbf0ca585e80ccd0a350cef885f0d0c29b80d239b9e0d355bcd0d4524670d4f7e850d5484500d53b8720d4d7b980d452ba70d36dfaa0d2356b50d0b04080cefe8870cd2ec110cb224360c8dd7f60c66eed80c3e05d30c1280880be4fb3b0bb593780b84ddcd0b52bb610b22384d0af2dafd0ac4dc560a9875110a6da5830a4353db0a199fbb09f0c37d09c8f6ce09a26eba097d28210959547d0937291709163d5d08f6446008d70bd608b897b1089bd99b087ffcb208652632084b48dd083285c0081a3ef20803266007ec99fc07d7149007c22cc507add4910799c82c07864c1d077345ff0760d87a074f180c073d3aaf072c5e6a071b3a2e070a48d706f99eab06e87d0a06d74e2106c581ca06b35bba06a12896068f0286067d362f066c0746065ae5a5064a3b7906394a22062825e6061749a106056c4405f3abd605e13e5105ce383305babc2405a6afbf0592578b057d6fc00567ea5405515df0053a455e0521fe9005093b7304ef5e1e04d4879e04b8aab5049bec9f047d787a045e3ff0043e46f3041d5b3903fb2fd303d75c2f03b21596038b8d820363c0d3033ae4950311307502e6decd02bc0f3f028fa7fa0261a95302324c030201c8ef01cfa683019ef0d8016f8915014203c801167e7d00ed957800c6ac5a00a2601a0081983f00649bc90049804800312d9b001da4a6000f58a9000708b80000cbde00000000000505cb000f5fe9001f28830030e8b200485a980064fbf100877a1b00aefe6800db46910109800b (by decide) (by decide +kernel)

theorem reject57 (ha : IsHoneycomb 57 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xc6a3ef90c9100140cb46e6f0cd466a90cf0c71f0d096fd90d1e427b0d2f22330d3bf3a80d449cee0d4905770d4916080d44b8ac0d3bd8a90d2e62750d1ca40e0d06e9290ced7b4a0cd0a1d80cb0a2310c8dbfbf0c683c070c4056bd0c164dd10bea5d810bbcc0660b8daf830b5d62520b2e2e280b0013050ad310e80aa727d20a7c57c30a52a0bb0a2a02ba0a027dc009dc11cd09b6bee1099284fc096f641e094d5c47092c6d77090c97ae08eddaec08d0373108b3ac7d08983083087db84808643820084ba3af0833ede6081d09050806e69407f1776707dcab9a07c8728c07b4bae107a1727e078e8685077be3520769760307572c760744f5470732bfd007207c29070e1b2506fb8e5506e8c80706d5bb4506c25bd606ae9e40069a77c80686ba3206735ac306604e01064d87b3063afae3062899df06165638060420c105f1e99205dfa00505cd32b605ba8f8305a7a38a05945b270580a37c056c6a6e05579ea105422f74052c0d030515282204fd725904e4dde804cb5dc004b0e5850495698b0478ded7045b3b1c043c7e5a041ca89103fbb9c103d9b1ea03b6910c03925727036d043b03469848031f134e02f6754d02ccbe4502a1ee360276052002490303021ae7e001ebb3b601bb6685018c55a2015eb8870132c8370108bf4b00e0da0100bb5649009873d700787430005b9abe00422cdf002c71fa001ab393000d3d5f00045d5c00000000000010910004791a000d22600019f3d5002ad38d003fa62f00584ee90074af5f0094a79900b815f400ded70f (by decide) (by decide +kernel)

theorem reject58 (ha : IsHoneycomb 58 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xc7a28ee0ca09b8e0cc3c48a0ce380c60cffaed90d182efd0d2ce2fc0d3dae210d4a752a0d531e390d5790c80d57b59b0d5376b60d4abf520d3d7bd20d2bf8fc0d16815d0cfd5d5c0ce0d3530cc1279e0c9e9cb00c7973230c51e9ca0c283dbf0bfcaa720bcf69b90ba0b3db0b70bf9e0b41dc2f0b14098f0ae747bd0abb96b90a90f6830a67671b0a3ee8810a177ab509f11db809cbd18909a7962809846b95096251d0094148d9092150b00902695608e492ca08c7cd0c08ac181c089169f50877b7e7085ef696084719fa0830155c0819db5808045dd807ef8e1407db5c9107c7b91d07b492ce07a1d800078f7651077d5a9f076b72840759ac520747f7170736429807247f5207129e7a070091fd06ee4c7f06dbc15b06c8e4a506b5ab2a06a20a71068ed0f6067bf4400669691c0657239e064517210633364906217303060fbe8405fe094905ec431705da5afc05c83f4a05b5dd9b05a322cd058ffc7e057c590a05682787055357c3053dda430527a03f05109ba104f8bf0504dffdb404c64ba604ab9d7f048fe88f047322d104554c45043664eb04166cc203f563cb03d34a0603b01f73038be412036697e303403ae60318cd1a02f04e8002c6bf18029c1ee202706dde0243ac0c0215d96c01e6f5fd01b701c001884be2015b0b29012f77dc0105cbd100de427800b918eb00968dfd0076e248005a583f0041343e002bbc9f001a39c9000cf64900043ee500000000000024d300049762000d4071001a077a002ad29f003f869e005806c2007434d50093f11100b71a0d00dd8cad (by decide) (by decide +kernel)

theorem reject59 (ha : IsHoneycomb 59 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xc89adf60cafd2ea0cd2b7380cf238070d0e34280d268c050d3b218f0d4bd8300d5894bc0d613d640d65b9aa0d65f2530d61d15e0d5941f80d4c30730d3ae8660d25b33c0d0cd84a0cf09ce10cd144630caf10530c8a40660c6312940c39c3250c0e8cc20be1a8810bb34df20b83b32d0b5521560b27986d0afb18720acfa1650aa533460a7bce150a5371d20a2c1e7d0a05d41609e0929d09bc5a1209992a75097703c60955e6050935d1320916c54d08f8c25608dbc84d08bfd73208a4ef05088b0606087211cc085a07490842dac5082c7fde0816e98808020a0a07edd2fe07da354e07c7213207b4862e07a25311079075f0077edc26076d73c3075c2b8b074af2f80739ba370728722807170c5c07057b1906f3b15606e1a2bd06cf43ac06bc893506a9691e0696aea706844f96067240fd0660773a064ee5f7063d802b062c381c061aff5b0609c6c805f87e9005e7162d05d57c6305c39f4205b16c25059ed121058bbd0505781f550563e849054f08cb053972750523178e050beb0a04f3e08704daec4d04c1034e04a61b21048a2a06046d2ffd044f2d060430212104100c4e03eeee8d03ccc7de03a9984103855fb603601e3d0339d3d60312808102ea243e02c0bf0d029650ee026ad9e1023e59e60210d0fd01e23f2601b2a461018449d201576591012c2f2e0102dfbf00dbb1ed00b6e2000094adf00075557200591a0900403f17002b09ed0019c1e0000cb05b000420f500000000000038a90004b4ef000d5d97001a1a23002ad0c4003f664e0057be2b0073ba4c00933b1b00b61f6900dc445d (by decide) (by decide +kernel)

theorem reject60 (ha : IsHoneycomb 60 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xc98d1920cbea9ad0ce14a000d008ff50d1c5a960d348a7c0d4901c00d59a3ea0d6655e60d6efdf40d73839f0d73cfaf0d6fcc1e0d6764100d5a83c70d4975b30d3482260d1bef690d0001cd0ce0fbbe0cbf1dd60c9aa6eb0c73d41f0c4ae0ee0c20073e0bf37f6a0bc580500b963f5c0b67ffca0b3ac19a0b0e84cc0ae349600ab90f550a8fd6ac0a679f650a4069800a1a34fc09f501da09d0d01a09ad9fbc098b70c0096a4325094a16ec092aec15090cc2a008ef9a8c08d373da08b84e8a089e2a9c0884fe91086cc047085564f8083ee13a082928fc08142f8807ffe77f07ec42d707d932dc07c6a82c07b492b607a2e1b7079183b707806688076f78ac075ea956074de868073d2672072c54b3071b6517070a4a3906f8f76006e7608306d57a4706c339ff06b095b0069e5568068c6f2c067ad84f0669857606586a9806477afc0636a93d0625e747061526590604570305f3692705e24bf805d0edf805bf3cf905ad2783059a9cd305878cd80573e830055fa027054aa6b30534ee75051e6ab705070f6804eed11e04d5a51304bb812504a05bd50484352304670d0f0448e39a0429b8c304098c8a03e85eef03c62ff303a2ff95037ecdd503599ab30333662f030c304a02e3f90302bac05a0290864f02654ae302390e15020bcfe501dd905301ae4f5f018050450153c8710128eec100fffb9000d928c400b4b1d90092d3f10073cde20057e046003f4d89002a59fc00194be8000c6b9f000403910000000000004c100004d1bb000d79c9001a2bc5002acdef003f45330057751900733fba009285af00b5260200dafe1d (by decide) (by decide +kernel)

theorem reject61 (ha : IsHoneycomb 61 A) : False :=
  mix_elim ha 13 0x100000000000000000000000000 1048576 0xca797120ccd23270cef80330d0e8be20d2a25760d422db70d5686e40d6714a50d73bbfd0d7c633e0d80f1fb0d8151000d7d6a450d7528e50d6879150d57a4250d42f1570d2aa5ed0d0f053e0cf050ca0ccec8460caaa9ad0c8431520c5b99ea0c311c9c0c04f10e0bd74d6e0ba866830b7a79bd0b4d871b0b218e9e0af690460acc8c130aa382050a7b721c0a545c580a2e40b90a091f3f09e4f7ea09c1cab9099f97ad097e5ec6095e2004093edb67092090ef0903409c08e6ea6e08cb8e6508b12c810897c4c1087f4de70867be1308510ac6083b28e008260c9f0811a99e07fdf2d507eada9407d8528407c64ba607b4b64f07a3822607929e220781f88807718049076125010750d6f70740871b07302708071fa901070efff206fe1f7106ecfbbe06db89c206c9bf1206b791ee06a5c73e069455420683318f0672510e0661a7ff065129f80640c9e506307a0906202bff060fd0b705ff587805eeb2de05ddceda05cc9ab105bb055a05a8fe7c0596766c05835e2b056fa762055b4461054628200530463a051992ed0502031904e98c3f04d0247f04b5c29b049a6692047e10640460c01104427599042330fc0402f23a03e1b95303bf8647039c5916037831c103531047032cf4a80305dee402ddcefb02b4c4ed028ac0ba025fc2620233c9e50206d74301d8ea7d01aa0392017c5ff2015034640125b71600fd1fae00d6a75300b288ba0091003600724bc20056ab13003e5fa90029acdb0018d7eb000c281b0003e6bb0000000000005f050004edc2000d9503001a3c5b002aca1c003f234900572b8a0072c51e0091d0cd00b42dd900d9b9ee (by decide) (by decide +kernel)

theorem reject62 (ha : IsHoneycomb 62 A) : False :=
  mix_elim ha 14 0x10000000000000000000000000000 1048576 0xe5d2a380e86bc6f0ead070d0ecfe9160eef430e0f0af6e80f22e7f90f36faec0f4715b40f531f800f5b00b20f5ea2d30f5df0890f58d5900f4f3eae0f4119ad0f2eae5e0f1842a10efe1a750ee0780a0ebf9bcf0e9bc4840e752f470e4c17a20e20b7970df347ae0dc3ff000d9313420d60b8d10d2d22bc0cfa9fc70cc92ff30c98d33f0c6989ab0c3b53380c0e2fe50be21fb30bb722a10b8d38b00b6461df0b3c9e2f0b15ed9f0af0502f0acbc5e00aa84eb10a85eaa30a6499b50a445be80a25313b0a0719af09ea0be209cdfde009b2e51c0998b675097f66320966e802094f2efa09382d950921d5b1090c189008f6e6d408e2307d08cde4e908b9f2cf08a648400892d3f0087f8535086c4c09085919050845dd6508328b04081f145e080b6c8f07f7875407e3590b07ced6b107b9f5e607a4aced078fcc22077b49c807671b7f07533644073f8e75072c17cf0718c56e070589ce06f256ca06df1d9e06cbcee306b85a9306a4b0040690bdea067c72560667bbff06528a43063ccd220626753e060f73d905f7bad105df3ca105c5ec5e05abbdb70590a4f3057496f10557892405397198051a46eb04fa091e04d8b83004b654220492dcf3046e52a40448b534042204a403fa40f403d16a2303a78032037c8320035072ee03234f9b02f5192802c5cf94029572e00264030c0231801701fdea0201cb8f91019aa3d3016b5b25013deb3c01128b3100e9738c00c2de4f009f0704007e2ac90060885e00466032002ff475001d8926000f64250005cd430000b24a000000000003a221000b835300178d1f0027a7e7003bbada0053abeb006f5fc5008eb9bd00b19bc600d7e6640101789b (by decide) (by decide +kernel)

theorem reject63 (ha : IsHoneycomb 63 A) : False :=
  mix_elim ha 14 0x10000000000000000000000000000 1048576 0xe6deccd0e9730b20ebd35590edfda020efeff650f1a87a10f3256300f464fda0f565aa90f625ddd0f6a41e20f6df0460f6d53af0f6857d10f5ee9690f50f6310f3ec4f20f289a8d0f0eba0e0ef164bd0ed0da2b0ead58430e871b560e5e5e2b0e335a080e0646c10dd75ac30da6cb1e0d74cb8f0d418e8e0d0f5d3e0cde37a00cae1db40c7f0f790c510cf00c2416190bf82af30bcd4b7f0ba377bd0b7aafac0b52f34d0b2c42a00b069da40ae2045a0abe76c10a9bf4da0a7a7ea50a5a14210a3ab54f0a1c622f09ff1ac009e2d5df09c789d409ad2c570993b28c097b110309633bb7094c260e0935c2d609200444090adbf408f63ae508e2117a08ce4f7508bae3f708a7bd7e0894cb250881fca8086f425f085c8d410849cee00836f96c0823ffb00810d51407fd6d9b07e9bde707d5bb3507c15b6107ac94e5079835110784325f077082ab075d1b320749f0960736f6da072421660711630506feade706ebf39e06d9252106c632c806b30c4f069fa0d1068bdecc0677b56106631452064dec0206382d700621ca38060ab48f05f2df4305da3dba05c0c3ef05a66672058b1a67056ed58605518e1705333af70513dc2504f371a104d1fb6c04af7985048bebec046752a20441ada6041afcf903f3409a03ca788903a0a4c70375c5530349da2d031ce35602eee0cd02bfd292028fb8a6025e9308022c61b801f924b701c72528019695830167a985013a963e010f921b00e6d4f000c09803009d161b007c8b89005f3638004555b9002f2b54001cfa15000f06dd0005987500009c97000000000003ae64000b92690017959d0027a06c003b9a16005368a5006ef0e1008e164400b0baed00d6bf9401000379 (by decide) (by decide +kernel)

/-- Every honeycomb array has radius at most $43$: `coarse_bound` together with the integer
certificates `reject44` to `reject145`. -/
theorem radius_bound (ha : IsHoneycomb r A) : r ≤ 43 := by
  by_contra! h
  have hh := coarse_bound ha
  interval_cases r
  · exact reject44 ha
  · exact reject45 ha
  · exact reject46 ha
  · exact reject47 ha
  · exact reject48 ha
  · exact reject49 ha
  · exact reject50 ha
  · exact reject51 ha
  · exact reject52 ha
  · exact reject53 ha
  · exact reject54 ha
  · exact reject55 ha
  · exact reject56 ha
  · exact reject57 ha
  · exact reject58 ha
  · exact reject59 ha
  · exact reject60 ha
  · exact reject61 ha
  · exact reject62 ha
  · exact reject63 ha
  · exact reject64 ha
  · exact reject65 ha
  · exact reject66 ha
  · exact reject67 ha
  · exact reject68 ha
  · exact reject69 ha
  · exact reject70 ha
  · exact reject71 ha
  · exact reject72 ha
  · exact reject73 ha
  · exact reject74 ha
  · exact reject75 ha
  · exact reject76 ha
  · exact reject77 ha
  · exact reject78 ha
  · exact reject79 ha
  · exact reject80 ha
  · exact reject81 ha
  · exact reject82 ha
  · exact reject83 ha
  · exact reject84 ha
  · exact reject85 ha
  · exact reject86 ha
  · exact reject87 ha
  · exact reject88 ha
  · exact reject89 ha
  · exact reject90 ha
  · exact reject91 ha
  · exact reject92 ha
  · exact reject93 ha
  · exact reject94 ha
  · exact reject95 ha
  · exact reject96 ha
  · exact reject97 ha
  · exact reject98 ha
  · exact reject99 ha
  · exact reject100 ha
  · exact reject101 ha
  · exact reject102 ha
  · exact reject103 ha
  · exact reject104 ha
  · exact reject105 ha
  · exact reject106 ha
  · exact reject107 ha
  · exact reject108 ha
  · exact reject109 ha
  · exact reject110 ha
  · exact reject111 ha
  · exact reject112 ha
  · exact reject113 ha
  · exact reject114 ha
  · exact reject115 ha
  · exact reject116 ha
  · exact reject117 ha
  · exact reject118 ha
  · exact reject119 ha
  · exact reject120 ha
  · exact reject121 ha
  · exact reject122 ha
  · exact reject123 ha
  · exact reject124 ha
  · exact reject125 ha
  · exact reject126 ha
  · exact reject127 ha
  · exact reject128 ha
  · exact reject129 ha
  · exact reject130 ha
  · exact reject131 ha
  · exact reject132 ha
  · exact reject133 ha
  · exact reject134 ha
  · exact reject135 ha
  · exact reject136 ha
  · exact reject137 ha
  · exact reject138 ha
  · exact reject139 ha
  · exact reject140 ha
  · exact reject141 ha
  · exact reject142 ha
  · exact reject143 ha
  · exact reject144 ha
  · exact reject145 ha

/-- The search space can be built entirely from bounded intervals and finite powersets. -/
noncomputable def pool (n : ℕ) : Finset (Finset Point) :=
  (range n).biUnion fun r => ((disk r).powersetCard (2*r+1)).filter (IsHoneycomb r)

theorem mem_pool (n : ℕ) (A : Finset Point) :
    A ∈ pool n ↔ ∃ r < n, IsHoneycomb r A := by
  unfold pool
  constructor
  · intro h
    obtain ⟨r, hr, hA⟩ := mem_biUnion.mp h
    exact ⟨r, mem_range.mp hr, (mem_filter.mp hA).2⟩
  · rintro ⟨r, hr, h⟩
    refine mem_biUnion.mpr ⟨r, mem_range.mpr hr, ?_⟩
    exact mem_filter.mpr ⟨mem_powersetCard.mpr ⟨fun _ hp => in_disk h hp, h.1⟩, h⟩


/- Finite certificates for the lower bound. -/

def point (r : ℕ) (u : List ℤ) (i : ℕ) : Point :=
  ![(i : ℤ)-r, u.getD i 0, (r : ℤ)-i-u.getD i 0]

def array (r : ℕ) (u : List ℤ) := (range (2*r+1)).image (point r u)

def lag (u : List ℤ) (d i : ℕ) := u.getD (i+d) 0 - u.getD i 0

def legal (r : ℕ) (u : List ℤ) : Prop :=
  (∀ i : Fin 3, (array r u).image (fun p => p i) = axis r) ∧
  ∀ d ∈ Icc 1 (2*r), ((range (2*r+1-d)).image (lag u d)).card = 2*r+1-d

instance (r : ℕ) (u : List ℤ) : Decidable (legal r u) := by
  unfold legal
  infer_instance

theorem certified (r : ℕ) (u : List ℤ) (h : legal r u) :
    IsHoneycomb r (array r u) := by
  have inj : Function.Injective (point r u) := by
    intro i j e
    have e' := congrFun e 0
    change (i : ℤ)-r = (j : ℤ)-r at e'
    omega
  refine ⟨?_, ?_, h.1, ?_⟩
  · rw [array, card_image_of_injective _ inj, card_range]
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    change (i : ℤ)-r + u.getD i 0 + ((r : ℤ)-i-u.getD i 0) = 0
    omega
  · have pos (i j k l : ℕ) (hi : i < 2*r+1) (hk : k < 2*r+1)
        (he : (i : ℤ)-j = (k : ℤ)-l) (hy : u.getD i 0 - u.getD j 0 = u.getD k 0 - u.getD l 0)
        (hji : j < i) : i = k ∧ j = l := by
      let d := i-j
      have hd : d ∈ Icc 1 (2*r) := by rw [mem_Icc]; dsimp [d]; omega
      have hinj : Set.InjOn (lag u d) ↑(range (2*r+1-d)) :=
        card_image_iff.mp ((h.2 d hd).trans (card_range _).symm)
      have hd₁ : j+d = i := by dsimp [d]; omega
      have hd₂ : l+d = k := by dsimp [d]; omega
      have hjl : j = l := hinj (mem_range.mpr (by omega)) (mem_range.mpr (by omega))
        (by rwa [lag, lag, hd₁, hd₂])
      omega
    intro p hp q hq x hx y hy hn _ he
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hq
    obtain ⟨k, hk, rfl⟩ := mem_image.mp hx
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hy
    simp only [mem_range] at hi hj hk hl
    have h₀ := congrFun he 0
    have h₁ := congrFun he 1
    change (i : ℤ)-r-((j : ℤ)-r) = (k : ℤ)-r-((l : ℤ)-r) at h₀
    change u.getD i 0 - u.getD j 0 = u.getD k 0 - u.getD l 0 at h₁
    rcases lt_or_gt_of_ne (show i ≠ j from fun e => hn (congrArg _ e)) with hlt | hgt
    · obtain ⟨rfl, rfl⟩ := pos j i l k hj hl (by omega) (by omega) hlt
      exact ⟨rfl, rfl⟩
    · obtain ⟨rfl, rfl⟩ := pos i j k l hi hk (by omega) h₁ hgt
      exact ⟨rfl, rfl⟩

/-- A small invariant distinguishing the examples. -/
def residue (p q : Point) := (∑ i, (p i - q i)^2).toNat % 63
def signature (A : Finset Point) := (A.card, A.sup fun p => A.sup (residue p))

theorem signature_eq {A B : Finset Point} (h : orbit A = orbit B) :
    signature A = signature B := by
  have h' : B ∈ orbit A := h.symm ▸ mem_orbit B
  obtain ⟨σ, ε, hε, rfl⟩ := h'
  let T := fun (p : Point) i => ε * p (σ i)
  have hinj : Function.Injective T := by
    intro p q he
    funext j
    obtain ⟨i, rfl⟩ := σ.surjective j
    have hh := congrFun he i
    exact mul_left_cancel₀ (show ε ≠ 0 by omega) hh
  change signature A = signature (A.image T)
  unfold signature
  rw [card_image_of_injective _ hinj, sup_image]
  congr 1
  refine sup_congr rfl fun p _ => ?_
  simp only [Function.comp_apply, sup_image]
  refine sup_congr rfl fun q _ => ?_
  have hsum := Equiv.sum_comp σ (fun i => (p i - q i)^2)
  simp only [Function.comp_apply, T, residue]
  rw [← hsum]
  rcases hε with rfl | rfl
  · simp
  · have eq (a b : ℤ) : (-1*a - -1*b)^2 = (a-b)^2 := by ring
    simp only [eq]

def u0 : List ℤ := [0]

set_option maxHeartbeats 1200000 in
theorem ok0 : IsHoneycomb 0 (array 0 u0) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key0 : signature (array 0 u0) = (1, 0) := by decide +kernel

def u1 : List ℤ := [0, 1, -1]

set_option maxHeartbeats 1200000 in
theorem ok1 : IsHoneycomb 1 (array 1 u1) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key1 : signature (array 1 u1) = (3, 6) := by decide +kernel

def u2 : List ℤ := [0, 1, 3, -2, 2, -1, -3]

set_option maxHeartbeats 1200000 in
theorem ok2 : IsHoneycomb 3 (array 3 u2) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key2 : signature (array 3 u2) = (7, 56) := by decide +kernel

def u3 : List ℤ := [1, -1, 3, 0, 2, -3, -2]

set_option maxHeartbeats 1200000 in
theorem ok3 : IsHoneycomb 3 (array 3 u3) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key3 : signature (array 3 u3) = (7, 54) := by decide +kernel

def u4 : List ℤ := [0, 2, 3, -2, 4, -3, 1, -1, -4]

set_option maxHeartbeats 1200000 in
theorem ok4 : IsHoneycomb 4 (array 4 u4) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key4 : signature (array 4 u4) = (9, 54) := by decide +kernel

def u5 : List ℤ := [1, -1, 2, 4, -2, 3, 0, -4, -3]

set_option maxHeartbeats 1200000 in
theorem ok5 : IsHoneycomb 4 (array 4 u5) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key5 : signature (array 4 u5) = (9, 62) := by decide +kernel

def u6 : List ℤ := [2, 6, -2, 1, -1, 7, 4, -6, 3, 5, -4, -3, -7, 0, -5]

set_option maxHeartbeats 1200000 in
theorem ok6 : IsHoneycomb 7 (array 7 u6) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key6 : signature (array 7 u6) = (15, 56) := by decide +kernel

def u7 : List ℤ := [2, 6, -2, 3, 4, 7, -3, -6, -4, 5, 1, -1, -7, 0, -5]

set_option maxHeartbeats 1200000 in
theorem ok7 : IsHoneycomb 7 (array 7 u7) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key7 : signature (array 7 u7) = (15, 62) := by decide +kernel

def u8 : List ℤ := [3, 5, 6, -3, 7, 2, -5, -2, -6, 0, 4, -7, 1, -1, -4]

set_option maxHeartbeats 1200000 in
theorem ok8 : IsHoneycomb 7 (array 7 u8) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key8 : signature (array 7 u8) = (15, 60) := by decide +kernel

def u9 : List ℤ := [4, 1, -1, 5, -4, 7, 10, 0, -5, 9, 3, 8, -7, -3, 6, 2, -10, -2, -9, -8, -6]

set_option maxHeartbeats 1200000 in
theorem ok9 : IsHoneycomb 10 (array 10 u9) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key9 : signature (array 10 u9) = (21, 62) := by decide +kernel

def u10 : List ℤ := [2, 7, -2, 4, 8, 9, 12, -4, -7, 10, 0, 13, -8, 3, -9, 11, -3, 6, -12, -10, 5, 1, -1, -6, -13, -5, -11]

set_option maxHeartbeats 1200000 in
theorem ok10 : IsHoneycomb 13 (array 13 u10) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key10 : signature (array 13 u10) = (27, 62) := by decide +kernel

def u11 : List ℤ := [5, 12, 14, 0, 8, -5, 15, 16, 20, 2, 21, -2, -8, -12, 18, 3, -14, 22, -3, 7, 13, -15, 19, -16, 11, 4, -7, 17, -20, -4, 10, -21, -18, -13, 9, -11, 6, 1, -1, -22, -10, -19, -6, -9, -17]

set_option maxHeartbeats 1200000 in
theorem ok11 : IsHoneycomb 22 (array 22 u11) :=
  certified _ _ (by decide +kernel)

set_option maxHeartbeats 1200000 in
theorem key11 : signature (array 22 u11) = (45, 62) := by decide +kernel

def rep : Fin 12 → Finset Point :=
  ![array 0 u0,
    array 1 u1,
    array 3 u2,
    array 3 u3,
    array 4 u4,
    array 4 u5,
    array 7 u6,
    array 7 u7,
    array 7 u8,
    array 10 u9,
    array 13 u10,
    array 22 u11]

def keys : Fin 12 → ℕ × ℕ :=
  ![(1, 0), (3, 6), (7, 56), (7, 54), (9, 54), (9, 62), (15, 56), (15, 62), (15, 60), (21, 62), (27, 62), (45, 62)]

theorem witnesses (i : Fin 12) : ∃ r, IsHoneycomb r (rep i) := by
  fin_cases i
  · exact ⟨0, ok0⟩
  · exact ⟨1, ok1⟩
  · exact ⟨3, ok2⟩
  · exact ⟨3, ok3⟩
  · exact ⟨4, ok4⟩
  · exact ⟨4, ok5⟩
  · exact ⟨7, ok6⟩
  · exact ⟨7, ok7⟩
  · exact ⟨7, ok8⟩
  · exact ⟨10, ok9⟩
  · exact ⟨13, ok10⟩
  · exact ⟨22, ok11⟩

theorem key_eq (i : Fin 12) : signature (rep i) = keys i := by
  fin_cases i
  · exact key0
  · exact key1
  · exact key2
  · exact key3
  · exact key4
  · exact key5
  · exact key6
  · exact key7
  · exact key8
  · exact key9
  · exact key10
  · exact key11

theorem distinct : Function.Injective (fun i => orbit (rep i)) := by
  have hk : ∀ i j, keys i = keys j → i = j := by decide +kernel
  intro i j h
  apply hk
  rw [← key_eq, ← key_eq]
  exact signature_eq h

theorem orbit_trans {A B C : Finset Point} (hab : B ∈ orbit A) (hbc : C ∈ orbit B) :
    C ∈ orbit A := by
  obtain ⟨σ, a, ha, rfl⟩ := hab
  obtain ⟨τ, b, hb, rfl⟩ := hbc
  refine ⟨τ.trans σ, b*a, ?_, ?_⟩
  · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> norm_num
  · rw [image_image]
    exact image_congr (fun _ _ => funext fun _ => (mul_assoc _ _ _).symm)

theorem orbit_symm {A B : Finset Point} (h : B ∈ orbit A) : A ∈ orbit B := by
  obtain ⟨σ, a, ha, rfl⟩ := h
  refine ⟨σ.symm, a, ha, ?_⟩
  rw [image_image]
  rcases ha with rfl | rfl <;> simp [Function.comp_def]

theorem orbit_iff {A B : Finset Point} : orbit A = orbit B ↔ A ∈ orbit B := by
  constructor
  · intro h
    rw [← h]
    exact mem_orbit A
  · exact fun h => Set.Subset.antisymm (fun _ hx => orbit_trans h hx)
      (fun _ hx => orbit_trans (orbit_symm h) hx)

noncomputable def family := orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}
def examples := Set.range (fun i => orbit (rep i))

theorem examples_subset : examples ⊆ family := by
  rintro _ ⟨i, rfl⟩
  exact ⟨rep i, witnesses i, rfl⟩

theorem twelve : examples.ncard = 12 := by
  rw [examples, Set.ncard_range_of_injective distinct]
  simp

/-- There are only finitely many orbits of honeycomb arrays (all have radius at most $43$). -/
theorem finite_family : family.Finite := by
  have he : {A | ∃ r : ℕ, IsHoneycomb r A} = (pool 44 : Set (Finset Point)) := by
    ext A
    change (∃ r : ℕ, IsHoneycomb r A) ↔ A ∈ pool 44
    rw [mem_pool]
    exact ⟨fun ⟨r, hr⟩ => ⟨r, Nat.lt_succ_of_le (radius_bound hr), hr⟩,
      fun ⟨r, _, hr⟩ => ⟨r, hr⟩⟩
  rw [family, he]
  exact (pool 44).finite_toSet.image orbit

/-- The twelve known arrays (Blackburn, Panoui, Paterson and Stinson, Figures 7 to 11) are
honeycomb arrays and lie in twelve distinct orbits, so there are at least twelve orbits. -/
theorem lower_bound : 12 ≤ (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).ncard :=
  twelve ▸ Set.ncard_le_ncard examples_subset finite_family


theorem reject43 (ha : IsHoneycomb 43 A) : False :=
  mix_elim ha 12 0x1000100010001000001000000 1048576 0x18b7baf1197ba7a01a347bee1adcb70b1b72d90a1bf431941c61777d1cba1fb81cfd62351d2a43611d40ec191d3dfd341d2594001cf85dc41cb88c6b1c6802e91c09e5c31b9ff5c81b2d7dcc1ab4a3b21a360d9119b24919192cdcc418a68e001820ed8b179d56de171ecf2016a3bbdf162d431015ba6ac5154b625314e0cbd6147b012e1419b40413bc403d136329a3130d552112bb89d9126de8c31222e48511dab3371195f07111546ffd11156e3c10d8ea61109eef511067fe3b10324f600ffe7fa20fcc88770f9bf5420f6c84fc0f3e85ce0f1067910ee380f90eb6dc870e8a0f920e5d6b200e3084880e02664b0dd4671d0da4f6d70d7463a20d426c770d0e9cb90cd8edde0ca1fcc80c6801b80c2b7ddd0bec7c1c0baafba80b6638e20b1e07940ad303560a8562400a3396f809ddc2760984abdc0927381508c5eaeb0860204307f589c6078681540713a909069d303a06221cf905a3953b051ffe8e049a5e1904140f55038ea300030ade88028c486702136e4d01a0f6510137065600d8e93000885fae00488e55001b58190002eee5000000000016a8b8004389e40086cc6100df749c014cba8501ce130f0264350e030c702b03c5447904893128 (by decide) (by decide +kernel)

/- Angular weights depend on three coordinate profiles. -/

def massAt (u : ℤ → ℤ) (x y z : ℤ) := max 0 (u x + u y + u z)
def mass (u : ℤ → ℤ) (b : Point) := massAt u (b 0) (b 1) (b 2)

def rowMoment (s : ℕ) (u : ℤ → ℤ) (k : ℕ) (x : ℤ) : ℤ :=
  ∑ y ∈ Icc (max (-(s : ℤ)) (-s-x)) (min (s : ℤ) (s-x)), (massAt u x y (-x-y))^k

theorem row_moment (s : ℕ) (u : ℤ → ℤ) (k : ℕ) (i : Fin 3) {x : ℤ} (hx : x ∈ axis s) :
    (∑ p ∈ disk s with p i = x, (mass u p)^k) = rowMoment s u k x := by
  have aux (a b c : Fin 3) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
      (hs : ∀ p : Point, p 0 + p 1 + p 2 = p a + p b + p c)
      (ht : ∀ j, j = a ∨ j = b ∨ j = c) :
      (∑ p ∈ disk s with p a = x, (mass u p)^k) = rowMoment s u k x := by
    apply sum_bij (fun p _ => p b)
    · intro p hp
      obtain ⟨⟨h, H⟩, he⟩ := (mem_filter.trans (and_congr_left' mem_disk)).mp hp
      rw [hs] at h
      have hb := H b
      have hc := H c
      simp only [axis, mem_Icc] at hb hc ⊢
      omega
    · intro p hp q hq he
      simp only [mem_filter, mem_disk, hs] at hp hq
      funext j
      rcases ht j with rfl | rfl | rfl <;> omega
    · intro y hy
      let p : Point := fun j => if j = a then x else if j = b then y else -x-y
      have ha : p a = x := by simp [p]
      have hb : p b = y := by simp [p, Ne.symm hab]
      have hc : p c = -x-y := by simp [p, Ne.symm hac, Ne.symm hbc]
      refine ⟨p, mem_filter.mpr ⟨mem_disk.mpr ⟨?_, ?_⟩, ha⟩, hb⟩
      · rw [hs, ha, hb, hc]
        omega
      · intro j
        simp only [mem_Icc] at hy
        simp only [axis, mem_Icc] at hx ⊢
        rcases ht j with rfl | rfl | rfl <;> omega
    · intro p hp
      obtain ⟨⟨he, _⟩, h⟩ := (mem_filter.trans (and_congr_left' mem_disk)).mp hp
      rw [hs] at he
      have hc : -x-p b = p c := by omega
      unfold mass massAt
      rw [hc, ← h, hs (fun j => u (p j))]
  fin_cases i
  · exact aux 0 1 2 (by decide) (by decide) (by decide) (fun _ => rfl) (by decide)
  · exact aux 1 2 0 (by decide) (by decide) (by decide) (fun p => by omega) (by decide)
  · exact aux 2 0 1 (by decide) (by decide) (by decide) (fun p => by omega) (by decide)

theorem mass_marginal (s : ℕ) (u : ℤ → ℤ) (i : Fin 3) (f : ℤ → ℤ) :
    (∑ b ∈ disk s, mass u b * f (b i)) = ∑ x ∈ axis s, rowMoment s u 1 x * f x := by
  rw [← sum_fiberwise_of_maps_to (g := fun b : Point => b i)
    (t := axis s) (fun b hb => (mem_disk.mp hb).2 i)]
  refine sum_congr rfl fun x hx => ?_
  rw [← row_moment s u 1 i hx, sum_mul]
  exact sum_congr rfl fun b hb => by rw [pow_one, (mem_filter.mp hb).2]

theorem mass_total (s : ℕ) (u : ℤ → ℤ) (k : ℕ) :
    (∑ b ∈ disk s, (mass u b)^k) = ∑ x ∈ axis s, rowMoment s u k x := by
  rw [← sum_fiberwise_of_maps_to (g := fun b : Point => b 0)
    (t := axis s) (fun b hb => (mem_disk.mp hb).2 0)]
  exact sum_congr rfl fun _ hx => row_moment s u k 0 hx

def angBudget (r s : ℕ) (u : ℤ → ℤ) : ℤ :=
  (∑ x ∈ axis s, rowMoment s u 1 x)^2 +
    (2*(r : ℤ)+3)*(∑ x ∈ axis s, rowMoment s u 2 x) -
    3*(∑ x ∈ axis s, (rowMoment s u 1 x)^2)

def angPair (r s : ℕ) (u F : ℤ → ℤ) : ℤ :=
  3*(∑ x ∈ axis s, rowMoment s u 1 x * (F ((r : ℤ)+x+1)-F (-(r : ℤ)+x)))

def angMult (A : Finset Point) (s : ℕ) (u : ℤ → ℤ) (x : Point) : ℤ :=
  ∑ b ∈ disk s, mass u b * ∑ a ∈ A, if a+b = x then 1 else 0

theorem ang_sum (ha : IsHoneycomb r A) (s : ℕ) (u : ℤ → ℤ) (G : Point → ℤ) :
    (∑ x ∈ disk (r+s), angMult A s u x * G x) =
      ∑ b ∈ disk s, mass u b * ∑ a ∈ A, G (a+b) := by
  simp only [angMult, sum_mul, mul_assoc]
  rw [sum_comm]
  refine sum_congr rfl fun b hb => ?_
  rw [← mul_sum]
  congr 1
  rw [sum_comm]
  refine sum_congr rfl fun a ha' => ?_
  have h : a+b ∈ disk (r+s) := by
    obtain ⟨e, he⟩ := mem_disk.mp (in_disk ha ha')
    obtain ⟨g, hg⟩ := mem_disk.mp hb
    refine mem_disk.mpr ⟨?_, fun i => ?_⟩
    · simp only [Pi.add_apply]
      omega
    · have h₁ := he i
      have h₂ := hg i
      simp only [Pi.add_apply, axis, mem_Icc] at h₁ h₂ ⊢
      omega
  simp [ite_mul, h]

theorem ang_pair (ha : IsHoneycomb r A) (s : ℕ) (u F : ℤ → ℤ) :
    (∑ x ∈ disk (r+s), angMult A s u x * liftWeight F x) = angPair r s u F := by
  have single (i : Fin 3) :
      (∑ b ∈ disk s, mass u b * ∑ a ∈ A, delta F ((a+b) i)) =
        ∑ x ∈ axis s, rowMoment s u 1 x * (F ((r : ℤ)+x+1)-F (-(r : ℤ)+x)) := by
    simp only [Pi.add_apply]
    rw [mass_marginal s u i (fun x => ∑ a ∈ A, delta F (a i + x))]
    refine sum_congr rfl fun x _ => ?_
    congr 1
    rw [← sum_image (f := fun t => delta F (t+x)) (proj_inj ha i), ha.2.2.1 i]
    have eq (z : ℤ) : delta F (z+x) = delta (fun y => F (y+x)) z := by
      unfold delta
      rw [show z+x+1 = z+1+x by omega]
    simp_rw [eq]
    rw [telescope (fun y => F (y+x)) _ _ (by omega)]
    rw [show (r : ℤ)+1+x = r+x+1 by omega]
  rw [ang_sum ha]
  simp only [liftWeight, sum_add_distrib, mul_add, single, angPair]
  ring

theorem ang_per (ha : IsHoneycomb r A) (s : ℕ) (u : ℤ → ℤ)
    (b : Point) (hb : b ∈ disk s) :
    (∑ a ∈ A, angMult A s u (a+b)) ≤
      (∑ c ∈ disk s, mass u c) + mass u b * (2*(r : ℤ)+3) -
        ∑ i : Fin 3, rowMoment s u 1 (b i) := by
  have H (c : Point) (hc : c ∈ disk s) :
      mass u c * (#(fibre A b c) : ℤ) +
        (∑ i : Fin 3, if c i = b i then mass u c else 0) ≤
      mass u c + (if c = b then mass u c * (2*(r : ℤ)+3) else 0) := by
    have H' := collision ha b c hb hc
    have h : (#(fibre A b c) : ℤ) + (∑ i : Fin 3, if b i = c i then (1:ℤ) else 0) ≤
        1 + (if c = b then 2*(r : ℤ)+3 else 0) := by exact_mod_cast H'
    simpa only [mul_add, mul_sum, mul_ite, mul_one, mul_zero, eq_comm (a := b _)] using
      mul_le_mul_of_nonneg_left h (show 0 ≤ mass u c from le_max_left _ _)
  have he := sum_le_sum H
  rw [sum_add_distrib, sum_add_distrib, sum_ite_eq',
    sum_comm (s := disk s) (t := univ)] at he
  simp only [hb, ite_true] at he
  rw [le_sub_iff_add_le]
  have hr (i : Fin 3) : rowMoment s u 1 (b i) =
      ∑ c ∈ disk s, if c i = b i then mass u c else 0 := by
    rw [← row_moment s u 1 i ((mem_disk.mp hb).2 i)]
    simp only [pow_one, sum_filter]
  simp_rw [hr]
  refine le_trans (le_of_eq ?_) he
  congr 1
  unfold angMult
  rw [sum_comm]
  refine sum_congr rfl fun c _ => ?_
  rw [← mul_sum, fibre, card_filter, sum_product]
  push_cast
  exact congrArg (mass u c * ·) (sum_congr rfl fun a _ => sum_congr rfl fun p _ => by
    simp only [eq_comm (a := p+c)])

theorem ang_bound (ha : IsHoneycomb r A) (s : ℕ) (u : ℤ → ℤ) :
    (∑ x ∈ disk (r+s), (angMult A s u x)^2) ≤ angBudget r s u := by
  simp only [sq]
  rw [ang_sum ha]
  refine (sum_le_sum (s := disk s) (fun b hb => mul_le_mul_of_nonneg_left
    (ang_per ha s u b hb) (show 0 ≤ mass u b from le_max_left _ _))).trans (le_of_eq ?_)
  simp only [mul_sub, mul_add, sum_sub_distrib, sum_add_distrib, ← mul_assoc, ← sum_mul]
  have he : (∑ b ∈ disk s, mass u b * ∑ i : Fin 3, rowMoment s u 1 (b i)) =
      3 * ∑ x ∈ axis s, (rowMoment s u 1 x)^2 := by
    simp only [mul_sum]
    rw [sum_comm]
    simp_rw [mass_marginal, ← sq]
    simp [← mul_sum]
  rw [he, angBudget, ← mass_total, ← mass_total]
  simp only [pow_one, sq]
  ring

theorem angular_test (ha : IsHoneycomb r A) (s : ℕ) (u F : ℤ → ℤ)
    {k : ℤ} (hk : 0 < k) :
    2*angPair r s u F ≤ k*angBudget r s u + rowCost (r+s) k F := by
  have h := sum_le_sum (s := disk (r+s)) fun p _ =>
    cost_bound k (liftWeight F p) (angMult A s u p) hk (by
      unfold angMult
      refine sum_nonneg fun b _ => mul_nonneg (le_max_left _ _) ?_
      exact sum_nonneg fun _ _ => by split <;> norm_num)
  simp only [mul_assoc, sum_add_distrib, ← mul_sum] at h
  simp_rw [mul_comm (liftWeight F _) (angMult A s u _)] at h
  rw [ang_pair ha, row_formula] at h
  exact h.trans (add_le_add_left (mul_le_mul_of_nonneg_left (ang_bound ha s u) hk.le) _)

def angularU (v : ℕ) (i : ℤ) : ℤ := (weights v i.natAbs : ℤ) - 64

def angularGap (r s v k data : ℕ) : Prop :=
  let u := angularU v
  let F := read32 (r+s) data
  (k : ℤ)*angBudget r s u + rowCost (r+s) k F < 2*angPair r s u F

instance (r s v k data : ℕ) : Decidable (angularGap r s v k data) := by
  unfold angularGap
  dsimp only
  infer_instance

theorem angular_elim (ha : IsHoneycomb r A) (s v k data : ℕ) (hk : 0 < (k : ℤ))
    (h : angularGap r s v k data) : False :=
  (angular_test ha s (angularU v) (read32 (r+s) data) hk).not_gt h

set_option maxHeartbeats 3000000 in
set_option maxRecDepth 8192 in
theorem reject42 (ha : IsHoneycomb 42 A) : False :=
  angular_elim ha 12 0x12223241505e6a757f868c8f90 32768 0x22674c1823b85e0b24f0ff67260d35912709c0f527e456ad289b55de292db04a299affb629e334ea2a072c7f2a08116329e7f3c029a8fa6e294dbf2d28d91689284e2bf027b0461d2702fb352649a5fc2587759124bfcf8b23f588f1232b87f72264432f21a1b87b20e5b38e20301d9f1f810d0b1ed880471e365e731d9acad31d059fb91c76ca791bee336f1b6bc5c71aef5eaf1a78bcb41a07e676199c724e19364b2f18d526ad1878a51e1820b34517ccd42b177cf7df1730912516e7636916a10b28165d2d08161b85fb15db8fa7159d0cf1155f6b56152272e814e59e7b14a8a60d146b0472142c81bc13ec8b6813aae45b1367063b1320adfa12d7803e128b1984123b3d3811e75e1e118f6c451132eab610d1c634106b9f1510002aed0f8f54af0f18b2b40e9c4b9c0e19ddf40d9146ea0d0271aa0c6d46900bd1b2f00b2f911c0a87045809d7f3c409225dd5086658e807a3ce3406dc896c06128872054841d804809bd203be6b670305162e0257cb4601b9e573012efada00ba5236005f16f500201da3000000000000e4e40024dc79006d11ad00da6119016cbb850223bab602fe506e03fadbd2051711fc064fb35807a0c54b (by decide) (by decide +kernel)


/-- **Main bound.** Every honeycomb array has radius at most $41$, i.e. at most $83$ dots.
The previously published bound is $r \le 643$ (Blackburn, Etzion, Martin and Paterson,
Corollary 12, as quoted by Blackburn, Panoui, Paterson and Stinson). -/
theorem tight_bound (ha : IsHoneycomb r A) : r ≤ 41 := by
  have hh := radius_bound ha
  by_contra! h
  interval_cases r
  · exact reject42 ha
  · exact reject43 ha

/- A direct enumeration on the first few rows. -/
def rows (r : ℕ) := (List.range (2*r+1)).map fun (i : ℕ) => (i : ℤ)-r

theorem mem_rows (r : ℕ) (x : ℤ) : x ∈ rows r ↔ x ∈ axis r := by
  simp only [rows, List.mem_map, List.mem_range, axis, mem_Icc]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro hx
    exact ⟨(x+r).toNat, by omega, by omega⟩

def allowed (r : ℕ) (B : Finset Point) (p : Point) : Prop :=
  p 2 ∈ axis r ∧ ∀ q ∈ B, p 1 ≠ q 1 ∧ p 2 ≠ q 2

instance (r : ℕ) (B : Finset Point) (p : Point) : Decidable (allowed r B p) := by
  unfold allowed
  infer_instance

def parts (r : ℕ) : List ℤ → Finset (Finset Point)
  | [] => {∅}
  | x :: xs => (parts r xs).biUnion fun B =>
      ((axis r).filter (fun y => allowed r B ![x,y,-x-y])).image
        (fun y => insert ![x,y,-x-y] B)

theorem complete_parts (ha : IsHoneycomb r A) : A ∈ parts r (rows r) := by
  have H (l : List ℤ) (hl : l.Nodup) (hs : ∀ x ∈ l, x ∈ axis r) :
      A.filter (fun p => p 0 ∈ l) ∈ parts r l := by
    induction l with
    | nil => simp [parts]
    | cons x l ih =>
      obtain ⟨hn, hl⟩ := List.nodup_cons.mp hl
      have hx := hs x (by simp)
      have hh := ih hl (fun y hy => hs y (by simp [hy]))
      have hx' : x ∈ A.image (fun p => p 0) := by rw [ha.2.2.1]; exact hx
      obtain ⟨p,hp,rfl⟩ := mem_image.mp hx'
      have ht := mem_disk.mp (in_disk ha hp)
      rw [parts]
      refine mem_biUnion.mpr ⟨_, hh, mem_image.mpr ⟨p 1, ?_, ?_⟩⟩
      · have he : ![p 0,p 1,-p 0-p 1] = p := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · change -p 0-p 1 = p 2
            omega
        rw [mem_filter, he]
        refine ⟨ht.2 1, ht.2 2, fun q hq => ?_⟩
        obtain ⟨hq,hm⟩ := mem_filter.mp hq
        have hnq : p ≠ q := fun h => hn (h.symm ▸ hm)
        exact ⟨fun h => hnq (proj_inj ha 1 hp hq h), fun h => hnq (proj_inj ha 2 hp hq h)⟩
      · have he : ![p 0,p 1,-p 0-p 1] = p := by
          funext i
          fin_cases i
          · rfl
          · rfl
          · change -p 0-p 1 = p 2
            omega
        rw [he]
        ext q
        simp only [mem_insert, mem_filter, List.mem_cons]
        exact ⟨fun h => h.elim (fun h => h.symm ▸ ⟨hp, Or.inl rfl⟩)
          (fun h => ⟨h.1, Or.inr h.2⟩),
          fun h => h.2.elim (fun he => Or.inl (proj_inj ha 0 h.1 hp he))
          (fun h' => Or.inr ⟨h.1,h'⟩)⟩
  have hd : (rows r).Nodup := by
    unfold rows
    apply List.Nodup.map _ List.nodup_range
    intro i j h
    change (i : ℤ)-r = (j : ℤ)-r at h
    omega
  have he := H (rows r) hd (fun x => (mem_rows r x).mp)
  rwa [filter_eq_self.mpr fun p hp => (mem_rows r _).mpr ((mem_disk.mp (in_disk ha hp)).2 0)] at he

def rot : Equiv.Perm (Fin 3) := Equiv.swap 0 1
def turn : Equiv.Perm (Fin 3) := Equiv.swap 1 2
def syms := [Equiv.refl (Fin 3),rot,turn,rot.trans turn,turn.trans rot,Equiv.swap 0 2]

def checkEarly (r : ℕ) (ids : List (Fin 12)) : Prop :=
  ∀ A ∈ parts r (rows r), IsHoneycomb r A →
    ∃ i ∈ ids, ∃ σ ∈ syms, ∃ e ∈ ([1,-1] : List ℤ),
      A = (rep i).image fun p j => e * p (σ j)

noncomputable instance (r : ℕ) (ids : List (Fin 12)) : Decidable (checkEarly r ids) := by
  unfold checkEarly
  infer_instance

theorem early (ha : IsHoneycomb r A) {ids : List (Fin 12)} (h : checkEarly r ids) :
    ∃ i, A ∈ orbit (rep i) := by
  obtain ⟨i,_,σ,_,e,he,hA⟩ := h A (complete_parts ha) ha
  exact ⟨i,σ,e,by simpa using he,hA⟩

set_option maxHeartbeats 3000000 in
/-- Classification of the radii $0$ to $3$ by exhaustive kernel enumeration: every honeycomb
array of radius at most $3$ lies in the orbit of one of the twelve known arrays (radius $2$ has
none). -/
theorem early_classification (ha : IsHoneycomb r A) (hr : r ≤ 3) :
    ∃ i, A ∈ orbit (rep i) := by
  interval_cases r
  · exact early ha (ids := [0]) (by decide +kernel)
  · exact early ha (ids := [1]) (by decide +kernel)
  · exact early ha (ids := []) (by decide +kernel)
  · exact early ha (ids := [2,3]) (by decide +kernel)


/-- **Reduction.** The conjecture `honeycomb_array_conjecture` (exactly twelve orbits) is
equivalent to a finite statement: for every radius $4 \le r \le 41$, each honeycomb array in the
explicit finite enumeration `parts r (rows r)` (one dot per row, built row by row) lies in the
orbit of one of the twelve known arrays. A new orbit, if one exists, has a representative in
these lists. -/
theorem reduction :
    (orbit '' {A | ∃ r : ℕ, IsHoneycomb r A}).ncard = 12 ↔
      ∀ r : ℕ, 4 ≤ r → r ≤ 41 → ∀ A ∈ parts r (rows r), IsHoneycomb r A →
        ∃ i : Fin 12, A ∈ orbit (rep i) := by
  change family.ncard = 12 ↔ _
  constructor
  · intro h r _ _ A _ hr
    have e := Set.eq_of_subset_of_ncard_le examples_subset (by rw [h, twelve]) finite_family
    have hm : orbit A ∈ family := ⟨A, ⟨r, hr⟩, rfl⟩
    rw [← e] at hm
    obtain ⟨i, hi⟩ := hm
    exact ⟨i, orbit_iff.mp hi.symm⟩
  · intro h
    have sub : family ⊆ examples := by
      rintro _ ⟨A, ⟨r, hr⟩, rfl⟩
      have ex : ∃ i, A ∈ orbit (rep i) := by
        by_cases hs : r ≤ 3
        · exact early_classification hr hs
        · exact h r (by omega) (tight_bound hr) A (complete_parts hr) hr
      obtain ⟨i, hi⟩ := ex
      exact ⟨i, (orbit_iff.mpr hi).symm⟩
    rw [Set.Subset.antisymm sub examples_subset, twelve]

end FC3Honey
