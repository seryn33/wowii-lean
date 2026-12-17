import FormalConjectures.WrittenOnTheWallII.GraphConjecture389a

/-!
Partial results on WOWII 389a. Combine the maximum cut argument from
FC-1 with the sampling lemma of FC-2 for 384b, here with p = 5/6.
The degree multiplicity M bounds the cost of each degree in the
sampling estimate. The two regimes leave an explicit interval for n/M.
-/
open SimpleGraph Finset
open WrittenOnTheWallII.GraphConjecture389a
namespace FC389a

noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

def p : ℚ := 5/6
def point (b : Bool) : ℚ := if b then p else 1 - p
def weight (f : α → Bool) : ℚ := ∏ x, point (f x)
def event (S : Finset α) (f : α → Bool) : ℚ :=
  if ∀ x ∈ S, f x = true then 1 else 0

omit [DecidableEq α] in
lemma weight_nonneg (f : α → Bool) : 0 ≤ weight f := by
  refine prod_nonneg fun x _ => ?_
  cases f x <;> norm_num [point, p]

lemma event_sum (S : Finset α) :
    ∑ f : α → Bool, weight f * event S f = p ^ S.card := by
  let g (x : α) (b : Bool) : ℚ := if x ∈ S ∧ b = false then 0 else point b
  have prod_event (f : α → Bool) : weight f * event S f = ∏ x, g x (f x) := by
    by_cases h : ∀ x ∈ S, f x = true
    · unfold weight event
      rw [ite_eq_left h, mul_one]
      refine prod_congr rfl fun x _ => ?_
      by_cases hx : x ∈ S
      · simp [g, h x hx]
      · simp [g, hx]
    · unfold event
      rw [ite_eq_right h, mul_zero]
      push Not at h
      obtain ⟨x, hx, hn⟩ := h
      symm
      exact prod_eq_zero (mem_univ x) (by simp [g, hx, hn])
  simp_rw [prod_event]
  rw [← Fintype.prod_sum]
  have gg (x : α) : ∑ b, g x b = if x ∈ S then p else 1 := by
    by_cases hx : x ∈ S <;> simp [g, hx, point]
  simp_rw [gg]
  rw [← prod_filter]
  simp

lemma weight_sum : ∑ f : α → Bool, weight f = 1 := by
  simpa [event] using event_sum (∅ : Finset α)

variable (G : SimpleGraph α) [DecidableRel G.Adj]

def free (f : α → Bool) : Finset α :=
  univ.filter fun v => f v = true ∧ 2 ≤ ((G.neighborFinset v).filter fun w => f w = false).card

lemma free_le (f : α → Bool) :
    (free G f).card + G.kDominationNumber 2 ≤ Fintype.card α := by
  let D := univ \ free G f
  have hD : G.IsKDominating 2 D := by
    intro v hv
    have hr : v ∈ free G f := by simpa [D] using hv
    refine (mem_filter.mp hr).2.2.trans (card_le_card ?_)
    intro w hw
    obtain ⟨hw, hn⟩ := mem_filter.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, fun h => by
      simpa [hn] using (mem_filter.mp h).2.1⟩, (G.mem_neighborFinset _ _).mp hw⟩
  have h := G.kDominationNumber_le_of_isKDominating hD
  have he : D.card + (free G f).card = Fintype.card α := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  omega

def gain (d : ℕ) : ℚ := p + ((d : ℚ) - 1) * p ^ (d + 1) - d * p ^ d

def term (v : α) (f : α → Bool) : ℚ :=
  event {v} f + ((G.degree v : ℚ) - 1) * event (insert v (G.neighborFinset v)) f -
    ∑ w ∈ G.neighborFinset v, event (insert v ((G.neighborFinset v).erase w)) f

lemma term_le (v : α) (f : α → Bool) :
    term G v f ≤ if v ∈ free G f then 1 else 0 := by
  let N := G.neighborFinset v
  change event {v} f + ((G.degree v : ℚ) - 1) * event (insert v N) f -
    (∑ w ∈ N, event (insert v (N.erase w)) f) ≤ _
  by_cases hv : f v = true
  · have h1 : event {v} f = 1 := by simp [event, hv]
    rw [h1]
    by_cases h : ∀ w ∈ N, f w = true
    · have h2 : event (insert v N) f = 1 := by simpa [event, hv] using h
      have h3 (w : α) : event (insert v (N.erase w)) f = 1 := by
        unfold event
        apply ite_eq_left
        simpa [hv] using (show ∀ u ∈ N.erase w, f u = true from
          fun u hu => h _ (mem_erase.mp hu).2)
      simp_rw [h2, h3]
      rw [sum_const, nsmul_eq_mul, show N.card = G.degree v from card_neighborFinset_eq_degree ..]
      split <;> linarith
    have h2 : event (insert v N) f = 0 := by simp [event, hv, h]
    rw [h2, mul_zero, add_zero]
    have hn (w : α) (_ : w ∈ N) : 0 ≤ event (insert v (N.erase w)) f := by
      unfold event
      split <;> norm_num
    split
    · exact sub_le_self _ (sum_nonneg hn)
    next hbad =>
      have hcard : (N.filter fun w => f w = false).card ≤ 1 := by
        have : ¬2 ≤ (N.filter fun w => f w = false).card :=
          fun hc => hbad (mem_filter.mpr ⟨mem_univ _, hv, hc⟩)
        omega
      push Not at h
      obtain ⟨w, hw, hwf⟩ := h
      have hw0 : f w = false := by simpa using hwf
      have hw1 : event (insert v (N.erase w)) f = 1 := by
        unfold event
        apply ite_eq_left
        intro u hu
        rcases mem_insert.mp hu with rfl | hu
        · exact hv
        obtain ⟨hne, hun⟩ := mem_erase.mp hu
        by_contra he
        exact hne (card_le_one.mp hcard u (mem_filter.mpr ⟨hun, by simpa using he⟩)
          w (mem_filter.mpr ⟨hw, hw0⟩))
      exact sub_nonpos.mpr (hw1.symm.le.trans (single_le_sum hn hw))
  · simp [event, hv, free]

lemma sum_term (v : α) :
    ∑ f : α → Bool, weight f * term G v f = gain (G.degree v) := by
  have cardinal : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by
    simp
  have ca (w : α) (hw : w ∈ G.neighborFinset v) :
      (insert v ((G.neighborFinset v).erase w)).card = G.degree v := by
    rw [card_insert_of_notMem (by simp), card_erase_add_one hw, card_neighborFinset_eq_degree]
  unfold term
  simp only [mul_sub, mul_add, mul_sum, sum_sub_distrib, sum_add_distrib]
  simp_rw [mul_left_comm (weight _) ((G.degree v : ℚ) - 1)]
  rw [← mul_sum, event_sum, event_sum, sum_comm]
  simp_rw [event_sum]
  rw [sum_congr rfl (fun w hw => congrArg (p ^ ·) (ca w hw))]
  simp [gain, cardinal]

/-- The expected number of vertices that can be discarded simultaneously. -/
theorem sampling :
    (∑ v, gain (G.degree v)) + G.kDominationNumber 2 ≤ (Fintype.card α : ℚ) := by
  have hh (f : α → Bool) : weight f * (∑ v, term G v f) ≤
      weight f * ((Fintype.card α : ℚ) - G.kDominationNumber 2) := by
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun v _ => term_le G v f).trans ?_)
      (weight_nonneg f)
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp only [filter_mem_eq_inter, univ_inter]
    apply le_sub_iff_add_le.mpr
    exact_mod_cast free_le G f
  have h := sum_le_sum (s := univ) (fun f _ => hh f)
  rw [← sum_mul, weight_sum, one_mul] at h
  simp_rw [mul_sum] at h
  rw [sum_comm] at h
  simp_rw [sum_term] at h
  exact le_sub_iff_add_le.mp h

def crosses (f : α → Bool) (x y : α) : ℕ :=
  if G.Adj x y ∧ f x ≠ f y then 1 else 0

def score (f : α → Bool) : ℕ := ∑ x, ∑ y, crosses G f x y

lemma peel (f : α → Bool) (v : α) :
    score G f = 2 * (∑ y, crosses G f v y) +
      ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, crosses G f x y := by
  have symmetry (x : α) : crosses G f x v = crosses G f v x := by
    simp [crosses, adj_comm, ne_comm]
  have column (x : α) :
      ∑ y, crosses G f x y = crosses G f v x + ∑ y ∈ univ.erase v, crosses G f x y := by
    rw [← symmetry x]
    exact (add_sum_erase univ _ (mem_univ v)).symm
  have hr : ∑ x ∈ univ.erase v, crosses G f v x = ∑ x, crosses G f v x :=
    sum_erase univ (by simp [crosses])
  unfold score
  rw [← add_sum_erase univ (fun x => ∑ y, crosses G f x y) (mem_univ v)]
  conv_lhs =>
    rhs
    arg 2
    ext x
    rw [column x]
  rw [sum_add_distrib, hr]
  omega

def flipAt (f : α → Bool) (v x : α) : Bool := if x = v then !(f x) else f x

lemma localBest (f : α → Bool) (v : α) (h : score G (flipAt f v) ≤ score G f) :
    G.degree v ≤ 2 * (∑ y, crosses G f v y) := by
  have he : (∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, crosses G (flipAt f v) x y) =
      ∑ x ∈ univ.erase v, ∑ y ∈ univ.erase v, crosses G f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [crosses, flipAt, (mem_erase.mp hx).1, (mem_erase.mp hy).1, ↓reduceIte]
  have hf : (∑ y, crosses G f v y) + (∑ y, crosses G (flipAt f v) v y) = G.degree v := by
    have hn : G.neighborFinset v = univ.filter (G.Adj v) := by
      ext y
      simp [mem_neighborFinset]
    rw [← sum_add_distrib, ← card_neighborFinset_eq_degree, hn, card_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases ha : G.Adj v y
    · have hne := ha.ne.symm
      simp only [crosses, flipAt, hne, ha, ↓reduceIte, true_and]
      cases f v <;> cases f y <;> decide
    · simp [crosses, ha]
  rw [peel G _ v, peel G f v, he] at h
  omega

def high : Finset α := univ.filter fun v => 3 ≤ G.degree v

/-- Twice the 2-domination number plus the number of vertices of degree at
least three is at most twice the order. -/
theorem cutBound : 2 * G.kDominationNumber 2 + (high G).card ≤ 2 * Fintype.card α := by
  obtain ⟨f, _, hf⟩ := univ.exists_max_image (score G) univ_nonempty
  have side (c : Bool) :
      G.kDominationNumber 2 + ((high G).filter fun v => f v = c).card ≤ Fintype.card α := by
    let S := (high G).filter fun v => f v = c
    let D := univ \ S
    have hD : G.IsKDominating 2 D := by
      intro v hv
      have hs : v ∈ S := by simpa [D] using hv
      obtain ⟨hh, hc⟩ := mem_filter.mp hs
      have hd : 3 ≤ G.degree v := (mem_filter.mp hh).2
      have hl := localBest G f v (hf _ (mem_univ _))
      have hcros : 2 ≤ ∑ y, crosses G f v y := by omega
      unfold crosses at hcros
      rw [← card_filter] at hcros
      refine hcros.trans (card_le_card ?_)
      intro y hy
      obtain ⟨_, ha, hn⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ha⟩
      intro hys
      exact hn (hc.trans (mem_filter.mp hys).2.symm)
    have h := G.kDominationNumber_le_of_isKDominating hD
    have hd : D.card + S.card = Fintype.card α := by
      rw [← card_univ]
      exact card_sdiff_add_card_eq_card (subset_univ _)
    exact (Nat.add_le_add_right h S.card).trans hd.le
  have partition := card_filter_add_card_filter_not (s := high G) (fun v => f v = true)
  simp only [Bool.not_eq_true] at partition
  have a := side true
  have b := side false
  omega

abbrev M := degreeSequenceMultiplicity G
abbrev low := univ.filter fun v => G.degree v ≤ 2

omit [DecidableEq α] in
lemma frequency (d : ℕ) : (univ.filter fun v => G.degree v = d).card ≤ M G := by
  let L := degreeSequence G
  have hh : (univ.filter fun v => G.degree v = d).card = L.count d := by
    have hco : (↑L : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
      Multiset.sort_eq _ _
    rw [← Multiset.coe_count, hco, Multiset.count_map]
    simp only [← Finset.filter_val, Finset.card_val, eq_comm]
  rw [hh]
  by_cases z : L.count d = 0
  · exact z ▸ Nat.zero_le _
  have mem := List.count_pos_iff.mp (Nat.pos_of_ne_zero z)
  let F := L.map fun n => L.count n
  have hf : L.count d ∈ F := List.mem_map.mpr ⟨d, mem, rfl⟩
  change _ ≤ F.max?.getD 0
  cases h : F.max? with
  | none => simp [List.max?_eq_none_iff.mp h] at hf
  | some a => exact (List.max?_eq_some_iff.mp h).2 _ hf

omit [DecidableEq α] in
lemma count_interval {S : Finset α} (a b : ℕ) (h : ∀ v ∈ S, a ≤ G.degree v ∧ G.degree v ≤ b) :
    S.card ≤ M G * (b + 1 - a) := by
  have hm : Set.MapsTo (fun v => G.degree v) (S : Set α) (↑(Icc a b) : Set ℕ) :=
    fun v hv => mem_Icc.mpr (h v hv)
  rw [card_eq_sum_card_fiberwise hm]
  calc
    _ ≤ ∑ _ ∈ Icc a b, M G := by
      refine sum_le_sum fun d _ => le_trans (card_le_card ?_) (frequency G d)
      exact fun _ hv => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp hv).2⟩
    _ = _ := by rw [sum_const, smul_eq_mul, Nat.card_Icc, mul_comm]

omit [DecidableEq α] in
lemma mode_ge_two [Nontrivial α] (hc : G.Connected) : 2 ≤ M G := by
  have hn := Fintype.one_lt_card (α := α)
  have h := count_interval G (S := univ) 1 (Fintype.card α - 1) (fun v _ =>
    ⟨hc.preconnected.degree_pos_of_nontrivial v, Nat.le_sub_one_of_lt (degree_lt_card_verts _)⟩)
  rw [card_univ] at h
  by_contra! hsmall
  have hh := Nat.mul_le_mul_right (Fintype.card α - 1 + 1 - 1) (show M G ≤ 1 by omega)
  omega

omit [DecidableEq α] in
lemma rank (k : ℕ) (hk : 0 < k) (hle : k ≤ Fintype.card α) :
    k ≤ (univ.filter fun v => G.degree v ≤ sortedDegree G k).card := by
  let L := degreeSequence G
  let q := sortedDegree G k
  have hL : L.length = Fintype.card α := by simp [L, degreeSequence]
  have hi : k-1 < L.length := by omega
  have hs : L.Pairwise (· ≤ ·) := Multiset.pairwise_sort _ _
  have hq : q = L[k-1] := List.getD_eq_getElem L 0 hi
  have ht : (L.take k).filter (fun d => decide (d ≤ q)) = L.take k := by
    refine List.filter_eq_self.mpr fun d hd => decide_eq_true ?_
    obtain ⟨i, rfl⟩ := List.mem_iff_get.mp hd
    rw [List.get_eq_getElem, List.getElem_take, hq]
    have hlt : i.val < k := (List.length_take_le k L).trans_lt' i.isLt
    exact hs.rel_get_of_le (a := ⟨i.val, by omega⟩) (b := ⟨k-1, hi⟩)
      (by simp only [Fin.le_def]; omega)
  have hcard : (univ.filter fun v => G.degree v ≤ q).card =
      (L.filter fun d => decide (d ≤ q)).length := by
    have hco : (↑L : Multiset ℕ) = Finset.univ.val.map (fun v => G.degree v) :=
      Multiset.sort_eq _ _
    rw [← Multiset.coe_card, ← Multiset.filter_coe, hco, Multiset.filter_map, Multiset.card_map]
    rfl
  change _ ≤ (univ.filter fun v => G.degree v ≤ q).card
  rw [hcard, ← List.take_append_drop k L, List.filter_append, ht, List.length_append,
    List.length_take]
  omega

lemma degree_bound (k : ℕ) (hk : 0 < k) (hle : k ≤ Fintype.card α) :
    k ≤ (low G).card + M G * (sortedDegree G k - 2) := by
  let q := sortedDegree G k
  let S := univ.filter fun v => G.degree v ≤ q
  let H := S.filter fun v => 3 ≤ G.degree v
  have sub : S ⊆ low G ∪ H := by
    intro v hv
    by_cases h : 3 ≤ G.degree v
    · exact mem_union.mpr (Or.inr (mem_filter.mpr ⟨hv, h⟩))
    · exact mem_union.mpr (Or.inl (mem_filter.mpr ⟨mem_univ _, by omega⟩))
  have hc : H.card ≤ M G * (q - 2) := by
    rw [show q-2 = q+1-3 by omega]
    exact count_interval G 3 q (fun _ hv => ⟨(mem_filter.mp hv).2,
      (mem_filter.mp (mem_filter.mp hv).1).2⟩)
  exact (rank G k hk hle).trans ((card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left hc _)))

def loss (d : ℕ) : ℚ := p - gain d
def tail (d : ℕ) : ℚ := (d+10) * p ^ d

lemma loss_eq (d : ℕ) : loss d = tail d - tail (d+1) := by
  unfold loss gain tail p
  rw [pow_succ]
  push_cast
  ring

lemma loss_nonneg (d : ℕ) : 0 ≤ loss d := by
  have hh : loss d = (5/6 + (d : ℚ)/6) * (5/6)^d := by
    unfold loss gain p
    rw [pow_succ]
    ring
  rw [hh]
  positivity

lemma loss_sum {n : ℕ} (hn : 3 ≤ n) : ∑ d ∈ Ico 3 n, loss d ≤ 1625/216 := by
  have h : ∑ d ∈ Ico 3 n, (tail (d+1) - tail d) = tail n - tail 3 := by
    rw [sum_Ico_eq_sub _ hn, sum_range_sub, sum_range_sub]
    ring
  have h0 : 0 ≤ tail n := by unfold tail p; positivity
  have h3 : tail 3 = 1625/216 := by norm_num [tail,p]
  simp_rw [loss_eq]
  rw [sum_sub_distrib] at h ⊢
  linarith

omit [DecidableEq α] in
lemma highLoss (hn : 3 ≤ Fintype.card α) :
    ∑ v ∈ high G, loss (G.degree v) ≤ M G * (1625/216 : ℚ) := by
  have hm (v : α) (hv : v ∈ high G) : G.degree v ∈ Ico 3 (Fintype.card α) :=
    mem_Ico.mpr ⟨(mem_filter.mp hv).2, degree_lt_card_verts v⟩
  rw [← sum_fiberwise_of_maps_to hm]
  refine le_trans (b := ∑ d ∈ Ico 3 (Fintype.card α), M G * loss d) ?_ ?_
  · refine sum_le_sum fun d _ => ?_
    have hf : ((high G).filter fun v => G.degree v = d).card ≤ M G := by
      exact le_trans (card_le_card fun _ hv => mem_filter.mpr
        ⟨mem_univ _, (mem_filter.mp hv).2⟩) (frequency G d)
    rw [sum_congr rfl (fun v hv => congrArg loss (mem_filter.mp hv).2),
      sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hf) (loss_nonneg d)
  · rw [← mul_sum]
    exact mul_le_mul_of_nonneg_left (loss_sum hn) (by positivity)

lemma sampleBound (hn : 3 ≤ Fintype.card α) :
    216 * G.kDominationNumber 2 ≤ 36 * Fintype.card α + 1625 * M G + 216 * (low G).card := by
  have hl : ∑ v ∈ low G, loss (G.degree v) ≤ ((low G).card : ℚ) := by
    refine le_trans (b := ∑ _ ∈ low G, (1 : ℚ)) ?_ (by simp)
    refine sum_le_sum fun v hv => ?_
    have hd : G.degree v ≤ 2 := (mem_filter.mp hv).2
    interval_cases G.degree v <;> norm_num [loss, gain, p]
  have part : ∑ v, loss (G.degree v) =
      (∑ v ∈ low G, loss (G.degree v)) + ∑ v ∈ high G, loss (G.degree v) := by
    have hh := sum_filter_add_sum_filter_not univ (fun v => G.degree v ≤ 2)
      (fun v => loss (G.degree v))
    simpa [low, high, Nat.not_le, Nat.lt_iff_add_one_le] using hh.symm
  conv_lhs at part => simp only [loss, sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ]
  have h' := highLoss G hn
  have ha := sampling G
  unfold p at part
  have hq : 216 * (G.kDominationNumber 2 : ℚ) ≤
      36 * Fintype.card α + 1625 * M G + 216 * (low G).card := by linarith
  exact_mod_cast hq

lemma arithmetic {n m k q e g a : ℕ} (hm : 2 ≤ m)
    (hc : 2*g ≤ n + e) (hs : 216*g ≤ 36*n + 1625*m + 216*e)
    (hk : k ≤ e + m * (q - 2)) (hk' : k ≤ m*q)
    (hq : 0 < q) (hn : n ≤ 4*k + a)
    (h : (a = 0 ∧ (n < 8*m + 2*e ∨ q ≤ 2)) ∨ 1193*m + 54*a < 18*n) :
    g < m * (q+e) := by
  have he := Nat.mul_le_mul_right e hm
  rw [Nat.mul_add]
  by_cases hq1 : q = 1
  · subst q
    simp only [mul_one, show 1 - 2 = (0 : ℕ) by decide, mul_zero] at hk hk' ⊢
    omega
  by_cases hq2 : q = 2
  · subst q
    simp only [Nat.sub_self, mul_zero, Nat.mul_two] at hk hk' ⊢
    omega
  have heq : m * q = m * (q - 2) + 2*m := by
    conv_lhs => rw [show q = q - 2 + 2 by omega, Nat.mul_add, Nat.mul_comm m 2]
  omega

/-- A structural sufficient condition for any of the three quartile indices. -/
theorem rankCase (hc : G.Connected) (hn : 2 < Fintype.card α)
    (k a : ℕ) (hk : 0 < k) (hle : k ≤ Fintype.card α) (hq : Fintype.card α ≤ 4*k+a)
    (h : (a = 0 ∧ (Fintype.card α < 8 * M G + 2 * (low G).card ∨ sortedDegree G k ≤ 2))
      ∨ 1193 * M G + 54*a < 18 * Fintype.card α) :
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (sortedDegree G k + (low G).card) - 1 := by
  let : Nontrivial α := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  have hc' : 2 * G.kDominationNumber 2 ≤ Fintype.card α + (low G).card := by
    have he : (low G).card + (high G).card = Fintype.card α := by
      simpa [low, high, Nat.not_le, Nat.lt_iff_add_one_le] using
        card_filter_add_card_filter_not (s := univ) (fun v => G.degree v ≤ 2)
    have := cutBound G
    omega
  have hk' : k ≤ M G * sortedDegree G k := by
    refine le_trans (rank G k hk hle) ?_
    have h' := count_interval G (S := univ.filter fun v => G.degree v ≤ sortedDegree G k)
      1 (sortedDegree G k) (fun v hv =>
        ⟨hc.preconnected.degree_pos_of_nontrivial v, (mem_filter.mp hv).2⟩)
    simpa using h'
  have hp : 0 < sortedDegree G k := by
    by_contra! hsmall
    rw [Nat.eq_zero_of_le_zero hsmall, mul_zero] at hk'
    omega
  have hz := arithmetic (mode_ge_two G hc) hc' (sampleBound G hn)
    (degree_bound G k hk hle) hk' hp hq h
  have hz' : (G.kDominationNumber 2 : ℤ) <
      degreeSequenceMultiplicity G * (sortedDegree G k + (low G).card) := by exact_mod_cast hz
  omega

theorem ceilCase (hc : G.Connected) (hn : 2 < Fintype.card α)
    (h : Fintype.card α < 8 * M G + 2 * (low G).card ∨
      sortedDegree G ((Fintype.card α + 3) / 4) ≤ 2 ∨ 1193 * M G < 18 * Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G ((Fintype.card α + 3) / 4) + A2.card) - 1 := by
  exact rankCase G hc hn _ 0 (by omega) (by omega) (by omega) (by omega)

theorem divisibleCase (hc : G.Connected) (hn : 2 < Fintype.card α)
    (h4 : 4 ∣ Fintype.card α)
    (h : Fintype.card α < 8 * M G + 2 * (low G).card ∨
      sortedDegree G (Fintype.card α / 4) ≤ 2 ∨ 1193 * M G < 18 * Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤
      degreeSequenceMultiplicity G * (sortedDegree G (Fintype.card α / 4) + A2.card) - 1 := by
  exact rankCase G hc hn _ 0 (by omega) (by omega) (by omega) (by omega)

theorem floorCase (hc : G.Connected) (hn : 2 < Fintype.card α)
    (h : 1193 * M G + 162 < 18 * Fintype.card α) :
    let A2 := Finset.univ.filter fun v => G.degree v ≤ 2
    (G.kDominationNumber 2 : ℤ) ≤ degreeSequenceMultiplicity G *
      (sortedDegree G (max 1 (Fintype.card α / 4)) + A2.card) - 1 := by
  exact rankCase G hc hn _ 3 (by omega) (by omega) (by omega) (by omega)

#print axioms sampleBound
#print axioms rankCase
#print axioms divisibleCase
#print axioms ceilCase
#print axioms floorCase
end
end FC389a
