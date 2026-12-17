import FormalConjectures.WrittenOnTheWallII.GraphConjecture384b

/-! A Bernoulli bound for 2-domination and an order reduction for WOWII 384b. -/
open SimpleGraph Finset
namespace FC384b

noncomputable section

universe u
variable {α : Type u} [Fintype α] [DecidableEq α]

def p : ℚ := 5/8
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

lemma triangles_degree (v : α) : G.numTrianglesAtVertex v ≤ (G.degree v).choose 2 := by
  rw [← card_neighborFinset_eq_degree, ← card_powersetCard]
  refine card_le_card_of_injOn (fun s : Finset α => s.erase v) ?_ ?_
  · intro s hs
    obtain ⟨hc, hv⟩ := mem_filter.mp hs
    have h := mem_cliqueFinset_iff.mp hc
    apply mem_powersetCard.mpr
    refine ⟨?_, ?_⟩
    · intro w hw
      obtain ⟨hne, hw⟩ := mem_erase.mp hw
      exact (G.mem_neighborFinset v w).mpr (h.isClique hv hw hne.symm)
    · rw [card_erase_of_mem hv, h.card_eq]
  · intro s hs t ht he
    have h := congrArg (insert v) he
    exact (insert_erase (mem_filter.mp hs).2).symm.trans
      (h.trans (insert_erase (mem_filter.mp ht).2))

def T : Finset ℕ := univ.image (numTrianglesAtVertex G)
def atLeast (d : ℕ) : Finset α := univ.filter (fun v => d ≤ G.degree v)

lemma count_bound (d : ℕ) :
    (T G).card ≤ (atLeast G (d+1)).card + (d.choose 2 + 1) := by
  let S := (atLeast G (d+1)).image (numTrianglesAtVertex G)
  have sub : T G ⊆ S ∪ range (d.choose 2 + 1) := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    by_cases h : d+1 ≤ G.degree v
    · exact mem_union.mpr (.inl (mem_image_of_mem _ (mem_filter.mpr ⟨mem_univ _, h⟩)))
    · exact mem_union.mpr (.inr (mem_range.mpr (Nat.lt_succ_of_le
        ((triangles_degree G v).trans (Nat.choose_le_choose 2 (by omega))))))
  exact (card_le_card sub).trans ((card_union_le _ _).trans
    (Nat.add_le_add card_image_le (card_range _).le))

lemma gain_mono : Monotone gain := by
  refine monotone_nat_of_le_succ (fun d => ?_)
  have he : gain (d+1) - gain d = d * (1-p)^2 * p^d := by
    unfold gain
    push_cast
    ring
  apply sub_nonneg.mp
  rw [he]
  have hp : 0 ≤ p := by norm_num [p]
  positivity

def lower (d : ℕ) : ℚ := min (gain d) (gain 2 + 1/2)

def price (g : ℕ → ℚ) : ℚ := 46*g 11 - 2*g 2 - 2*g 3 - 3*g 4 - 4*g 5 - 5*g 6 -
  6*g 7 - 7*g 8 - 8*g 9 - 9*g 10

omit [DecidableEq α] in
lemma first_moment (g : ℕ → ℚ) (hg : Monotone g) (h0 : 0 ≤ g 0) :
    g 2 * (atLeast G 2).card ≤ ∑ v, g (min 2 (G.degree v)) := by
  have hh (v : α) : (if 2 ≤ G.degree v then g 2 else 0) ≤ g (min 2 (G.degree v)) := by
    split
    next h => rw [min_eq_left h]
    next h => exact h0.trans (hg (Nat.zero_le _))
  have hs := sum_le_sum (s := univ) (fun v _ => hh v)
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm] at hs
  exact hs

lemma step_cost (g : ℕ → ℚ) (hg : Monotone g) (d : ℕ) :
    (g (d+1)-g d) * ((T G).card - (d.choose 2 + 1 : ℚ)) ≤
      (∑ v, g (min (d+1) (G.degree v))) - ∑ v, g (min d (G.degree v)) := by
  have hm := sub_nonneg.mpr (hg (Nat.le_succ d))
  have hh (v : α) : g (min (d+1) (G.degree v)) - g (min d (G.degree v)) =
      if d+1 ≤ G.degree v then g (d+1) - g d else 0 := by
    split
    next h => rw [min_eq_left h, min_eq_left (by omega)]
    next h => rw [min_eq_right (by omega), min_eq_right (by omega), sub_self]
  rw [← sum_sub_distrib]
  simp_rw [hh]
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  refine mul_le_mul_of_nonneg_right (sub_le_iff_le_add.mpr ?_) hm
  exact_mod_cast count_bound G d

lemma cumulative (g : ℕ → ℚ) (hg : Monotone g) (h0 : 0 ≤ g 0) :
    g 2 * (atLeast G 2).card + (g 11-g 2)*(T G).card ≤
      (∑ v, g (G.degree v)) + price g := by
  have last : ∑ v, g (min 11 (G.degree v)) ≤ ∑ v, g (G.degree v) :=
    sum_le_sum (fun v _ => hg (min_le_right _ _))
  have h2 := step_cost G g hg 2
  have h3 := step_cost G g hg 3
  have h4 := step_cost G g hg 4
  have h5 := step_cost G g hg 5
  have h6 := step_cost G g hg 6
  have h7 := step_cost G g hg 7
  have h8 := step_cost G g hg 8
  have h9 := step_cost G g hg 9
  have h10 := step_cost G g hg 10
  norm_num [Nat.choose] at h2 h3 h4 h5 h6 h7 h8 h9 h10
  unfold price
  linarith [first_moment G g hg h0]

theorem weighted_bound :
    45/512 * ((atLeast G 2).card : ℚ) + (T G).card/2 + G.kDominationNumber 2 ≤
      (Fintype.card α : ℚ) + 39908258595/8589934592 + 1/2 := by
  have hm : Monotone lower := fun _ _ hab => min_le_min (gain_mono hab) le_rfl
  have hs := cumulative G lower hm (by norm_num [lower, gain, p])
  have ht : (∑ v, lower (G.degree v)) + G.kDominationNumber 2 ≤ (Fintype.card α : ℚ) :=
    le_trans (add_le_add_left (sum_le_sum (fun v _ => min_le_left _ _)) _) (sampling G)
  have he : price lower = 39908258595/8589934592 + 1/2 := by
    norm_num [price, lower, gain, p]
  rw [he, show lower 11 - lower 2 = 1/2 by norm_num [lower, gain, p],
      show lower 2 = 45/512 by norm_num [lower, gain, p]] at hs
  linarith

def fails : Prop :=
  ¬ (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - (T G).card / 2⌋

lemma fails_iff : fails G ↔ 2 * Fintype.card α < 2 * G.kDominationNumber 2 + (T G).card := by
  unfold fails
  rw [Int.le_floor, not_le]
  push_cast
  norm_cast
  have h : (Fintype.card α : ℝ) - (T G).card / 2 < G.kDominationNumber 2 ↔
      2 * (Fintype.card α : ℝ) < 2 * (G.kDominationNumber 2 : ℝ) + (T G).card := by
    constructor <;> intro ha <;> linarith
  rw [h]
  norm_cast

theorem few_nonleaves (bad : fails G) : (atLeast G 2).card ≤ 52 := by
  have h : 2 * (Fintype.card α : ℚ) + 1 ≤ 2 * (G.kDominationNumber 2 : ℚ) + (T G).card := by
    exact_mod_cast Nat.succ_le_of_lt ((fails_iff G).mp bad)
  by_contra hb
  have hc : 53 ≤ ((atLeast G 2).card : ℚ) := by
    exact_mod_cast (show 53 ≤ (atLeast G 2).card by omega)
  linarith [weighted_bound G]

lemma few_triangles {v : α} (hv : v ∉ atLeast G 2) : G.numTrianglesAtVertex v = 0 := by
  have hd : G.degree v ≤ 1 := by
    simp [atLeast] at hv
    omega
  have hu := (triangles_degree G v).trans (Nat.choose_le_choose 2 hd)
  exact Nat.eq_zero_of_le_zero hu

lemma triangles_induce (S : Finset α) (hS : atLeast G 2 ⊆ S) (v : S) :
    (G.induce (↑S : Set α)).numTrianglesAtVertex v = G.numTrianglesAtVertex v := by
  let e : (↑S : Set α) ↪ α := Function.Embedding.subtype _
  unfold numTrianglesAtVertex
  refine card_bij (fun s _ => s.map e) ?_ ?_ ?_
  · intro s hs
    obtain ⟨hc, hv⟩ := mem_filter.mp hs
    exact mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ((G.isNClique_induce_iff _ _ 3).mp
      (mem_cliqueFinset_iff.mp hc)), mem_map.mpr ⟨v, hv, rfl⟩⟩
  · intro s hs t ht he
    exact map_injective e he
  · intro t ht
    obtain ⟨hc, hv⟩ := mem_filter.mp ht
    have hs (w : α) (hw : w ∈ t) : w ∈ S := by
      apply hS
      by_contra hb
      have hh : 0 < G.numTrianglesAtVertex w := card_pos.mpr ⟨t, mem_filter.mpr ⟨hc, hw⟩⟩
      exact hh.ne' (few_triangles G hb)
    let s := t.subtype fun x => x ∈ S
    have he : s.map e = t := by
      exact (subtype_map (fun x => x ∈ S)).trans (filter_eq_self.mpr hs)
    refine ⟨s, mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, ?_⟩, he⟩
    · rw [G.isNClique_induce_iff]
      exact he.symm ▸ (mem_cliqueFinset_iff.mp hc)
    · simpa [s] using hv

lemma kdom_induce (S : Finset α) :
    G.kDominationNumber 2 + Fintype.card S ≤
      (G.induce (↑S : Set α)).kDominationNumber 2 + Fintype.card α := by
  let H := G.induce (↑S : Set α)
  let e : (↑S : Set α) ↪ α := Function.Embedding.subtype _
  have hx : {k | ∃ D : Finset S, H.IsKDominating 2 D ∧ D.card = k}.Nonempty :=
    ⟨_, univ, by simp [IsKDominating], rfl⟩
  obtain ⟨D, hd, he⟩ := Nat.sInf_mem hx
  change D.card = H.kDominationNumber 2 at he
  let E := D.map e ∪ (univ \ S)
  have he' : G.IsKDominating 2 E := by
    intro w hw
    have hs : w ∈ S := by
      by_contra h
      exact hw (mem_union.mpr (.inr (mem_sdiff.mpr ⟨mem_univ _, h⟩)))
    let v : S := ⟨w, hs⟩
    have hv : v ∉ D := fun h => hw (mem_union.mpr (.inl (mem_map.mpr ⟨v, h, rfl⟩)))
    refine (hd v hv).trans (card_le_card_of_injOn e ?_ e.injective.injOn)
    intro y hy
    obtain ⟨hy, ha⟩ := mem_filter.mp hy
    exact mem_filter.mpr ⟨mem_union.mpr (.inl (mem_map.mpr ⟨y, hy, rfl⟩)), ha⟩
  have h := (G.kDominationNumber_le_of_isKDominating he').trans (card_union_le _ _)
  rw [card_map, he] at h
  have ha := card_sdiff_add_card_eq_card (subset_univ S)
  rw [card_univ] at ha
  change _ ≤ H.kDominationNumber 2 + _
  rw [Fintype.card_coe]
  omega


/- Fixed-size samples give an improvement for small orders. -/

def selected (R : Finset α) (v : α) : Bool := decide (v ∉ R)

lemma uniform_event (r : ℕ) (S : Finset α) :
    ∑ R ∈ univ.powersetCard r, event S (selected R) =
      ((Fintype.card α - S.card).choose r : ℚ) := by
  have he : (univ.powersetCard r).filter (fun R => ∀ x ∈ S, selected R x = true) =
      (univ \ S).powersetCard r := by
    ext R
    simp only [mem_filter, mem_powersetCard, subset_univ, true_and, selected,
      decide_eq_true_eq]
    constructor
    · rintro ⟨hr, h⟩
      exact ⟨fun x hx => mem_sdiff.mpr ⟨mem_univ _, fun hs => h x hs hx⟩, hr⟩
    · rintro ⟨h, hr⟩
      exact ⟨hr, fun x hs hx => (mem_sdiff.mp (h hx)).2 hs⟩
  unfold event
  rw [sum_boole, he, card_powersetCard, card_sdiff_of_subset (subset_univ _), card_univ]

def fixed (n r d : ℕ) : ℚ :=
  (n-1).choose r + ((d : ℚ)-1) * (n-(d+1)).choose r - d * (n-d).choose r

lemma uniform_term (r : ℕ) (v : α) :
    ∑ R ∈ univ.powersetCard r, term G v (selected R) =
      fixed (Fintype.card α) r (G.degree v) := by
  have cardinal : (insert v (G.neighborFinset v)).card = G.degree v + 1 := by simp
  have ca (w : α) (hw : w ∈ G.neighborFinset v) :
      (insert v ((G.neighborFinset v).erase w)).card = G.degree v := by
    rw [card_insert_of_notMem (by simp), card_erase_add_one hw, card_neighborFinset_eq_degree]
  unfold term
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, uniform_event, uniform_event, sum_comm]
  simp_rw [uniform_event]
  rw [sum_congr rfl (fun w hw =>
    congrArg (fun d => ((Fintype.card α - d).choose r : ℚ)) (ca w hw))]
  simp [fixed, cardinal]

theorem fixed_sampling (r : ℕ) :
    (∑ v, fixed (Fintype.card α) r (G.degree v)) ≤
      (Fintype.card α).choose r * ((Fintype.card α : ℚ) - G.kDominationNumber 2) := by
  have hh (R : Finset α) :
      (∑ v, term G v (selected R)) ≤ (Fintype.card α : ℚ) - G.kDominationNumber 2 := by
    refine (sum_le_sum fun v _ => term_le G v (selected R)).trans ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    simp only [filter_mem_eq_inter, univ_inter]
    apply le_sub_iff_add_le.mpr
    exact_mod_cast free_le G (selected R)
  have h := sum_le_sum (s := univ.powersetCard r) (fun R _ => hh R)
  rw [sum_comm, sum_const, card_powersetCard, card_univ, nsmul_eq_mul] at h
  simp_rw [uniform_term] at h
  exact h

lemma fixed_mono (n r : ℕ) : Monotone (fixed n (r+2)) := by
  refine monotone_nat_of_le_succ (fun d => ?_)
  have hc : ((n-(d+1)).choose (r+2) : ℚ) * 2 ≤
      (n-d).choose (r+2) + ((n-(d+2)).choose (r+2) : ℚ) := by
    by_cases h : d+2 ≤ n
    · let k := n-(d+2)
      rw [show n-d = k+1+1 by omega, show n-(d+1) = k+1 by omega]
      rw [Nat.choose_succ_succ (k+1), Nat.choose_succ_succ k (r+1),
        Nat.choose_succ_succ k r]
      push_cast
      linarith [Nat.cast_nonneg (α := ℚ) (k.choose r)]
    · rw [show n-(d+1) = 0 by omega, Nat.choose_zero_succ]
      simp
      positivity
  unfold fixed
  push_cast
  linarith [mul_le_mul_of_nonneg_left hc (Nat.cast_nonneg d)]

def limit (n r : ℕ) : ℚ := fixed n r 2 + (n.choose r : ℚ)/2
def capped (n r d : ℕ) : ℚ := min (fixed n r d) (limit n r)

def goodParams (n r : ℕ) : Prop :=
  limit n r ≤ fixed n r 11 ∧
  price (capped n r) < fixed n r 2 * ((n : ℚ)-1) + (n.choose r : ℚ)/2

set_option maxHeartbeats 3000000 in
lemma params (n : ℕ) (hl : 46 ≤ n) (hu : n ≤ 53) : ∃ r, goodParams n (r+2) := by
  refine ⟨if n ≤ 51 then 16 else 17, ?_⟩
  unfold goodParams price capped limit fixed
  simp only [Nat.choose_eq_descFactorial_div_factorial]
  interval_cases n <;> decide +kernel

theorem two_low (bad : fails G) (hl : 46 ≤ Fintype.card α) (hu : Fintype.card α ≤ 53) :
    (atLeast G 2).card + 2 ≤ Fintype.card α := by
  let n := Fintype.card α
  obtain ⟨r, hr⟩ := params n hl hu
  let C : ℚ := n.choose (r+2)
  have hc : 0 ≤ C := Nat.cast_nonneg _
  have hm := fixed_mono n r
  have hz : fixed n (r+2) 0 = 0 := by simp [fixed]
  have hg : Monotone (capped n (r+2)) := fun _ _ hab => min_le_min (hm hab) le_rfl
  have h2 : capped n (r+2) 2 = fixed n (r+2) 2 := min_eq_left (le_add_of_nonneg_right
    (div_nonneg hc (by norm_num)))
  have hp : 0 ≤ fixed n (r+2) 2 := hz.symm.le.trans (hm (by decide : 0 ≤ 2))
  have h0 : 0 ≤ capped n (r+2) 0 :=
    le_min hz.ge (add_nonneg hp (div_nonneg hc (by norm_num)))
  have h11 : capped n (r+2) 11 - capped n (r+2) 2 = C/2 := by
    rw [h2, show capped n (r+2) 11 = limit n (r+2) from min_eq_right hr.1]
    unfold limit
    dsimp [C]
    ring
  have ha := cumulative G _ hg h0
  rw [h11, h2] at ha
  have hb : ∑ v, capped n (r+2) (G.degree v) ≤ C * ((n : ℚ) - G.kDominationNumber 2) :=
    (sum_le_sum (fun v _ => min_le_left _ _)).trans (fixed_sampling G _)
  have hd : 2 * (n : ℚ) + 1 ≤ 2 * (G.kDominationNumber 2 : ℚ) + (T G).card := by
    exact_mod_cast Nat.succ_le_of_lt ((fails_iff G).mp bad)
  by_contra ht
  have ht' : (n : ℚ)-1 ≤ (atLeast G 2).card := by
    apply sub_le_iff_le_add.mpr
    exact_mod_cast (show n ≤ (atLeast G 2).card + 1 by omega)
  have hprice : price (capped n (r+2)) < fixed n (r+2) 2 * ((n : ℚ)-1) + C/2 := hr.2
  linarith only [ha, hb, mul_le_mul_of_nonneg_left hd hc, hprice,
    mul_le_mul_of_nonneg_left ht' hp]

lemma shrink (h : G.Connected) (hn : 3 < Fintype.card α) (bad : fails G)
    (hh : (atLeast G 2).card + 2 ≤ Fintype.card α) :
    ∃ S : Finset α, 2 < Fintype.card S ∧ Fintype.card S < Fintype.card α ∧
      (G.induce (↑S : Set α)).Connected ∧ fails (G.induce (↑S : Set α)) := by
  have h52 := few_nonleaves G bad
  have hu : (atLeast G 2).card ≤ Fintype.card α := card_le_univ _
  obtain ⟨S, hS, _, hm⟩ := exists_subsuperset_card_eq (subset_univ (atLeast G 2))
    (show (atLeast G 2).card ≤ min (Fintype.card α - 1) 53 by omega)
    (by rw [card_univ]; omega)
  have hsc : Fintype.card S = min (Fintype.card α - 1) 53 := (Fintype.card_coe _).trans hm
  refine ⟨S, by omega, by omega, ?_, ?_⟩
  · rw [connected_iff]
    have hp : 0 < Fintype.card S := by omega
    refine ⟨h.preconnected.induce_of_degree_eq_one ?_, Fintype.card_pos_iff.mp hp⟩
    intro v hv x hx y hy
    have hv' : v ∉ atLeast G 2 := fun ha => hv (hS ha)
    simp [atLeast] at hv'
    have hc : (G.neighborFinset v).card ≤ 1 := by rw [card_neighborFinset_eq_degree]; omega
    exact card_le_one.mp hc _ ((G.mem_neighborFinset _ _).mpr hx)
      _ ((G.mem_neighborFinset _ _).mpr hy)
  · let H := G.induce (↑S : Set α)
    have hsub : T G ⊆ T H := by
      intro k hk
      obtain ⟨v, _, rfl⟩ := mem_image.mp hk
      by_cases hv : v ∈ S
      · exact mem_image.mpr ⟨⟨v, hv⟩, mem_univ _, triangles_induce G S hS ⟨v, hv⟩⟩
      · have hlt : S.card < Fintype.card α := by
          rw [← card_univ]
          exact card_lt_card (ssubset_iff_of_subset (subset_univ _)
            |>.mpr ⟨v, mem_univ _, hv⟩)
        obtain ⟨w, hw, hw'⟩ := exists_mem_notMem_of_card_lt_card
          (show (atLeast G 2).card < S.card by omega)
        exact mem_image.mpr ⟨⟨w, hw⟩, mem_univ _, (triangles_induce G S hS ⟨w, hw⟩).trans
          ((few_triangles G hw').trans (few_triangles G (fun ha => hv (hS ha))).symm)⟩
    rw [fails_iff] at bad ⊢
    have hk := kdom_induce G S
    have ht := card_le_card hsub
    change (T G).card ≤ (T (G.induce (↑S : Set α))).card at ht
    change 2 * Fintype.card S < _
    omega

/-- Every counterexample contains a connected induced counterexample of order at most 45. -/
theorem order_reduction {α : Type u} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (h : G.Connected) (hn : 2 < Fintype.card α) (bad : fails G) :
    ∃ (β : Type u) (_ : Fintype β) (_ : DecidableEq β) (H : SimpleGraph β)
      (_ : DecidableRel H.Adj), 2 < Fintype.card β ∧ Fintype.card β ≤ 45 ∧
      H.Connected ∧ fails H ∧ Nonempty (H ↪g G) := by
  by_cases hs : Fintype.card α ≤ 45
  · exact ⟨α, inferInstance, inferInstance, G, inferInstance, hn, hs, h, bad, ⟨.refl⟩⟩
  have hh : (atLeast G 2).card + 2 ≤ Fintype.card α := by
    by_cases hu : Fintype.card α ≤ 53
    · exact two_low G bad (by omega) hu
    · have h52 := few_nonleaves G bad
      omega
  obtain ⟨S, hlo, hlt, hconn, hf⟩ := shrink G h (by omega) bad hh
  obtain ⟨β, ft, de, H, dr, hb, hu, hc, hbad, ⟨i⟩⟩ :=
    order_reduction (G.induce (↑S : Set α)) hconn hlo hf
  exact ⟨β, ft, de, H, dr, hb, hu, hc, hbad, ⟨(SimpleGraph.Embedding.induce _).comp i⟩⟩
termination_by Fintype.card α
decreasing_by exact hlt

section Transport
variable {β : Type*} [Fintype β] [DecidableEq β] {H : SimpleGraph β} [DecidableRel H.Adj]

lemma triangle_le (e : G ≃g H) (v : α) :
    G.numTrianglesAtVertex v ≤ H.numTrianglesAtVertex (e v) := by
  let f := e.toEquiv.toEmbedding
  unfold numTrianglesAtVertex
  refine card_le_card_of_injOn (Finset.map f) ?_ (Finset.map_injective f).injOn
  intro s hs
  obtain ⟨hc, hv⟩ := mem_filter.mp hs
  refine mem_filter.mpr ⟨mem_cliqueFinset_iff.mpr ?_, mem_map.mpr ⟨v,hv,rfl⟩⟩
  have ht := mem_cliqueFinset_iff.mp hc
  refine ⟨?_, by rw [card_map, ht.card_eq]⟩
  intro a ha b hb hn
  obtain ⟨x, hx, rfl⟩ := mem_map.mp (show a ∈ s.map f from ha)
  obtain ⟨y, hy, rfl⟩ := mem_map.mp (show b ∈ s.map f from hb)
  exact e.map_rel_iff.mpr (ht.isClique hx hy (fun he => hn (congrArg f he)))

lemma transport (e : G ≃g H) (bad : fails G) : fails H := by
  have hsub : T G ⊆ T H := by
    intro k hk
    obtain ⟨v, _, rfl⟩ := mem_image.mp hk
    refine mem_image.mpr ⟨e v, mem_univ _, le_antisymm ?_ (triangle_le G e v)⟩
    simpa using triangle_le H e.symm (e v)
  have hk : G.kDominationNumber 2 ≤ H.kDominationNumber 2 := by
    have hex : {k | ∃ D : Finset β, H.IsKDominating 2 D ∧ D.card = k}.Nonempty :=
      ⟨_, univ, by simp [IsKDominating], rfl⟩
    obtain ⟨D, hD, he⟩ := Nat.sInf_mem hex
    change D.card = H.kDominationNumber 2 at he
    let f := e.symm.toEquiv.toEmbedding
    have hd : G.IsKDominating 2 (D.map f) := by
      intro v hv
      have hv' : e v ∉ D := fun hh => hv (mem_map.mpr ⟨e v, hh, e.symm_apply_apply v⟩)
      refine (hD (e v) hv').trans (card_le_card_of_injOn f ?_ f.injective.injOn)
      intro y hy
      obtain ⟨hy, ha⟩ := mem_filter.mp hy
      refine mem_filter.mpr ⟨mem_map.mpr ⟨y,hy,rfl⟩, ?_⟩
      change G.Adj v (e.symm y)
      apply e.map_rel_iff.mp
      simpa using ha
    simpa only [card_map, he] using G.kDominationNumber_le_of_isKDominating hd
  have ht := card_le_card hsub
  have hn := Fintype.card_congr e.toEquiv
  rw [fails_iff] at bad ⊢
  omega
end Transport

/-- Only graphs on explicitly labelled vertex sets of sizes 3 through 45 are needed. -/
def finiteClaim : Prop :=
  ∀ n : Fin 46, 2 < n.val → ∀ (H : SimpleGraph (Fin n.val)) [DecidableRel H.Adj],
    H.Connected → ¬ fails H

theorem of_finite (small : finiteClaim) {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected) (hn : 2 < Fintype.card V) :
    let T := Finset.univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card V : ℝ) - T.card / 2⌋ := by
  by_contra hb
  obtain ⟨W, ft, de, H, dr, hlo, hhi, hc, hbad, _⟩ := order_reduction G h hn hb
  let f := (Fintype.equivFin W).symm
  let e := (SimpleGraph.Iso.comap f H).symm
  exact small ⟨Fintype.card W, by omega⟩ hlo (H.comap f)
    (e.connected_iff.mp hc) (transport H e hbad)

end
end FC384b

#print axioms FC384b.sampling
#print axioms FC384b.weighted_bound
#print axioms FC384b.few_nonleaves
#print axioms FC384b.fixed_sampling
#print axioms FC384b.two_low
#print axioms FC384b.order_reduction
#print axioms FC384b.transport
#print axioms FC384b.of_finite
