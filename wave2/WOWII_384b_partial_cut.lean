import FormalConjectures.WrittenOnTheWallII.GraphConjecture384b

/-! Partial assignments for maximum cuts and WOWII 384b.
The sets B true and B false may overlap. The vertices in each B c can be discarded
simultaneously with all free vertices receiving color c. A private cut potential
allows vertices outside both B's to count as permanent support for both colors.
-/
open SimpleGraph Finset
namespace Paint384b

variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
  [DecidableRel G.Adj] (X : Finset α) (B : Bool → Finset α)

def crosses (f : α → Bool) (x y : α) : ℕ :=
  if G.Adj x y ∧ f x ≠ f y then 1 else 0

def score (f : α → Bool) : ℕ :=
  ∑ x ∈ X, ∑ y ∈ X, crosses G f x y

omit [Fintype α] in
lemma peel (f : α → Bool) (v : α) (hv : v ∈ X) :
    score G X f = 2 * (∑ y ∈ X, crosses G f v y) +
      ∑ x ∈ X.erase v, ∑ y ∈ X.erase v, crosses G f x y := by
  have symmetry (x : α) : crosses G f x v = crosses G f v x := by
    simp [crosses, adj_comm, ne_comm]
  have column (x : α) :
      ∑ y ∈ X, crosses G f x y = crosses G f v x + ∑ y ∈ X.erase v, crosses G f x y := by
    rw [← symmetry x]
    exact (add_sum_erase X _ hv).symm
  have hr : ∑ x ∈ X.erase v, crosses G f v x = ∑ x ∈ X, crosses G f v x :=
    sum_erase X (by simp [crosses])
  unfold score
  rw [← add_sum_erase X (fun x => ∑ y ∈ X, crosses G f x y) hv]
  conv_lhs =>
    rhs
    arg 2
    ext x
    rw [column x]
  rw [sum_add_distrib, hr]
  omega

def flipAt (f : α → Bool) (v x : α) : Bool := if x = v then !(f x) else f x

def outside (v : α) (c : Bool) : ℕ := ((G.neighborFinset v \ X) \ B c).card

def potential (f : α → Bool) : ℕ := score G X f + 2 * ∑ v ∈ X, outside G X B v (f v)

def hits (f : α → Bool) (v : α) : ℕ :=
  ∑ y ∈ X, crosses G f v y

lemma optimal (f : α → Bool) (v : α) (hv : v ∈ X)
    (h : potential G X B (flipAt f v) ≤ potential G X B f) :
    (X.filter (G.Adj v)).card + outside G X B v true + outside G X B v false ≤
      2 * (hits G X f v + outside G X B v (f v)) := by
  have he : (∑ x ∈ X.erase v, ∑ y ∈ X.erase v, crosses G (flipAt f v) x y) =
      ∑ x ∈ X.erase v, ∑ y ∈ X.erase v, crosses G f x y := by
    refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => ?_
    simp only [crosses, flipAt, (mem_erase.mp hx).1, (mem_erase.mp hy).1, ↓reduceIte]
  have hf : (∑ y ∈ X, crosses G f v y) + (∑ y ∈ X, crosses G (flipAt f v) v y) =
      (X.filter (G.Adj v)).card := by
    rw [← sum_add_distrib, card_filter]
    refine sum_congr rfl fun y _ => ?_
    by_cases ha : G.Adj v y
    · have hne := ha.ne.symm
      simp only [crosses, flipAt, hne, ha, ↓reduceIte, true_and]
      cases f v <;> cases f y <;> decide
    · simp [crosses, ha]
  have hup : (∑ x ∈ X.erase v, outside G X B x (flipAt f v x)) =
      ∑ x ∈ X.erase v, outside G X B x (f x) := by
    refine sum_congr rfl fun x hx => ?_
    simp [flipAt, (mem_erase.mp hx).1]
  have hvb : outside G X B v (flipAt f v v) + outside G X B v (f v) =
      outside G X B v true + outside G X B v false := by
    simp only [flipAt, ↓reduceIte]
    cases f v <;> simp [add_comm]
  unfold hits
  unfold potential at h
  rw [peel G X _ _ hv, peel G X f _ hv, he,
      ← add_sum_erase X (fun x => outside G X B x (flipAt f v x)) hv,
      ← add_sum_erase X (fun x => outside G X B x (f x)) hv, hup] at h
  omega

def discarded (f : α → Bool) (c : Bool) : Finset α := B c ∪ X.filter fun x => f x = c

def admissible : Prop :=
  (∀ c, Disjoint X (B c)) ∧
  (∀ c, ∀ v ∈ B c, 2 ≤ outside G X B v c) ∧
  (∀ v ∈ X, 3 ≤ (X.filter (G.Adj v)).card + outside G X B v true + outside G X B v false)

lemma discard_bound (h : admissible G X B) (f : α → Bool)
    (hf : ∀ g, potential G X B g ≤ potential G X B f) (c : Bool) :
    G.kDominationNumber 2 + (B c).card + (X.filter fun x => f x = c).card ≤
      Fintype.card α := by
  let D := univ \ discarded X B f c
  have ext (v : α) : (G.neighborFinset v \ X) \ B c ⊆ D.filter (G.Adj v) := by
    intro w hw
    obtain ⟨hw, hb⟩ := mem_sdiff.mp hw
    obtain ⟨ha, hx⟩ := mem_sdiff.mp hw
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [discarded, hb, hx]⟩,
      (G.mem_neighborFinset _ _).mp ha⟩
  have hD : G.IsKDominating 2 D := by
    intro v hv
    have hs : v ∈ discarded X B f c := by simpa [D] using hv
    rcases mem_union.mp hs with hb | hx
    · exact (h.2.1 c v hb).trans (card_le_card (ext v))
    obtain ⟨hx, hc⟩ := mem_filter.mp hx
    have ht := optimal G X B f v hx (hf _)
    have hv3 := h.2.2 v hx
    rw [hc] at ht
    have hl : 2 ≤ hits G X f v + outside G X B v c := by omega
    let I := X.filter fun w => G.Adj v w ∧ f v ≠ f w
    have hi : I ⊆ D.filter (G.Adj v) := by
      intro w hw
      obtain ⟨hw, ha, hne⟩ := mem_filter.mp hw
      have hb := disjoint_left.mp (h.1 c) hw
      refine mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, ?_⟩, ha⟩
      intro hs
      exact hne (hc.trans (mem_filter.mp ((mem_union.mp hs).resolve_left hb)).2.symm)
    have hd : Disjoint I ((G.neighborFinset v \ X) \ B c) := by
      exact disjoint_left.mpr fun _ h1 h2 =>
        (mem_sdiff.mp (mem_sdiff.mp h2).1).2 (mem_filter.mp h1).1
    have he : hits G X f v = I.card := (card_filter _ _).symm
    rw [he, outside, ← card_union_of_disjoint hd] at hl
    exact hl.trans (card_le_card (union_subset hi (ext v)))
  have ht := G.kDominationNumber_le_of_isKDominating hD
  have he : D.card + (discarded X B f c).card = Fintype.card α := by
    rw [← card_univ]
    exact card_sdiff_add_card_eq_card (subset_univ _)
  rw [discarded, card_union_of_disjoint
    (disjoint_of_subset_right (filter_subset _ _) (h.1 c).symm)] at he
  omega

theorem partial_cut (h : admissible G X B) :
    2 * G.kDominationNumber 2 + X.card + (B true).card + (B false).card ≤
      2 * Fintype.card α := by
  obtain ⟨f, _, hf⟩ := univ.exists_max_image (potential G X B) univ_nonempty
  have ht := discard_bound G X B h f (fun g => hf _ (mem_univ g)) true
  have hf' := discard_bound G X B h f (fun g => hf _ (mem_univ g)) false
  have he := card_filter_add_card_filter_not (s := X) (fun v => f v = true)
  simp only [Bool.not_eq_true] at he
  omega

def high : Finset α := univ.filter (fun v => 3 ≤ G.degree v)
noncomputable def counts : Finset ℕ := univ.image (numTrianglesAtVertex G)

lemma sufficient (q : 2 * G.kDominationNumber 2 + (counts G).card ≤ 2 * Fintype.card α) :
    let T := univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  change _ ≤ ⌊(Fintype.card α : ℝ) - (counts G).card / 2⌋
  rw [Int.le_floor]
  push_cast
  have hr : 2 * (G.kDominationNumber 2 : ℝ) + (counts G).card ≤
      2 * Fintype.card α := by exact_mod_cast q
  linarith

lemma admissible_of_support
    (hd : ∀ c, Disjoint X (B c))
    (hf : ∀ c, ∀ v ∈ B c, 2 ≤ outside G X B v c)
    (hx : ∀ v ∈ X, 3 ≤ (G.neighborFinset v \ (B true ∩ B false)).card) :
    admissible G X B := by
  refine ⟨hd, hf, fun v hv => (hx v hv).trans ?_⟩
  let I := X.filter (G.Adj v)
  let A (c : Bool) := (G.neighborFinset v \ X) \ B c
  have hs : G.neighborFinset v \ (B true ∩ B false) ⊆ I ∪ A true ∪ A false := by
    intro w hw
    obtain ⟨hw, hnb⟩ := mem_sdiff.mp hw
    by_cases h : w ∈ X
    · exact mem_union.mpr (.inl (mem_union.mpr (.inl
        (mem_filter.mpr ⟨h, (G.mem_neighborFinset _ _).mp hw⟩))))
    have he := mem_sdiff.mpr ⟨hw, h⟩
    by_cases hb : w ∈ B true
    · exact mem_union.mpr (.inr (mem_sdiff.mpr ⟨he, fun hc => hnb (mem_inter.mpr ⟨hb, hc⟩)⟩))
    · exact mem_union.mpr (.inl (mem_union.mpr (.inr (mem_sdiff.mpr ⟨he, hb⟩))))
  exact (card_le_card hs).trans ((card_union_le _ _).trans
    (Nat.add_le_add_right (card_union_le _ _) _))

/-- The two shores P and Q give each other support. Vertices in Z are discarded on
both sides. Other high vertices only need three neighbors outside Z. -/
theorem overlap (P Q Z : Finset α)
    (hpq : Disjoint P Q) (hpz : Disjoint P Z) (hqz : Disjoint Q Z)
    (hP : ∀ v ∈ P ∪ Z, 2 ≤ (Q.filter (G.Adj v)).card)
    (hQ : ∀ v ∈ Q ∪ Z, 2 ≤ (P.filter (G.Adj v)).card)
    (hX : ∀ v ∈ high G \ (P ∪ Q ∪ Z), 3 ≤ (G.neighborFinset v \ Z).card) :
    2 * G.kDominationNumber 2 + (high G ∪ (P ∪ Q ∪ Z)).card + Z.card ≤
      2 * Fintype.card α := by
  let U := P ∪ Q ∪ Z
  let Y := high G \ U
  let C (c : Bool) := if c then P ∪ Z else Q ∪ Z
  have csub (c : Bool) : C c ⊆ U := by
    intro v hv
    cases c <;> simp [C, U] at * <;> tauto
  have hdis (c : Bool) : Disjoint Y (C c) :=
    disjoint_left.mpr fun _ hy hc => (mem_sdiff.mp hy).2 (csub _ hc)
  have hc : C true ∩ C false = Z := by
    ext x
    have hx : x ∈ P → x ∉ Q := fun h => disjoint_left.mp hpq h
    simp [C]
    tauto
  have he (c : Bool) : Disjoint (C (!c) \ Z) (C c) := by
    refine disjoint_left.mpr fun x hx h => (mem_sdiff.mp hx).2 ?_
    rw [← hc]
    cases c
    · exact mem_inter.mpr ⟨(mem_sdiff.mp hx).1, h⟩
    · exact mem_inter.mpr ⟨h, (mem_sdiff.mp hx).1⟩
  have hf (c : Bool) (v : α) (hv : v ∈ C c) : 2 ≤ outside G Y C v c := by
    have hu : 2 ≤ ((C (!c) \ Z).filter (G.Adj v)).card := by
      cases c
      · have hh : C true \ Z = P := by
          ext x
          have hx : x ∈ P → x ∉ Z := fun h => disjoint_left.mp hpz h
          simp [C]; tauto
        exact hh.symm ▸ hQ v hv
      · have hh : C false \ Z = Q := by
          ext x
          have hx : x ∈ Q → x ∉ Z := fun h => disjoint_left.mp hqz h
          simp [C]; tauto
        exact hh.symm ▸ hP v hv
    refine hu.trans (card_le_card ?_)
    intro w hw
    obtain ⟨hw, ha⟩ := mem_filter.mp hw
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨(G.mem_neighborFinset _ _).mpr ha,
      disjoint_right.mp (hdis _) (mem_sdiff.mp hw).1⟩, disjoint_left.mp (he c) hw⟩
  have ha := partial_cut G Y C (admissible_of_support G Y C hdis hf (by
    rw [hc]
    exact hX))
  have he1 : (C true).card = P.card + Z.card := card_union_of_disjoint hpz
  have he2 : (C false).card = Q.card + Z.card := card_union_of_disjoint hqz
  have he3 : U.card = P.card + Q.card + Z.card := by
    unfold U
    rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨hpz, hqz⟩), card_union_of_disjoint hpq]
  have he4 : Y.card + U.card = (high G ∪ U).card := by
    rw [← card_union_of_disjoint (show Disjoint Y U from sdiff_disjoint),
      show Y ∪ U = high G ∪ U from sdiff_union_self_eq_union]
  change 2 * _ + (high G ∪ U).card + Z.card ≤ _
  omega

lemma lowTriangles (v : α) (h : G.degree v ≤ 2) : G.numTrianglesAtVertex v ≤ 1 := by
  let S := insert v (G.neighborFinset v)
  have he (K : Finset α) (hk : K ∈ G.cliqueFinset 3) (hv : v ∈ K) : K = S := by
    have hc := mem_cliqueFinset_iff.mp hk
    apply eq_of_subset_of_card_le
    · intro w hw
      by_cases hwv : w = v
      · exact mem_insert.mpr (.inl hwv)
      · exact mem_insert.mpr (.inr ((G.mem_neighborFinset _ _).mpr
          (hc.isClique hv hw (Ne.symm hwv))))
    · have hh : S.card ≤ G.degree v + 1 := card_insert_le _ _
      rw [hc.card_eq]
      omega
  apply card_le_one.mpr
  intro K hk L hl
  obtain ⟨hk, hv⟩ := mem_filter.mp hk
  obtain ⟨hl, hw⟩ := mem_filter.mp hl
  exact (he K hk hv).trans (he L hl hw).symm

lemma countBound : (counts G).card ≤ (high G).card + 2 := by
  let U := (high G).image (numTrianglesAtVertex G)
  have sub : counts G ⊆ insert 0 (insert 1 U) := by
    intro x hx
    obtain ⟨v, _, rfl⟩ := mem_image.mp hx
    by_cases h : 3 ≤ G.degree v
    · have hv : v ∈ high G := mem_filter.mpr ⟨mem_univ _, h⟩
      exact mem_insert.mpr (.inr (mem_insert.mpr (.inr (mem_image_of_mem _ hv))))
    · have hl := lowTriangles G v (by omega)
      simp only [mem_insert]
      omega
  have h1 := card_insert_le 0 (insert 1 U)
  have h2 := card_insert_le 1 U
  have h3 : U.card ≤ (high G).card := card_image_le
  have h4 := card_le_card sub
  omega


omit [Fintype α] in
lemma two_neighbors {x a b : α} (h : a ≠ b) (ha : G.Adj x a) (hb : G.Adj x b) :
    2 ≤ (({a,b} : Finset α).filter (G.Adj x)).card := by
  exact one_lt_card.mpr ⟨a, mem_filter.mpr ⟨by simp, ha⟩,
    b, mem_filter.mpr ⟨by simp, hb⟩, h⟩

/-- Every cycle of length four may be fixed first. Additional common neighbors
can be discarded on both sides when the other high degrees remain at least three. -/
theorem square (a b c d : α) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (Z : Finset α) (hz : ∀ v ∈ Z, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d)
    (hx : ∀ v ∈ high G \ (({a,c} : Finset α) ∪ {b,d} ∪ Z),
      3 ≤ (G.neighborFinset v \ Z).card) :
    2 * G.kDominationNumber 2 +
      (high G ∪ (({a,c} : Finset α) ∪ {b,d} ∪ Z)).card + Z.card ≤ 2 * Fintype.card α := by
  refine overlap G {a,c} {b,d} Z ?_ ?_ ?_ ?_ ?_ hx
  · simp [hab.ne.symm, hbc.ne, hcd.ne.symm, hda.ne]
  · refine disjoint_left.mpr fun x hx hz' => ?_
    have ht := hz x hz'
    simp at hx
    rcases hx with rfl | rfl <;> simp at ht
  · refine disjoint_left.mpr fun x hx hz' => ?_
    have ht := hz x hz'
    simp at hx
    rcases hx with rfl | rfl <;> simp at ht
  · intro x hx'
    simp only [mem_union, mem_insert, mem_singleton] at hx'
    rcases hx' with (rfl | rfl) | ht
    · exact two_neighbors G hbd hab hda.symm
    · exact two_neighbors G hbd hbc.symm hcd
    · exact two_neighbors G hbd (hz x ht).2.1 (hz x ht).2.2.2
  · intro x hx'
    simp only [mem_union, mem_insert, mem_singleton] at hx'
    rcases hx' with (rfl | rfl) | ht
    · exact two_neighbors G hac hab.symm hbc
    · exact two_neighbors G hac hda hcd.symm
    · exact two_neighbors G hac (hz x ht).1 (hz x ht).2.2.1

theorem square_sufficient (a b c d : α) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (Z : Finset α) (hz : ∀ v ∈ Z, G.Adj v a ∧ G.Adj v b ∧ G.Adj v c ∧ G.Adj v d)
    (hx : ∀ v ∈ high G \ (({a,c} : Finset α) ∪ {b,d} ∪ Z),
      3 ≤ (G.neighborFinset v \ Z).card)
    (hg : 2 ≤ Z.card ∨ (1 ≤ Z.card ∧ Even (high G).card)) :
    let T := univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  apply sufficient G
  have ht := square G a b c d hac hbd hab hbc hcd hda Z hz hx
  have hl := card_le_card (show high G ⊆ high G ∪ (({a,c} : Finset α) ∪ {b,d} ∪ Z)
    from subset_union_left)
  have hc := countBound G
  rcases hg with h | ⟨h, k, hk⟩ <;> omega

/-- When h is even, a four-cycle in a neighborhood suffices if the hub has
no degree-three neighbor outside the four-cycle. -/
theorem wheel_even (he : Even (high G).card)
    (a b c d v : α) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (hva : G.Adj v a) (hvb : G.Adj v b) (hvc : G.Adj v c) (hvd : G.Adj v d)
    (h3 : ∀ w, G.Adj v w → G.degree w = 3 → w ∈ ({a,b,c,d} : Finset α)) :
    let T := univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  refine square_sufficient G a b c d hac hbd hab hbc hcd hda {v} ?_ ?_ (.inr ⟨by simp, he⟩)
  · intro w hw
    rw [mem_singleton.mp hw]
    exact ⟨hva, hvb, hvc, hvd⟩
  · intro w hw
    obtain ⟨hw, hh⟩ := mem_sdiff.mp hw
    have hg : 3 ≤ G.degree w := (mem_filter.mp hw).2
    rw [sdiff_singleton_eq_erase]
    by_cases haw : G.Adj v w
    · have hne : G.degree w ≠ 3 := by
        intro heq
        have hmem := h3 w haw heq
        simp at hh hmem
        tauto
      rw [card_erase_of_mem ((G.mem_neighborFinset _ _).mpr haw.symm),
        card_neighborFinset_eq_degree]
      omega
    · rw [erase_eq_of_notMem (fun h => haw ((G.mem_neighborFinset _ _).mp h).symm),
        card_neighborFinset_eq_degree]
      exact hg

/-- Another even case. One vertex of the fixed four-cycle has degree at most two. -/
theorem low_square_even (he : Even (high G).card)
    (a b c d : α) (hac : a ≠ c) (hbd : b ≠ d)
    (hab : G.Adj a b) (hbc : G.Adj b c) (hcd : G.Adj c d) (hda : G.Adj d a)
    (ha : G.degree a ≤ 2) :
    let T := univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  apply sufficient G
  have ht := square G a b c d hac hbd hab hbc hcd hda ∅ (by simp) (by
    intro w hw
    have hw' : 3 ≤ G.degree w := (mem_filter.mp (mem_sdiff.mp hw).1).2
    simpa using hw')
  have has : a ∉ high G := by simp [high]; omega
  have hsub : insert a (high G) ⊆ high G ∪ (({a,c} : Finset α) ∪ {b,d} ∪ ∅) :=
    insert_subset (by simp) subset_union_left
  have hl := card_le_card hsub
  rw [card_insert_of_notMem has] at hl
  obtain ⟨k, hk⟩ := he
  have hc := countBound G
  omega

/-- Count low vertices that can be discarded together, charging only their
distinct high neighbors. No assumption on edges among the high vertices. -/
theorem low_family (L A : Finset α)
    (hd : ∀ v ∈ L, G.degree v = 2)
    (hi : ∀ v ∈ L, ∀ w ∈ L, ¬ G.Adj v w)
    (ha : ∀ v ∈ L, ∀ w ∈ high G, G.Adj v w → w ∈ A) :
    2 * G.kDominationNumber 2 + (high G).card + 2 * L.card ≤ 2 * Fintype.card α + A.card := by
  let Y := high G \ A
  have he (v : α) (hv : v ∈ L) : G.neighborFinset v ⊆ (G.neighborFinset v \ Y) \ L := by
    intro w hw
    have hw' := (G.mem_neighborFinset _ _).mp hw
    refine mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨hw, ?_⟩, fun h => hi _ hv _ h hw'⟩
    intro hy
    exact (mem_sdiff.mp hy).2 (ha v hv w (mem_sdiff.mp hy).1 hw')
  have hb : admissible G Y (fun _ => L) := by
    apply admissible_of_support
    · intro c
      refine disjoint_left.mpr fun v hv hv' => ?_
      have hg : 3 ≤ G.degree v := (mem_filter.mp (mem_sdiff.mp hv).1).2
      have := hd v hv'
      omega
    · intro c v hv
      have hc : 2 ≤ (G.neighborFinset v).card := by simp [hd v hv]
      exact hc.trans (card_le_card (he v hv))
    · intro w hw
      obtain ⟨hg, hn⟩ := mem_sdiff.mp hw
      have hh : Disjoint (G.neighborFinset w) L :=
        disjoint_left.mpr fun v hv h => hn (ha v h w hg ((G.mem_neighborFinset _ _).mp hv).symm)
      rw [inter_self, sdiff_eq_self_of_disjoint hh, card_neighborFinset_eq_degree]
      exact (mem_filter.mp hg).2
  have ht := partial_cut G Y (fun _ => L) hb
  have hu : (high G).card ≤ Y.card + A.card :=
    (card_le_card (show high G ⊆ Y ∪ A by
      rw [show Y ∪ A = high G ∪ A from sdiff_union_self_eq_union]
      exact subset_union_left)).trans (card_union_le _ _)
  omega

theorem low_family_sufficient (L A : Finset α)
    (hd : ∀ v ∈ L, G.degree v = 2)
    (hi : ∀ v ∈ L, ∀ w ∈ L, ¬ G.Adj v w)
    (ha : ∀ v ∈ L, ∀ w ∈ high G, G.Adj v w → w ∈ A)
    (hs : A.card + 2 ≤ 2 * L.card ∨ (A.card < 2 * L.card ∧ Even (high G).card)) :
    let T := univ.image (numTrianglesAtVertex G)
    (G.kDominationNumber 2 : ℤ) ≤ ⌊(Fintype.card α : ℝ) - T.card / 2⌋ := by
  apply sufficient G
  have ht := low_family G L A hd hi ha
  have hc := countBound G
  rcases hs with h | ⟨h, k, hk⟩ <;> omega
end Paint384b

#print axioms Paint384b.partial_cut
#print axioms Paint384b.overlap
#print axioms Paint384b.square
#print axioms Paint384b.square_sufficient
#print axioms Paint384b.wheel_even
#print axioms Paint384b.low_square_even
#print axioms Paint384b.low_family
#print axioms Paint384b.low_family_sufficient
