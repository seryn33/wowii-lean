import FormalConjectures.Arxiv.«2603.16004».PermutationAvoidanceGame

/-!
# Reverse replies for the permutation avoidance game

Inside a sufficiently large permutation, keep a fixed occurrence and a homogeneous
monotone block of length k. A copy of the block may be stretched arbitrarily
without introducing new k-patterns. Among the fixed points keep only a minimal
set supporting the pattern or its reverse alongside that block. Every remaining
occurrence of either must use all those points. Its first and last entries
then have a forced relative order, so only one orientation occurs.
-/

open Finset Arxiv.«2603.16004»
namespace FC2PermutationSecond

abbrev Perm (n : ℕ) := Equiv.Perm (Fin n)

variable {n k : ℕ}

/-- An increasing or decreasing chain, with the orientation fixed by a proposition. -/
private def Chain (σ : Perm n) (s : Finset (Fin n)) (up : Prop) : Prop :=
  ∀ x ∈ s, ∀ y ∈ s, x < y → (σ x < σ y ↔ up)

private lemma chain_extend (σ : Perm n) (s : Finset (Fin n)) (x : Fin n) (up : Prop)
    (hc : Chain σ s up) (hx : ∀ y ∈ s, x < y ∧ (σ x < σ y ↔ up)) :
    Chain σ (insert x s) up := by
  intro i hi j hj hij
  rcases mem_insert.mp hi with rfl | hi1
  · rcases mem_insert.mp hj with rfl | hj1
    · exact (lt_irrefl _ hij).elim
    · exact (hx _ hj1).2
  · rcases mem_insert.mp hj with rfl | hj1
    · exact (not_lt_of_ge (hx _ hi1).1.le hij).elim
    · exact hc _ hi1 _ hj1 hij

private lemma chain_exists (σ : Perm n) (a b : ℕ) (s : Finset (Fin n))
    (h : 2 ^ (a + b) ≤ s.card) :
    (∃ t ⊆ s, a ≤ t.card ∧ Chain σ t True) ∨ (∃ t ⊆ s, b ≤ t.card ∧ Chain σ t False) := by
  induction a generalizing b s with
  | zero => exact Or.inl ⟨∅, empty_subset _, by simp, by simp [Chain]⟩
  | succ a iha =>
    induction b generalizing s with
    | zero => exact Or.inr ⟨∅, empty_subset _, by simp, by simp [Chain]⟩
    | succ b ihb =>
      have hs : s.Nonempty := card_pos.mp (lt_of_lt_of_le (by positivity) h)
      let x := s.min' hs
      have hx : x ∈ s := min'_mem s hs
      have hxy : ∀ y ∈ s.erase x, x < y := fun y hy =>
        lt_of_le_of_ne (min'_le _ y (mem_erase.mp hy).2) (mem_erase.mp hy).1.symm
      let U := (s.erase x).filter (fun y => σ x < σ y)
      let D := (s.erase x).filter (fun y => ¬ σ x < σ y)
      have hsum : U.card + D.card = s.card - 1 :=
        (card_filter_add_card_filter_not (s := s.erase x) (fun y => σ x < σ y)).trans
          (card_erase_of_mem hx)
      have hU : U ⊆ s.erase x := filter_subset _ _
      have hD : D ⊆ s.erase x := filter_subset _ _
      rw [show a + 1 + (b + 1) = a + (b + 1) + 1 by omega, pow_succ] at h
      by_cases hlarge : 2 ^ (a + (b + 1)) ≤ U.card
      · rcases iha (b + 1) U hlarge with ⟨t, ht, hcard, hc⟩ | ⟨t, ht, hcard, hc⟩
        · have hs' := ht.trans hU
          refine Or.inl ⟨insert x t, insert_subset hx (hs'.trans (erase_subset _ _)), ?_,
            chain_extend σ t x True hc ?_⟩
          · rw [card_insert_of_notMem (fun h => notMem_erase x s (hs' h))]
            omega
          · intro y hy
            exact ⟨hxy y (hs' hy), iff_true_intro (mem_filter.mp (ht hy)).2⟩
        · exact Or.inr ⟨t, ht.trans (hU.trans (erase_subset _ _)), hcard, hc⟩
      · have hsmall : 2 ^ (a + 1 + b) ≤ D.card := by
          rw [show a + 1 + b = a + (b + 1) by omega]
          omega
        rcases ihb D hsmall with ⟨t, ht, hcard, hc⟩ | ⟨t, ht, hcard, hc⟩
        · exact Or.inl ⟨t, ht.trans (hD.trans (erase_subset _ _)), hcard, hc⟩
        · have hs' := ht.trans hD
          refine Or.inr ⟨insert x t, insert_subset hx (hs'.trans (erase_subset _ _)), ?_,
            chain_extend σ t x False hc ?_⟩
          · rw [card_insert_of_notMem (fun h => notMem_erase x s (hs' h))]
            omega
          · intro y hy
            exact ⟨hxy y (hs' hy), iff_false_intro (mem_filter.mp (ht hy)).2⟩

private abbrev Color (k : ℕ) := Fin k → Bool × Bool

private def threshold (k : ℕ) : ℕ :=
  2 * k + Fintype.card (Color k) * 2 ^ (k + k) + 1

private structure Block (σ : Perm n) (P : Finset (Fin n)) (b : Fin n) (up : Prop)
    (B : Fin k → Fin n) : Prop where
  mono : StrictMono B
  order : ∀ i j, i < j → (σ (B i) < σ (B j) ↔ up)
  vacant : b ∉ P
  apart : ∀ i, B i ∉ P
  hor : ∀ x ∈ P, ∀ i, x < B i ↔ x < b
  vert : ∀ x ∈ P, ∀ i, σ x < σ (B i) ↔ σ x < σ b

private lemma block_exists (σ : Perm n) (f : Fin k → Fin n) (hk : 3 ≤ k)
    (hn : threshold k ≤ n) :
    ∃ (b : Fin n) (up : Prop) (B : Fin k → Fin n), Block σ (univ.image f) b up B := by
  let P := univ.image f
  let c : Fin n → Color k := fun x j => (decide (f j < x), decide (σ (f j) < σ x))
  have hP : P.card ≤ k := by simpa [P] using (card_image_le (s := univ) (f := f))
  have hbound : Fintype.card (Color k) • (2 ^ (k + k) : ℕ) < ((univ \ P).card : ℕ) := by
    rw [smul_eq_mul, card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin]
    unfold threshold at hn
    omega
  obtain ⟨y, _, hy⟩ := exists_lt_card_fiber_of_nsmul_lt_card_of_maps_to
    (f := c) (s := univ \ P) (t := univ) (M := ℕ) (fun _ _ => mem_univ _) hbound
  let s := (univ \ P).filter (fun z => c z = y)
  have he : ∃ t ⊆ s, k ≤ t.card ∧ ∃ up : Prop, Chain σ t up := by
    rcases chain_exists σ k k s hy.le with ⟨t, ht, ht', hc⟩ | ⟨t, ht, ht', hc⟩
    · exact ⟨t, ht, ht', True, hc⟩
    · exact ⟨t, ht, ht', False, hc⟩
  obtain ⟨t, ht, ht', up, hc⟩ := he
  let B := t.orderEmbOfCardLe ht'
  have hb : ∀ i, B i ∈ t := t.orderEmbOfCardLe_mem ht'
  have hd : ∀ i, B i ∉ P := fun i =>
    (mem_sdiff.mp (mem_filter.mp (ht (hb i))).1).2
  let z : Fin k := ⟨0, by omega⟩
  have heq : ∀ i j, c (B i) j = c (B z) j := fun i j =>
    congrFun ((mem_filter.mp (ht (hb i))).2.trans (mem_filter.mp (ht (hb z))).2.symm) j
  refine ⟨B z, up, B, B.strictMono, fun i j hij =>
    hc _ (hb i) _ (hb j) (B.strictMono hij), hd z, hd, ?_, ?_⟩
  · intro x hx i
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    simpa [c] using congrArg Prod.fst (heq i j)
  · intro x hx i
    obtain ⟨j, _, rfl⟩ := mem_image.mp hx
    simpa [c] using congrArg Prod.snd (heq i j)

/-- A pattern in the template. The marker b may appear repeatedly. -/
private structure Fits (σ : Perm n) (b : Fin n) (up : Prop) (q : Perm k)
    (g : Fin k → Fin n) : Prop where
  mono : Monotone g
  once : ∀ i j, g i = g j → g i ≠ b → i = j
  order : ∀ i j, i < j →
    (q i < q j ↔ σ (g i) < σ (g j) ∨ g i = g j ∧ up)

private def support (b : Fin n) (g : Fin k → Fin n) := (univ.image g).erase b

private lemma mem_support {b : Fin n} {g : Fin k → Fin n} {x : Fin n} :
    x ∈ support b g ↔ x ≠ b ∧ ∃ i, g i = x := by simp [support]

private lemma support_le (b : Fin n) (g : Fin k → Fin n) :
    (support b g).card ≤ k := by
  refine (card_le_card (erase_subset _ _)).trans ?_
  simpa using (card_image_le (s := univ) (f := g))

private lemma support_lt {σ : Perm n} {b : Fin n} {up : Prop} {q : Perm k}
    {g : Fin k → Fin n} (hg : Fits σ b up q g) :
    (support b g).card < k ↔ ∃ i, g i = b := by
  by_cases h : b ∈ univ.image g
  · have h' : (support b g).card < k := by
      rw [support, card_erase_of_mem h]
      have h₁ := card_pos.mpr ⟨_, h⟩
      have h₂ : (univ.image g).card ≤ k := by simpa using
        (card_image_le (s := univ) (f := g))
      omega
    simpa using iff_of_true h' h
  · have hi : Function.Injective g := fun i j heq =>
      hg.once i j heq (fun h' => h (mem_image.mpr ⟨i, mem_univ _, h'⟩))
    rw [support, erase_eq_of_notMem h, card_image_of_injective _ hi]
    simp at h ⊢
    exact h

private lemma same_range {σ : Perm n} {b : Fin n} {up : Prop} {p q : Perm k}
    {f g : Fin k → Fin n} (hf : Fits σ b up p f) (hg : Fits σ b up q g)
    (he : support b f = support b g) : Set.range f = Set.range g := by
  ext x
  by_cases h : x = b
  · subst x
    exact (support_lt hf).symm.trans (by rw [he]; exact support_lt hg)
  · simpa [mem_support, h, Set.mem_range] using
      (show x ∈ support b f ↔ x ∈ support b g by rw [he])

private lemma reverse_conflict {σ : Perm n} {b : Fin n} {up : Prop} {p : Perm k}
    {f g : Fin k → Fin n} (hk : 3 ≤ k)
    (hf : Fits σ b up p f) (hg : Fits σ b up (reversePattern p) g)
    (he : support b f = support b g) : False := by
  let a : Fin k := ⟨0, by omega⟩
  let z := a.rev
  have haz : a < z := by simp [a, z, Fin.lt_def, Fin.val_rev]; omega
  have ha (x : Fin k) : a ≤ x := Nat.zero_le _
  have hz (x : Fin k) : x ≤ z := by simp [z, a, Fin.le_def, Fin.val_rev]; omega
  have hr := same_range hf hg he
  have hfg (x : Fin k) : f x ∈ Set.range g := by rw [← hr]; exact ⟨_, rfl⟩
  have hgf (x : Fin k) : g x ∈ Set.range f := by rw [hr]; exact ⟨_, rfl⟩
  have h₁ : f a = g a := by
    obtain ⟨i, hi⟩ : ∃ i, g i = f a := hfg a
    obtain ⟨j, hj⟩ : ∃ j, f j = g a := hgf a
    exact le_antisymm ((hf.mono (ha j)).trans_eq hj) ((hg.mono (ha i)).trans_eq hi)
  have h₂ : f z = g z := by
    obtain ⟨i, hi⟩ : ∃ i, g i = f z := hfg z
    obtain ⟨j, hj⟩ : ∃ j, f j = g z := hgf z
    exact le_antisymm (hi.symm.trans_le (hg.mono (hz i))) (hj.symm.trans_le (hf.mono (hz j)))
  have hp := hf.order a z haz
  rw [h₁, h₂] at hp
  have hc : p a < p z ↔ p z < p a := by
    simpa [reversePattern, z] using hp.trans (hg.order a z haz).symm
  exact (ne_of_lt haz) (p.injective
    (le_antisymm (le_of_not_gt (fun h => (hc.mpr h).asymm h))
      (le_of_not_gt (fun h => (hc.mp h).asymm h))))

private lemma contains_of_lt {σ : Perm n} {p : Perm k} (f : Fin k → Fin n)
    (hf : StrictMono f) (hp : ∀ i j, i < j → (p i < p j ↔ σ (f i) < σ (f j))) :
    Contains σ p := by
  refine ⟨f, hf, fun i j => ?_⟩
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hp i j hij
  · simp
  · rw [← not_le, ← not_le (a := σ (f j)), le_iff_lt_or_eq, le_iff_lt_or_eq,
      hp j i hji, p.injective.eq_iff, σ.injective.eq_iff, hf.injective.eq_iff]

private lemma not_lt_iff_gt {α : Type*} [LinearOrder α] {x y : α} (h : x ≠ y) :
    x < y ↔ ¬ y < x := by grind

private lemma Block.realize {σ : Perm n} {P : Finset (Fin n)} {b : Fin n} {up : Prop}
    {B : Fin k → Fin n} (hB : Block σ P b up B) {p : Perm k} {g : Fin k → Fin n}
    (hg : Fits σ b up p g) (hs : support b g ⊆ P) : Contains σ p := by
  let f (i : Fin k) := if g i = b then B i else g i
  have hgP (i : Fin k) (h : g i ≠ b) : g i ∈ P :=
    hs (mem_support.mpr ⟨h, i, rfl⟩)
  have hcases (i j : Fin k) (hij : i < j) : f i < f j ∧ (p i < p j ↔ σ (f i) < σ (f j)) := by
    rw [hg.order _ _ hij]
    by_cases hi : g i = b
    · by_cases hj : g j = b
      · simpa [f, hi, hj, hB.order _ _ hij] using hB.mono hij
      · have hb : b < g j := lt_of_le_of_ne (hi ▸ hg.mono hij.le) (Ne.symm hj)
        have hne : B i ≠ g j := fun h => hB.apart i (h ▸ hgP _ hj)
        simp only [f, ite_eq_left hi, ite_eq_right hj, hi, (Ne.symm hj), false_and, or_false]
        constructor
        · exact (not_lt_iff_gt hne).mpr (fun h => hb.asymm ((hB.hor _ (hgP _ hj) _).mp h))
        · rw [not_lt_iff_gt (σ.injective.ne hb.ne), not_lt_iff_gt (σ.injective.ne hne),
            hB.vert _ (hgP _ hj)]
    · by_cases hj : g j = b
      · have hb : g i < b := lt_of_le_of_ne (hj ▸ hg.mono hij.le) hi
        simp only [f, ite_eq_right hi, ite_eq_left hj, hj, hi, false_and, or_false]
        exact ⟨(hB.hor _ (hgP _ hi) _).mpr hb, (hB.vert _ (hgP _ hi) _).symm⟩
      · have hne : g i ≠ g j := fun h => hij.ne (hg.once i j h hi)
        simp [f, hi, hj, hne, lt_of_le_of_ne (hg.mono hij.le) hne]
  exact contains_of_lt f (fun {_ _} h => (hcases _ _ h).1) (fun i j h => (hcases i j h).2)

/-- Ranking a list of distinct labels gives a permutation. -/
private lemma rank_labels {α : Type} [LinearOrder α] (y : Fin n → α)
    (hy : Function.Injective y) :
    ∃ π : Perm n, ∀ i j, π i < π j ↔ y i < y j := by
  let s := univ.image y
  have hs : s.card = n := by simp [s, card_image_of_injective _ hy]
  let z (i : Fin n) : s := ⟨y i, mem_image.mpr ⟨_, mem_univ _, rfl⟩⟩
  let f i := (s.orderIsoOfFin hs).symm (z i)
  have hf : Function.Injective f := fun _ _ he =>
    hy (congrArg Subtype.val ((s.orderIsoOfFin hs).symm.injective he))
  refine ⟨Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩), fun i j => ?_⟩
  exact (s.orderIsoOfFin hs).symm.lt_iff_lt

private lemma rank_template (σ : Perm n) (up : Prop) (x : Fin n → Fin n) :
    ∃ π : Perm n, ∀ i j, i < j →
      (π i < π j ↔ σ (x i) < σ (x j) ∨ x i = x j ∧ up) := by
  classical
  let y (i : Fin n) := toLex (σ (x i), if up then i else i.rev)
  have hy : Function.Injective y := by
    intro i j h
    have e := congrArg (fun t => (ofLex t).2) h
    by_cases h' : up
    · simpa [y, h'] using e
    · simpa [y, h'] using e
  obtain ⟨π, hπ⟩ := rank_labels y hy
  refine ⟨π, fun i j hij => ?_⟩
  rw [hπ]
  by_cases hu : up <;> simp [y, Prod.Lex.toLex_lt_toLex, hij, hu, hij.not_gt]

/-- Every length-k pattern in this new permutation comes from the template.
The extra copies at b ensure the converse as well. -/
private lemma inflate (σ : Perm n) (b : Fin n) (up : Prop) (A : Finset (Fin n))
    (hb : b ∉ A) (hn : A.card + k ≤ n) :
    ∃ π : Perm n, ∀ q : Perm k,
      Contains π q ↔ ∃ g, Fits σ b up q g ∧ support b g ⊆ A := by
  let fixed (a : Fin n) := toLex (a, (0 : ℕ))
  let extra (i : ℕ) := toLex (b, i)
  let S := A.image fixed ∪ (range (n - A.card)).image extra
  have hs : S.card = n := by
    have hd : Disjoint (A.image fixed) ((range (n - A.card)).image extra) := by
      rw [disjoint_left]
      intro t ht hs'
      obtain ⟨a, ha, rfl⟩ := mem_image.mp ht
      obtain ⟨i, _, he⟩ := mem_image.mp hs'
      have h : b = a := congrArg (fun t => (ofLex t).1) he
      exact hb (h.symm ▸ ha)
    have hfi : Function.Injective fixed := fun _ _ he => congrArg (fun t => (ofLex t).1) he
    have hei : Function.Injective extra := fun _ _ he => congrArg (fun t => (ofLex t).2) he
    rw [show S = _ from rfl, card_union_of_disjoint hd, card_image_of_injective _ hfi,
      card_image_of_injective _ hei, card_range]
    omega
  let e := S.orderIsoOfFin hs
  let x (i : Fin n) := (ofLex (e i).val).1
  have hmono : Monotone x := fun i j hij =>
    Prod.Lex.monotone_fst (e i).val (e j).val (e.monotone hij)
  have hfix (i : Fin n) (hi : x i ≠ b) : x i ∈ A ∧ (e i).val = fixed (x i) := by
    rcases mem_union.mp (e i).property with h | h
    · obtain ⟨a, ha, he⟩ := mem_image.mp h
      have he' : x i = a := congrArg (fun t => (ofLex t).1) he.symm
      rw [he']
      exact ⟨ha, he.symm⟩
    · obtain ⟨j, _, he⟩ := mem_image.mp h
      exact (hi (congrArg (fun t => (ofLex t).1) he.symm)).elim
  obtain ⟨π, hπ⟩ := rank_template σ up x
  refine ⟨π, fun q => ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf, hq⟩
    refine ⟨x ∘ f, ⟨hmono.comp hf.monotone, ?_, ?_⟩, ?_⟩
    · intro i j h he
      apply hf.injective
      apply e.injective
      apply Subtype.ext
      change x (f i) = x (f j) at h
      rw [(hfix (f i) he).2, (hfix (f j) (h ▸ he)).2, h]
    · exact fun i j hij => (hq i j).trans (hπ _ _ (hf hij))
    · intro a ha
      obtain ⟨h, i, rfl⟩ := mem_support.mp ha
      exact (hfix _ h).1
  · rintro ⟨g, hg, ha⟩
    let d (i : Fin k) := toLex (g i, if g i = b then i.val else 0)
    have hd (i : Fin k) : d i ∈ S := by
      by_cases hi : g i = b
      · have hh : i.val ∈ range (n - A.card) := mem_range.mpr (by omega)
        simpa [d, hi, extra] using (show extra i.val ∈ S from
          mem_union_right _ (mem_image_of_mem extra hh))
      · have hh : g i ∈ A := ha (mem_support.mpr ⟨hi, i, rfl⟩)
        simpa [d, hi, fixed] using (show fixed (g i) ∈ S from
          mem_union_left _ (mem_image_of_mem fixed hh))
    let f (i : Fin k) := e.symm ⟨d i, hd i⟩
    have hfx (i : Fin k) : x (f i) = g i := by
      simp [x, f, d]
    have hf : StrictMono f := by
      intro i j hij
      apply e.symm.strictMono
      change d i < d j
      simp only [d, Prod.Lex.toLex_lt_toLex]
      rcases lt_or_eq_of_le (hg.mono hij.le) with h | h
      · exact Or.inl h
      · have he : g i = b := Classical.byContradiction fun h' => hij.ne (hg.once i j h h')
        exact Or.inr ⟨h, by rw [← h, he]; simpa using (Fin.lt_def.mp hij)⟩
    refine contains_of_lt f hf (fun i j hij => ?_)
    rw [hπ _ _ (hf hij), hfx, hfx, hg.order _ _ hij]

private lemma reverse_twice (p : Perm k) :
    reversePattern (reversePattern p) = p := by
  ext i
  simp [reversePattern]

private lemma reversed {σ : Perm n} {p : Perm k} (h : Contains σ p) :
    Contains (reversePattern σ) (reversePattern p) := by
  obtain ⟨f, hf, he⟩ := h
  refine ⟨fun i => (f i.rev).rev, ?_, ?_⟩
  · intro i j hij
    exact Fin.rev_lt_rev.mpr (hf (Fin.rev_lt_rev.mpr hij))
  · intro i j
    simpa [reversePattern] using he i.rev j.rev

/-- Symmetry and closure under removal of k-patterns hold between rounds. -/
private structure Closed (k : ℕ) (X : Set (Perm n)) : Prop where
  rev : ∀ σ ∈ X, reversePattern σ ∈ X
  down : ∀ σ ∈ X, ∀ π : Perm n, (∀ q : Perm k, Contains π q → Contains σ q) → π ∈ X

private lemma Closed.pair {X : Set (Perm n)} (h : Closed k X) (p : Perm k) :
    Closed k (avoiding (avoiding X p) (reversePattern p)) := by
  constructor
  · rintro σ ⟨⟨hs, hp⟩, hr⟩
    refine ⟨⟨h.rev _ hs, fun h' => hr ?_⟩, fun h' => hp ?_⟩
    · simpa only [reverse_twice] using reversed h'
    · simpa only [reverse_twice] using reversed h'
  · rintro σ ⟨⟨hs, hp⟩, hr⟩ π hπ
    exact ⟨⟨h.down σ hs π hπ, fun h' => hp (hπ _ h')⟩, fun h' => hr (hπ _ h')⟩

private lemma Closed.legal {X : Set (Perm n)} (h : Closed k X)
    (hk : 3 ≤ k) (hn : threshold k ≤ n) (p : Perm k)
    (hp : ∃ σ ∈ X, Contains σ p) :
    ∃ π ∈ avoiding X p, Contains π (reversePattern p) := by
  classical
  obtain ⟨σ, hs, f, hf, he⟩ := hp
  let P := univ.image f
  obtain ⟨b, up, B, hB⟩ := block_exists σ f hk hn
  let good (g : Fin k → Fin n) :=
    Fits σ b up p g ∨ Fits σ b up (reversePattern p) g
  let C := univ.filter (fun g => good g ∧ support b g ⊆ P)
  have hc : C.Nonempty := by
    refine ⟨f, mem_filter.mpr ⟨mem_univ _, Or.inl ⟨hf.monotone,
      fun i j h _ => hf.injective h, ?_⟩, erase_subset _ _⟩⟩
    intro i j hij
    simpa [hf.injective.ne hij.ne] using he i j
  obtain ⟨g, hg, hmin⟩ := exists_min_image C (fun g => (support b g).card) hc
  obtain ⟨hgood, hsub⟩ := (mem_filter.mp hg).2
  let A := support b g
  have hA : A.card + k ≤ n := by
    have := support_le b g
    unfold threshold at hn
    dsimp [A]
    omega
  obtain ⟨π, hπ⟩ := inflate σ b up A (notMem_erase _ _) hA
  have hπX : π ∈ X := by
    apply h.down σ hs
    intro q hq
    obtain ⟨w, hw, hwa⟩ := (hπ q).mp hq
    exact hB.realize hw (hwa.trans hsub)
  have hforced (w : Fin k → Fin n) (hw : good w) (hwa : support b w ⊆ A) :
      support b w = A :=
    eq_of_subset_of_card_le hwa (hmin w (mem_filter.mpr ⟨mem_univ _, hw, hwa.trans hsub⟩))
  have hboth : ¬ (Contains π p ∧ Contains π (reversePattern p)) := by
    rintro ⟨hp', hr'⟩
    obtain ⟨u, hu, hua⟩ := (hπ _).mp hp'
    obtain ⟨v, hv, hva⟩ := (hπ _).mp hr'
    exact reverse_conflict hk hu hv ((hforced u (Or.inl hu) hua).trans
      (hforced v (Or.inr hv) hva).symm)
  rcases hgood with h' | h'
  · have hh : Contains π p := (hπ _).mpr ⟨g, h', Subset.rfl⟩
    refine ⟨reversePattern π, ⟨h.rev π hπX, fun h' => hboth ⟨hh, ?_⟩⟩, reversed hh⟩
    simpa only [reverse_twice] using reversed h'
  · have hh : Contains π (reversePattern p) := (hπ _).mpr ⟨g, h', Subset.rfl⟩
    exact ⟨π, ⟨hπX, fun h' => hboth ⟨h', hh⟩⟩, hh⟩

private lemma reverse_wins (hk : 3 ≤ k) (hn : threshold k ≤ n) (X : Set (Perm n))
    (h : Closed k X) : ReverseStrategyWins n k X := by
  refine .intro X (h.legal hk hn) (fun p hp => ?_)
  exact reverse_wins hk hn _ (h.pair p)
termination_by X.ncard
decreasing_by
  refine Set.ncard_lt_ncard ?_ (Set.toFinite X)
  refine ⟨fun _ h => h.1.1, ?_⟩
  obtain ⟨σ, hσ, hp⟩ := hp
  exact fun H => (H hσ).1.2 hp

private lemma p_position {X : Set (Perm n)} (h : ReverseStrategyWins n k X) :
    IsPPosition n k X := by
  induction h with
  | intro X hlegal _ ih =>
    refine .intro X ?_
    rintro _ ⟨p, hp, rfl⟩
    exact .intro _ _ ⟨reversePattern p, hlegal p hp, rfl⟩ (ih p hp)

private theorem proof_reverse_strategy_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, ReverseStrategyWins n k Set.univ :=
  ⟨threshold k, fun _ hn => reverse_wins hk hn _ ⟨fun _ _ => trivial, fun _ _ _ _ => trivial⟩⟩

theorem proof_second_player_wins (k : ℕ) (hk : 3 ≤ k) :
    ∃ n₀, ∀ n ≥ n₀, IsPPosition n k Set.univ := by
  obtain ⟨n₀, h⟩ := proof_reverse_strategy_wins k hk
  exact ⟨n₀, fun n hn => p_position (h n hn)⟩

#print axioms proof_second_player_wins

end FC2PermutationSecond
