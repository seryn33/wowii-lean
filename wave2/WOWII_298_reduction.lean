import FormalConjectures.WrittenOnTheWallII.GraphConjecture298

/-!
# A transversal bound for total domination (WOWII 298)

A self-contained proof of the bound 4τ ≤ n+m for triples. The proof
retains a strict inequality in the linear case with maximum vertex
degree two if some row has both a private and a shared element.
-/
open SimpleGraph Finset
namespace FC298
variable {ι V : Type*} [DecidableEq ι] [DecidableEq V]
  {f : ι → Finset V} {U T : Finset ι} {a b c : ι}

def Hits (f : ι → Finset V) (U : Finset ι) (D : Finset V) : Prop :=
  ∀ i ∈ U, ∃ v ∈ D, v ∈ f i

def Touch (f : ι → Finset V) (U : Finset ι) (a b : ι) : Prop :=
  a ∈ U ∧ b ∈ U ∧ a ≠ b ∧ ∃ x ∈ f a, x ∈ f b

def Own (f : ι → Finset V) (U : Finset ι) (a : ι) : Prop :=
  ∃ x ∈ f a, ∀ b ∈ U, x ∈ f b → b = a

def Thin (f : ι → Finset V) (U : Finset ι) : Prop :=
  (∀ a ∈ U, ∀ b ∈ U, a ≠ b → (f a ∩ f b).card ≤ 1) ∧
  (∀ a ∈ U, ∀ b ∈ U, a ≠ b → ∀ x ∈ f a, x ∈ f b → ∀ c ∈ U, x ∈ f c → c = a ∨ c = b)

def Bonus (f : ι → Finset V) (U : Finset ι) : Prop :=
  Thin f U ∧ ∃ a b, Touch f U a b ∧ Own f U a

def Gone (f : ι → Finset V) (U T : Finset ι) := U.biUnion f \ (U \ T).biUnion f

lemma gone_mem {p : V} (ha : a ∈ U) (hp : p ∈ f a)
    (h : ∀ i ∈ U, p ∈ f i → i ∈ T) : p ∈ Gone f U T := by
  refine mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨a, ha, hp⟩, ?_⟩
  intro hn
  obtain ⟨i, hi, hpi⟩ := mem_biUnion.mp hn
  exact (mem_sdiff.mp hi).2 (h i (mem_sdiff.mp hi).1 hpi)

lemma gone_sum (f : ι → Finset V) (U T : Finset ι) :
    (Gone f U T).card + ((U \ T).biUnion f).card = (U.biUnion f).card := by
  apply card_sdiff_add_card_eq_card
  intro x hx
  obtain ⟨a, ha, h⟩ := mem_biUnion.mp hx
  exact mem_biUnion.mpr ⟨_, (mem_sdiff.mp ha).1, h⟩

omit [DecidableEq ι] in
lemma Thin.mono (h : Thin f U) (ht : T ⊆ U) : Thin f T :=
  ⟨fun a ha b hb => h.1 a (ht ha) b (ht hb),
    fun a ha b hb e x hx hy c hc => h.2 a (ht ha) b (ht hb) e x hx hy c (ht hc)⟩

lemma common (h : Thin f U) (ha : a ∈ U) (hb : b ∈ U) (hn : a ≠ b) :
    f a ∩ f b ⊆ Gone f U {a,b} := by
  intro x hx
  obtain ⟨hu, hv⟩ := mem_inter.mp hx
  refine gone_mem ha hu (fun c hc hcx => ?_)
  simpa using h.2 a ha b hb hn x hu hv c hc hcx

lemma three (h : Thin f U) (ht : Touch f U a b) (ha : Own f U a) (hb : Own f U b) :
    3 ≤ (Gone f U {a,b}).card := by
  obtain ⟨hua, hub, hn, x, hx, hx'⟩ := ht
  obtain ⟨y, hy, hy'⟩ := ha
  obtain ⟨z, hz, hz'⟩ := hb
  have xg := common h hua hub hn (mem_inter.mpr ⟨hx,hx'⟩)
  have yg : y ∈ Gone f U {a,b} :=
    gone_mem hua hy (fun i hi hi' => by simp [hy' i hi hi'])
  have zg : z ∈ Gone f U {a,b} :=
    gone_mem hub hz (fun i hi hi' => by simp [hz' i hi hi'])
  have xy : x ≠ y := fun e => hn (hy' b hub (e ▸ hx')).symm
  have xz : x ≠ z := fun e => hn (hz' a hua (e ▸ hx))
  have yz : y ≠ z := fun e => hn (hz' a hua (e ▸ hy))
  have m : ({x,y,z} : Finset V) ⊆ Gone f U {a,b} := by
    exact insert_subset xg (insert_subset yg (singleton_subset_iff.mpr zg))
  simpa [xy,xz,yz] using card_le_card m

/-- After taking a pair with a private element if one is available,
either three columns disappear or a new mixed row remains. -/
lemma next_bonus (h : Thin f U) (hf : ∀ i ∈ U, (f i).card = 3)
    (ht : Touch f U a b) (choose : Bonus f U → Own f U a)
    (few : ∀ i j, Touch f U i j → (Gone f U {i,j}).card ≤ 2) :
    Bonus f (U \ {a,b}) := by
  have ha := ht.1
  have hb := ht.2.1
  have he : ¬ f a ⊆ Gone f U {a,b} := by
    intro hs
    have := (card_le_card hs).trans (few a b ht)
    rw [hf a ha] at this
    omega
  obtain ⟨p,hp,hng⟩ := not_subset.mp he
  have hr : p ∈ (U \ {a,b}).biUnion f := by
    by_contra hn'
    exact hng (mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨_,ha,hp⟩,hn'⟩)
  obtain ⟨c,hc,hpc⟩ := mem_biUnion.mp hr
  have hcu := (mem_sdiff.mp hc).1
  have hca : c ≠ a := by
    intro e
    exact (mem_sdiff.mp hc).2 (by simp [e])
  have hac : Touch f U a c := ⟨ha,hcu,hca.symm,p,hp,hpc⟩
  have no : ¬ Own f U c := by
    intro hc'
    have ho := choose ⟨h,c,a,⟨hcu,ha,hca,p,hpc,hp⟩,hc'⟩
    have := three h hac ho hc'
    have := few a c hac
    omega
  have priv : Own f (U \ {a,b}) c := by
    refine ⟨p,hpc,fun i hi hip => ?_⟩
    exact (h.2 c hcu a ha hca p hpc hp i (mem_sdiff.mp hi).1 hip).resolve_right
      (fun e => (mem_sdiff.mp hi).2 (by simp [e]))
  have hcb : c ≠ b := fun e => (mem_sdiff.mp hc).2 (by simp [e])
  have hns : ¬ f c ⊆ (f c ∩ f a) ∪ (f c ∩ f b) := by
    intro hs
    have := (card_le_card hs).trans (card_union_le _ _)
    have := h.1 c hcu a ha hca
    have := h.1 c hcu b hb hcb
    have := hf c hcu
    omega
  obtain ⟨q,hq,hq'⟩ := not_subset.mp hns
  unfold Own at no
  push Not at no
  obtain ⟨d,hd,hqd,hne⟩ := no q hq
  have hd' : d ∈ U \ {a,b} := by
    refine mem_sdiff.mpr ⟨hd, ?_⟩
    intro hm
    simp only [mem_insert, mem_singleton] at hm
    rcases hm with rfl | rfl
    · exact hq' (mem_union_left _ (mem_inter.mpr ⟨hq,hqd⟩))
    exact hq' (mem_union_right _ (mem_inter.mpr ⟨hq,hqd⟩))
  exact ⟨h.mono sdiff_subset,c,d,⟨hc,hd',hne.symm,q,hq,hqd⟩,priv⟩


open scoped Classical in
noncomputable def extra (f : ι → Finset V) (U : Finset ι) : ℕ :=
  if Bonus f U then 1 else 0

/-- Transversal bound for arbitrary indexed triples, allowing repeated rows. -/
theorem triples (f : ι → Finset V) (U : Finset ι) (hf : ∀ i ∈ U, (f i).card = 3) :
    ∃ D : Finset V, Hits f U D ∧ 4 * D.card + extra f U ≤ U.card + (U.biUnion f).card := by
  classical
  induction U using Finset.strongInductionOn with
  | _ U ih =>
    have step (T : Finset ι) (ht : T ⊆ U) (hne : T.Nonempty)
        (x : V) (hx : ∀ i ∈ T, x ∈ f i)
        (gain : 4 + extra f U ≤ T.card + (Gone f U T).card + extra f (U \ T)) :
        ∃ D : Finset V, Hits f U D ∧ 4 * D.card + extra f U ≤ U.card + (U.biUnion f).card := by
      have hlt : U \ T ⊂ U := by
        obtain ⟨i,hi⟩ := hne
        exact ⟨sdiff_subset, fun h => (mem_sdiff.mp (h (ht hi))).2 hi⟩
      obtain ⟨D,hd,hs⟩ := ih _ hlt (fun i hi => hf i (mem_sdiff.mp hi).1)
      refine ⟨insert x D, ?_, ?_⟩
      · intro i hi
        by_cases hit : i ∈ T
        · exact ⟨x, mem_insert_self _ _,hx i hit⟩
        obtain ⟨v,hv,he⟩ := hd i (mem_sdiff.mpr ⟨hi,hit⟩)
        exact ⟨_,mem_insert_of_mem hv,he⟩
      have := gone_sum f U T
      have := card_sdiff_add_card_eq_card ht
      have := card_insert_le x D
      omega
    by_cases h : Thin f U
    · have hsmall : extra f U ≤ 1 := by unfold extra; split <;> omega
      have pair {i j : ι} (ht : Touch f U i j)
          (hg : 2 + extra f U ≤ (Gone f U {i,j}).card + extra f (U \ {i,j})) :
          ∃ D : Finset V, Hits f U D ∧ 4 * D.card + extra f U ≤ U.card + (U.biUnion f).card := by
        obtain ⟨hi,hj,hn,x,hx,hx'⟩ := ht
        refine step {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp) x ?_ ?_
        · simp [hx,hx']
        rw [card_insert_of_notMem (by simp [hn]), card_singleton]
        omega
      by_cases large : ∃ i j, Touch f U i j ∧ 3 ≤ (Gone f U {i,j}).card
      · obtain ⟨i,j,ht,hg⟩ := large
        exact pair ht (by omega)
      have few : ∀ i j, Touch f U i j → (Gone f U {i,j}).card ≤ 2 := by
        push Not at large
        exact fun i j ht => by have := large i j ht; omega
      by_cases overlap : ∃ i j, Touch f U i j
      · obtain ⟨i,j,ht,hchoose⟩ : ∃ i j, Touch f U i j ∧ (Bonus f U → Own f U i) := by
          by_cases bonus : Bonus f U
          · obtain ⟨i,j,ht,ho⟩ := bonus.2
            exact ⟨i,j,ht,fun _ => ho⟩
          obtain ⟨i,j,ht⟩ := overlap
          exact ⟨i,j,ht,fun hb => (bonus hb).elim⟩
        refine pair ht ?_
        have hnext := next_bonus h hf ht hchoose few
        have hinc : extra f (U \ {i,j}) = 1 := by simp [extra, hnext]
        obtain ⟨hi,hj,hn,x,hx,hx'⟩ := ht
        have hxg := common h hi hj hn (mem_inter.mpr ⟨hx,hx'⟩)
        by_cases bonus : Bonus f U
        · obtain ⟨y,hy,hy'⟩ := hchoose bonus
          have yg : y ∈ Gone f U {i,j} :=
            gone_mem hi hy (fun k hk hk' => by simp [hy' k hk hk'])
          have two : ¬ (Gone f U {i,j}).card ≤ 1 :=
            fun hc => hn (hy' j hj ((card_le_one.mp hc x hxg y yg) ▸ hx')).symm
          omega
        have := card_pos.mpr (show (Gone f U {i,j}).Nonempty from ⟨_,hxg⟩)
        have := show extra f U = 0 by simp [extra, bonus]
        omega
      have no : ¬ Bonus f U := by
        rintro ⟨_,i,j,ht,_⟩
        exact overlap ⟨i,j,ht⟩
      have ne : extra f U = 0 := by simp [extra,no]
      rcases U.eq_empty_or_nonempty with hu | ⟨i,hi⟩
      · subst U
        exact ⟨∅,by simp [Hits],by simp [ne]⟩
      have sub : f i ⊆ Gone f U {i} := by
        intro x hx
        refine gone_mem hi hx (fun j hj he => mem_singleton.mpr ?_)
        by_contra hn
        exact overlap ⟨j,i,hj,hi,hn,x,he,hx⟩
      obtain ⟨x,hx⟩ := card_pos.mp (show 0 < (f i).card by rw [hf i hi]; decide)
      refine step {i} (singleton_subset_iff.mpr hi) (singleton_nonempty _) x (by simp [hx]) ?_
      have := card_le_card sub
      rw [hf i hi] at this
      rw [card_singleton]
      omega
    have ne : extra f U = 0 := by
      have : ¬ Bonus f U := fun hb => h hb.1
      simp [extra,this]
    by_cases high : ∃ x : V, 3 ≤ (U.filter fun i => x ∈ f i).card
    · obtain ⟨x,hx⟩ := high
      let T := U.filter fun i => x ∈ f i
      have ht : T.Nonempty := card_pos.mp (by unfold T; omega)
      obtain ⟨i,hi⟩ := id ht
      have hg : x ∈ Gone f U T := gone_mem (mem_filter.mp hi).1 (mem_filter.mp hi).2
        (fun j hj h => mem_filter.mpr ⟨hj,h⟩)
      refine step T (filter_subset _ _) ht x (fun i hi => (mem_filter.mp hi).2) ?_
      have := card_pos.mpr (show (Gone f U T).Nonempty from ⟨_,hg⟩)
      change 3 ≤ T.card at hx
      omega
    have couple : ∀ i ∈ U, ∀ j ∈ U, i ≠ j → ∀ x ∈ f i, x ∈ f j →
        ∀ k ∈ U, x ∈ f k → k = i ∨ k = j := by
      intro i hi j hj hn x hx hx' k hk hxk
      by_contra! hne
      have sub : ({i,j,k} : Finset ι) ⊆ U.filter (fun t => x ∈ f t) :=
        insert_subset (mem_filter.mpr ⟨hi,hx⟩) (insert_subset (mem_filter.mpr ⟨hj,hx'⟩)
          (singleton_subset_iff.mpr (mem_filter.mpr ⟨hk,hxk⟩)))
      apply high
      refine ⟨x, le_trans ?_ (card_le_card sub)⟩
      simp [hn,hne.1.symm,hne.2.symm]
    have bad : ¬ ∀ i ∈ U, ∀ j ∈ U, i ≠ j → (f i ∩ f j).card ≤ 1 := fun hh => h ⟨hh,couple⟩
    push Not at bad
    obtain ⟨i,hi,j,hj,hn,hbig⟩ := bad
    have sub : f i ∩ f j ⊆ Gone f U {i,j} := by
      intro x hx
      obtain ⟨hu,hv⟩ := mem_inter.mp hx
      exact gone_mem hi hu (fun k hk hk' => by simpa using couple i hi j hj hn x hu hv k hk hk')
    obtain ⟨x,hx⟩ := card_pos.mp (lt_trans (by decide : 0 < 1) hbig)
    obtain ⟨hxi,hxj⟩ := mem_inter.mp hx
    refine step {i,j} (insert_subset hi (singleton_subset_iff.mpr hj)) (by simp) x
      (by simp [hxi,hxj]) ?_
    have := card_le_card sub
    rw [card_insert_of_notMem (by simp [hn]),card_singleton]
    omega


section Graph
variable {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
  [DecidableRel G.Adj]

omit [DecidableEq α] in
lemma budget (D : Finset α) (h : ∑ v ∈ D, G.degree v ≤ G.edgeFinset.card) :
    D.card ≤ G.annihilationNumber := by
  let d := D.val.map (fun v => G.degree v)
  have hd : d ≤ G.degreeMultiset := Multiset.map_le_map (val_le_iff.mpr (subset_univ D))
  have hs : d.sum ≤ G.edgeFinset.card := h
  have ht := le_sup (f := Multiset.card) (mem_filter.mpr
    ⟨mem_Iic.mpr hd, hs⟩ : d ∈ (Iic G.degreeMultiset).filter fun m => m.sum ≤ G.edgeFinset.card)
  simpa [d, annihilationNumber] using ht

theorem half : Fintype.card α / 2 ≤ G.annihilationNumber := by
  obtain ⟨D, -, -, hd⟩ := exists_subsuperset_card_eq (empty_subset (univ : Finset α))
    (show (∅ : Finset α).card ≤ Fintype.card α / 2 by simp)
    (by rw [card_univ]; omega)
  have he := sum_compl_add_sum D (fun v => G.degree v)
  rw [G.sum_degrees_eq_twice_card_edges] at he
  by_cases h : ∑ v ∈ D, G.degree v ≤ G.edgeFinset.card
  · exact hd ▸ budget G D h
  refine le_trans ?_ (budget G Dᶜ (by omega))
  rw [card_compl,hd]
  omega

/-- Choose some vertices beforehand. Every row still uncovered must have three
available neighbours. This also handles vertices of degree one and two when
the prescribed set covers them. -/
theorem total_bound (P : Finset α)
    (h : ∀ i, (∀ v ∈ P, ¬ G.Adj i v) → 3 ≤ G.degree i) :
    4 * G.totalDominationNumber + (univ.filter fun i => ∃ v ∈ P, G.Adj i v).card ≤
      2 * Fintype.card α + 3 * P.card := by
  let W := univ.filter fun i => ∃ v ∈ P, G.Adj i v
  have pick (i : α) (hi : i ∈ Wᶜ) : ∃ T : Finset α, T ⊆ G.neighborFinset i ∧ T.card = 3 := by
    have hu := h i (fun v hv he => (mem_compl.mp hi)
      (mem_filter.mpr ⟨mem_univ _,v,hv,he⟩))
    exact exists_subsuperset_card_eq (empty_subset (G.neighborFinset i)) (by simp)
      ((card_neighborFinset_eq_degree G i).symm ▸ hu) |>.imp fun _ h => h.2
  choose! f hf hcard using pick
  obtain ⟨D,hd,hs⟩ := triples f Wᶜ hcard
  have covered : Wᶜ.biUnion f ⊆ Pᶜ := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_biUnion.mp hx
    exact mem_compl.mpr (fun hp => (mem_compl.mp hi)
      (mem_filter.mpr ⟨mem_univ _,x,hp,(G.mem_neighborFinset _ _).mp (hf i hi hx)⟩))
  have ht : G.totalDominationNumber ≤ (P ∪ D).card := by
    refine Nat.sInf_le (show ∃ T, G.IsTotalNDominatingSet (P ∪ D).card T from
      ⟨P ∪ D, ?_, rfl⟩)
    intro i
    by_cases hi : i ∈ W
    · obtain ⟨_,v,hv,he⟩ := mem_filter.mp hi
      exact ⟨v,mem_union_left _ hv,he⟩
    obtain ⟨x,hx,he⟩ := hd i (mem_compl.mpr hi)
    exact ⟨x,mem_union_right _ hx,(G.mem_neighborFinset _ _).mp (hf i (mem_compl.mpr hi) he)⟩
  have := card_le_card covered
  have := card_compl_add_card W
  have := card_compl_add_card P
  have := card_union_le P D
  change 4 * G.totalDominationNumber + W.card ≤ _
  omega


theorem covered (P : Finset α)
    (low : ∀ i, G.degree i ≤ 2 → ∃ v ∈ P, G.Adj i v)
    (spread : 3 * P.card ≤ (univ.filter fun i => ∃ v ∈ P, G.Adj i v).card + 1) :
    G.totalDominationNumber ≤ G.annihilationNumber := by
  have ht := total_bound G P (by
    intro i hi
    by_contra! h
    obtain ⟨v,hv,he⟩ := low i (by omega)
    exact hi v hv he)
  have := half G
  omega

open scoped Classical in
theorem partial298 (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected)
    (_hn : 2 < Fintype.card α) (P : Finset α)
    (low : ∀ i, G.degree i ≤ 2 → ∃ v ∈ P, G.Adj i v)
    (room : 2 * Fintype.card α + 3 * P.card ≤ 4 * G.annihilationNumber +
      (univ.filter fun i => ∃ v ∈ P, G.Adj i v).card + 3) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  have ht := total_bound G P (by
    intro i hi
    by_contra! h
    obtain ⟨v,hv,he⟩ := low i (by omega)
    exact hi v hv he)
  omega

open scoped Classical in
theorem minDegree298 (G : SimpleGraph α) [DecidableRel G.Adj] (_h : G.Connected)
    (_hn : 2 < Fintype.card α) (hδ : 3 ≤ G.minDegree) :
    G.totalDominationNumber ≤ G.annihilationNumber +
      if ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
        G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a then 0 else 1 := by
  apply le_trans (covered G ∅ ?_ (by simp)) (Nat.le_add_right _ _)
  intro i hi
  have := G.minDegree_le_degree i
  omega

end Graph
end FC298
#print axioms FC298.triples
#print axioms FC298.half
#print axioms FC298.total_bound
#print axioms FC298.covered
#print axioms FC298.partial298
#print axioms FC298.minDegree298
