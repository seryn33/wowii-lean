import FormalConjectures.WrittenOnTheWallII.GraphConjecture180

/-!
# Connected sets in the square of a graph

The square-connected set K can include vertices of either parity. Starting
with one representative, pay for each new connector by an independent
representative in K. The obstruction is local in K, and no preferred root
or BFS ordering is needed. The growth lemmas are adapted from FC2Growth,
with a nonempty initial set of representatives and a stronger invariant.
-/
open SimpleGraph Finset
namespace FC2Square
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
-- Reachability inside S, phrased universally to avoid moving between subtypes.
def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (H : SimpleGraph V), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
    ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y

structure Grows (G : SimpleGraph V) (S U : Finset V) : Prop where
  sub : S ⊆ U
  link : Linked G S
  near : ∀ x ∈ U, x ∉ S → ∃ y ∈ S, G.Adj x y

def Free (G : SimpleGraph V) (A : Finset V) : Prop :=
  ∀ x ∈ A, ∀ y ∈ A, ¬ G.Adj x y

variable {S U A D : Finset V}

omit [Fintype V] [DecidableEq V] in
lemma start {r : V} (hr : r ∈ U) (hne : ∀ x ∈ U, x ≠ r → G.Adj x r) :
    Grows G {r} U where
  sub := singleton_subset_iff.mpr hr
  link := by
    intro H _ x hx y hy
    rw [mem_singleton.mp hx, mem_singleton.mp hy]
  near := fun x hx hx' => ⟨r, mem_singleton_self _, hne x hx (by simpa using hx')⟩

omit [Fintype V] in
lemma Grows.expand (h : Grows G S U) {T W : Finset V}
    (hs : S ⊆ T) (ht : T ⊆ U) (hu : U ⊆ W)
    (hw : ∀ x ∈ W, x ∉ U → ∃ y ∈ T, G.Adj x y) :
    Grows G T W where
  sub := ht.trans hu
  link := by
    intro H he x hx y hy
    have go : ∀ z ∈ T, ∃ t ∈ S, H.Reachable z t := by
      intro z hz
      by_cases hz' : z ∈ S
      · exact ⟨z, hz', .rfl⟩
      obtain ⟨t, hts, hzt⟩ := h.near z (ht hz) hz'
      exact ⟨t, hts, (he z hz t (hs hts) hzt).reachable⟩
    obtain ⟨u, hu', xu⟩ := go x hx
    obtain ⟨v, hv', yv⟩ := go y hy
    exact xu.trans ((h.link H (fun a ha b hb => he a (hs ha) b (hs hb)) u hu' v hv').trans yv.symm)
  near := by
    intro x hx hx'
    by_cases hxu : x ∈ U
    · obtain ⟨y, hy, hxy⟩ := h.near x hxu (mt (@hs x) hx')
      exact ⟨y, hs hy, hxy⟩
    exact hw x hx hxu

omit [Fintype V] in
lemma Grows.step (h : Grows G S U) {x y : V} (hx : x ∈ U) (he : G.Adj x y) :
    Grows G (insert x S) (insert y U) := by
  refine h.expand (subset_insert _ _) (insert_subset hx h.sub) (subset_insert _ _) ?_
  intro z hz hzu
  rw [(mem_insert.mp hz).resolve_right hzu]
  exact ⟨x, mem_insert_self _ _, he.symm⟩

lemma Grows.finish (h : Grows G S U) {T : Finset V}
    (hT : T ⊆ U \ S) (hout : ∀ x ∉ U, ∃ y ∈ U \ T, G.Adj x y) :
    Grows G (U \ T) univ := by
  refine h.expand ?_ sdiff_subset (subset_univ _) (fun x _ => hout x)
  intro x hx
  exact mem_sdiff.mpr ⟨h.sub hx, fun ht => (mem_sdiff.mp (hT ht)).2 hx⟩

omit [DecidableEq V] in
lemma from_tree [DecidableRel G.Adj] {T : SimpleGraph V} [DecidableRel T.Adj]
    (hle : T ≤ G) (ht : T.IsTree) (hleaves : ∀ x ∈ S, T.degree x = 1) :
    (S.card : ℝ) ≤ Ls G := by
  classical
  let R := toSubgraph T hle
  have hr : R.IsSpanning := toSubgraph.isSpanning T hle
  have htr : R.coe.IsTree := (R.spanningCoeEquivCoeOfSpanning hr).isTree_iff.mp ht
  let F (J : G.Subgraph) := J.verts.toFinset.filter fun x => J.degree x = 1
  have hsub : S ⊆ F R := by
    intro x hx
    refine mem_filter.mpr ⟨Set.mem_toFinset.mpr (hr x), ?_⟩
    exact (degree_toSubgraph G T hle).trans (hleaves x hx)
  refine le_trans (b := ((F R).card : ℝ)) (by exact_mod_cast card_le_card hsub) ?_
  unfold Ls
  apply le_csSup
  · refine ⟨(Fintype.card V : ℝ), ?_⟩
    rintro z ⟨J, _, rfl⟩
    change ((F J).card : ℝ) ≤ _
    exact_mod_cast (F J).card_le_univ
  · exact ⟨R, ⟨hr, htr⟩, rfl⟩

/-- Retain all edges within the core, but only one incident edge at each
outside vertex. Any spanning tree in that graph keeps those leaves. -/
lemma Grows.leaves [Nontrivial V] [DecidableRel G.Adj] (h : Grows G S univ) :
    ((Sᶜ.card : ℕ) : ℝ) ≤ Ls G := by
  classical
  have near (x : V) : ∃ y ∈ S, x = y ∨ G.Adj x y := by
    by_cases hx : x ∈ S
    · exact ⟨x, hx, Or.inl rfl⟩
    obtain ⟨y, hy, hxy⟩ := h.near x (mem_univ _) hx
    exact ⟨y, hy, Or.inr hxy⟩
  choose f hf he using near
  let H : SimpleGraph V := {
    Adj := fun x y => G.Adj x y ∧
        ((x ∈ S ∧ y ∈ S) ∨ (x ∉ S ∧ f x = y) ∨ (y ∉ S ∧ f y = x))
    symm := by
      constructor
      intro x y he'
      exact ⟨he'.1.symm, by rcases he'.2 with h | h | h <;> tauto⟩
    loopless := ⟨fun _ h' => h'.1.ne rfl⟩ }
  have le : H ≤ G := fun _ _ he' => he'.1
  have go (x : V) : H.Reachable x (f x) := by
    by_cases hx : x ∈ S
    · exact h.link H (fun _ hu _ hv he' => ⟨he', Or.inl ⟨hu, hv⟩⟩) x hx _ (hf x)
    have hne : x ≠ f x := fun e => hx (e.symm ▸ hf x)
    exact Adj.reachable (G := H) ⟨(he x).resolve_left hne, Or.inr (Or.inl ⟨hx, rfl⟩)⟩
  have hc : H.Connected := by
    refine ⟨fun x y => (go x).trans (Reachable.trans ?_ (go y).symm)⟩
    exact h.link H (fun _ hu _ hv he' => ⟨he', Or.inl ⟨hu, hv⟩⟩) _ (hf x) _ (hf y)
  obtain ⟨T, ht, tree⟩ := hc.exists_isTree_le
  refine from_tree (ht.trans le) tree ?_
  intro x hx
  have hx' := mem_compl.mp hx
  have hy : ∀ y, T.Adj x y → y = f x := by
    intro y hxy
    rcases (ht hxy).2 with hm | hm | hm
    · exact (hx' hm.1).elim
    · exact hm.2.symm
    · exact (hx' (hm.2 ▸ hf y)).elim
  obtain ⟨z, hz⟩ := (mem_support T).mp (by rw [tree.connected.preconnected.support_eq_univ]; trivial :
    x ∈ T.support)
  exact degree_eq_one_iff_existsUnique_adj.mpr ⟨z, hz, fun y hxy => (hy y hxy).trans (hy z hz).symm⟩

lemma bipartite (ha : Free G A) (hd : Free G D) (hs : D ⊆ Aᶜ) :
    ((A.card + D.card : ℕ) : ℝ) ≤ b G := by
  have hdis : Disjoint A D := disjoint_left.mpr fun _ hx hy => (mem_compl.mp (hs hy)) hx
  unfold b
  rw [← card_union_of_disjoint hdis]
  norm_cast
  unfold largestInducedBipartiteSubgraphSize
  apply le_csSup
  · exact ⟨Fintype.card V, fun n ⟨t, _, ht⟩ => ht ▸ t.card_le_univ⟩
  refine ⟨A ∪ D, (induce_isBipartite_iff_exists_coloring _ _).mpr ?_, rfl⟩
  refine ⟨fun x => if x ∈ A then 0 else 1, ?_⟩
  intro x hx y hy hxy
  by_cases hxa : x ∈ A <;> by_cases hya : y ∈ A
  · exact (ha x hxa y hya hxy).elim
  · simp [hxa, hya]
  · simp [hxa, hya]
  exact (hd x ((mem_union.mp hx).resolve_left hxa) y ((mem_union.mp hy).resolve_left hya) hxy).elim

omit [DecidableEq V] in
lemma enlarge {P : Finset V → Prop} (he : ∃ U, P U) :
    ∃ U, P U ∧ ∀ W, P W → W.card ≤ U.card := by
  classical
  obtain ⟨W, hw⟩ := he
  let z := univ.filter P
  obtain ⟨U, hu, hm⟩ := exists_max_image z card ⟨W, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

omit [Fintype V] in
lemma Free.add (h : Free G D) {y : V} (hn : ∀ x ∈ D, ¬ G.Adj x y) :
    Free G (insert y D) := by
  intro u hu v hv
  rcases mem_insert.mp hu with h1 | h1 <;> rcases mem_insert.mp hv with h2 | h2
  · rw [h1, h2]; exact G.irrefl
  · rw [h1]; exact fun he => hn v h2 he.symm
  · rw [h2]; exact hn u h1
  · exact h u h1 v h2


omit [Fintype V] in
lemma Linked.extend (h : Linked G S) {x z : V} (hx : x ∈ S) (hxz : G.Adj x z) :
    Linked G (insert z S) := by
  have ht : Grows G S S := ⟨Subset.rfl, h, fun _ ha hb => (hb ha).elim⟩
  have hg : Grows G S (insert z S) := by
    refine ht.expand Subset.rfl Subset.rfl (subset_insert _ _) ?_
    intro u hu hu'
    rw [(mem_insert.mp hu).resolve_right hu']
    exact ⟨x, hx, hxz.symm⟩
  exact (hg.expand (subset_insert _ _) Subset.rfl Subset.rfl
    (fun _ hm hn => (hn hm).elim)).link

variable {K I : Finset V} {r : V}


/-- Each connector used after initialization contributes at most one
vertex to D. Representatives in the forbidden set must lie in I. -/
def Ready (G : SimpleGraph V) (K A I S : Finset V) : Prop :=
  Linked G S ∧ ∃ D ⊆ S ∩ K, Free G D ∧ D ∩ A ⊆ I ∧ S.card + 1 ≤ (S ∩ K).card + D.card

variable {F : Finset V}

omit [Fintype V] in
lemma Ready.extend (h : Ready G K A I S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ K) (hn : y ∉ S) (he : G.Adj x y) :
    Ready G K A I (insert y S) := by
  obtain ⟨hl, D, hd, hf, hi, hsz⟩ := h
  refine ⟨hl.extend hx he, D, hd.trans (inter_subset_inter (subset_insert _ _) Subset.rfl),
    hf, hi, ?_⟩
  rw [card_insert_of_notMem hn, insert_inter_of_mem hy,
    card_insert_of_notMem (fun h => hn (mem_inter.mp h).1)]
  omega

omit [Fintype V] in
lemma Ready.pay (h : Ready G K A I S) {x z y w : V} (hx : x ∈ S)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hy : y ∈ K) (hn : y ∉ S)
    (hw : w ∈ K) (hw' : w ∉ S) (hyw : w = y ∨ G.Adj y w)
    (hwi : w ∈ A → w ∈ I) (hfree : ∀ t ∈ S, ¬ G.Adj t w) :
    Ready G K A I (insert w (insert y (insert z S))) := by
  obtain ⟨hl, D, hd, hf, hi, hsz⟩ := h
  have hg := (hl.extend hx hxz).extend (mem_insert_self _ _) hzy
  refine ⟨?_, insert w D, ?_, hf.add (fun t ht => hfree t (mem_inter.mp (hd ht)).1), ?_, ?_⟩
  · rcases hyw with rfl | he
    · simpa using hg
    exact hg.extend (mem_insert_self _ _) he
  · exact insert_subset (mem_inter.mpr ⟨mem_insert_self _ _, hw⟩) (hd.trans (inter_subset_inter
      (((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _)) Subset.rfl))
  · intro t ht
    obtain ⟨ht', hta⟩ := mem_inter.mp ht
    rcases mem_insert.mp ht' with rfl | htd
    · exact hwi hta
    exact hi (mem_inter.mpr ⟨htd, hta⟩)
  · have hn' : w ∉ D := fun h => hw' (mem_inter.mp (hd h)).1
    rw [card_insert_of_notMem hn']
    have hyn : y ∉ insert z S := by simp [hzy.ne.symm, hn]
    have hsub : (S ∩ K).card ≤ ((insert z S) ∩ K).card :=
      card_le_card (inter_subset_inter (subset_insert _ _) Subset.rfl)
    have hsz' := card_insert_le z S
    by_cases hwin : w ∈ insert y (insert z S)
    · rw [insert_eq_of_mem hwin, card_insert_of_notMem hyn, insert_inter_of_mem hy,
        card_insert_of_notMem (fun h => hyn (mem_inter.mp h).1)]
      omega
    rw [card_insert_of_notMem hwin, card_insert_of_notMem hyn, insert_inter_of_mem hw,
      card_insert_of_notMem (fun h => hwin (mem_inter.mp h).1), insert_inter_of_mem hy,
      card_insert_of_notMem (fun h => hyn (mem_inter.mp h).1)]
    omega


/-- Every nonempty subset of K closed under steps of length one or two
within K must equal K. -/
def SquareConnected (G : SimpleGraph V) (K : Finset V) : Prop :=
  K.Nonempty ∧ ∀ T ⊆ K, T.Nonempty →
    (∀ x ∈ T, ∀ y ∈ K, G.Adj x y ∨ (∃ z, G.Adj x z ∧ G.Adj z y) → y ∈ T) → K ⊆ T

lemma span (hc : SquareConnected G K)
    (hp : ∀ x ∈ K, ∃ w ∈ K, (w = x ∨ G.Adj x w) ∧ (w ∈ A → w ∈ I)) :
    ∃ S, Ready G K A I S ∧ K ⊆ S := by
  obtain ⟨x, hx⟩ := hc.1
  obtain ⟨q, hq, _, hqa⟩ := hp x hx
  let P (W : Finset V) := q ∈ W ∧ Ready G K A I W
  have init : ∃ W, P W := by
    refine ⟨{q}, mem_singleton_self _, (start (G := G) (mem_singleton_self q)
      (fun _ h he => (he (mem_singleton.mp h)).elim)).link, {q},
      singleton_subset_iff.mpr (mem_inter.mpr ⟨mem_singleton_self _, hq⟩), ?_, ?_, by simp [hq]⟩
    · intro a ha b hb
      rw [mem_singleton.mp ha, mem_singleton.mp hb]
      exact G.irrefl
    · intro a ha
      obtain ⟨h, ha⟩ := mem_inter.mp ha
      rw [mem_singleton.mp h] at ha ⊢
      exact hqa ha
  obtain ⟨S, ⟨hqs, hs⟩, hm⟩ := enlarge init
  refine ⟨S, hs, ?_⟩
  have out (y : V) (hy : y ∈ K) (hn : y ∉ S) : ∀ x ∈ S, ¬ G.Adj x y := by
    intro x hx hxy
    have := hm _ ⟨mem_insert_of_mem hqs, hs.extend hx hy hn hxy⟩
    rw [card_insert_of_notMem hn] at this
    omega
  suffices h : K ⊆ S ∩ K from h.trans inter_subset_left
  refine hc.2 _ inter_subset_right ⟨q, mem_inter.mpr ⟨hqs, hq⟩⟩ ?_
  intro x hx y hy he
  refine mem_inter.mpr ⟨?_, hy⟩
  have hx := (mem_inter.mp hx).1
  by_contra hn
  obtain ⟨z, hxz, hzy⟩ := he.resolve_left (out y hy hn _ hx)
  obtain ⟨w, hw, hyw, hwi⟩ := hp y hy
  have hns : w ∉ S := by
    rcases hyw with rfl | he
    · exact hn
    exact fun h => out y hy hn _ h he.symm
  have hpay := hs.pay hx hxz hzy hy hn hw hns hyw hwi (out w hw hns)
  have := hm _ ⟨mem_insert_of_mem (mem_insert_of_mem (mem_insert_of_mem hqs)), hpay⟩
  have hlt : S ⊂ insert w (insert y (insert z S)) := by
    refine ⟨((subset_insert _ _).trans (subset_insert _ _)).trans (subset_insert _ _), ?_⟩
    exact fun h => hn (h (mem_insert_of_mem (mem_insert_self _ _)))
  exact (not_lt.mpr this) (card_lt_card hlt)

noncomputable def forbidden (G : SimpleGraph V) (A F : Finset V) : Finset V := by
  classical
  exact univ.filter fun x => x ∈ A ∨ x ∈ F ∨ ∃ y ∈ F, G.Adj x y

lemma outside (x : V) :
    x ∉ forbidden G A F ↔ x ∉ A ∧ x ∉ F ∧ ∀ y ∈ F, ¬ G.Adj x y := by
  classical
  simp [forbidden]

lemma combine (ha : Free G A) (hf : Free G F) (hfa : F ⊆ Aᶜ)
    (hd : Free G D) (hi : D ∩ forbidden G A F ⊆ I) :
    ((A.card + D.card + F.card : ℕ) : ℝ) ≤ b G + I.card := by
  let E := D \ forbidden G A F
  have h (x : V) (hx : x ∈ E) := (outside x).mp (mem_sdiff.mp hx).2
  have he : Free G (E ∪ F) := by
    intro x hx y hy
    rcases mem_union.mp hx with hx | hx <;> rcases mem_union.mp hy with hy | hy
    · exact hd _ (mem_sdiff.mp hx).1 _ (mem_sdiff.mp hy).1
    · exact (h x hx).2.2 y hy
    · exact fun a => (h y hy).2.2 x hx a.symm
    · exact hf x hx y hy
  have hs : E ∪ F ⊆ Aᶜ := union_subset (fun x hx => mem_compl.mpr (h x hx).1) hfa
  have hb := bipartite ha he hs
  rw [card_union_of_disjoint (disjoint_left.mpr fun x hx => (h x hx).2.1)] at hb
  refine le_trans ?_ (add_le_add_left hb _)
  norm_cast
  have hh : E.card + (D ∩ forbidden G A F).card = D.card :=
    card_sdiff_add_card_inter _ _
  have := card_le_card hi
  omega

lemma dominate [Nontrivial V] [DecidableRel G.Adj] {O : Finset V} (hko : K ⊆ O)
    (hs : Ready G K (forbidden G A F) I S) (hks : K ⊆ S) (ha : Free G A)
    (hF : Free G F) (hfa : F ⊆ Aᶜ)
    (he : ∀ x ∉ O, ∃ y ∈ S, G.Adj x y) (ho : ∀ x ∈ O \ K, ∃ y ∉ O, G.Adj x y) :
    1 + (A.card : ℝ) + (Oᶜ.card : ℝ) + F.card ≤ Ls G + b G + I.card := by
  classical
  obtain ⟨hl, D, hd, hf, hi, hsz⟩ := hs
  have hg : Grows G S (S ∪ Oᶜ) := by
    refine ⟨subset_union_left, hl, ?_⟩
    intro x hx hn
    obtain ⟨y, hy, hxy⟩ := he x (mem_compl.mp ((mem_union.mp hx).resolve_left hn))
    exact ⟨y, hy, hxy⟩
  have hex : ∀ x ∈ O \ K, ∃ y ∉ O, G.Adj x y :=
    ho
  choose! f hf' hff using hex
  let T := S ∪ (O \ K).image f
  have hgt : Grows G T univ := by
    refine hg.expand subset_union_left (union_subset subset_union_left ?_) (subset_univ _) ?_
    · intro y hy
      obtain ⟨x, hx, rfl⟩ := mem_image.mp hy
      exact mem_union_right _ (mem_compl.mpr (hf' x hx))
    · intro x _ hx
      have hx' : x ∈ O \ K := by
        simp only [mem_union, mem_compl, not_or, not_not] at hx
        exact mem_sdiff.mpr ⟨hx.2, fun h => hx.1 (hks h)⟩
      exact ⟨f x, mem_union_right _ (mem_image_of_mem f hx'), hff x hx'⟩
  have hbd := combine ha hF hfa hf hi
  rw [add_assoc (Ls G) (b G)]
  refine le_trans ?_ (add_le_add hgt.leaves hbd)
  norm_cast
  have hst : T.card ≤ S.card + (O \ K).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset hko] at hst
  have := card_le_card hko
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := K))
  have := card_compl_add_card O
  have := card_compl_add_card T
  omega

open scoped Classical in
noncomputable def boundary (G : SimpleGraph V) (K : Finset V) : Finset V :=
  Kᶜ.filter fun x => ∃ y ∈ K, G.Adj x y

lemma mem_boundary (x : V) :
    x ∈ boundary G K ↔ x ∉ K ∧ ∃ y ∈ K, G.Adj x y := by
  classical
  simp [boundary]

/-- Every vertex outside the closed neighbourhood of K has a neighbour
in its external boundary. -/
def WithinTwo (G : SimpleGraph V) (K : Finset V) : Prop :=
  ∀ x ∉ K, x ∉ boundary G K → ∃ y ∈ boundary G K, G.Adj x y

open scoped Classical in
noncomputable def unpaid (G : SimpleGraph V) [DecidableRel G.Adj] (K A F : Finset V) : Finset V :=
  K.filter fun x => ∀ y ∈ K, y = x ∨ G.Adj x y → y ∈ forbidden G A F

variable [Nontrivial V] [DecidableRel G.Adj]

theorem square_bound (hc : SquareConnected G K) (hr : WithinTwo G K)
    (ha : Free G A) (hf : Free G F) (hfa : F ⊆ Aᶜ) :
    1 + (A.card : ℝ) + (boundary G K).card + F.card ≤
      Ls G + b G + (unpaid G K A F).card := by
  classical
  have hp (x : V) (hx : x ∈ K) :
      ∃ w ∈ K, (w = x ∨ G.Adj x w) ∧ (w ∈ forbidden G A F → w ∈ unpaid G K A F) := by
    by_cases h : ∀ w ∈ K, w = x ∨ G.Adj x w → w ∈ forbidden G A F
    · exact ⟨x, hx, Or.inl rfl, fun _ => mem_filter.mpr ⟨hx, h⟩⟩
    push Not at h
    obtain ⟨w, hw, he, hn⟩ := h
    exact ⟨w, hw, he, fun h => (hn h).elim⟩
  obtain ⟨S, hs, hks⟩ := span hc hp
  have hk : K ⊆ (boundary G K)ᶜ := fun x h =>
    mem_compl.mpr (fun hm => ((mem_boundary x).mp hm).1 h)
  have he (x : V) (hx : x ∉ (boundary G K)ᶜ) : ∃ y ∈ S, G.Adj x y := by
    obtain ⟨y, hy, e⟩ := ((mem_boundary x).mp (by simpa using hx : x ∈ boundary G K)).2
    exact ⟨_, hks hy, e⟩
  have ho (x : V) (hx : x ∈ (boundary G K)ᶜ \ K) :
      ∃ y ∉ (boundary G K)ᶜ, G.Adj x y := by
    obtain ⟨h, h'⟩ := mem_sdiff.mp hx
    obtain ⟨y, hy, e⟩ := hr x h' (mem_compl.mp h)
    exact ⟨_, by simpa using hy, e⟩
  simpa only [compl_compl] using dominate hk hs hks ha hf hfa he ho

theorem square180 (G : SimpleGraph V) [DecidableRel G.Adj]
    (A K F : Finset V) (ha : Free G A) (hf : Free G F) (hfa : F ⊆ Aᶜ)
    (hc : SquareConnected G K) (hr : WithinTwo G K)
    (h : ∀ x, G.indepNum + G.distEven x + (unpaid G K A F).card ≤
      A.card + (boundary G K).card + F.card) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  obtain ⟨x, _, he⟩ := mem_image.mp (max'_mem (univ.image (distEven G)) (by simp))
  have hz : (G.indepNum : ℝ) + G.distEven x + (unpaid G K A F).card ≤
      A.card + (boundary G K).card + (F.card : ℝ) := by exact_mod_cast h x
  dsimp only
  rw [← he]
  linarith [square_bound hc hr ha hf hfa]

end FC2Square

#print axioms FC2Square.square_bound
#print axioms FC2Square.square180
