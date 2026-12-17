import FormalConjectures.WrittenOnTheWallII.GraphConjecture180

/-!
# A seeded growth argument for WOWII 180

Start with any linked set Z meeting the first layer, and an independent
reserve F disjoint from A. Only odd vertices needed to cover the next
even layer need enter the core K. New representatives may not touch F.
A whole component already reached from Z needs no new representative.
The initial growth and leaf lemmas are adapted from the FC-1 proofs.
-/
open SimpleGraph Finset
namespace FC2Growth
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
def Ready (G : SimpleGraph V) (k : ℕ) (K A I S : Finset V) : Prop :=
  Linked G S ∧ ∃ D ⊆ S ∩ K, Free G D ∧ D ∩ A ⊆ I ∧ S.card ≤ (S ∩ K).card + D.card + k

variable {k : ℕ} {Z F : Finset V}

omit [Fintype V] in
lemma Ready.extend (h : Ready G k K A I S) {x y : V}
    (hx : x ∈ S) (hy : y ∈ K) (hn : y ∉ S) (he : G.Adj x y) :
    Ready G k K A I (insert y S) := by
  obtain ⟨hl, D, hd, hf, hi, hsz⟩ := h
  refine ⟨hl.extend hx he, D, hd.trans (inter_subset_inter (subset_insert _ _) Subset.rfl),
    hf, hi, ?_⟩
  rw [card_insert_of_notMem hn, insert_inter_of_mem hy,
    card_insert_of_notMem (fun h => hn (mem_inter.mp h).1)]
  omega

omit [Fintype V] in
lemma Ready.pay (h : Ready G k K A I S) {x z y w : V} (hx : x ∈ S)
    (hxz : G.Adj x z) (hzy : G.Adj z y) (hy : y ∈ K) (hn : y ∉ S)
    (hw : w ∈ K) (hw' : w ∉ S) (hyw : w = y ∨ G.Adj y w)
    (hwi : w ∈ A → w ∈ I) (hfree : ∀ t ∈ S, ¬ G.Adj t w) :
    Ready G k K A I (insert w (insert y (insert z S))) := by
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


/-- The seed may already meet several components. -/
lemma span (hz : Linked G Z) (hp : ∀ x ∈ K, x ∉ Z →
    ∃ w ∈ K, (w = x ∨ G.Adj x w) ∧ (w ∈ A → w ∈ I))
    (crossing : ∀ S : Finset V, Z ⊆ S →
      (∀ x ∈ S, ∀ z y, G.Adj x z → G.Adj z y → y ∈ K → y ∈ S) → K ⊆ S) :
    ∃ S, Z ⊆ S ∧ Ready G (Z \ K).card K A I S ∧ K ⊆ S := by
  let P (W : Finset V) := Z ⊆ W ∧ Ready G (Z \ K).card K A I W
  have init : ∃ W, P W := by
    refine ⟨Z, Subset.rfl, hz, ∅, empty_subset _, ?_, by simp, ?_⟩
    · simp [Free]
    · have h := card_sdiff_add_card_inter Z K
      rw [card_empty]
      omega
  obtain ⟨S, ⟨hqs, hs⟩, hm⟩ := enlarge init
  refine ⟨S, hqs, hs, crossing S hqs ?_⟩
  have out (y : V) (hy : y ∈ K) (hn : y ∉ S) : ∀ x ∈ S, ¬ G.Adj x y := by
    intro x hx hxy
    have := hm _ ⟨hqs.trans (subset_insert _ _), hs.extend hx hy hn hxy⟩
    rw [card_insert_of_notMem hn] at this
    omega
  intro x hx z y hxz hzy hy
  by_contra hn
  obtain ⟨w, hw, hyw, hwi⟩ := hp y hy (fun h => hn (hqs h))
  have hns : w ∉ S := by
    rcases hyw with rfl | he
    · exact hn
    exact fun h => out y hy hn _ h he.symm
  have hpay := hs.pay hx hxz hzy hy hn hw hns hyw hwi (out w hw hns)
  have := hm _ ⟨((hqs.trans (subset_insert _ _)).trans (subset_insert _ _)).trans (subset_insert _ _), hpay⟩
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
    (hs : Ready G k K (forbidden G A F) I S) (hks : K ⊆ S) (ha : Free G A)
    (hF : Free G F) (hfa : F ⊆ Aᶜ)
    (he : ∀ x ∉ O, ∃ y ∈ S, G.Adj x y) (ho : ∀ x ∈ O, ∃ y ∉ O, G.Adj x y) :
    (A.card : ℝ) + (Oᶜ.card : ℝ) + F.card ≤ Ls G + b G + I.card + k := by
  classical
  obtain ⟨hl, D, hd, hf, hi, hsz⟩ := hs
  have hg : Grows G S (S ∪ Oᶜ) := by
    refine ⟨subset_union_left, hl, ?_⟩
    intro x hx hn
    obtain ⟨y, hy, hxy⟩ := he x (mem_compl.mp ((mem_union.mp hx).resolve_left hn))
    exact ⟨y, hy, hxy⟩
  have hex : ∀ x ∈ O \ K, ∃ y ∉ O, G.Adj x y :=
    fun x hx => ho x (mem_sdiff.mp hx).1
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
  refine le_trans ?_ (add_le_add_left (add_le_add hgt.leaves hbd) _)
  norm_cast
  have hst : T.card ≤ S.card + (O \ K).card :=
    (card_union_le _ _).trans (Nat.add_le_add_left card_image_le _)
  rw [card_sdiff_of_subset hko] at hst
  have := card_le_card hko
  have := card_le_card (inter_subset_right (s₁ := S) (s₂ := K))
  have := card_compl_add_card O
  have := card_compl_add_card T
  omega

omit [Fintype V] [DecidableEq V] in
lemma descend (hc : G.Connected) {x : V} (hne : x ≠ r) :
    ∃ z, G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist x r
  cases p with
  | nil => exact (hne rfl).elim
  | @cons _ z _ h p =>
    refine ⟨z, h, ?_⟩
    rw [dist_comm, dist_comm (u := r) (v := z)]
    have hl := dist_le p
    have hu := hc.dist_triangle (u := x) (v := z) (w := r)
    rw [dist_eq_one_iff_adj.mpr h] at hu
    rw [Walk.length_cons] at hp
    omega

omit [Fintype V] [DecidableEq V] in
def Child (G : SimpleGraph V) (r x : V) : Prop :=
  ∃ z, G.Adj x z ∧ G.dist r z = G.dist r x + 1

noncomputable def oddSet (G : SimpleGraph V) (r : V) : Finset V :=
  (univ.filter fun x => Even (G.dist r x))ᶜ

lemma odd_iff (x : V) : x ∈ oddSet G r ↔ G.dist r x % 2 = 1 := by
  simp only [oddSet, mem_compl, mem_filter, mem_univ, true_and, Nat.even_iff]
  omega

lemma parent (hc : G.Connected) {x : V} (hx : x ∈ oddSet G r) :
    ∃ z ∉ oddSet G r, G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  have hx' := (odd_iff _).mp hx
  obtain ⟨z, he, hd⟩ := descend hc (r := r) (x := x)
    (fun e => by rw [e, dist_self] at hx'; omega)
  exact ⟨z, by rw [odd_iff]; omega, he, hd⟩

lemma oddParent (hc : G.Connected) {x : V} (hx : x ∉ oddSet G r) (hn : x ≠ r) :
    ∃ z ∈ oddSet G r, Child G r z ∧ G.Adj x z ∧ G.dist r x = G.dist r z + 1 := by
  rw [odd_iff] at hx
  obtain ⟨z, he, hd⟩ := descend hc hn
  exact ⟨z, by rw [odd_iff]; omega, ⟨x, he.symm, hd⟩, he, hd⟩


/-- Each non-root even vertex has a predecessor in K or a neighbour in the seed. -/
def Covers (G : SimpleGraph V) (r : V) (K Z : Finset V) : Prop :=
  K ⊆ oddSet G r ∧ ∀ x ∉ oddSet G r, x ≠ r →
    (∃ y ∈ K, G.Adj x y ∧ G.dist r x = G.dist r y + 1) ∨ ∃ y ∈ Z, G.Adj x y

lemma Covers.reach (hc : G.Connected) (cover : Covers G r K Z) {q : V}
    (hqr : G.Adj q r) (S : Finset V) (hzs : Z ⊆ S) (hq : q ∈ S)
    (close : ∀ x ∈ S, ∀ z y, G.Adj x z → G.Adj z y → y ∈ K → y ∈ S) :
    K ⊆ S := by
  intro x hx
  induction x using WellFounded.induction (measure (G.dist r)).wf with
  | h x ih =>
    obtain ⟨z, hz, hxz, hd⟩ := parent hc (cover.1 hx)
    by_cases hzr : z = r
    · subst z
      exact close q hq r x hqr hxz.symm hx
    rcases cover.2 z hz hzr with ⟨y, hy, hzy, hd'⟩ | ⟨y, hy, hzy⟩
    · exact close y (ih y (show G.dist r y < G.dist r x by omega) hy) z x hzy.symm hxz.symm hx
    exact close y (hzs hy) z x hzy.symm hxz.symm hx

/-- Only count an obstruction when neither the vertex nor a neighbour in
the selected odd set can be used as an extra vertex of the second colour.
The initial seed Z is exempt. -/
noncomputable def blocked (G : SimpleGraph V) [DecidableRel G.Adj] (K Z A F : Finset V) : Finset V := by
  classical
  exact (K \ Z).filter fun x => ∀ w ∈ K, w = x ∨ G.Adj x w → w ∈ forbidden G A F

variable [Nontrivial V] [DecidableRel G.Adj]

/-- Quantitative form with a freely chosen seed and a preselected independent set. -/
theorem seeded {R : Finset V} (hc : G.Connected) (ha : Free G A) (hf : Free G F) (hfa : F ⊆ Aᶜ)
    (cover : Covers G r K Z) (hz : Linked G Z)
    (hsave : R ⊆ oddSet G r \ K) (hsaved : ∀ x ∈ R, ∃ y ∈ Z, G.Adj x y)
    (startEdge : ∃ q ∈ Z ∩ K, G.Adj q r) :
    (A.card : ℝ) + (distEven G r : ℝ) + F.card + R.card ≤
      Ls G + b G + (blocked G K Z A F).card + (Z \ K).card := by
  classical
  obtain ⟨q, hq, he⟩ := startEdge
  obtain ⟨hqz, hqk⟩ := mem_inter.mp hq
  have hp (x : V) (hx : x ∈ K) (hn : x ∉ Z) :
      ∃ w ∈ K, (w = x ∨ G.Adj x w) ∧ (w ∈ forbidden G A F → w ∈ blocked G K Z A F) := by
    by_cases h : ∀ w ∈ K, w = x ∨ G.Adj x w → w ∈ forbidden G A F
    · exact ⟨x, hx, Or.inl rfl, fun _ => mem_filter.mpr ⟨mem_sdiff.mpr ⟨hx, hn⟩, h⟩⟩
    push Not at h
    obtain ⟨w, hw, hw', hw''⟩ := h
    exact ⟨w, hw, hw', fun h => (hw'' h).elim⟩
  obtain ⟨T, hzt, ht, hsub⟩ := span hz hp (fun S hs => cover.reach hc he S hs (hs hqz))
  have hk : K ⊆ oddSet G r \ R := by
    intro x hx
    exact mem_sdiff.mpr ⟨cover.1 hx, fun h => (mem_sdiff.mp (hsave h)).2 hx⟩
  have hbound := dominate hk ht hsub ha hf hfa
    (by
      intro x hx
      by_cases hxr : x ∈ R
      · obtain ⟨y, hy, hxy⟩ := hsaved x hxr
        exact ⟨y, hzt hy, hxy⟩
      by_cases hr : x = r
      · subst x; exact ⟨q,hsub hqk,he.symm⟩
      have hxo : x ∉ oddSet G r := fun h => hx (mem_sdiff.mpr ⟨h, hxr⟩)
      rcases cover.2 x hxo hr with ⟨y, hy, hxy, -⟩ | ⟨y, hy, hxy⟩
      · exact ⟨y, hsub hy, hxy⟩
      exact ⟨y, hzt hy, hxy⟩)
    (by
      intro x hx
      obtain ⟨y, hy, hxy, -⟩ := parent hc (mem_sdiff.mp hx).1
      exact ⟨y, fun h => hy (mem_sdiff.mp h).1, hxy⟩)
  have heq : ((oddSet G r \ R)ᶜ : Finset V).card = G.distEven r + R.card := by
    have hrs : R ⊆ oddSet G r := hsave.trans sdiff_subset
    have e : G.distEven r = ((oddSet G r)ᶜ : Finset V).card := by simp [distEven, oddSet]
    rw [e, card_compl, card_compl, card_sdiff_of_subset hrs]
    have := card_le_card hrs
    have := (oddSet G r).card_le_univ
    omega
  rw [heq, Nat.cast_add] at hbound
  linarith

/-- The two colour classes need not include a maximum independent set.
A loss in the first class can be compensated by extra vertices in the other,
or by omitted odd vertices already dominated from Z. -/
theorem certificate (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (r : V) (hr : ∀ x, G.distEven x ≤ G.distEven r)
    (A K Z F R : Finset V) (ha : Free G A)
    (hf : Free G F) (hfa : F ⊆ Aᶜ) (cover : Covers G r K Z) (hz : Linked G Z)
    (hsave : R ⊆ oddSet G r \ K) (hsaved : ∀ x ∈ R, ∃ y ∈ Z, G.Adj x y)
    (hstart : ∃ q ∈ Z ∩ K, G.Adj q r)
    (budget : 1 + G.indepNum + (blocked G K Z A F).card + (Z \ K).card ≤ A.card + F.card + R.card) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  have he : (Finset.univ.image (distEven G)).max' (by simp) ≤ distEven G r := by
    apply max'_le
    intro x hx
    obtain ⟨y, _, rfl⟩ := mem_image.mp hx
    exact hr y
  have hreal : ((Finset.univ.image (distEven G)).max' (by simp) : ℝ) ≤ distEven G r :=
    by exact_mod_cast he
  have hd := seeded h ha hf hfa cover hz hsave hsaved hstart
  have hbudget : 1 + (G.indepNum : ℝ) + (blocked G K Z A F).card + (Z \ K).card ≤
      A.card + (F.card : ℝ) + R.card :=
    by exact_mod_cast budget
  dsimp only
  linarith

theorem sufficient (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (r : V) (hr : ∀ x, G.distEven x ≤ G.distEven r)
    (A K Z F : Finset V) (ha : G.IsNIndepSet G.indepNum A)
    (hf : Free G F) (hfa : F ⊆ Aᶜ) (cover : Covers G r K Z) (hz : Linked G Z)
    (hstart : ∃ q ∈ Z ∩ K, G.Adj q r)
    (budget : 1 + (blocked G K Z A F).card + (Z \ K).card ≤ F.card) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  have hfree : Free G A := fun _ hx _ hy he => ha.isIndepSet hx hy he.ne he
  apply certificate G h r hr A K Z F ∅ hfree hf hfa cover hz (empty_subset _) (by simp) hstart
  rw [ha.card_eq, card_empty]
  omega

omit [Nontrivial V] in
lemma no_block (h : K ⊆ Z) : blocked G K Z A F = ∅ := by
  classical
  simp [blocked, sdiff_eq_empty_iff_subset.mpr h]

omit [Fintype V] [Nontrivial V] [DecidableRel G.Adj] in
lemma clique_linked (h : ∀ x ∈ K, ∀ y ∈ K, x ≠ y → G.Adj x y) : Linked G K := by
  intro H hh x hx y hy
  by_cases e : x = y
  · rw [e]
  exact (hh x hx y hy (h x hx y hy e)).reachable

/-- In particular, if the root attaining the maximum has eccentricity
at most three, the conjectured bound always holds. -/
theorem shallow (G : SimpleGraph V) [DecidableRel G.Adj] (h : G.Connected)
    (r : V) (hr : ∀ x, G.distEven x ≤ G.distEven r)
    (short : ∀ x, G.dist r x ≤ 3) :
    let maxDistEven := (Finset.univ.image (distEven G)).max' (by simp)
    1 + (G.indepNum : ℝ) + maxDistEven ≤ Ls G + b G := by
  classical
  obtain ⟨A, hA⟩ := exists_isNIndepSet_indepNum (G := G)
  have ha : Free G A := fun _ hx _ hy he => hA.isIndepSet hx hy he.ne he
  obtain ⟨q, he⟩ := h.preconnected.exists_adj_of_nontrivial r
  let N := G.neighborFinset r
  have hN : ∀ x, x ∈ N ↔ G.Adj r x := fun x => G.mem_neighborFinset r x
  have hq : q ∈ N := (hN _).mpr he
  have hodd : N ⊆ oddSet G r := by
    intro x hx
    rw [odd_iff, dist_eq_one_iff_adj.mpr ((hN _).mp hx)]
  have step (x : V) (hx : x ∉ oddSet G r) (hne : x ≠ r) :
      ∃ y ∈ N, G.Adj x y ∧ G.dist r x = G.dist r y + 1 := by
    obtain ⟨y, hy, -, hxy, hd⟩ := oddParent h hx hne
    rw [odd_iff] at hy
    have := short x
    exact ⟨y, (hN _).mpr (dist_eq_one_iff_adj.mp (by omega)), hxy, hd⟩
  by_cases pair : ∃ x ∉ A, ∃ y ∉ A, x ≠ y ∧ ¬ G.Adj x y
  · obtain ⟨x, hx, y, hy, hne, hxy⟩ := pair
    have hf : Free G {x,y} := by
      exact Free.add (D := {y}) (by simp [Free]) (by simpa using fun e => hxy e.symm)
    have hz : Linked G (insert r N) := by
      have hs := start (G := G) (mem_insert_self r N) (fun z hz hn =>
        ((hN _).mp ((mem_insert.mp hz).resolve_left hn)).symm)
      exact (hs.expand (singleton_subset_iff.mpr (mem_insert_self _ _)) Subset.rfl Subset.rfl
        (fun _ hm hn => (hn hm).elim)).link
    refine sufficient G h r hr A N (insert r N) {x,y} hA hf (insert_subset (mem_compl.mpr hx) (singleton_subset_iff.mpr (mem_compl.mpr hy)))
      ⟨hodd, fun x hx hn => Or.inl (step x hx hn)⟩ hz ⟨q, mem_inter.mpr ⟨mem_insert_of_mem hq, hq⟩, he.symm⟩ ?_
    have hsub : insert r N \ N ⊆ {r} := by
      intro v hv
      exact mem_singleton.mpr ((mem_insert.mp (mem_sdiff.mp hv).1).resolve_right (mem_sdiff.mp hv).2)
    rw [no_block (subset_insert r N), card_empty, card_insert_of_notMem (by simp [hne]),
      card_singleton]
    have := card_le_card hsub
    rw [card_singleton] at this
    omega
  push Not at pair
  have inC (x : V) (hx : x ∉ oddSet G r) (hne : x ≠ r) :
      ∃ y ∈ N \ A, G.Adj x y ∧ G.dist r x = G.dist r y + 1 := by
    obtain ⟨y, hy, hxy, hd⟩ := step x hx hne
    refine ⟨y, mem_sdiff.mpr ⟨hy, ?_⟩, hxy, hd⟩
    intro hya
    have hry := (hN _).mp hy
    have hnr : r ∉ A := fun ht => ha _ ht _ hya hry
    have hnx : x ∉ A := fun ht => ha _ ht _ hya hxy
    have hd' := dist_eq_one_iff_adj.mpr (pair r hnr x hnx hne.symm)
    rw [odd_iff] at hx
    omega
  by_cases hn : (N \ A).Nonempty
  · obtain ⟨w, hw⟩ := hn
    have hwa := (mem_sdiff.mp hw).2
    have hz : Linked G (N \ A) := clique_linked (fun x hx y hy =>
      pair x (mem_sdiff.mp hx).2 y (mem_sdiff.mp hy).2)
    refine sufficient G h r hr A (N \ A) (N \ A) {w} hA (by simp [Free])
      (by simp [hwa]) ⟨sdiff_subset.trans hodd, fun x hx hn => Or.inl (inC x hx hn)⟩ hz
      ⟨w, mem_inter.mpr ⟨hw, hw⟩, ((hN _).mp (mem_sdiff.mp hw).1).symm⟩ ?_
    simp [no_block (Subset.rfl : N \ A ⊆ N \ A)]
  have hqa : q ∈ A := by
    by_contra ht
    exact hn ⟨q, mem_sdiff.mpr ⟨hq, ht⟩⟩
  have hrna : r ∉ A := fun ht => ha _ ht _ hqa he
  have cover : Covers G r {q} {q} := by
    refine ⟨singleton_subset_iff.mpr (hodd hq), fun x hx hx' => ?_⟩
    obtain ⟨z, hz, -⟩ := inC x hx hx'
    exact (hn ⟨z,hz⟩).elim
  refine sufficient G h r hr A {q} {q} {r} hA (by simp [Free]) (by simp [hrna])
    cover (clique_linked (by simp)) ⟨q, by simp, he.symm⟩ ?_
  simp [no_block (Subset.rfl : ({q} : Finset V) ⊆ {q})]

end FC2Growth
#print axioms FC2Growth.seeded
#print axioms FC2Growth.certificate
#print axioms FC2Growth.sufficient
#print axioms FC2Growth.shallow
