import FormalConjectures.WrittenOnTheWallII.GraphConjecture190

/-!
A necessary condition for the hypotheses of WOWII 190. Given a family
of disjoint closed neighbourhoods of vertices of degree at least σ ≥ 2,
one can grow a spanning tree with at least 2 + (σ−2)k leaves, where k
is the size of the family. Apply this bound to every third vertex of a
geodesic, allowing for one exceptional vertex below the second degree.
The initial growth and degree lemmas are adapted from FC-1 (177, 180).
-/
open SimpleGraph Finset
namespace FC190
variable {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
-- Reachability inside S, phrased universally to avoid moving between subtypes.
def Linked (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ (H : SimpleGraph V), (∀ x ∈ S, ∀ y ∈ S, G.Adj x y → H.Adj x y) →
    ∀ x ∈ S, ∀ y ∈ S, H.Reachable x y

structure Grows (G : SimpleGraph V) (S U : Finset V) : Prop where
  sub : S ⊆ U
  link : Linked G S
  near : ∀ x ∈ U, x ∉ S → ∃ y ∈ S, G.Adj x y

variable {S U : Finset V}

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

omit [DecidableEq V] in
lemma enlarge {P : Finset V → Prop} (he : ∃ U, P U) :
    ∃ U, P U ∧ ∀ W, P W → W.card ≤ U.card := by
  classical
  obtain ⟨W, hw⟩ := he
  let z := univ.filter P
  obtain ⟨U, hu, hm⟩ := exists_max_image z card ⟨W, mem_filter.mpr ⟨mem_univ _, hw⟩⟩
  exact ⟨U, (mem_filter.mp hu).2, fun T ht => hm T (mem_filter.mpr ⟨mem_univ _, ht⟩)⟩

lemma exception [DecidableRel G.Adj] [Nontrivial V] :
    ∃ r : V, ∀ x, x ≠ r → secondSmallestDegree G ≤ G.degree x := by
  let ds := degreeSequence G
  have hlen : 2 ≤ ds.length := by
    simpa [ds, degreeSequence] using Nat.succ_le_of_lt (Fintype.one_lt_card (α := V))
  obtain ⟨a, b, t, e⟩ : ∃ a b t, ds = a :: b :: t := by
    cases ed : ds with
    | nil => simp [ed] at hlen
    | cons a t =>
      cases et : t with
      | nil => simp [ed, et] at hlen
      | cons b t => exact ⟨_, _, _, rfl⟩
  have hs : ds.Pairwise (· ≤ ·) := by simp [ds, degreeSequence]
  rw [e, List.pairwise_cons, List.pairwise_cons] at hs
  have ha : a ∈ univ.val.map (fun v => G.degree v) := by
    have := show a ∈ ds by rw [e]; simp
    simpa [ds, degreeSequence] using this
  obtain ⟨r, hr, her⟩ := Multiset.mem_map.mp ha
  refine ⟨r, ?_⟩
  intro x hx
  have co : (↑ds : Multiset ℕ) = univ.val.map (fun v => G.degree v) := by simp [ds, degreeSequence]
  have hm : G.degree x ∈ (univ.erase r).val.map (fun v => G.degree v) :=
    Multiset.mem_map_of_mem _ (mem_erase.mpr ⟨hx, mem_univ _⟩ : x ∈ univ.erase r)
  rw [erase_val, Multiset.map_erase_of_mem _ _ hr, ← co, e, her] at hm
  have hb : G.degree x = b ∨ G.degree x ∈ t := by simpa using hm
  have eq : secondSmallestDegree G = b := by change ds.getD 1 0 = b; rw [e]; rfl
  rw [eq]
  exact hb.elim (fun h => h.ge) (hs.2.1 _)


variable [Nontrivial V] [DecidableRel G.Adj]

omit [Fintype V] [DecidableEq V] [Nontrivial V] [DecidableRel G.Adj] in
lemma closed (hc : G.Connected) {p : V → Prop}
    (edge : ∀ x y, p x → G.Adj x y → p y) {x y : V} (hx : p x) : p y := by
  obtain ⟨w⟩ := hc x y
  induction w with
  | nil => exact hx
  | cons h _ ih => exact ih (edge _ _ hx h)


/-- Any partially grown connected core can be extended to cover the graph
without decreasing the number of prospective leaves. -/
lemma frontier (hc : G.Connected) (h : Grows G S U) (hne : U.Nonempty) :
    ((U.card - S.card : ℕ) : ℝ) ≤ Ls G := by
  let P (W : Finset V) := U ⊆ W ∧ ∃ T, Grows G T W ∧ T.card + U.card ≤ W.card + S.card
  obtain ⟨W, ⟨huw, T, ht, hsz⟩, hm⟩ :=
    enlarge (P := P) ⟨U, Subset.rfl, S, h, by omega⟩
  have hedge : ∀ x y, x ∈ W → G.Adj x y → y ∈ W := by
    intro x y hx hxy
    by_contra hy
    have := card_insert_of_notMem hy
    have := card_insert_le x T
    have := hm (insert y W) ⟨huw.trans (subset_insert _ _), insert x T, ht.step hx hxy, by omega⟩
    omega
  obtain ⟨v,hv⟩ := hne
  have he : W = univ := eq_univ_of_forall (fun _ => closed hc hedge (huw hv))
  subst W
  refine le_trans ?_ ht.leaves
  norm_cast
  rw [card_univ] at hsz
  rw [card_compl]
  omega

/-- All edges from v can be used to start the growth process. -/
lemma degree_bound (hc : G.Connected) (v : V) : (G.degree v : ℝ) ≤ Ls G := by
  have hg : Grows G {v} (insert v (G.neighborFinset v)) := by
    refine start (mem_insert_self _ _) ?_
    intro x hx hn
    exact ((G.mem_neighborFinset _ _).mp ((mem_insert.mp hx).resolve_left hn)).symm
  have := frontier hc hg ⟨v, mem_insert_self _ _⟩
  rw [card_insert_of_notMem (by simp), card_neighborFinset_eq_degree, card_singleton,
    Nat.add_sub_cancel] at this
  exact this

omit [Nontrivial V] in
def ball1 (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  insert x (G.neighborFinset x)

omit [Nontrivial V] in
lemma center_mem (x : V) : x ∈ ball1 G x := mem_insert_self _ _

omit [Nontrivial V] in
lemma card_ball1 (x : V) : (ball1 G x).card = G.degree x + 1 := by
  simp [ball1]

omit [Nontrivial V] in
lemma Grows.join (hs : Grows G S U) (x y z : V)
    (hx : x ∈ U) (he : G.Adj x y) (hy : y ∈ ball1 G z) :
    Grows G (insert z (insert y (insert x S))) (U ∪ ball1 G z) := by
  have step : Grows G (insert y (insert x S)) (insert z (insert y U)) := by
    refine (hs.step hx he).expand (subset_insert _ _)
      (insert_subset (mem_insert_self _ _) (insert_subset (mem_insert_of_mem hx)
        (hs.sub.trans (subset_insert _ _)))) (subset_insert _ _) ?_
    intro v hv hn
    rw [(mem_insert.mp hv).resolve_right hn]
    have hn' : y ≠ z := by
      intro h
      exact hn ((mem_insert.mp hv).elim (fun e => mem_insert.mpr (.inl (e.trans h.symm))) id)
    exact ⟨y, mem_insert_self _ _, (G.mem_neighborFinset _ _).mp
      ((mem_insert.mp hy).resolve_left hn')⟩
  refine step.expand (subset_insert _ _) (insert_subset (mem_insert_self _ _)
      (step.sub.trans Subset.rfl)) (insert_subset (mem_union_right _ (center_mem _))
      (insert_subset (mem_union_right _ hy) subset_union_left)) ?_
  intro v hv hn
  have hb : v ∈ ball1 G z := (mem_union.mp hv).resolve_left
    (fun h => hn (mem_insert_of_mem (mem_insert_of_mem h)))
  have hnz : v ≠ z := fun e => hn (mem_insert.mpr (.inl e))
  exact ⟨z, mem_insert_self _ _, ((G.mem_neighborFinset _ _).mp
    ((mem_insert.mp hb).resolve_left hnz)).symm⟩

omit [Nontrivial V] in
def Packed (G : SimpleGraph V) [DecidableRel G.Adj] (T : Finset V) : Prop :=
  ∀ c ∈ T, ∀ d ∈ T, ∀ y ∈ ball1 G c, y ∈ ball1 G d → c = d

/-- Credit every packed star in full when growing into it for the first time.
The initial star contributes all its neighbours. Later ones cost at most
two potential leaves each, one for each end of the joining edge. -/
theorem packing (hc : G.Connected) {T : Finset V} (hne : T.Nonempty)
    (hp : Packed G T) {b : ℕ} (hdeg : ∀ c ∈ T, 2+b ≤ G.degree c) :
    ((2 + T.card * b : ℕ) : ℝ) ≤ Ls G := by
  obtain ⟨r, hr⟩ := hne
  let P (W : Finset V) := r ∈ W ∧
    (∀ c ∈ T, ∀ y ∈ ball1 G c, y ∈ W → ball1 G c ⊆ W) ∧
    ∃ Q, Grows G Q W ∧ Q.card + 2 + (T ∩ W).card * b ≤ W.card
  have init : P (ball1 G r) := by
    refine ⟨center_mem _, ?_, {r}, start (center_mem _) ?_, ?_⟩
    · intro c hct y hy hy'
      rw [hp c hct r hr y hy hy']
    · intro v hv hn
      exact ((G.mem_neighborFinset _ _).mp ((mem_insert.mp hv).resolve_left hn)).symm
    · have hle : (T ∩ ball1 G r).card ≤ 1 := by
        have sub : T ∩ ball1 G r ⊆ {r} := fun x hx => mem_singleton.mpr
          (hp x (mem_inter.mp hx).1 r hr x (center_mem _) (mem_inter.mp hx).2)
        simpa using card_le_card sub
      rw [card_singleton, card_ball1]
      have := Nat.mul_le_mul_right b hle
      have := hdeg r hr
      omega
  obtain ⟨W, ⟨hrw, hfull, Q, hq, hsize⟩, hm⟩ := enlarge (P := P) ⟨_, init⟩
  have closedW (x y : V) (hx : x ∈ W) (he : G.Adj x y) : y ∈ W := by
    by_contra hy
    by_cases hit : ∃ c ∈ T, y ∈ ball1 G c
    · obtain ⟨c, hct, hyc⟩ := hit
      have hd : Disjoint W (ball1 G c) := disjoint_left.mpr
        fun z hz hzc => hy (hfull c hct z hzc hz hyc)
      have card := card_union_of_disjoint hd
      rw [card_ball1] at card
      have next : P (W ∪ ball1 G c) := by
        refine ⟨mem_union_left _ hrw, ?_, _, hq.join x y c hx he hyc, ?_⟩
        · intro d hdt v hv hw
          rcases mem_union.mp hw with hvw | hvc
          · exact (hfull d hdt v hv hvw).trans subset_union_left
          · rw [hp d hdt c hct v hv hvc]
            exact subset_union_right
        · have sub : T ∩ (W ∪ ball1 G c) ⊆ insert c (T ∩ W) := by
            intro v hv
            obtain ⟨hvt, hv'⟩ := mem_inter.mp hv
            rcases mem_union.mp hv' with hvw | hvc
            · exact mem_insert_of_mem (mem_inter.mpr ⟨hvt, hvw⟩)
            exact mem_insert.mpr (.inl (hp v hvt c hct v (center_mem _) hvc))
          have hmul := Nat.mul_le_mul_right b ((card_le_card sub).trans (card_insert_le _ _))
          rw [Nat.add_mul, one_mul] at hmul
          have := card_insert_le c (insert y (insert x Q))
          have := card_insert_le y (insert x Q)
          have := card_insert_le x Q
          have := hdeg c hct
          omega
      have := hm _ next
      omega
    · have next : P (insert y W) := by
        refine ⟨mem_insert_of_mem hrw, ?_, _, hq.step hx he, ?_⟩
        · intro c hct v hvc hv
          have hvw := (mem_insert.mp hv).resolve_left (fun e => hit ⟨c, hct, e ▸ hvc⟩)
          exact (hfull c hct v hvc hvw).trans (subset_insert _ _)
        · have hyt : y ∉ T := fun h => hit ⟨y, h, center_mem _⟩
          rw [card_insert_of_notMem hy, inter_insert_of_notMem hyt]
          have := card_insert_le x Q
          omega
      have := hm _ next
      rw [card_insert_of_notMem hy] at this
      omega
  have : W = univ := eq_univ_of_forall (fun _ => closed hc closedW hrw)
  subst W
  rw [inter_univ, card_univ] at hsize
  refine le_trans ?_ hq.leaves
  norm_cast
  rw [card_compl]
  omega

theorem packing_limit (hc : G.Connected) (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree)
    (k : ℕ) (hk : 0 < k) (hσ : 2 ≤ G.secondSmallestDegree)
    (size : 2 * G.secondSmallestDegree ≤ 2 + k * (G.secondSmallestDegree - 2))
    {T : Finset V} (hp : Packed G T) (ht : ∀ x ∈ T, G.secondSmallestDegree ≤ G.degree x) :
    T.card < k := by
  by_contra! htk
  have hn := card_pos.mp (lt_of_lt_of_le hk htk)
  have leaf := packing hc hn hp (b := G.secondSmallestDegree - 2)
    (fun x hx => by have := ht x hx; omega)
  have hm := Nat.mul_le_mul_right (G.secondSmallestDegree - 2) htk
  have lb : 2 * (G.secondSmallestDegree : ℝ) ≤ Ls G := by
    refine le_trans ?_ leaf
    exact_mod_cast (show 2 * G.secondSmallestDegree ≤
      2 + T.card * (G.secondSmallestDegree - 2) by omega)
  linarith

omit [Nontrivial V] in
lemma geodesic_stars (hc : G.Connected) (k : ℕ) (hk : 3*k ≤ G.diam) :
    ∃ T : Finset V, T.card = k+1 ∧ Packed G T := by
  let : Nonempty V := hc.nonempty
  obtain ⟨u,v,he⟩ := G.exists_dist_eq_diam
  obtain ⟨p,hp⟩ := hc.exists_walk_length_eq_dist u v
  let c (i : ℕ) := p.getVert (3*i)
  have hd (i : ℕ) (hi : i ∈ range (k+1)) : G.dist u (c i) = 3*i := by
    have := mem_range.mp hi
    have hlen : 3*i ≤ p.length := by omega
    have lo := dist_le (p.take (3*i))
    have hi' := dist_le (p.drop (3*i))
    rw [Walk.take_length, inf_eq_left.mpr hlen] at lo
    rw [Walk.drop_length] at hi'
    have hh := hc.dist_triangle (u := u) (v := c i) (w := v)
    unfold c at hh ⊢
    omega
  have inj : Set.InjOn c ↑(range (k+1)) := by
    intro i hi j hj hij
    have e := hd i hi
    rw [hij, hd j hj] at e
    omega
  refine ⟨(range (k+1)).image c, by rw [card_image_of_injOn inj, card_range], ?_⟩
  have close (i : ℕ) (hi : i ∈ range (k+1)) (x : V) (hx : x ∈ ball1 G (c i)) :
      G.dist u x ≤ 3*i + 1 ∧ 3*i ≤ G.dist u x + 1 := by
    have := hd i hi
    rcases mem_insert.mp hx with e | h
    · rw [e]
      omega
    have := ((G.mem_neighborFinset _ _).mp h).diff_dist_adj (u := u)
    omega
  intro a ha b hb y hya hyb
  obtain ⟨i, hi, rfl⟩ := mem_image.mp ha
  obtain ⟨j, hj, rfl⟩ := mem_image.mp hb
  have := close i hi y hya
  have := close j hj y hyb
  exact congrArg c (by omega)

theorem diam_limit (hc : G.Connected) (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree)
    (k : ℕ) (hk : 0 < k) (hσ : 2 ≤ G.secondSmallestDegree)
    (size : 2 * G.secondSmallestDegree ≤ 2 + k * (G.secondSmallestDegree - 2)) :
    G.diam < 3*k := by
  by_contra! hlarge
  obtain ⟨T, ht, hp⟩ := geodesic_stars hc k hlarge
  obtain ⟨r, hr⟩ := exception (G := G)
  have pp : Packed G (T.erase r) := fun c hct d hdt =>
    hp c (mem_erase.mp hct).2 d (mem_erase.mp hdt).2
  have hh := packing_limit hc hG k hk hσ size pp (fun x hx => hr x (mem_erase.mp hx).1)
  have := card_le_card (show T ⊆ insert r (T.erase r) by
    intro v hv
    by_cases h : v = r <;> simp [h, hv])
  have := card_insert_le r (T.erase r)
  omega

omit [Nontrivial V] in
def ball2 (G : SimpleGraph V) [DecidableRel G.Adj] (x : V) :=
  (ball1 G x).biUnion (ball1 G)

omit [Nontrivial V] in
lemma mem_ball1_symm {x y : V} (h : x ∈ ball1 G y) : y ∈ ball1 G x := by
  rcases mem_insert.mp h with rfl | ha
  · exact center_mem _
  exact mem_insert_of_mem ((G.mem_neighborFinset _ _).mpr ((G.mem_neighborFinset _ _).mp ha).symm)

omit [Nontrivial V] in
lemma card_ball2 {D : ℕ} (hD : ∀ v, G.degree v ≤ D) (v : V) :
    (ball2 G v).card ≤ 1 + D^2 := by
  let F (y : V) := (ball1 G y).erase v
  have sub : ball2 G v ⊆ insert v ((G.neighborFinset v).biUnion F) := by
    intro x hx
    by_cases h : x = v
    · exact mem_insert.mpr (.inl h)
    obtain ⟨y, hy, hx'⟩ := mem_biUnion.mp hx
    rcases mem_insert.mp hy with rfl | he
    · exact mem_insert_of_mem (mem_biUnion.mpr
        ⟨x, (mem_insert.mp hx').resolve_left h, mem_erase.mpr ⟨h, center_mem _⟩⟩)
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨y, he, mem_erase.mpr ⟨h, hx'⟩⟩)
  have bound (y : V) (hy : y ∈ G.neighborFinset v) : (F y).card ≤ D := by
    have hv : v ∈ ball1 G y := mem_ball1_symm (mem_insert_of_mem hy)
    unfold F
    rw [card_erase_of_mem hv, card_ball1]
    exact hD y
  have hc := (card_le_card sub).trans (card_insert_le _ _)
  have hu := card_biUnion_le_card_mul _ F D bound
  rw [card_neighborFinset_eq_degree] at hu
  have := hu.trans (Nat.mul_le_mul_right D (hD v))
  rw [sq]
  omega

theorem order_limit (hc : G.Connected) (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree)
    (k : ℕ) (hk : 0 < k) (hσ : 2 ≤ G.secondSmallestDegree)
    (size : 2 * G.secondSmallestDegree ≤ 2 + k * (G.secondSmallestDegree - 2)) :
    Fintype.card V ≤ 1 + (k-1) * (1 + (2*G.secondSmallestDegree-1)^2) := by
  obtain ⟨r, hr⟩ := exception (G := G)
  let P (T : Finset V) := r ∉ T ∧ Packed G T
  have init : P ∅ := by simp [P, Packed]
  obtain ⟨T, ⟨hrt, hp⟩, hm⟩ := enlarge (P := P) ⟨_, init⟩
  have hsize := packing_limit hc hG k hk hσ size hp
    (fun x hx => hr x (fun e => hrt (e ▸ hx)))
  have cover : univ ⊆ insert r (T.biUnion (ball2 G)) := by
    intro v _
    by_cases h : v = r
    · exact mem_insert.mpr (.inl h)
    refine mem_insert_of_mem ?_
    by_contra missing
    have sep (c : V) (hc : c ∈ T) (y : V) (hy : y ∈ ball1 G c) (hyv : y ∈ ball1 G v) :
        False := missing (mem_biUnion.mpr ⟨c, hc, mem_biUnion.mpr ⟨y, hy, mem_ball1_symm hyv⟩⟩)
    have hvt : v ∉ T := fun hv => sep v hv v (center_mem _) (center_mem _)
    have ins : P (insert v T) := by
      refine ⟨by simp [Ne.symm h, hrt], ?_⟩
      intro c hc d hd y hyc hyd
      rcases mem_insert.mp hc with e | hc' <;> rcases mem_insert.mp hd with f | hd'
      · exact e.trans f.symm
      · exact (sep d hd' y hyd (e ▸ hyc)).elim
      · exact (sep c hc' y hyc (f ▸ hyd)).elim
      · exact hp c hc' d hd' y hyc hyd
    have := hm _ ins
    rw [card_insert_of_notMem hvt] at this
    omega
  have hdegree (x : V) : G.degree x ≤ 2 * G.secondSmallestDegree - 1 := by
    have hb : (G.degree x : ℝ) + 1 ≤ 2 * G.secondSmallestDegree := by
      linarith [degree_bound hc x]
    have hn : G.degree x + 1 ≤ 2 * G.secondSmallestDegree := by exact_mod_cast hb
    omega
  have hcov := (card_le_card cover).trans (card_insert_le _ _)
  rw [card_univ] at hcov
  have hu := card_biUnion_le_card_mul T (ball2 G) _ (fun v _ => card_ball2 hdegree v)
  have := hu.trans (Nat.mul_le_mul_right _ (show T.card ≤ k-1 by omega))
  omega

theorem sigmaThree (hc : G.Connected) (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree)
    (hσ : G.secondSmallestDegree = 3) : G.diam ≤ 11 ∧ Fintype.card V ≤ 79 := by
  have hd := diam_limit hc hG 4 (by decide) (by omega) (by omega)
  have hn := order_limit hc hG 4 (by decide) (by omega) (by omega)
  rw [hσ] at hn
  omega

theorem sigmaFour (hc : G.Connected) (hG : (G.Ls + 1) / 2 ≤ G.secondSmallestDegree)
    (hσ : 4 ≤ G.secondSmallestDegree) :
    G.diam ≤ 8 ∧ Fintype.card V ≤ 3 + 2 * (2 * G.secondSmallestDegree - 1)^2 := by
  have hd := diam_limit hc hG 3 (by decide) (by omega) (by omega)
  have hn := order_limit hc hG 3 (by decide) (by omega) (by omega)
  omega

#print axioms packing
#print axioms packing_limit
#print axioms diam_limit
#print axioms order_limit
#print axioms sigmaThree
#print axioms sigmaFour
end FC190
