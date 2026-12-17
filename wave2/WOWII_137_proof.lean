import FormalConjectures.WrittenOnTheWallII.GraphConjecture137

/-!
WOWII 137. A single path in the complement covering every vertex makes
the complement connected. Whenever both a graph and its complement are
connected, we find an induced four-vertex path using a maximal disconnected
vertex set. For all larger covers it suffices to find one edge.
-/
open SimpleGraph Finset
namespace FC137
variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V] {G : SimpleGraph V}

private def Crosses (G : SimpleGraph V) (S : Finset V) : Prop :=
  ∀ P : V → Prop, ∀ x ∈ S, P x → ∀ y ∈ S, ¬ P y →
    ∃ a ∈ S, ∃ b ∈ S, P a ∧ ¬ P b ∧ G.Adj a b

omit [DecidableEq V] [Nontrivial V] in
private lemma connected_crosses (h : G.Connected) : Crosses G univ := by
  intro P x hx0 hx y hy0 hy
  clear hx0 hy0
  by_contra hn
  obtain ⟨p⟩ := h x y
  induction p with
  | nil => exact hy hx
  | @cons a b _ e _ ih =>
    have hb : P b := by
      by_contra hnb
      exact hn ⟨a, mem_univ _, b, mem_univ _, hx, hnb, e⟩
    exact ih hb hy

omit [Nontrivial V] in
private lemma four (a b c d : V) (hab : G.Adj a b) (hbc : G.Adj b c)
    (hcd : G.Adj c d) (hac : ¬ G.Adj a c) (had : ¬ G.Adj a d) (hbd : ¬ G.Adj b d)
    (h₁ : a ≠ c) (h₂ : a ≠ d) (h₃ : b ≠ d) : 4 ≤ G.path := by
  refine G.length_le_path_of_isInducedPath [a, b, c, d] ⟨?_, ?_⟩
  · simp [hab.ne, hbc.ne, hcd.ne, h₁, h₂, h₃]
  · intro i j
    have hca : ¬ G.Adj c a := fun e => hac e.symm
    have hda : ¬ G.Adj d a := fun e => had e.symm
    have hdb : ¬ G.Adj d b := fun e => hbd e.symm
    fin_cases i <;> fin_cases j <;>
      simp [hab, hbc, hcd, hab.symm, hbc.symm, hcd.symm, hac, had, hbd, hca, hda, hdb]

omit [Nontrivial V] in
private lemma extend {S : Finset V} {x y z : V}
    (hx : x ∈ S) (hy : y ∈ S) (hz : z ∉ S) (hxz : ¬ G.Adj x z)
    (hc : Crosses G (insert z S)) (P : V → Prop) (hpx : P x) (hpy : ¬ P y)
    (sep : ∀ a ∈ S, ∀ b ∈ S, P a → ¬ P b → ¬ G.Adj a b) : 4 ≤ G.path := by
  have zx : x ∈ insert z S := mem_insert_of_mem hx
  have zy : y ∈ insert z S := mem_insert_of_mem hy
  have zz := mem_insert_self z S
  obtain ⟨d, hd, u, hu, ⟨ds, dp⟩, hnu, edu⟩ :=
    hc (fun v => v ∈ S ∧ ¬ P v) y zy ⟨hy, hpy⟩ z zz (fun h => hz h.1)
  have euz : u = z := by
    rcases mem_insert.mp hu with e | us
    · exact e
    · have pu : P u := by
        by_contra hn
        exact hnu ⟨us, hn⟩
      exact (sep u us d ds pu dp edu.symm).elim
  subst u
  obtain ⟨a, ha, b, hb, ⟨as', pa, naz⟩, hnb, eab⟩ :=
    hc (fun v => v ∈ S ∧ P v ∧ ¬ G.Adj v z) x zx ⟨hx, hpx, hxz⟩ z zz (fun h => hz h.1)
  have bs : b ∈ S := (mem_insert.mp hb).resolve_left (fun e => naz (e ▸ eab))
  have pb : P b := by
    by_contra hn
    exact sep a as' b bs pa hn eab
  have ebz : G.Adj b z := by
    by_contra hn
    exact hnb ⟨bs, pb, hn⟩
  exact four a b z d eab ebz edu.symm naz (sep a as' d ds pa dp) (sep b bs d ds pb dp)
    (fun e => hz (e ▸ as')) (fun e => dp (e ▸ pa)) (fun e => dp (e ▸ pb))

private lemma connected_complement (h : G.Connected) (hc : Gᶜ.Connected) : 4 ≤ G.path := by
  classical
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  obtain ⟨v, e⟩ := hc.preconnected.exists_adj_of_nontrivial u
  obtain ⟨huv, hn⟩ := (G.compl_adj u v).mp e
  have pair : ¬ Crosses G {u,v} := by
    intro hp
    obtain ⟨a, _, b, hb, rfl, hbu, hab⟩ :=
      hp (fun x => x = u) u (by simp) rfl v (by simp) huv.symm
    rw [mem_insert, mem_singleton] at hb
    exact hn ((hb.resolve_left hbu) ▸ hab)
  let D := univ.filter (fun S : Finset V => ¬ Crosses G S)
  obtain ⟨S, hS, hm⟩ := exists_max_image D card
    ⟨{u,v}, mem_filter.mpr ⟨mem_univ _, pair⟩⟩
  have hnS : ¬ Crosses G S := (mem_filter.mp hS).2
  have proper : S ≠ univ := fun he => hnS (he.symm ▸ connected_crosses h)
  obtain ⟨w, hw⟩ : ∃ w, w ∉ S := by
    by_contra! h'
    exact proper (eq_univ_of_forall h')
  unfold Crosses at hnS
  push Not at hnS
  obtain ⟨P, a, ha, hpa, b, hb, hpb, sep⟩ := hnS
  obtain ⟨x, _, z, _, hx, hz, exz⟩ :=
    connected_crosses hc (· ∈ S) a (mem_univ _) ha w (mem_univ _) hw
  have hxz := ((G.compl_adj x z).mp exz).2
  have ext : Crosses G (insert z S) := by
    by_contra hn'
    have hle := hm (insert z S) (mem_filter.mpr ⟨mem_univ _, hn'⟩)
    rw [card_insert_of_notMem hz] at hle
    omega
  by_cases hp : P x
  · exact extend hx hb hz hxz ext P hp hpb sep
  exact extend hx ha hz hxz ext (fun t => ¬ P t) hp (not_not.mpr hpa)
    (fun s hs t ht ps pt e' => sep t ht s hs (not_not.mp pt) ps e'.symm)

omit [Nontrivial V] in
private lemma connected_of_one (h : G.pathCoverNumber = 1) : G.Connected := by
  let C := {k | ∃ P : Finset (Finset V), P.card = k ∧ IsPathCover G P}
  have he : C.Nonempty := by
    by_contra hne
    have hc : C = ∅ := Set.not_nonempty_iff_eq_empty.mp hne
    change sInf C = 1 at h
    rw [hc, Nat.sInf_empty] at h
    omega
  have h1 : 1 ∈ C := h ▸ (show G.pathCoverNumber ∈ C from Nat.sInf_mem he)
  obtain ⟨P, hp, _, hcov, hpath⟩ := h1
  obtain ⟨S, rfl⟩ := card_eq_one.mp hp
  obtain ⟨x, y, p, _, rfl⟩ := hpath S (mem_singleton_self _)
  have allv (v : V) : v ∈ p.support := by
    simpa using hcov (mem_univ v)
  let : Nonempty V := ⟨x⟩
  exact ⟨fun u v => (p.takeUntil u (allv u)).reachable.symm.trans
    (p.takeUntil v (allv v)).reachable⟩

private lemma two (h : G.Connected) : 2 ≤ G.path := by
  obtain ⟨u⟩ := (inferInstance : Nonempty V)
  obtain ⟨v, e⟩ := h.preconnected.exists_adj_of_nontrivial u
  refine G.length_le_path_of_isInducedPath [u, v] ⟨by simp [e.ne], ?_⟩
  intro i j
  fin_cases i <;> fin_cases j <;> simp [e, e.symm]

theorem proof137 (G : SimpleGraph V) (h : G.Connected) :
    (4 : ℝ) / Gᶜ.pathCoverNumber ≤ G.path := by
  rcases Nat.eq_zero_or_pos Gᶜ.pathCoverNumber with hz | hp
  · simp [hz]
  by_cases h1 : Gᶜ.pathCoverNumber = 1
  · rw [h1, Nat.cast_one, div_one]
    exact_mod_cast connected_complement h (connected_of_one h1)
  apply (div_le_iff₀ (by exact_mod_cast hp : (0 : ℝ) < Gᶜ.pathCoverNumber)).mpr
  have h2 : 2 ≤ Gᶜ.pathCoverNumber := by omega
  exact_mod_cast (show 4 ≤ G.path * Gᶜ.pathCoverNumber from Nat.mul_le_mul (two h) h2)

#print axioms proof137
end FC137
