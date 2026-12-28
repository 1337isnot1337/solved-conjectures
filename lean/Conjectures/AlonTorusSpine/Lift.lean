import Conjectures.AlonTorusSpine.Defs

/-!
# Lifting the complement of a spine (Step 2)

If `S` is a vertex spine, then a walk of the lattice whose image avoids `S` and whose ends have the
same image is closed (`eq_of_walk_avoids`). Hence the complement of `S` lifts to a set `D` of
lattice points which is a set of representatives and is closed under steps that avoid `S`
(`exists_lifted_complement`).
-/

namespace AlonTorusSpine

open SimpleGraph

theorem eq_of_walk_avoids {m d : ℕ} (hm : 3 ≤ m) {S : Finset (Fin d → ZMod m)}
    (hS : IsSpine m d S) : ∀ (n : ℕ) {x y : Fin d → ℤ} (w : (lattice d).Walk x y),
      w.length = n → (∀ u ∈ w.support, proj m u ∉ S) → proj m x = proj m y → x = y := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro x y w hn hA hxy
  by_contra hne
  cases w with
  | nil => exact hne rfl
  | @cons _ z _ h w =>
    subst hn
    simp only [Walk.length_cons] at ih
    have hA' : ∀ u ∈ w.support, proj m u ∉ S := fun u hu => hA u (by simp [hu])
    -- the quotient map is injective on the vertices after the first one
    have hinj : ∀ u ∈ w.support, ∀ v ∈ w.support, proj m u = proj m v → u = v := by
      intro u hu v hv huv
      by_cases hv' : v ∈ (w.dropUntil u hu).support
      · refine ih _ ?_ ((w.dropUntil u hu).takeUntil v hv') rfl (fun t ht => hA' t ?_) huv
        · have h1 := (w.dropUntil u hu).length_takeUntil_le_length hv'
          have h2 := w.length_dropUntil_le_length hu
          omega
        · exact w.support_dropUntil_subset_support hu
            ((w.dropUntil u hu).support_takeUntil_subset_support hv' ht)
      · have hv'' : v ∈ (w.takeUntil u hu).support := by
          have h1 := hv
          rw [← w.take_spec hu, Walk.mem_support_append_iff] at h1
          exact h1.resolve_right hv'
        refine (ih _ ?_ ((w.takeUntil u hu).dropUntil v hv'') rfl (fun t ht => hA' t ?_)
          huv.symm).symm
        · have h1 := (w.takeUntil u hu).length_dropUntil_le_length hv''
          have h2 := w.length_takeUntil_le_length hu
          omega
        · exact w.support_takeUntil_subset_support hu
            ((w.takeUntil u hu).support_dropUntil_subset_support hv'' ht)
    have hsub := w.support_bypass_subset_support
    obtain ⟨p, hp, hps, hpl⟩ : ∃ p : (torus m d).Walk (proj m z) (proj m x), p.IsPath ∧
        p.support = w.bypass.support.map (proj m) ∧ p.length = w.bypass.length := by
      rw [hxy]
      have hs : (w.bypass.map (projHom d hm)).support = w.bypass.support.map (proj m) :=
        Walk.support_map _ _
      refine ⟨w.bypass.map (projHom d hm), Walk.IsPath.mk' ?_, hs, Walk.length_map _ _⟩
      refine hs.symm ▸ (w.bypass_isPath.support_nodup).map_on
        fun u hu v hv huv => hinj u (hsub hu) v (hsub hv) huv
    let c : (torus m d).Walk (proj m x) (proj m x) := .cons (proj_adj hm h) p
    have hsupp : IsLift (.cons h w.bypass) c := by
      simp only [IsLift, c, Walk.support_cons, List.map_cons, hps]
    have hc : c.IsCycle := by
      rw [Walk.cons_isCycle_iff]
      refine ⟨hp, fun hmem => ?_⟩
      rw [Sym2.eq_swap] at hmem
      have hl := hp.length_eq_one_of_mem_edges hmem
      rw [hpl] at hl
      have hzy := Walk.adj_of_length_eq_one hl
      have h1 := step_unique hm h.symm hzy rfl hxy
      exact hne (sub_left_injective h1).symm
    obtain ⟨v, hv, hvS⟩ := hS _ c hc ⟨x, y, _, hsupp, hne⟩
    rw [← hsupp, List.mem_map] at hv
    obtain ⟨u, hu, rfl⟩ := hv
    rw [Walk.support_cons, List.mem_cons] at hu
    rcases hu with rfl | hu
    · exact hA _ (by simp) hvS
    · exact hA' u (hsub hu) hvS

/-- Two lattice points joined by a walk whose image avoids `S`. -/
def Joined {m d : ℕ} (S : Finset (Fin d → ZMod m)) (x y : Fin d → ℤ) : Prop :=
  ∃ w : (lattice d).Walk x y, ∀ u ∈ w.support, proj m u ∉ S

theorem Joined.of_eq {m d : ℕ} {S : Finset (Fin d → ZMod m)} {x y : Fin d → ℤ}
    (hx : proj m x ∉ S) (h : x = y) : Joined S x y := by
  subst h
  exact ⟨.nil, by simpa using hx⟩

theorem Joined.symm {m d : ℕ} {S : Finset (Fin d → ZMod m)} {x y : Fin d → ℤ}
    (h : Joined S x y) : Joined S y x := by
  obtain ⟨w, hw⟩ := h
  exact ⟨w.reverse, by simpa using hw⟩

theorem Joined.trans {m d : ℕ} {S : Finset (Fin d → ZMod m)} {x y z : Fin d → ℤ}
    (h : Joined S x y) (h' : Joined S y z) : Joined S x z := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨w', hw'⟩ := h'
  refine ⟨w.append w', fun u hu => ?_⟩
  rw [Walk.mem_support_append_iff] at hu
  exact hu.elim (hw u) (hw' u)

theorem Joined.translate {m d : ℕ} {S : Finset (Fin d → ZMod m)} {x y : Fin d → ℤ}
    (h : Joined S x y) (v : Fin d → ℤ) :
    Joined S (x + (m : ℤ) • v) (y + (m : ℤ) • v) := by
  obtain ⟨w, hw⟩ := h
  rw [add_comm x, add_comm y]
  refine ⟨w.map (shiftHom ((m : ℤ) • v)), fun u hu => ?_⟩
  have hu := (Walk.support_map (shiftHom ((m : ℤ) • v)) w) ▸ hu
  rw [List.mem_map] at hu
  obtain ⟨t, ht, rfl⟩ := hu
  have h1 : proj m (shiftHom ((m : ℤ) • v) t) = proj m t := by
    change proj m ((m : ℤ) • v + t) = _
    rw [proj_add, proj_smul, zero_add]
  rw [h1]
  exact hw t ht

/-- **Step 2.** The complement of a vertex spine lifts to a set `D` of lattice points: `D` contains
exactly one translate by `mℤ^d` of every point above the complement, and every neighbour of a
point of `D` lies in `D` or above `S`. -/
theorem exists_lifted_complement {m d : ℕ} (hm : 3 ≤ m) {S : Finset (Fin d → ZMod m)}
    (hS : IsSpine m d S) : ∃ D : Set (Fin d → ℤ),
      (∀ x ∈ D, proj m x ∉ S) ∧
      (∀ x, proj m x ∉ S → ∃ v : Fin d → ℤ, x + (m : ℤ) • v ∈ D) ∧
      (∀ x ∈ D, ∀ y ∈ D, proj m x = proj m y → x = y) ∧
      (∀ x ∈ D, ∀ y, (lattice d).Adj x y → proj m y ∉ S → y ∈ D) := by
  classical
  -- points above the complement, up to walks that avoid `S` and translations by `mℤ^d`
  let P := {x : Fin d → ℤ // proj m x ∉ S}
  let r : Setoid P :=
    { r := fun x y => ∃ v : Fin d → ℤ, Joined S (x.1 + (m : ℤ) • v) y.1
      iseqv := by
        refine ⟨fun x => ⟨0, (Joined.of_eq x.2 (by simp)).symm⟩, ?_, ?_⟩
        · rintro x y ⟨v, h⟩
          refine ⟨-v, ?_⟩
          have h1 := (h.translate (-v)).symm
          rwa [add_assoc, ← smul_add, add_neg_cancel, smul_zero, add_zero] at h1
        · rintro x y z ⟨v, h⟩ ⟨u, h'⟩
          refine ⟨v + u, ?_⟩
          have h1 := h.translate u
          rw [add_assoc, ← smul_add] at h1
          exact h1.trans h' }
  let ρ : P → P := fun x => (Quotient.mk r x).out
  have hρ : ∀ x : P, r (ρ x) x := fun x => Quotient.exact (Quotient.out_eq _)
  have hρ' : ∀ x y : P, r x y → ρ x = ρ y := fun x y h => by
    have : Quotient.mk r x = Quotient.mk r y := Quotient.sound h
    simp only [ρ, this]
  refine ⟨{x | ∃ h : proj m x ∉ S, Joined S (ρ ⟨x, h⟩).1 x}, fun x hx => hx.1, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨v, hv⟩ := hρ ⟨x, hx⟩
    have h1 := hv.translate (-v)
    rw [add_assoc, ← smul_add, add_neg_cancel, smul_zero, add_zero] at h1
    have hx' : proj m (x + (m : ℤ) • (-v)) ∉ S := by rwa [proj_add, proj_smul, add_zero]
    refine ⟨-v, hx', ?_⟩
    rw [← hρ' ⟨x, hx⟩ ⟨_, hx'⟩ ⟨-v, .of_eq hx' rfl⟩]
    exact h1
  · rintro x ⟨hx, h⟩ y ⟨hy, h'⟩ hxy
    obtain ⟨v, rfl⟩ := proj_eq_iff.1 hxy
    rw [← hρ' ⟨x, hx⟩ ⟨_, hy⟩ ⟨v, .of_eq hy rfl⟩] at h'
    obtain ⟨w, hw⟩ := h.symm.trans h'
    exact eq_of_walk_avoids hm hS _ w rfl hw hxy
  · rintro x ⟨hx, h⟩ y hxy hy
    have h1 : Joined S x y := ⟨.cons hxy .nil, by simp [hx, hy]⟩
    refine ⟨hy, ?_⟩
    rw [← hρ' ⟨x, hx⟩ ⟨y, hy⟩ ⟨0, by simpa using h1⟩]
    exact h.trans h1

end AlonTorusSpine
