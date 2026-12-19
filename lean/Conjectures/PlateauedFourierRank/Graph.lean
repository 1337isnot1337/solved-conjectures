import Conjectures.PlateauedFourierRank.Basic

/-!
# Periods, the directed graph and terminal components (Sections 2–4 of the proof)

Throughout, `a : G → ℤ` is a coefficient function.  For a frequency `x` in the support,
`U a x` is the space of periods forced by restriction (formula (1)), and `Edge a x y` is the
directed edge of Section 3.
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

variable (a : G → ℤ)

/-- `ε_x = - sign (a x)`. -/
def eps (x : G) : ℤ := - Int.sign (a x)

theorem sign_pm {z : ℤ} (hz : z ≠ 0) : Int.sign z = 1 ∨ Int.sign z = -1 := by
  rcases lt_trichotomy z 0 with h | h | h
  · right; exact Int.sign_eq_neg_one_of_neg h
  · exact absurd h hz
  · left; exact Int.sign_eq_one_of_pos h

omit [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] in
theorem eps_mul_self {x : G} (hx : a x ≠ 0) : eps a x * eps a x = 1 := by
  unfold eps
  rcases sign_pm hx with h | h <;> rw [h] <;> norm_num

omit [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] in
theorem eps_pm {x : G} (hx : a x ≠ 0) : eps a x = 1 ∨ eps a x = -1 := by
  unfold eps
  rcases sign_pm hx with h | h <;> rw [h] <;> norm_num

omit [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] in
theorem eps_ne_zero {x : G} (hx : a x ≠ 0) : eps a x ≠ 0 := by
  rcases eps_pm a hx with h | h <;> rw [h] <;> norm_num

/-- The period space `U_x` of formula (1). -/
def U (x : G) : Submodule (ZMod 2) V where
  carrier := {u | u x = 0 ∧ ∀ y, u y = 1 → a (y + x) = eps a x * a y}
  add_mem' := by
    rintro u v ⟨hu0, hu⟩ ⟨hv0, hv⟩
    refine ⟨by simp [hu0, hv0], fun y hy => ?_⟩
    simp only [LinearMap.add_apply] at hy
    rcases zmod2_cases (u y) with h | h
    · rw [h, zero_add] at hy; exact hv y hy
    · exact hu y h
  zero_mem' := by
    refine ⟨by simp, fun y hy => ?_⟩
    simp at hy
  smul_mem' := by
    rintro c u ⟨hu0, hu⟩
    rcases zmod2_cases c with rfl | rfl
    · refine ⟨by simp, fun y hy => ?_⟩; simp at hy
    · simpa using ⟨hu0, hu⟩

omit [Fintype G] in
theorem mem_U {x : G} {u : V} : u ∈ U a x ↔ u x = 0 ∧ ∀ y, u y = 1 → a (y + x) = eps a x * a y :=
  Iff.rfl

/-- The directed edge `x → y` of Section 3. -/
def Edge (x y : G) : Prop := a x ≠ 0 ∧ x ≠ 0 ∧ a y ≠ 0 ∧ ∃ u ∈ U a x, u y = 1

variable {a}

omit [Fintype G] in
theorem Edge.y_ne_zero {x y : G} (h : Edge a x y) : y ≠ 0 := by
  obtain ⟨-, -, -, u, -, hu⟩ := h
  rintro rfl; simp at hu

omit [Fintype G] in
theorem Edge.ne {x y : G} (h : Edge a x y) : x ≠ y := by
  obtain ⟨-, -, -, u, hu, huy⟩ := h
  rintro rfl; rw [hu.1] at huy; exact zero_ne_one huy

omit [Fintype G] in
theorem Edge.coeff {x y : G} (h : Edge a x y) : a (x + y) = eps a x * a y := by
  obtain ⟨-, -, -, u, hu, huy⟩ := h
  rw [add_comm]; exact hu.2 y huy

omit [Fintype G] in
theorem Edge.sum_ne_zero {x y : G} (h : Edge a x y) : a (x + y) ≠ 0 := by
  rw [h.coeff]; exact mul_ne_zero (eps_ne_zero a h.1) h.2.2.1

omit [Fintype G] in
theorem Edge.add_ne_zero {x y : G} (h : Edge a x y) : x + y ≠ 0 := by
  intro h0; exact h.ne (eq_of_add_eq_zero' h0)

omit [Fintype G] in
theorem Edge.to_sum {x y : G} (h : Edge a x y) : Edge a x (x + y) := by
  obtain ⟨hx, hx0, hy, u, hu, huy⟩ := h
  refine ⟨hx, hx0, ?_, u, hu, by simp [hu.1, huy]⟩
  exact Edge.sum_ne_zero ⟨hx, hx0, hy, u, hu, huy⟩

omit [AddCommGroup G] [Module (ZMod 2) G] [Fintype G] in
theorem eps_mul_of_coeff {y z : G} (s : ℤ) (hs : s = 1 ∨ s = -1) (h : a z = s * a y) :
    eps a z = s * eps a y := by
  unfold eps; rw [h, Int.sign_mul]
  rcases hs with rfl | rfl <;> simp

omit [Fintype G] in
theorem Edge.eps_sum {x y : G} (h : Edge a x y) : eps a (x + y) = eps a x * eps a y :=
  eps_mul_of_coeff _ (eps_pm a h.1) h.coeff

omit [Fintype G] in
/-- Period comparison, formula (3). -/
theorem Edge.period_comparison {x y : G} (h : Edge a x y) {v : V} (hv : v ∈ U a y) (hvx : v x = 0) :
    v ∈ U a x := by
  obtain ⟨hx, hx0, hy, u, hu, huy⟩ := h
  refine ⟨hvx, fun w hw => ?_⟩
  rcases zmod2_cases (u w) with huw | huw
  · -- `u (w + y) = 1`
    have h1 : u (w + y) = 1 := by simp [huw, huy]
    have e1 : a (w + y + x) = eps a x * a (w + y) := hu.2 _ h1
    have h2 : v (w + x) = 1 := by simp [hw, hvx]
    have e2 : a (w + x + y) = eps a y * a (w + x) := hv.2 _ h2
    have e3 : a (w + y) = eps a y * a w := hv.2 _ hw
    have hyy : eps a y * eps a y = 1 := eps_mul_self a hy
    have : w + y + x = w + x + y := by abel
    rw [this, e2, e3] at e1
    have : eps a y * (eps a y * a (w + x)) = eps a y * (eps a y * (eps a x * a w)) := by
      rw [e1]; ring
    rw [← mul_assoc, ← mul_assoc, hyy, one_mul, one_mul] at this
    exact this
  · exact hu.2 w huw

/-! ### Dimensions of period spaces -/

theorem finrank_le_inf_ker_add_one (P : Submodule (ZMod 2) V) (ℓ : V →ₗ[ZMod 2] ZMod 2) :
    finrank (ZMod 2) P ≤ finrank (ZMod 2) ↥(P ⊓ LinearMap.ker ℓ) + 1 := by
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq P (LinearMap.ker ℓ)
  have h2 := LinearMap.finrank_range_add_finrank_ker ℓ
  have h3 : finrank (ZMod 2) (LinearMap.range ℓ) ≤ 1 := by
    have := Submodule.finrank_le (LinearMap.range ℓ)
    simpa using this
  have h4 := Submodule.finrank_le (P ⊔ LinearMap.ker ℓ)
  omega

theorem Edge.finrank_le {x y : G} (h : Edge a x y) :
    finrank (ZMod 2) (U a y) ≤ finrank (ZMod 2) (U a x) ∧
      (¬ Edge a y x → finrank (ZMod 2) (U a y) < finrank (ZMod 2) (U a x)) := by
  obtain ⟨u, hu, huy⟩ := h.2.2.2
  have hle : U a y ⊓ LinearMap.ker (ev x) < U a x := by
    refine lt_of_le_of_ne (fun v hv => ?_) ?_
    · exact h.period_comparison hv.1 (by simpa using hv.2)
    · intro heq
      have : u ∈ U a y ⊓ LinearMap.ker (ev x) := heq ▸ hu
      rw [this.1.1] at huy; exact zero_ne_one huy
  have hlt := Submodule.finrank_lt_finrank_of_lt hle
  have hc := finrank_le_inf_ker_add_one (U a y) (ev x)
  refine ⟨by omega, fun hn => ?_⟩
  have : U a y ⊓ LinearMap.ker (ev x) = U a y := by
    refine inf_eq_left.mpr (fun v hv => ?_)
    rw [LinearMap.mem_ker, ev_apply]
    by_contra hvx
    exact hn ⟨h.2.2.1, h.y_ne_zero, h.1, v, hv, zmod2_eq_one_of_ne_zero hvx⟩
  rw [this] at hlt; exact hlt

/-! ### Reachability and terminal components -/

variable (a)

/-- Reachability along directed edges. -/
def R : G → G → Prop := Relation.ReflTransGen (Edge a)

/-- A vertex is terminal if everything it reaches reaches it back. -/
def Terminal (x0 : G) : Prop := ∀ y, R a x0 y → R a y x0

/-- The set of vertices reachable from `x0`. -/
def reach (x0 : G) : Finset G := univ.filter (R a x0)

/-- A terminal strongly connected component. -/
def IsComp (C : Finset G) : Prop := ∃ x0, a x0 ≠ 0 ∧ x0 ≠ 0 ∧ Terminal a x0 ∧ C = reach a x0

/-- The finite set of terminal components. -/
def comps : Finset (Finset G) :=
  (univ.filter (fun x0 => a x0 ≠ 0 ∧ x0 ≠ 0 ∧ Terminal a x0)).image (reach a)

variable {a}

theorem mem_reach {x0 y : G} : y ∈ reach a x0 ↔ R a x0 y := by
  unfold reach; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem mem_comps {C : Finset G} : C ∈ comps a ↔ IsComp a C := by
  unfold comps IsComp
  simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨x0, ⟨h1, h2, h3⟩, rfl⟩; exact ⟨x0, h1, h2, h3, rfl⟩
  · rintro ⟨x0, h1, h2, h3, rfl⟩; exact ⟨x0, ⟨h1, h2, h3⟩, rfl⟩

theorem R.finrank_le {x y : G} (h : R a x y) : finrank (ZMod 2) (U a y) ≤ finrank (ZMod 2) (U a x) := by
  induction h with
  | refl => exact le_rfl
  | tail _ he ih => exact le_trans he.finrank_le.1 ih

omit [Fintype G] in
theorem R.supp {x y : G} (h : R a x y) (hx : a x ≠ 0) (hx0 : x ≠ 0) : a y ≠ 0 ∧ y ≠ 0 := by
  induction h with
  | refl => exact ⟨hx, hx0⟩
  | tail _ he _ => exact ⟨he.2.2.1, he.y_ne_zero⟩

namespace IsComp

variable {C : Finset G} (hC : IsComp a C)
include hC

theorem nonempty : C.Nonempty := by
  obtain ⟨x0, -, -, -, rfl⟩ := hC
  exact ⟨x0, mem_reach.mpr Relation.ReflTransGen.refl⟩

theorem supp {y : G} (hy : y ∈ C) : a y ≠ 0 ∧ y ≠ 0 := by
  obtain ⟨x0, h1, h2, -, rfl⟩ := hC
  simp only [mem_reach] at hy
  exact hy.supp h1 h2

theorem closed {y z : G} (hy : y ∈ C) (he : Edge a y z) : z ∈ C := by
  obtain ⟨x0, -, -, -, rfl⟩ := hC
  simp only [mem_reach, R] at hy ⊢
  exact hy.tail he

theorem closedR {y z : G} (hy : y ∈ C) (he : R a y z) : z ∈ C := by
  induction he with
  | refl => exact hy
  | tail _ he ih => exact hC.closed ih he

theorem conn {y z : G} (hy : y ∈ C) (hz : z ∈ C) : R a y z := by
  obtain ⟨x0, -, -, ht, rfl⟩ := hC
  simp only [mem_reach] at hy hz
  exact (ht y hy).trans hz

theorem symm_edge {y z : G} (hy : y ∈ C) (hz : z ∈ C) (he : Edge a y z) : Edge a z y := by
  by_contra hn
  have h1 := he.finrank_le.2 hn
  have h2 := (hC.conn hz hy).finrank_le
  omega

end IsComp

/-! ### Hypotheses of the terminal-component case -/

variable (a)

/-- The support spans the frequency space. -/
def Spans : Prop := Submodule.span (ZMod 2) (supp a : Set G) = ⊤

/-- Every restriction has a nonzero period. -/
def HasPeriods : Prop := ∀ x, a x ≠ 0 → x ≠ 0 → ∃ u ∈ U a x, u ≠ 0

variable {a}

theorem eq_of_agree (hspan : Spans a) {v w : V} (h : ∀ s, a s ≠ 0 → v s = w s) : v = w := by
  apply LinearMap.ext_on hspan
  intro s hs
  exact h s (mem_supp.mp hs)

theorem exists_supp_ne_zero (hspan : Spans a) {u : V} (hu : u ≠ 0) : ∃ s, a s ≠ 0 ∧ u s = 1 := by
  by_contra h
  push Not at h
  apply hu
  apply eq_of_agree hspan
  intro s hs
  have := h s hs
  rw [LinearMap.zero_apply]
  rcases zmod2_cases (u s) with h' | h'
  · exact h'
  · exact absurd h' this

theorem exists_out_edge (hspan : Spans a) (hper : HasPeriods a) {x : G} (hx : a x ≠ 0) (hx0 : x ≠ 0) :
    ∃ y, Edge a x y := by
  obtain ⟨u, hu, hu0⟩ := hper x hx hx0
  obtain ⟨s, hs, hus⟩ := exists_supp_ne_zero hspan hu0
  exact ⟨s, hx, hx0, hs, u, hu, hus⟩

theorem exists_terminal {x : G} (hx : a x ≠ 0) (hx0 : x ≠ 0) :
    ∃ x0, R a x x0 ∧ Terminal a x0 := by
  induction hn : (reach a x).card using Nat.strong_induction_on generalizing x with
  | _ n ih =>
    by_cases ht : Terminal a x
    · exact ⟨x, Relation.ReflTransGen.refl, ht⟩
    · unfold Terminal at ht
      push Not at ht
      obtain ⟨y, hxy, hyx⟩ := ht
      have hsub : reach a y ⊂ reach a x := by
        refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz => ?_, fun heq => ?_⟩
        · simp only [mem_reach] at hz ⊢
          exact hxy.trans hz
        · have : x ∈ reach a x := mem_reach.mpr Relation.ReflTransGen.refl
          rw [← heq] at this
          simp only [mem_reach] at this
          exact hyx this
      obtain ⟨hy, hy0⟩ := hxy.supp hx hx0
      obtain ⟨x0, h1, h2⟩ := ih _ (hn ▸ Finset.card_lt_card hsub) hy hy0 rfl
      exact ⟨x0, hxy.trans h1, h2⟩

theorem IsComp.incoming (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)
    {y : G} (hy : y ∈ C) : ∃ z ∈ C, Edge a z y := by
  obtain ⟨hy1, hy2⟩ := hC.supp hy
  obtain ⟨z, hz⟩ := exists_out_edge hspan hper hy1 hy2
  have hzC := hC.closed hy hz
  exact ⟨z, hzC, hC.symm_edge hy hzC hz⟩

theorem IsComp.eq_of_mem {C C' : Finset G} (hC : IsComp a C) (hC' : IsComp a C') {y : G}
    (hy : y ∈ C) (hy' : y ∈ C') : C = C' := by
  obtain ⟨x0, -, -, ht, rfl⟩ := hC
  obtain ⟨x1, -, -, ht', rfl⟩ := hC'
  simp only [mem_reach] at hy hy'
  have h01 : R a x0 x1 := hy.trans (ht' y hy')
  have h10 : R a x1 x0 := hy'.trans (ht y hy)
  ext z
  simp only [mem_reach]
  exact ⟨fun h => h10.trans h, fun h => h01.trans h⟩

/-! ### The space `L_C` and the restriction map `π_C` -/

variable (a)

/-- `L_C = ∑_{x ∈ C} U_x`. -/
def L (C : Finset G) : Submodule (ZMod 2) V := ⨆ z : {z // z ∈ C}, U a z.1

/-- `π_C g = 0`. -/
def Kills (C : Finset G) (g : G) : Prop := ∀ ψ ∈ L a C, ψ g = 0

variable {a}

omit [Fintype G] in
theorem U_le_L {C : Finset G} {z : G} (hz : z ∈ C) : U a z ≤ L a C :=
  le_iSup (fun z : {z // z ∈ C} => U a z.1) ⟨z, hz⟩

omit [Fintype G] in
theorem kills_iff {C : Finset G} {g : G} : Kills a C g ↔ ∀ z ∈ C, ∀ u ∈ U a z, u g = 0 := by
  constructor
  · intro h z hz u hu; exact h u (U_le_L hz hu)
  · intro h ψ hψ
    refine Submodule.iSup_induction _ (motive := fun ψ => ψ g = 0) hψ ?_ ?_ ?_
    · intro i x hx; exact h i.1 i.2 x hx
    · simp
    · intro x y hx hy; simp [hx, hy]

omit [Fintype G] in
theorem kills_zero (C : Finset G) : Kills a C 0 := fun ψ _ => by simp

omit [Fintype G] in
theorem kills_add {C : Finset G} {g h : G} (hg : Kills a C g) (hh : Kills a C h) : Kills a C (g + h) :=
  fun ψ hψ => by simp [hg ψ hψ, hh ψ hψ]

omit [Fintype G] in
theorem kills_of_add {C : Finset G} {g h : G} (hg : Kills a C g) (hgh : Kills a C (g + h)) : Kills a C h := by
  have := kills_add hg hgh
  rwa [add_add_cancel_left'] at this

omit [Fintype G] in
theorem kills_comm {C : Finset G} {g h : G} (hgh : Kills a C (g + h)) : Kills a C (h + g) := by
  rwa [add_comm]

/-- Frequencies with nonzero image are exactly the members of `C` (Section 4). -/
theorem IsComp.not_kills_iff (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)
    {y : G} (hy : a y ≠ 0) (_hy0 : y ≠ 0) : ¬ Kills a C y ↔ y ∈ C := by
  constructor
  · intro h
    rw [kills_iff] at h
    push Not at h
    obtain ⟨z, hz, u, hu, huy⟩ := h
    obtain ⟨hz1, hz2⟩ := hC.supp hz
    exact hC.closed hz ⟨hz1, hz2, hy, u, hu, zmod2_eq_one_of_ne_zero huy⟩
  · intro hyC hk
    obtain ⟨z, hz, he⟩ := hC.incoming hspan hper hyC
    obtain ⟨u, hu, huy⟩ := he.2.2.2
    rw [kills_iff] at hk
    rw [hk z hz u hu] at huy
    exact zero_ne_one huy

theorem IsComp.not_kills (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)
    {y : G} (hy : y ∈ C) : ¬ Kills a C y :=
  (hC.not_kills_iff hspan hper (hC.supp hy).1 (hC.supp hy).2).mpr hy

theorem IsComp.kills_of_not_mem (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)
    {y : G} (hy : a y ≠ 0) (hyC : y ∉ C) : Kills a C y := by
  by_cases hy0 : y = 0
  · subst hy0; exact kills_zero C
  · by_contra h; exact hyC ((hC.not_kills_iff hspan hper hy hy0).mp h)

end PlateauedFourierRank
