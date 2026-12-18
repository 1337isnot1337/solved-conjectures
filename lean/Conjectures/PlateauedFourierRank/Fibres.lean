import Conjectures.PlateauedFourierRank.Graph

/-!
# Fibres of a terminal component (Section 4 of the proof)
-/


open Module Finset

noncomputable section

open Classical

namespace PlateauedFourierRank

variable {G : Type} [AddCommGroup G] [Module (ZMod 2) G] [Fintype G]

local notation "V" => Dual (ZMod 2) G

variable {a : G → ℤ} (hspan : Spans a) (hper : HasPeriods a) {C : Finset G} (hC : IsComp a C)

theorem zmod2_eq_of_add_eq_zero {c d : ZMod 2} (h : c + d = 0) : c = d := by
  rcases zmod2_cases c with rfl | rfl <;> rcases zmod2_cases d with rfl | rfl <;> simp_all

omit [Fintype G] in
theorem kills_eval_eq {g h : G} (hk : Kills a C (g + h)) {ψ : V} (hψ : ψ ∈ L a C) : ψ g = ψ h := by
  have := hk ψ hψ
  rw [map_add] at this
  exact zmod2_eq_of_add_eq_zero this

include hC in
theorem IsComp.edge_transfer {y y' : G} (hy : y ∈ C) (hy' : y' ∈ C) (hk : Kills a C (y + y')) {x : G}
    (hx : Edge a y x) : Edge a y' x := by
  have hxC := hC.closed hy hx
  have hxy := hC.symm_edge hy hxC hx
  obtain ⟨hx1, hx2, -, u, hu, huy⟩ := hxy
  have : u y' = 1 := by rw [← kills_eval_eq hk (U_le_L hxC hu)]; exact huy
  exact hC.symm_edge hxC hy' ⟨hx1, hx2, (hC.supp hy').1, u, hu, this⟩

include hC in
theorem IsComp.caseA {y y' : G} (hy : y ∈ C) (hy' : y' ∈ C) (hk : Kills a C (y + y')) {v : V}
    (hv : v ∈ U a y) {x : G} (hx : Edge a y x) (hvx : v x = 0) : v ∈ U a y' := by
  have hxC := hC.closed hy hx
  have hxy := hC.symm_edge hy hxC hx
  have hvUx : v ∈ U a x := hxy.period_comparison hv hvx
  have hvy' : v y' = 0 := by rw [← kills_eval_eq hk (U_le_L hxC hvUx)]; exact hv.1
  exact (hC.edge_transfer hy hy' hk hx).period_comparison hvUx hvy'

include hspan in
theorem agree_B {y : G} (hy : a y ≠ 0) (hy0 : y ≠ 0) {v w : V} (hv : v ∈ U a y)
    (hvB : ∀ x, Edge a y x → v x = 1) (hw : ∀ s, a s ≠ 0 → w s = 1 → Edge a y s)
    (hwB : ∀ x, Edge a y x → w x = 1) : v = w := by
  apply eq_of_agree hspan
  intro s hs
  by_cases he : Edge a y s
  · rw [hvB s he, hwB s he]
  · have h1 : v s = 0 := by
      by_contra h
      exact he ⟨hy, hy0, hs, v, hv, zmod2_eq_one_of_ne_zero h⟩
    have h2 : w s = 0 := by
      by_contra h
      exact he (hw s hs (zmod2_eq_one_of_ne_zero h))
    rw [h1, h2]

include hspan hper hC in
/-- Equal images give equal period spaces (Section 4). -/
theorem IsComp.U_le {y y' : G} (hy : y ∈ C) (hy' : y' ∈ C) (hk : Kills a C (y + y')) :
    U a y ≤ U a y' := by
  obtain ⟨hy1, hy2⟩ := hC.supp hy
  obtain ⟨hy1', hy2'⟩ := hC.supp hy'
  have hk' : Kills a C (y' + y) := kills_comm hk
  have hwU : ∀ w ∈ U a y, ∀ s, a s ≠ 0 → w s = 1 → Edge a y s :=
    fun w hw s hs hws => ⟨hy1, hy2, hs, w, hw, hws⟩
  intro v hv
  by_cases hA : ∃ x, Edge a y x ∧ v x = 0
  · obtain ⟨x, hx, hvx⟩ := hA
    exact hC.caseA hy hy' hk hv hx hvx
  push Not at hA
  have hvB : ∀ x, Edge a y x → v x = 1 := fun x hx => zmod2_eq_one_of_ne_zero (hA x hx)
  by_cases hw : ∃ w ∈ U a y, w ≠ 0 ∧ w ≠ v
  · obtain ⟨w, hwy, hw0, hwv⟩ := hw
    have hwA : ∃ x, Edge a y x ∧ w x = 0 := by
      by_contra hn
      push Not at hn
      exact hwv (agree_B hspan hy1 hy2 hwy (fun x hx => zmod2_eq_one_of_ne_zero (hn x hx))
        (hwU v hv) hvB)
    obtain ⟨x, hx, hwx⟩ := hwA
    have hw' : w ∈ U a y' := hC.caseA hy hy' hk hwy hx hwx
    have hvwy : v + w ∈ U a y := (U a y).add_mem hv hwy
    have hvwA : ∃ x, Edge a y x ∧ (v + w) x = 0 := by
      by_contra hn
      push Not at hn
      have := agree_B hspan hy1 hy2 hvwy (fun x hx => zmod2_eq_one_of_ne_zero (hn x hx))
        (hwU v hv) hvB
      apply hw0
      have h2 : v + w + v = v + v := by rw [this]
      rw [add_comm v w, add_assoc, add_self', add_zero] at h2
      exact h2
    obtain ⟨x', hx', hvwx⟩ := hvwA
    have hvw' : v + w ∈ U a y' := hC.caseA hy hy' hk hvwy hx' hvwx
    have := (U a y').add_mem hvw' hw'
    rwa [add_add_cancel_right'] at this
  · push Not at hw
    obtain ⟨w', hw'U, hw'0⟩ := hper y' hy1' hy2'
    by_cases hA' : ∃ x, Edge a y' x ∧ w' x = 0
    · obtain ⟨x, hx, hwx⟩ := hA'
      have : w' ∈ U a y := hC.caseA hy' hy hk' hw'U hx hwx
      rw [← hw w' this hw'0]; exact hw'U
    · push Not at hA'
      have heq : v = w' := by
        refine agree_B hspan hy1 hy2 hv hvB (fun s hs hws => ?_) (fun x hx => ?_)
        · exact hC.edge_transfer hy' hy hk' ⟨hy1', hy2', hs, w', hw'U, hws⟩
        · exact zmod2_eq_one_of_ne_zero (hA' x (hC.edge_transfer hy hy' hk hx))
      rw [heq]; exact hw'U

include hspan hper hC in
theorem IsComp.U_eq {y y' : G} (hy : y ∈ C) (hy' : y' ∈ C) (hk : Kills a C (y + y')) :
    U a y = U a y' :=
  le_antisymm (hC.U_le hspan hper hy hy' hk) (hC.U_le hspan hper hy' hy (kills_comm hk))

/-! ### Propagation along a component -/

include hspan hper hC in
theorem IsComp.fibre_step {t : G} (hk : Kills a C t) {σ : ℤ} {x : G} (hx : x ∈ C) (hxt : x + t ∈ C)
    (hσ : eps a x * eps a (x + t) = σ) {w : G} (hw : Edge a x w) :
    w ∈ C ∧ w + t ∈ C ∧ eps a w * eps a (w + t) = σ ∧ a (w + t) = σ * a w := by
  have hkx : Kills a C (x + (x + t)) := by rwa [add_add_cancel_left']
  have hUeq := hC.U_eq hspan hper hx hxt hkx
  obtain ⟨hx1, hx2, hw1, u, hu, huw⟩ := hw
  have hu' : u ∈ U a (x + t) := hUeq ▸ hu
  have huwx : u (w + x) = 1 := by rw [map_add, huw, hu.1, add_zero]
  obtain ⟨hxt1, hxt2⟩ := hC.supp hxt
  have hwx : a (w + x) ≠ 0 := by
    rw [add_comm]; exact Edge.sum_ne_zero ⟨hx1, hx2, hw1, u, hu, huw⟩
  have he2 : Edge a (x + t) (w + x) := ⟨hxt1, hxt2, hwx, u, hu', huwx⟩
  have hsum : x + t + (w + x) = w + t := by
    rw [add_comm w x, ← add_assoc, add_assoc x t x, add_comm t x, ← add_assoc, add_self', zero_add,
      add_comm]
  have c1 : a (w + t) = eps a (x + t) * a (w + x) := by rw [← hsum]; exact he2.coeff
  have c2 : a (w + x) = eps a x * a w := by
    rw [add_comm]; exact Edge.coeff ⟨hx1, hx2, hw1, u, hu, huw⟩
  have hwC : w ∈ C := hC.closed hx ⟨hx1, hx2, hw1, u, hu, huw⟩
  have hwtC : w + t ∈ C := by rw [← hsum]; exact hC.closed hxt he2.to_sum
  have hcoeff : a (w + t) = σ * a w := by rw [c1, c2, ← hσ]; ring
  have hσpm : σ = 1 ∨ σ = -1 := by
    rw [← hσ]
    rcases eps_pm a hx1 with h1 | h1 <;> rcases eps_pm a hxt1 with h2 | h2 <;> simp [h1, h2]
  refine ⟨hwC, hwtC, ?_, hcoeff⟩
  have := eps_mul_of_coeff σ hσpm hcoeff
  rw [this, mul_left_comm, eps_mul_self a hw1, mul_one]

include hspan hper hC in
/-- Translating a component by the difference of two members of one fibre. -/
theorem IsComp.fibre_shift {y y' : G} (hy : y ∈ C) (hy' : y' ∈ C) (hk : Kills a C (y + y'))
    {x : G} (hx : x ∈ C) :
    x + (y + y') ∈ C ∧ a (x + (y + y')) = eps a y * eps a y' * a x := by
  set t := y + y'
  set σ := eps a y * eps a y'
  have good : ∀ z, R a y z → z ∈ C ∧ z + t ∈ C ∧ eps a z * eps a (z + t) = σ := by
    intro z hz
    induction hz with
    | refl =>
      refine ⟨hy, ?_, ?_⟩
      · show y + (y + y') ∈ C; rwa [add_add_cancel_left']
      · show eps a y * eps a (y + (y + y')) = _; rw [add_add_cancel_left']
    | tail _ he ih =>
      obtain ⟨h1, h2, h3⟩ := ih
      obtain ⟨h4, h5, h6, -⟩ := hC.fibre_step hspan hper hk h1 h2 h3 he
      exact ⟨h4, h5, h6⟩
  obtain ⟨z, hzC, hzx⟩ := hC.incoming hspan hper hx
  obtain ⟨h1, h2, h3⟩ := good z (hC.conn hy hzC)
  obtain ⟨-, h5, -, h7⟩ := hC.fibre_step hspan hper hk h1 h2 h3 hzx
  exact ⟨h5, h7⟩

/-! ### The translation subspace `T_C` and its character -/

variable (a) in
/-- `T_C`: translations preserving `C` and killed by `π_C`. -/
def T (C : Finset G) : Submodule (ZMod 2) G where
  carrier := {t | Kills a C t ∧ ∀ x ∈ C, x + t ∈ C}
  add_mem' := by
    rintro s t ⟨hs1, hs2⟩ ⟨ht1, ht2⟩
    refine ⟨kills_add hs1 ht1, fun x hx => ?_⟩
    rw [← add_assoc]; exact ht2 _ (hs2 x hx)
  zero_mem' := ⟨kills_zero C, fun x hx => by simpa using hx⟩
  smul_mem' := by
    rintro c t ht
    rcases smul_cases c t with h | h <;> rw [h]
    · exact ⟨kills_zero C, fun x hx => by simpa using hx⟩
    · exact ht

omit [Fintype G] in
theorem mem_T {t : G} : t ∈ T a C ↔ Kills a C t ∧ ∀ x ∈ C, x + t ∈ C := Iff.rfl

variable (a) in
/-- The sign character `λ_C` attached to a base point `x0`. -/
def lam (x0 t : G) : ℤ := Int.sign (a (x0 + t)) * Int.sign (a x0)

include hspan hper hC in
theorem IsComp.mem_T_of_fibre {x x' : G} (hx : x ∈ C) (hx' : x' ∈ C) (hk : Kills a C (x + x')) :
    x + x' ∈ T a C :=
  ⟨hk, fun _ hz => (hC.fibre_shift hspan hper hx hx' hk hz).1⟩

include hspan hper hC in
theorem IsComp.lam_spec {x0 : G} (hx0 : x0 ∈ C) {t : G} (ht : t ∈ T a C) {x : G} (hx : x ∈ C) :
    a (x + t) = lam a x0 t * a x := by
  have hx0t : x0 + t ∈ C := ht.2 x0 hx0
  have hk : Kills a C (x0 + (x0 + t)) := by rw [add_add_cancel_left']; exact ht.1
  have := (hC.fibre_shift hspan hper hx0 hx0t hk hx).2
  rw [add_add_cancel_left'] at this
  rw [this, lam]
  unfold eps; ring

include hC in
theorem IsComp.lam_pm {x0 : G} (hx0 : x0 ∈ C) {t : G} (ht : t ∈ T a C) :
    lam a x0 t = 1 ∨ lam a x0 t = -1 := by
  unfold lam
  rcases sign_pm (hC.supp (ht.2 x0 hx0)).1 with h1 | h1 <;>
    rcases sign_pm (hC.supp hx0).1 with h2 | h2 <;> simp [h1, h2]

include hspan hper hC in
theorem IsComp.lam_mul {x0 : G} (hx0 : x0 ∈ C) {s t : G} (hs : s ∈ T a C) (ht : t ∈ T a C) :
    lam a x0 (s + t) = lam a x0 s * lam a x0 t := by
  have h1 := hC.lam_spec hspan hper hx0 ((T a C).add_mem hs ht) hx0
  have h2 := hC.lam_spec hspan hper hx0 hs (ht.2 x0 hx0)
  have h3 := hC.lam_spec hspan hper hx0 ht hx0
  have : x0 + t + s = x0 + (s + t) := by abel
  rw [this, h1, h3] at h2
  have hne := (hC.supp hx0).1
  have : (lam a x0 (s + t) - lam a x0 s * lam a x0 t) * a x0 = 0 := by linear_combination h2
  rcases mul_eq_zero.mp this with h | h
  · linarith
  · exact absurd h hne

omit [Module (ZMod 2) G] [Fintype G] in
theorem lam_zero (x0 : G) (hx0 : a x0 ≠ 0) : lam a x0 0 = 1 := by
  unfold lam; rw [add_zero]
  rcases sign_pm hx0 with h | h <;> rw [h] <;> norm_num

include hspan hper hC in
theorem IsComp.not_mem_T {x : G} (hx : x ∈ C) : x ∉ T a C := fun h =>
  hC.not_kills hspan hper hx h.1

/-! ### Every other frequency lies in some `T_C` -/

include hspan hper hC in
theorem IsComp.other_of_edge {w c : G} (hw : a w ≠ 0) (_hw0 : w ≠ 0) (hc : c ∈ C) (he : Edge a w c) :
    w ∈ C ∨ w ∈ T a C := by
  by_cases hwC : w ∈ C
  · exact Or.inl hwC
  right
  have hkw : Kills a C w := hC.kills_of_not_mem hspan hper hw hwC
  have hwc : w + c ∈ C := by
    refine (hC.not_kills_iff hspan hper he.sum_ne_zero he.add_ne_zero).mp (fun hk => ?_)
    exact hC.not_kills hspan hper hc (kills_of_add hkw hk)
  have e : c + (w + c) = w := by rw [add_comm w c, add_add_cancel_left']
  have := hC.mem_T_of_fibre hspan hper hc hwc (by rw [e]; exact hkw)
  rwa [e] at this

include hspan hper in
theorem mem_comp_or_T {z : G} (hz : a z ≠ 0) (hz0 : z ≠ 0) :
    ∃ C, IsComp a C ∧ (z ∈ C ∨ z ∈ T a C) := by
  obtain ⟨x0, hzx0, ht⟩ := exists_terminal hz hz0
  obtain ⟨hx1, hx2⟩ := hzx0.supp hz hz0
  have hC : IsComp a (reach a x0) := ⟨x0, hx1, hx2, ht, rfl⟩
  refine ⟨reach a x0, hC, ?_⟩
  -- backwards induction along the path from `z` to `x0`
  have key : ∀ w, R a w x0 → a w ≠ 0 → w ≠ 0 → (w ∈ reach a x0 ∨ w ∈ T a (reach a x0)) := by
    intro w hw
    induction hw using Relation.ReflTransGen.head_induction_on with
    | refl => intro _ _; left; exact mem_reach.mpr Relation.ReflTransGen.refl
    | head he hrest ih =>
      rename_i w w'
      intro hw hw0
      have hw1' : a w' ≠ 0 := he.2.2.1
      have hw2' : w' ≠ 0 := he.y_ne_zero
      rcases ih hw1' hw2' with h | h
      · exact hC.other_of_edge hspan hper hw hw0 h he
      · -- `w'` is a translation: `w` has an edge into `C`
        obtain ⟨u, hu, huw'⟩ := he.2.2.2
        obtain ⟨y0, hy0⟩ := hC.nonempty
        have hy0' : y0 + w' ∈ reach a x0 := h.2 y0 hy0
        have hsplit : u y0 + u (y0 + w') = 1 := by
          rw [map_add, ← add_assoc, zmod2_add_self, zero_add, huw']
        rcases zmod2_cases (u y0) with h0 | h0
        · rw [h0, zero_add] at hsplit
          exact hC.other_of_edge hspan hper hw hw0 hy0'
            ⟨hw, hw0, (hC.supp hy0').1, u, hu, hsplit⟩
        · exact hC.other_of_edge hspan hper hw hw0 hy0 ⟨hw, hw0, (hC.supp hy0).1, u, hu, h0⟩
  exact key z hzx0 hz hz0

end PlateauedFourierRank
