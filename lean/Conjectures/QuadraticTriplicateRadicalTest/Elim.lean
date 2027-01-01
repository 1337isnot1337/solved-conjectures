import Conjectures.QuadraticTriplicateRadicalTest.Apply
import Conjectures.QuadraticTriplicateRadicalTest.Walsh
import Conjectures.QuadraticTriplicate.Main

/-!
# Ruling out the correction

Section "Ruling out the correction" of `results/quadratic-triplicate-functions/RADICALS.md`.
From `F(y) = B(y, J y) + ε B(x, y) + h(y) p` with `h` a product of two affine functions that are
independent or both constant, we show `J^2 + J + I = 0`, `ε = 0` and `F(J y) + F(y) ∈ {0, p}`;
the one-bit case of the projection theorem (`project_invariant`) then gives `F(J y) = F(y)`.
-/

set_option linter.unusedSectionVars false

namespace QuadraticTriplicateRadicalTest

open Finset Conjectures.QuadraticTriplicate

variable {V W : Type*} [AddCommGroup V] [Module (ZMod 2) V] [Fintype V] [DecidableEq V]
  [AddCommGroup W] [Module (ZMod 2) W] [Fintype W] [DecidableEq W]

/-- A subgroup on which an additive map takes values in `{0, P}` is at most twice its
intersection with the kernel. -/
lemma card_le_two_mul {T : Finset V} (hT : IsSub T) (M : V →+ W) {P : W}
    (hM : ∀ z ∈ T, M z = 0 ∨ M z = P) : T.card ≤ 2 * (T.filter fun z => M z = 0).card := by
  have hs := card_filter_add_card_filter_not (s := T) (fun z => M z = 0)
  suffices h : (T.filter fun z => ¬ M z = 0).card ≤ (T.filter fun z => M z = 0).card by omega
  rcases (T.filter fun z => ¬ M z = 0).eq_empty_or_nonempty with h | ⟨z1, hz1⟩
  · rw [h, card_empty]; exact Nat.zero_le _
  · rw [mem_filter] at hz1
    have hP : M z1 = P := (hM z1 hz1.1).resolve_left hz1.2
    refine card_le_card_of_injOn (· + z1) ?_ ?_
    · intro z hz
      simp only [mem_coe, mem_filter] at hz ⊢
      have hzP : M z = P := (hM z hz.1).resolve_left hz.2
      exact ⟨hT.2 _ hz.1 _ hz1.1, by rw [map_add, hzP, hP, a2]⟩
    · intro a _ b _ h
      exact add_right_cancel h

namespace RadTest

variable {F : V → W} {m : ℕ} (hF : Triplicate F m)
include hF

lemma card_le_four {T : Finset V} (hT : IsSub T) {P : W}
    (hT2 : ∀ y ∈ T, ∀ z ∈ T, polar F y z = 0 ∨ polar F y z = P) : T.card ≤ 4 := by
  by_cases h : ∃ y ∈ T, y ≠ 0
  · obtain ⟨y, hy, hy0⟩ := h
    have h1 := card_le_two_mul hT (hF.B y) (fun z hz => hT2 y hy z hz)
    have h2 : (T.filter fun z => hF.B y z = 0) ⊆ {0, y} := by
      intro z hz
      rw [mem_filter] at hz
      rcases hF.apn hy0 hz.2 with rfl | rfl <;> simp
    have h3 := (card_le_card h2).trans card_le_two
    omega
  · push Not at h
    have : T ⊆ {0} := fun y hy => mem_singleton.2 (h y hy)
    have := card_le_card this
    rw [card_singleton] at this
    omega

lemma four_le_card (hm : 1 ≤ m) : 4 ≤ Fintype.card V := by
  rw [hF.cardV]
  calc 4 = 4 ^ 1 := by norm_num
    _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm

/-- A map `E` with `B(y, E y) ∈ {0, P}` cannot have a kernel of index two. -/
lemma rank_one_false (hm : 2 ≤ m) {P : W} {E : V →+ V}
    (hE : ∀ y, polar F y (E y) = 0 ∨ polar F y (E y) = P)
    (hS : 2 * (univ.filter fun y => E y = 0).card = Fintype.card V) : False := by
  set S := univ.filter fun y => E y = 0 with hSd
  have hSs : IsSub S := isSub_ker E
  have hmem : ∀ y, y ∈ S ↔ E y = 0 := fun y => by simp [hSd]
  obtain ⟨y0, hy0⟩ := exists_notMem_of_card hS
  set v := E y0 with hv
  have hv0 : v ≠ 0 := fun h => hy0 ((hmem y0).2 h)
  have hEv : ∀ y, y ∉ S → E y = v := by
    intro y hy
    have := (hmem _).1 (hSs.add_mem_of_two hS hy hy0)
    rw [map_add] at this
    exact eq_iff_add_eq_zero.2 this
  have hall : ∀ z, hF.B v z = 0 ∨ hF.B v z = P := by
    intro z
    simp only [Triplicate.B_apply]
    rw [polar_comm]
    by_cases hz : z ∈ S
    · have hzy : z + y0 ∉ S := hSs.add_notMem hz hy0
      have e : z = y0 + (z + y0) := by rw [add_comm z y0, ← add_assoc, a2, zero_add]
      rw [e, hF.polar_add]
      have h1 := hE y0
      have h2 := hE (z + y0)
      rw [← hv] at h1
      rw [hEv _ hzy] at h2
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2]
      · left; simp
      · right; simp
      · right; simp
      · left; exact a2 P
    · rw [← hEv z hz]; exact hE z
  have h1 := card_le_two_mul isSub_univ (hF.B v) (fun z _ => hall z)
  rw [card_univ, card_ker_B hF hv0] at h1
  have := four_le_card hF (by omega)
  have h16 : 16 ≤ Fintype.card V := by
    rw [hF.cardV]
    calc 16 = 4 ^ 2 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  omega

/-- A projection `J` cannot satisfy the polarized identity (3). -/
lemma proj_false (hm : 3 ≤ m) {J : V →+ V} {P : W} {kh : V → V → ZMod 2}
    (h3 : ∀ y z, polar F y z = polar F y (J z) + polar F z (J y) + kh y z • P)
    (hD : ∀ y, J (J y) = J y) : False := by
  set S0 := univ.filter fun y => J y = 0 with hS0
  set S1 := univ.filter fun y => (J + AddMonoidHom.id V) y = 0 with hS1
  have hS0s : IsSub S0 := isSub_ker J
  have hS1s : IsSub S1 := isSub_ker (J + AddMonoidHom.id V)
  have hm0 : ∀ y, y ∈ S0 ↔ J y = 0 := fun y => by simp [hS0]
  have hm1 : ∀ y, y ∈ S1 ↔ J y = y := fun y => by
    simp only [hS1, mem_filter, mem_univ, true_and, AddMonoidHom.add_apply,
      AddMonoidHom.id_apply]
    exact eq_iff_add_eq_zero.symm
  have hc0 : S0.card ≤ 4 := card_le_four hF hS0s (P := P) (by
    intro y hy z hz
    have := h3 y z
    rw [(hm0 z).1 hz, (hm0 y).1 hy, hF.polar_zero_right, hF.polar_zero_right, zero_add,
      zero_add] at this
    rw [this]; exact smul_cases _ _)
  have hc1 : S1.card ≤ 4 := card_le_four hF hS1s (P := P) (by
    intro y hy z hz
    have := h3 y z
    rw [(hm1 z).1 hz, (hm1 y).1 hy, polar_comm F z y, a2, zero_add] at this
    rw [this]; exact smul_cases _ _)
  have hcov : (univ : Finset V) ⊆ (S0 ×ˢ S1).image fun p => p.1 + p.2 := by
    intro y _
    refine mem_image.2 ⟨(y + J y, J y), mem_product.2 ⟨(hm0 _).2 ?_, (hm1 _).2 (hD y)⟩, ?_⟩
    · rw [map_add, hD, a2]
    · simp only; rw [add_assoc, a2, add_zero]
  have := (card_le_card hcov).trans card_image_le
  rw [card_product, card_univ, hF.cardV] at this
  have h64 : 64 ≤ 4 ^ m := by
    calc 64 = 4 ^ 3 := by norm_num
      _ ≤ 4 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have : S0.card * S1.card ≤ 16 := by nlinarith
  omega

/-- The elimination: the representation forces the symmetry. -/
theorem cond2_of_rep (hm : 3 ≤ m) {x : V} (hx : x ≠ 0) {J : V →+ V} {ε : ZMod 2} {P : W}
    {α β : V →+ ZMod 2} {a' b' : ZMod 2} (hP : P ≠ 0) (hαx : α x = 0) (hβx : β x = 0)
    (hnd : ∀ w, (∀ z, α w * β z + α z * β w = 0) → α w = 0 ∧ β w = 0)
    (hrep : ∀ y, F y = polar F y (J y) + ε • polar F x y + ((α y + a') * (β y + b')) • P) :
    Cond2 F := by
  classical
  set h : V → ZMod 2 := fun y => (α y + a') * (β y + b') with hhd
  set kh : V → V → ZMod 2 := fun y z => α y * β z + α z * β y with hkhd
  have hab0 : a' * b' = 0 := by
    have := hrep 0
    rw [hF.F_zero, hF.polar_zero_left, hF.polar_zero_right, smul_zero, map_zero, map_zero] at this
    simp only [zero_add] at this
    exact (smul_eq_zero_iff' hP).1 this.symm
  have hh : ∀ y z, h (y + z) = h y + h z + kh y z := by
    intro y z
    simp only [hhd, hkhd, map_add]
    have key : ∀ s s' t t' a b : ZMod 2, a * b = 0 →
        (s + s' + a) * (t + t' + b) = (s + a) * (t + b) + (s' + a) * (t' + b) + (s * t' + s' * t) := by
      decide
    exact key _ _ _ _ _ _ hab0
  have h3 : ∀ y z, polar F y z = polar F y (J z) + polar F z (J y) + kh y z • P := by
    intro y z
    show F (y + z) + F y + F z = _
    rw [hrep (y + z), hrep y, hrep z]
    have e := hh y z
    simp only [hhd] at e
    rw [e, map_add J]
    simp only [hF.polar_add, hF.polar_add_right, smul_add, add_smul]
    c2
  have h3b : ∀ y, polar F y (J (J y) + J y) = kh y (J y) • P := by
    intro y
    have := h3 y (J y)
    rw [hF.polar_self (J y), add_zero] at this
    rw [hF.polar_add_right, this]
    c2
  have hpair : ∀ y, polar F y (J (J y) + J y) = 0 ∨ polar F y (J (J y) + J y) = P := by
    intro y; rw [h3b]; exact smul_cases _ _
  -- the kernel count
  have hRot : Rot J := by
    let D : V →+ V := J.comp J + J
    have hDv : ∀ y, D y = J (J y) + J y := fun y => rfl
    set S := univ.filter fun y => D y = 0 with hSd
    set S' := univ.filter fun y => (D + AddMonoidHom.id V) y = 0 with hS'd
    have hSs : IsSub S := isSub_ker D
    have hS's : IsSub S' := isSub_ker (D + AddMonoidHom.id V)
    have hmS : ∀ y, y ∈ S ↔ J (J y) + J y = 0 := fun y => by simp [hSd, hDv]
    have hmS' : ∀ y, y ∈ S' ↔ J (J y) + J y + y = 0 := fun y => by simp [hS'd, hDv]
    by_cases hS'u : S' = univ
    · intro y
      exact (hmS' y).1 (by rw [hS'u]; exact mem_univ _)
    exfalso
    by_cases hSu : S = univ
    · refine proj_false hF hm h3 fun y => ?_
      exact eq_iff_add_eq_zero.2 ((hmS y).1 (by rw [hSu]; exact mem_univ _))
    by_cases hS2 : 2 * S.card = Fintype.card V
    · exact rank_one_false hF (by omega) (E := D) (fun y => hpair y) hS2
    by_cases hS'2 : 2 * S'.card = Fintype.card V
    · refine rank_one_false hF (by omega) (E := D + AddMonoidHom.id V) (P := P) (fun y => ?_) hS'2
      simp only [AddMonoidHom.add_apply, AddMonoidHom.id_apply, hDv]
      rw [hF.polar_add_right, hF.polar_self, add_zero]
      exact hpair y
    -- both kernels have index at least four
    have hQ := cardV_pow hF
    have hquarter : ∀ T : Finset V, IsSub T → T ≠ univ → 2 * T.card ≠ Fintype.card V →
        4 * T.card ≤ 2 ^ (2 * m) := by
      intro T hT hne h2
      obtain ⟨i, hi, hTi⟩ := hT.exists_pow hQ
      have hlt : i < 2 * m := by
        rcases lt_or_eq_of_le hi with h | h
        · exact h
        · exfalso; apply hne; apply eq_univ_of_card; rw [hTi, h, hQ]
      rcases pow_two_cases hlt with e | e
      · exfalso; apply h2; rw [hTi, hQ, e]
      · rw [hTi]; exact e
    have ha := hquarter S hSs hSu hS2
    have hb := hquarter S' hS's hS'u hS'2
    -- the two kernels meet in zero
    have hinter : S ∩ S' = {0} := by
      ext y
      simp only [mem_inter, hmS, hmS', mem_singleton]
      constructor
      · rintro ⟨h1, h2⟩; rw [h1, zero_add] at h2; exact h2
      · rintro rfl; simp
    have hprod := hSs.card_mul_le hS's
    rw [hinter, card_singleton, one_mul, hQ] at hprod
    have hunion := card_union_add_card_inter S S'
    rw [hinter, card_singleton] at hunion
    -- the Walsh count
    have hcov : (univ.filter fun y : V => y ≠ 0 ∧ ∀ v, polar F y v ≠ P) ⊆ (S ∪ S').erase 0 := by
      intro y hy
      simp only [mem_filter, mem_univ, true_and] at hy
      refine mem_erase.2 ⟨hy.1, ?_⟩
      have h0 : polar F y (J (J y) + J y) = 0 := (hpair y).resolve_right (hy.2 _)
      rcases hF.apn hy.1 h0 with e | e
      · exact mem_union_left _ ((hmS y).2 e)
      · exact mem_union_right _ ((hmS' y).2 (by rw [e, a2]))
    have hN := card_le_card hcov
    rw [card_erase_of_mem (mem_union_left _ hSs.1)] at hN
    have hW := walsh_count hF hP
    have hq8 : 8 ≤ 2 ^ m := by
      calc 8 = 2 ^ 3 := by norm_num
        _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
    have hQq : 2 ^ (2 * m) = 2 ^ m * 2 ^ m := by rw [two_mul, pow_add]
    have h4 : (4 : ℤ) ^ m = ((2 ^ m * 2 ^ m : ℕ) : ℤ) := by
      push_cast; rw [← mul_pow]; norm_num
    rw [h4] at hW
    set N := (univ.filter fun y : V => y ≠ 0 ∧ ∀ v, polar F y v ≠ P).card
    set a := S.card
    set b := S'.card
    set q := 2 ^ m
    rw [hQq] at ha hb hprod
    have hab : 4 * (a + b) ≤ q * q + 16 := by
      rcases le_or_gt a 4 with h1 | h1
      · omega
      rcases le_or_gt b 4 with h2 | h2
      · omega
      nlinarith
    have hW' : q * q ≤ 2 * q + 2 * N := by exact_mod_cast hW
    have hU : 1 ≤ (S ∪ S').card := card_pos.2 ⟨0, mem_union_left _ hSs.1⟩
    have hNab : N + 2 ≤ a + b := by
      clear_value N a b
      omega
    have hqq : q * q ≤ 4 * q + 8 := by linarith
    nlinarith
  -- the symmetry
  have hJJ : ∀ y, J (J y) + J y = y := fun y => by
    have := hRot y; exact eq_iff_add_eq_zero.2 this
  have hkhJ : ∀ y, kh y (J y) = 0 := by
    intro y
    have := h3b y
    rw [hJJ, hF.polar_self] at this
    exact (smul_eq_zero_iff' hP).1 this.symm
  have hpol : ∀ y z, kh y (J z) + kh z (J y) = 0 := by
    intro y z
    have e := hkhJ (y + z)
    have e1 := hkhJ y
    have e2 := hkhJ z
    simp only [hkhd, map_add] at e e1 e2 ⊢
    linear_combination e - e1 - e2
  have hJx : ∀ z, α (J x) * β z + α z * β (J x) = 0 := by
    intro z
    have := hpol z x
    simp only [hkhd, hαx, hβx, zero_mul, mul_zero, add_zero] at this
    linear_combination this
  obtain ⟨hα1, hβ1⟩ := hnd (J x) hJx
  have hε : ε = 0 := by
    rcases zmod2_cases ε with e | e
    · exact e
    · exfalso
      have := hrep (J x)
      rw [hα1, hβ1, zero_add, zero_add, hab0, zero_smul, add_zero, hRot.sq, hF.polar_add_right,
        hF.polar_self, add_zero, e, one_smul, polar_comm F (J x) x, a2] at this
      exact hx ((hRot.eq_zero_iff x).1 ((hF.zero_iff _).1 this))
  have hinv : ∀ y, F (J y) = F y + (h (J y) + h y) • P := by
    intro y
    rw [hrep (J y), hrep y, hε, zero_smul, zero_smul, add_zero, add_zero, hRot.sq,
      hF.polar_add_right, hF.polar_self, add_zero, polar_comm F (J y) y, add_smul]
    simp only [hhd]
    c2
  refine ⟨J, hRot, ?_⟩
  let π := (Submodule.span (ZMod 2) {P}).mkQ
  have hπ : Module.finrank (ZMod 2) (LinearMap.ker π) ≤ 2 := by
    rw [Submodule.ker_mkQ, finrank_span_singleton hP]; norm_num
  have hπP : π P = 0 :=
    (Submodule.Quotient.mk_eq_zero _).2 (Submodule.mem_span_singleton_self P)
  refine project_invariant hF hRot hm π hπ fun y => ?_
  rw [hinv, map_add, map_smul, hπP, smul_zero, add_zero]

end RadTest

end QuadraticTriplicateRadicalTest
