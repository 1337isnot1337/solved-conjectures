import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# A lower bound for the support of a space of functions

Exponents of monomials in three variables are triples of natural numbers. A function on triples is
*balanced* if `F(v + e₁) + F(v + e₂) = 2 F(v + e₃)` for all `v`. If a space of balanced functions of
dimension `d` is supported on a set `N` of monomials of degree `n`, then `N` has at least
`phi d n = ∑_{v < d} (n + 1 - v)` elements. This is the case of Green's hyperplane restriction
theorem that is needed for monomials.
-/

namespace PureOTypeFive

open Module

/-- Exponents of monomials in three variables. -/
abbrev Tri := ℕ × ℕ × ℕ

/-- The degree. -/
def deg (v : Tri) : ℕ := v.1 + v.2.1 + v.2.2

/-- Multiplication by the first variable. -/
def up1 (v : Tri) : Tri := (v.1 + 1, v.2.1, v.2.2)
/-- Multiplication by the second variable. -/
def up2 (v : Tri) : Tri := (v.1, v.2.1 + 1, v.2.2)
/-- Multiplication by the third variable. -/
def up3 (v : Tri) : Tri := (v.1, v.2.1, v.2.2 + 1)

@[simp] theorem deg_up1 (v : Tri) : deg (up1 v) = deg v + 1 := by simp only [deg, up1]; omega
@[simp] theorem deg_up2 (v : Tri) : deg (up2 v) = deg v + 1 := by simp only [deg, up2]; omega
@[simp] theorem deg_up3 (v : Tri) : deg (up3 v) = deg v + 1 := by simp only [deg, up3]; omega

theorem up3_injective : Function.Injective up3 := by
  rintro ⟨a, b, c⟩ ⟨a', b', c'⟩ h
  simp only [up3, Prod.mk.injEq] at h ⊢
  omega

/-- The relation `F(v + e₁) + F(v + e₂) = 2 F(v + e₃)`. -/
def Balanced (F : Tri → ℚ) : Prop := ∀ v, F (up1 v) + F (up2 v) = 2 * F (up3 v)

/-- `phi d n = ∑_{v < d} (n + 1 - v)`. -/
def phi (d n : ℕ) : ℕ := ∑ v ∈ Finset.range d, (n + 1 - v)

theorem phi_mono {d d' : ℕ} (h : d ≤ d') (n : ℕ) : phi d n ≤ phi d' n :=
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem phi_succ_succ (d n : ℕ) : phi (d + 1) (n + 1) = n + 2 + phi d n := by
  rw [phi, Finset.sum_range_succ', phi, add_comm]
  congr 1
  exact Finset.sum_congr rfl fun v _ => by omega

theorem phi_succ_right {d n : ℕ} (h : d ≤ n + 1) : phi d (n + 1) = d + phi d n := by
  have : ∀ v ∈ Finset.range d, n + 1 + 1 - v = 1 + (n + 1 - v) := fun v hv => by
    have := Finset.mem_range.1 hv
    omega
  rw [phi, Finset.sum_congr rfl this, Finset.sum_add_distrib, phi]
  simp

theorem two_mul_phi {d n : ℕ} (h : d ≤ n + 2) : 2 * phi d n + d * d = d * (2 * n + 3) := by
  induction d with
  | zero => simp [phi]
  | succ d ih =>
    have h1 := ih (by omega)
    have h2 : phi (d + 1) n = phi d n + (n + 1 - d) := Finset.sum_range_succ _ _
    obtain ⟨k, hk⟩ : ∃ k, n + 1 = d + k := ⟨n + 1 - d, by omega⟩
    rw [h2, hk, Nat.add_sub_cancel_left]
    have h3 : 2 * n + 3 = 2 * d + 2 * k + 1 := by omega
    rw [h3] at h1 ⊢
    linarith

/-- A balanced function that vanishes on monomials without the third variable is zero. -/
theorem eq_zero_of_row {F : Tri → ℚ} (hF : Balanced F) (h0 : ∀ a b, F (a, b, 0) = 0) :
    F = 0 := by
  have : ∀ r a b, F (a, b, r) = 0 := by
    intro r
    induction r with
    | zero => exact h0
    | succ r ih =>
      intro a b
      have h := hF (a, b, r)
      simp only [up1, up2, up3, ih] at h
      linarith
  funext ⟨a, b, r⟩
  exact this r a b

/-- Contraction by the third variable. -/
def shift3 : (Tri → ℚ) →ₗ[ℚ] (Tri → ℚ) := LinearMap.funLeft ℚ ℚ up3

/-- Values on a finite set. -/
def res (B : Finset Tri) : (Tri → ℚ) →ₗ[ℚ] (B → ℚ) := LinearMap.funLeft ℚ ℚ Subtype.val

theorem finrank_le_card (V : Submodule ℚ (Tri → ℚ)) (B : Finset Tri)
    (h : ∀ F ∈ V, (∀ v ∈ B, F v = 0) → F = 0) : finrank ℚ V ≤ B.card := by
  have h1 : Function.Injective ((res B).domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨F, hF⟩ hF0
    exact Subtype.ext (h F hF fun v hv => congrFun (LinearMap.mem_ker.1 hF0) ⟨v, hv⟩)
  have := LinearMap.finrank_le_finrank_of_injective h1
  simpa using this

theorem finite_of_support (V : Submodule ℚ (Tri → ℚ)) (B : Finset Tri)
    (h : ∀ F ∈ V, ∀ v, F v ≠ 0 → v ∈ B) : FiniteDimensional ℚ V := by
  have h1 : Function.Injective ((res B).domRestrict V) := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    rintro ⟨F, hF⟩ hF0
    refine Subtype.ext (funext fun v => ?_)
    by_contra hv
    exact hv (congrFun (LinearMap.mem_ker.1 hF0) ⟨v, h F hF v hv⟩)
  exact FiniteDimensional.of_injective _ h1

/-- Balanced functions without the third variable alternate in sign along the row. -/
theorem row_kernel {F : Tri → ℚ} (hF : Balanced F) (h0 : ∀ v, F (up3 v) = 0) (n : ℕ) {x : ℕ}
    (hx : x ≤ n) (h : F (x, n - x, 0) = 0) : ∀ y ≤ n, F (y, n - y, 0) = 0 := by
  have step : ∀ y, y < n → (F (y, n - y, 0) = 0 ↔ F (y + 1, n - (y + 1), 0) = 0) := by
    intro y hy
    have h1 := hF (y, n - (y + 1), 0)
    rw [h0] at h1
    simp only [up1, up2] at h1
    rw [show n - (y + 1) + 1 = n - y by omega] at h1
    constructor <;> intro h2 <;> linarith
  have hz : F (0, n - 0, 0) = 0 := by
    clear * - step hx h
    induction x with
    | zero => exact h
    | succ x ih => exact ih (by omega) ((step x (by omega)).2 h)
  intro y hy
  induction y with
  | zero => exact hz
  | succ y ih => exact (step y (by omega)).1 (ih (by omega))

/-- **The restriction bound.** -/
theorem phi_le_card (n : ℕ) : ∀ (V : Submodule ℚ (Tri → ℚ)) (N : Finset Tri),
    (∀ v ∈ N, deg v = n) → (∀ F ∈ V, Balanced F) → (∀ F ∈ V, ∀ v, F v ≠ 0 → v ∈ N) →
      finrank ℚ V ≤ n + 1 ∧ phi (finrank ℚ V) n ≤ N.card := by
  induction n with
  | zero =>
    intro V N hN hV hs
    have h1 : N ⊆ {((0, 0, 0) : Tri)} := by
      rintro ⟨a, b, c⟩ hv
      have := hN (a, b, c) hv
      simp only [deg] at this
      simp only [Finset.mem_singleton, Prod.mk.injEq]
      omega
    have h2 : N.card ≤ 1 := by simpa using Finset.card_le_card h1
    have h3 : finrank ℚ V ≤ N.card := finrank_le_card V N fun F hF h => by
      funext v
      by_contra hv
      exact hv (h v (hs F hF v hv))
    refine ⟨by omega, ?_⟩
    have : finrank ℚ V = 0 ∨ finrank ℚ V = 1 := by omega
    rcases this with h | h <;> rw [h] at h3 ⊢
    · simp [phi]
    · simpa [phi] using h3
  | succ n ih =>
    intro V N hN hV hs
    have hfin := finite_of_support V N hs
    set N0 := N.filter (fun v => v.2.2 = 0) with hN0
    set N' := (N.filter (fun v => v.2.2 ≠ 0)).image (fun v => (v.1, v.2.1, v.2.2 - 1)) with hN'
    have hmem : ∀ v, v ∈ N' ↔ up3 v ∈ N := by
      rintro ⟨a, b, c⟩
      simp only [hN', Finset.mem_image, Finset.mem_filter, up3, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨a', b', c'⟩, ⟨h1, h2⟩, rfl, rfl, rfl⟩
        simpa [Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.2 h2)] using h1
      · exact fun h => ⟨_, ⟨h, by simp⟩, rfl, rfl, by simp⟩
    have hcard : N.card = N0.card + N'.card := by
      rw [hN', Finset.card_image_of_injOn, hN0, Finset.card_filter_add_card_filter_not]
      rintro ⟨a, b, c⟩ h1 ⟨a', b', c'⟩ h2 h
      simp only [Finset.coe_filter, Set.mem_ofPred_eq] at h1 h2
      simp only [Prod.mk.injEq] at h ⊢
      omega
    have hrow : ∀ v ∈ N0, ∃ x ≤ n + 1, v = (x, n + 1 - x, 0) := by
      rintro ⟨a, b, c⟩ hv
      obtain ⟨h1, h2⟩ := Finset.mem_filter.1 hv
      have h3 := hN (a, b, c) h1
      simp only [deg] at h2 h3
      exact ⟨a, by omega, by
        rw [show b = n + 1 - a by omega, show c = 0 by omega]⟩
    have hsub : N0 ⊆ (Finset.range (n + 2)).image (fun x => ((x, n + 1 - x, 0) : Tri)) := by
      intro v hv
      obtain ⟨x, hx, rfl⟩ := hrow v hv
      exact Finset.mem_image_of_mem _ (Finset.mem_range.2 (by omega))
    have hc0 : N0.card ≤ n + 2 := (Finset.card_le_card hsub).trans
      (Finset.card_image_le.trans (Finset.card_range _).le)
    have hle0 : finrank ℚ V ≤ N0.card := finrank_le_card V N0 fun F hF h => by
      refine eq_zero_of_row (hV F hF) fun a b => ?_
      by_contra hv
      exact hv (h _ (Finset.mem_filter.2 ⟨hs F hF _ hv, rfl⟩))
    obtain ⟨h1, h2⟩ := ih (V.map shift3) N' (fun v hv => by
        have := hN _ ((hmem v).1 hv)
        rw [deg_up3] at this
        omega) (by
        rintro _ ⟨F, hF, rfl⟩ v
        exact hV F hF (up3 v)) (by
        rintro _ ⟨F, hF, rfl⟩ v hv
        exact (hmem v).2 (hs F hF _ hv))
    set Ke : Submodule ℚ (Tri → ℚ) := V ⊓ LinearMap.ker shift3 with hKe
    have hrank : finrank ℚ (V.map shift3) + finrank ℚ Ke = finrank ℚ V := by
      have h3 := (shift3.domRestrict V).finrank_range_add_finrank_ker
      rw [LinearMap.range_domRestrict] at h3
      have h4 : Ke = (LinearMap.ker (shift3.domRestrict V)).map V.subtype := by
        rw [LinearMap.ker_domRestrict, Submodule.map_comap_subtype]
      rw [← h3, h4, Submodule.finrank_map_subtype_eq]
    refine ⟨by omega, ?_⟩
    by_cases hfull : N0.card = n + 2
    · have h4 : finrank ℚ Ke ≤ 1 := by
        have := finrank_le_card Ke {((0, n + 1, 0) : Tri)} fun F hF h => by
          have hF0 : ∀ v, F (up3 v) = 0 := fun v => congrFun (LinearMap.mem_ker.1 hF.2) v
          refine eq_zero_of_row (hV F hF.1) fun a b => ?_
          by_contra hv
          obtain ⟨x, hx, hxe⟩ := hrow _ (Finset.mem_filter.2 ⟨hs F hF.1 _ hv, rfl⟩)
          rw [hxe] at hv
          exact hv (row_kernel (hV F hF.1) hF0 (n + 1) (Nat.zero_le _)
            (h _ (Finset.mem_singleton_self _)) x hx)
        simpa using this
      rw [hcard, hfull]
      refine (phi_mono (show _ ≤ finrank ℚ (V.map shift3) + 1 by omega) _).trans ?_
      rw [phi_succ_succ]
      omega
    · have h4 : finrank ℚ Ke = 0 := by
        have hx : ∃ x ≤ n + 1, ((x, n + 1 - x, 0) : Tri) ∉ N := by
          by_contra hcon
          push Not at hcon
          refine hfull (le_antisymm hc0 ?_)
          have h5 : (Finset.range (n + 2)).image (fun x => ((x, n + 1 - x, 0) : Tri)) ⊆ N0 := by
            intro v hv
            obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hv
            exact Finset.mem_filter.2 ⟨hcon x (by have := Finset.mem_range.1 hx; omega), rfl⟩
          have h6 := Finset.card_le_card h5
          rwa [Finset.card_image_of_injective _ fun x y h => (Prod.mk.inj h).1,
            Finset.card_range] at h6
        obtain ⟨x, hx, hxN⟩ := hx
        have := finrank_le_card Ke ∅ fun F hF _ => by
          have hF0 : ∀ v, F (up3 v) = 0 := fun v => congrFun (LinearMap.mem_ker.1 hF.2) v
          refine eq_zero_of_row (hV F hF.1) fun a b => ?_
          by_contra hv
          obtain ⟨y, hy, hye⟩ := hrow _ (Finset.mem_filter.2 ⟨hs F hF.1 _ hv, rfl⟩)
          rw [hye] at hv
          refine hv (row_kernel (hV F hF.1) hF0 (n + 1) hx ?_ y hy)
          by_contra h7
          exact hxN (hs F hF.1 _ h7)
        simpa using this
      rw [h4, add_zero] at hrank
      rw [← hrank, phi_succ_right h1, hcard]
      omega

end PureOTypeFive
