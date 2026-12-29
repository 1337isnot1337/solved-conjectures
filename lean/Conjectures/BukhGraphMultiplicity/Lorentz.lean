import Mathlib.LinearAlgebra.BilinearMap
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Ring.Int.Parity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Module

/-!
# Odd unimodular lattices in the Lorentzian rational space

An odd unimodular integral lattice whose rational quadratic space is isometric to
`n⟨1⟩ ⊥ ⟨-1⟩` has a `ℤ`-basis with this same Gram matrix. This is the case of the classification
of indefinite odd unimodular lattices that is needed here. The rational isometry is recorded by an
orthogonal family of lattice vectors with norms `k², …, k², -k²`.
-/

namespace BukhGraphMultiplicity

variable {M : Type*} [AddCommGroup M]

/-- Every nonzero vector of a unimodular lattice is a nonzero multiple of a vector `x` which pairs
to one with some `y`. -/
theorem exists_primitive (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ)
    (hinj : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hsurj : ∀ φ : M →ₗ[ℤ] ℤ, ∃ x, ∀ y, B x y = φ y) (u : M) (hu : u ≠ 0) :
    ∃ (g : ℤ) (x y : M), g ≠ 0 ∧ u = g • x ∧ B x y = 1 := by
  obtain ⟨g, hg⟩ := (IsPrincipalIdealRing.principal (LinearMap.range (B u))).principal
  have hmem : ∀ z, g ∣ B u z := fun z => by
    have : B u z ∈ LinearMap.range (B u) := ⟨z, rfl⟩
    rw [hg] at this
    exact Ideal.mem_span_singleton.1 this
  have hg0 : g ≠ 0 := by
    rintro rfl
    exact hu (hinj u fun y => zero_dvd_iff.1 (hmem y))
  obtain ⟨y, hy⟩ : g ∈ LinearMap.range (B u) := by
    rw [hg]; exact Ideal.mem_span_singleton_self g
  choose φ hφ using hmem
  let ψ : M →ₗ[ℤ] ℤ :=
    { toFun := φ
      map_add' := fun a b => mul_left_cancel₀ hg0 (by
        rw [← hφ, map_add, hφ a, hφ b, mul_add])
      map_smul' := fun a b => mul_left_cancel₀ hg0 (by
        rw [← hφ, map_smul, hφ b]; simp; ring) }
  obtain ⟨x, hx⟩ := hsurj ψ
  have hx' : ∀ z, B x z = φ z := hx
  refine ⟨g, x, y, hg0, ?_, ?_⟩
  · refine sub_eq_zero.1 (hinj _ fun z => ?_)
    rw [map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply, hx', hφ z]
    simp
  · refine mul_left_cancel₀ hg0 ?_
    rw [hx', ← hφ, hy, mul_one]

/-- The rank one case. -/
theorem lorentz_zero (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (hs : ∀ x y, B x y = B y x)
    (hinj : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hsurj : ∀ φ : M →ₗ[ℤ] ℤ, ∃ x, ∀ y, B x y = φ y)
    (w : M) (k : ℤ) (hk : k ≠ 0) (hw : B w w = -k ^ 2) (hspan : ∀ z, B w z = 0 → z = 0) :
    ∃ e : M, B e e = -1 ∧ ∀ z, z = -(B e z • e) := by
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hw; exact hk hw
  obtain ⟨g, x, y, hg, rfl, hxy⟩ := exists_primitive B hinj hsurj w hw0
  have hsp : ∀ z, B x z = 0 → z = 0 := fun z hz => hspan z (by simp [hz])
  have hxx : B x x < 0 := by
    have h1 : g ^ 2 * B x x = -k ^ 2 := by rw [← hw]; simp; ring
    have h2 : 0 < k ^ 2 := by positivity
    have h3 : 0 < g ^ 2 := by positivity
    by_contra h
    nlinarith [mul_nonneg h3.le (not_lt.1 h)]
  have key : ∀ z, B x x • z = B x z • x := fun z =>
    sub_eq_zero.1 (hsp _ (by simp; ring))
  have h1 : B x x * B y y = 1 := by
    have := congrArg (B y) (key y)
    rw [map_smul, map_smul, hxy, hs y x, hxy] at this
    simpa using this
  have h2 : B x x = -1 := by
    rcases Int.isUnit_iff.1 (IsUnit.of_mul_eq_one _ h1) with h | h <;> omega
  refine ⟨x, h2, fun z => ?_⟩
  have := key z
  rw [h2] at this
  rw [← this]; simp

/-- An odd unimodular lattice whose rational space contains an isotropic vector splits off a vector
of norm one, with odd orthogonal complement. -/
theorem exists_norm_one (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ) (hs : ∀ x y, B x y = B y x)
    (hinj : ∀ x, (∀ y, B x y = 0) → x = 0)
    (hsurj : ∀ φ : M →ₗ[ℤ] ℤ, ∃ x, ∀ y, B x y = φ y)
    (t : M) (ht : Odd (B t t)) (u : M) (hu : u ≠ 0) (huu : B u u = 0) :
    ∃ y t', B y y = 1 ∧ B y t' = 0 ∧ B t' t' = -1 := by
  obtain ⟨g, x, y, hg, rfl, hxy⟩ := exists_primitive B hinj hsurj u hu
  have hxx : B x x = 0 := by
    simp at huu; tauto
  obtain ⟨y₂, h1, m, hm⟩ : ∃ y₂, B x y₂ = 1 ∧ Odd (B y₂ y₂) := by
    rcases Int.even_or_odd (B y y) with ⟨a, ha⟩ | h
    · refine ⟨t + (1 - B x t) • y, by simp [hxy], ?_⟩
      obtain ⟨b, hb⟩ := ht
      refine ⟨b + (1 - B x t) * B t y + (1 - B x t) ^ 2 * a, ?_⟩
      simp only [map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hs y t, hb, ha,
        smul_eq_mul]
      ring
    · exact ⟨y, hxy, h⟩
  have h2 : B y₂ x = 1 := by rw [hs, h1]
  refine ⟨y₂ - m • x, y₂ - m • x - x, ?_, ?_, ?_⟩ <;>
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hxx, h1, h2, hm,
        smul_eq_mul] <;> ring

/-- **Classification of odd unimodular lattices in `n⟨1⟩ ⊥ ⟨-1⟩`.** Let `B` be a symmetric
unimodular integral form taking an odd value `B t t`, and suppose that the lattice contains
pairwise orthogonal vectors `w i`, `w₀` of norms `k²` and `-k²` with no nonzero vector orthogonal
to all of them. Then the lattice has an orthogonal basis with `n` vectors of norm `1` and one of
norm `-1`. -/
theorem lorentz (n : ℕ) : ∀ {M : Type*} [AddCommGroup M] (B : M →ₗ[ℤ] M →ₗ[ℤ] ℤ)
    (_ : ∀ x y, B x y = B y x) (_ : ∀ x, (∀ y, B x y = 0) → x = 0)
    (_ : ∀ φ : M →ₗ[ℤ] ℤ, ∃ x, ∀ y, B x y = φ y)
    (t : M) (_ : Odd (B t t)) (w : Fin n → M) (w₀ : M) (k : ℤ) (_ : k ≠ 0)
    (_ : ∀ i j, B (w i) (w j) = if i = j then k ^ 2 else 0) (_ : B w₀ w₀ = -k ^ 2)
    (_ : ∀ i, B (w i) w₀ = 0)
    (_ : ∀ z, (∀ i, B (w i) z = 0) → B w₀ z = 0 → z = 0),
    ∃ (e : Fin n → M) (e₀ : M), (∀ i j, B (e i) (e j) = if i = j then 1 else 0) ∧
      B e₀ e₀ = -1 ∧ (∀ i, B (e i) e₀ = 0) ∧
      ∀ z, z = ∑ i, B (e i) z • e i - B e₀ z • e₀ := by
  induction n with
  | zero =>
    intro M _ B hs hinj hsurj t ht w w₀ k hk hw h0 hw0 hspan
    obtain ⟨e, he, hz⟩ := lorentz_zero B hs hinj hsurj w₀ k hk h0
      (fun z hz => hspan z (fun i => i.elim0) hz)
    exact ⟨fun i => i.elim0, e, fun i => i.elim0, he, fun i => i.elim0, fun z => by simpa using hz z⟩
  | succ n ih =>
    intro M _ B hs hinj hsurj t ht w w₀ k hk hw h0 hw0 hspan
    have hk2 : 0 < k ^ 2 := by positivity
    have hu : w 0 + w₀ ≠ 0 := fun h => by
      have := congrArg (B (w 0)) h
      rw [map_add, hw, hw0] at this
      simp at this; exact hk this
    obtain ⟨y, t', hy, hyt, ht'⟩ := exists_norm_one B hs hinj hsurj t ht (w 0 + w₀) hu (by
      simp only [map_add, LinearMap.add_apply, hw, h0, hw0, hs w₀ (w 0)]; simp)
    -- a reflection moving `w 0` to a multiple of `y`
    obtain ⟨s, hs2, hr⟩ : ∃ s : ℤ, s ^ 2 = 1 ∧
        B (w 0 - (s * k) • y) (w 0 - (s * k) • y) ≠ 0 := by
      have hw00 : B (w 0) (w 0) = k ^ 2 := by rw [hw]; simp
      have e : ∀ s : ℤ, B (w 0 - (s * k) • y) (w 0 - (s * k) • y) =
          k ^ 2 - 2 * (s * k) * B (w 0) y + (s * k) ^ 2 := fun s => by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hy, hs y (w 0),
          hw00, smul_eq_mul]
        ring
      by_contra hcon
      push Not at hcon
      have h1 := hcon 1 (by norm_num)
      have h2 := hcon (-1) (by norm_num)
      rw [e] at h1 h2
      nlinarith
    set r := w 0 - (s * k) • y with hrdef
    set c := B r r with hc
    have hcv : c = 2 * k ^ 2 - 2 * (s * k) * B (w 0) y := by
      rw [hc, hrdef]
      have hw00 : B (w 0) (w 0) = k ^ 2 := by rw [hw]; simp
      simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hy, hs y (w 0),
          hw00, smul_eq_mul]
      linear_combination k ^ 2 * hs2
    let ρ : M → M := fun z => c • z - (2 * B r z) • r
    have hρ : ∀ a b, B (ρ a) (ρ b) = c ^ 2 * B a b := fun a b => by
      simp only [ρ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hs a r, ← hc]
      ring
    have hρs : ∀ a b, B (ρ a) b = B a (ρ b) := fun a b => by
      simp only [ρ, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul,
        hs a r]
      ring
    have hρ0 : ρ (w 0) = (c * (s * k)) • y := by
      have h1 : 2 * B r (w 0) = c := by
        have hw00 : B (w 0) (w 0) = k ^ 2 := by rw [hw]; simp
        rw [hcv, hrdef, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hw00,
          hs y (w 0), smul_eq_mul]
        ring
      have : ρ (w 0) = c • w 0 - c • r := by simp only [ρ, h1]
      rw [this, hrdef]
      module
    have hsk : s * k ≠ 0 := mul_ne_zero (by rintro rfl; simp at hs2) hk
    have hyρ : ∀ a, B (w 0) a = 0 → B y (ρ a) = 0 := fun a ha => by
      have h1 := hρ (w 0) a
      rw [ha, mul_zero, hρ0, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      exact (mul_eq_zero.1 h1).resolve_left (mul_ne_zero hr hsk)
    -- the orthogonal complement of `y`
    let N : Submodule ℤ M := LinearMap.ker (B y)
    have hN : ∀ z, z ∈ N ↔ B y z = 0 := fun z => LinearMap.mem_ker
    let B' : N →ₗ[ℤ] N →ₗ[ℤ] ℤ := B.domRestrict₁₂ N N
    have hB' : ∀ a b : N, B' a b = B a b := fun a b => rfl
    let π : M →ₗ[ℤ] N := LinearMap.codRestrict N (LinearMap.id - (B y).smulRight y) (fun z => by
      rw [hN]; simp [hy])
    have hπ : ∀ z, (π z : M) = z - B y z • y := fun z => rfl
    have hNB : ∀ (a : N) z, B a (π z) = B a z := fun a z => by
      rw [hπ, map_sub, map_smul, hs a y, (hN a).1 a.2]; simp
    obtain ⟨e, e₀, he, he0, hee, hz⟩ := ih B' (fun a b => hs a b)
      (fun a ha => Subtype.ext (hinj a fun z => by rw [← hNB]; exact ha (π z)))
      (fun φ => by
        obtain ⟨x, hx⟩ := hsurj (φ ∘ₗ π)
        refine ⟨π x, fun z => ?_⟩
        rw [hB', hs, hNB, hs, hx, LinearMap.comp_apply]
        congr 1
        apply Subtype.ext
        rw [hπ, (hN z).1 z.2]; simp)
      ⟨t', (hN _).2 hyt⟩ (by rw [hB', ht']; decide)
      (fun i => ⟨ρ (w i.succ), (hN _).2 (hyρ _ (by rw [hw]; simp [Fin.succ_ne_zero, eq_comm]))⟩)
      ⟨ρ w₀, (hN _).2 (hyρ _ (hw0 0))⟩ (c * k) (mul_ne_zero hr hk)
      (fun i j => by
        rw [hB', hρ, hw]
        simp only [Fin.succ_inj]
        split_ifs <;> ring)
      (by rw [hB', hρ, h0]; ring)
      (fun i => by rw [hB', hρ, hw0]; ring)
      (fun z hz hz0 => by
        have hall : ρ z = 0 := by
          refine hspan _ (fun i => ?_) ?_
          · rw [← hρs]
            refine Fin.cases ?_ (fun i => hz i) i
            rw [hρ0, map_smul, LinearMap.smul_apply, (hN z).1 z.2, smul_zero]
          · rw [← hρs]; exact hz0
        refine Subtype.ext (hinj _ fun v => ?_)
        have := hρ z v
        rw [hall, map_zero, LinearMap.zero_apply] at this
        exact (mul_eq_zero.1 this.symm).resolve_left (pow_ne_zero 2 hr))
    refine ⟨Fin.cons y (fun i => (e i : M)), e₀, ?_, he0, ?_, ?_⟩
    · intro i j
      refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · simp [hy]
      · simp [(Fin.succ_ne_zero _).symm, (hN _).1 (e j).2]
      · simp [Fin.succ_ne_zero, hs _ y, (hN _).1 (e i).2]
      · simpa [Fin.succ_inj, hB'] using he i j
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · simp [(hN _).1 e₀.2]
      · simpa [hB'] using hee i
    · intro z
      have h := congrArg (Subtype.val) (hz (π z))
      simp only [hB', hNB, Submodule.coe_sub, Submodule.coe_smul, Submodule.coe_sum] at h
      rw [hπ] at h
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      rw [add_sub_assoc, ← h]
      abel

end BukhGraphMultiplicity
