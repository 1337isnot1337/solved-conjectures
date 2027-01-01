import Conjectures.GeodesicIntersectionEntropy.Rates
import Mathlib.GroupTheory.SpecificGroups.Dihedral
import Mathlib.Algebra.Group.Subgroup.Lattice
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Prime.Infinite

/-!
# Covers with high ramification, and the lower limit

Sections 2, 3 and 5 of `LOWER.md`. The first part gives the finite quotients of the surface group
that define the covers. The second part is the arithmetic of the crossing bound and of the limits
in the ramification index.
-/

open Filter Topology

namespace GeodesicIntersectionEntropy

/-! ## The monodromy -/

/-- For `b ≥ 1` ends and genus `g`, with `g > 0` if `b = 1`, and every odd prime `m > b`, there is a
finite quotient of the surface group, of order `m` or `2m`, in which every peripheral generator
has order `m`. The data are the images of the handle generators `x j, y j` and the peripheral
generators `c i`, satisfying the relation `∏ [x j, y j] ∏ c i = 1`. In the associated regular cover
the peripheral generators act with cycles of length `m`. -/
theorem exists_peripheral_quotient (g b m : ℕ) (hb : 1 ≤ b) (hg : b = 1 → 0 < g) (hm : m.Prime)
    (hodd : Odd m) (hbm : b < m) :
    ∃ (G : Type) (_ : Group G) (_ : Fintype G) (x y : Fin g → G) (c : Fin b → G),
      (Fintype.card G = m ∨ Fintype.card G = 2 * m) ∧
      (List.ofFn fun j => x j * y j * (x j)⁻¹ * (y j)⁻¹).prod * (List.ofFn c).prod = 1 ∧
      Subgroup.closure (Set.range x ∪ Set.range y ∪ Set.range c) = ⊤ ∧
      ∀ i, orderOf (c i) = m := by
  have := Fact.mk hm
  have h2 : ¬ m ∣ 2 := fun h => by
    have := (Nat.prime_dvd_prime_iff_eq hm Nat.prime_two).1 h
    subst this; exact absurd hodd (by decide)
  rcases Nat.lt_or_ge 1 b with hb1 | hb1
  · -- the cyclic group
    obtain ⟨n, rfl⟩ : ∃ n, b = n + 1 := ⟨b - 1, by omega⟩
    have hn0 : ((n : ℕ) : ZMod m) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      intro h; have := Nat.le_of_dvd (by omega) h; omega
    let c : Fin (n + 1) → Multiplicative (ZMod m) :=
      Fin.snoc (fun _ : Fin n => Multiplicative.ofAdd 1) (Multiplicative.ofAdd (-(n : ZMod m)))
    have hc : ∀ i, c i = Multiplicative.ofAdd 1 ∨ c i = Multiplicative.ofAdd (-(n : ZMod m)) := by
      intro i
      refine Fin.lastCases ?_ (fun i => ?_) i
      · right; simp [c]
      · left; simp [c]
    have horder : ∀ i, orderOf (c i) = m := by
      intro i
      refine orderOf_eq_prime ?_ ?_
      · rw [← ofAdd_toAdd (c i), ← ofAdd_nsmul]; simp
      · rcases hc i with h | h <;> rw [h]
        · simp
        · simpa using hn0
    refine ⟨Multiplicative (ZMod m), inferInstance, inferInstance, fun _ => 1, fun _ => 1, c,
      Or.inl (by simp), ?_, ?_, horder⟩
    · rw [List.prod_ofFn, List.prod_ofFn, Fin.prod_univ_castSucc]
      simp only [c, Fin.snoc_castSucc, Fin.snoc_last, Finset.prod_const_one, one_mul, mul_one,
        inv_one,
        Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [← ofAdd_nsmul, ← ofAdd_add]; simp
    · rw [eq_top_iff]
      intro z _
      have h1 : c 0 ∈ Subgroup.closure (Set.range (fun _ : Fin g => (1 : Multiplicative (ZMod m))) ∪
          Set.range (fun _ : Fin g => (1 : Multiplicative (ZMod m))) ∪ Set.range c) :=
        Subgroup.subset_closure (Or.inr ⟨0, rfl⟩)
      have h3 : Subgroup.zpowers (c 0) = ⊤ := by
        refine Subgroup.eq_top_of_card_eq _ ?_
        rw [Nat.card_zpowers, horder 0]; simp
      have h4 : z ∈ Subgroup.zpowers (c 0) := h3 ▸ Subgroup.mem_top z
      exact (Subgroup.zpowers_le.2 h1) h4
  · -- the dihedral group
    obtain rfl : b = 1 := by omega
    obtain ⟨g, rfl⟩ : ∃ k, g = k + 1 := ⟨g - 1, by have := hg rfl; omega⟩
    let x : Fin (g + 1) → DihedralGroup m := Fin.cons (.sr 0) fun _ => 1
    let y : Fin (g + 1) → DihedralGroup m := Fin.cons (.sr 1) fun _ => 1
    have hcomm : (.sr 0 * .sr 1 * (.sr 0)⁻¹ * (.sr 1)⁻¹ : DihedralGroup m) = .r 2 := by
      simp only [DihedralGroup.inv_sr, DihedralGroup.sr_mul_sr, DihedralGroup.r_mul_sr]
      congr 1; ring
    have horder : orderOf (DihedralGroup.r (-2) : DihedralGroup m) = m := by
      refine orderOf_eq_prime ?_ ?_
      · rw [DihedralGroup.r_pow]; simp
      · rw [DihedralGroup.one_def]
        intro h
        have h3 : (-2 : ZMod m) = 0 := DihedralGroup.r.inj h
        apply h2
        rw [← ZMod.natCast_eq_zero_iff]
        simpa using h3
    refine ⟨DihedralGroup m, inferInstance, inferInstance, x, y, fun _ => .r (-2),
      Or.inr DihedralGroup.card, ?_, ?_, fun _ => horder⟩
    · have e : (fun j => x j * y j * (x j)⁻¹ * (y j)⁻¹) = (Fin.cons (.r 2) fun _ => 1 : Fin (g + 1) → DihedralGroup m) := by
        funext j
        refine Fin.cases ?_ (fun j => ?_) j
        · simpa [x, y] using hcomm
        · simp [x, y]
      rw [e, List.ofFn_succ, List.ofFn_succ]
      simp [DihedralGroup.r_mul_r]
    · rw [eq_top_iff]
      set S := Subgroup.closure (Set.range x ∪ Set.range y ∪
        Set.range fun _ : Fin 1 => (DihedralGroup.r (-2) : DihedralGroup m))
      have hx : DihedralGroup.sr 0 ∈ S := Subgroup.subset_closure (Or.inl (Or.inl ⟨0, rfl⟩))
      have hy : DihedralGroup.sr 1 ∈ S := Subgroup.subset_closure (Or.inl (Or.inr ⟨0, rfl⟩))
      have hr1 : (DihedralGroup.r 1 : DihedralGroup m) ∈ S := by
        have := S.mul_mem hx hy
        rwa [DihedralGroup.sr_mul_sr, sub_zero] at this
      have hr : ∀ i : ZMod m, DihedralGroup.r i ∈ S := by
        intro i
        have := S.pow_mem hr1 i.val
        rwa [DihedralGroup.r_one_pow, ZMod.natCast_zmod_val] at this
      rintro (i | i) -
      · exact hr i
      · have := S.mul_mem hx (hr i)
        rwa [DihedralGroup.sr_mul_r, zero_add] at this

/-! ## Crossing bound for the projected root -/

/-- Inequality (4) of `LOWER.md` from identity (3). Here `j ≥ 1` is the power, `J` the crossing
number of the root, and the `d` pairings with deck translates are close to `1 / (π²Q)` after
division by `H²`. -/
theorem root_crossings_le {D : Type*} [Fintype D] {j J H Q δ : ℝ} (pairing : D → ℝ) (hj : 1 ≤ j)
    (hJ : 0 ≤ J) (hD : 0 < Fintype.card D)
    (identity : j ^ 2 * (2 * J) = ∑ a, pairing a)
    (near : ∀ a, pairing a ≤ (1 / (Real.pi ^ 2 * Q) + 2 * δ / Fintype.card D) * H ^ 2) :
    J ≤ (Fintype.card D / (2 * Real.pi ^ 2 * Q) + δ) * H ^ 2 := by
  have h1 : ∑ a, pairing a ≤
      Fintype.card D * ((1 / (Real.pi ^ 2 * Q) + 2 * δ / Fintype.card D) * H ^ 2) := by
    refine (Finset.sum_le_card_nsmul _ _ _ fun a _ => near a).trans (le_of_eq ?_)
    rw [nsmul_eq_mul]; rfl
  have h2 : 2 * J ≤ j ^ 2 * (2 * J) := le_mul_of_one_le_left (by positivity) (one_le_pow₀ hj)
  have h3 : (0 : ℝ) < Fintype.card D := by exact_mod_cast hD
  have h4 : Fintype.card D * ((1 / (Real.pi ^ 2 * Q) + 2 * δ / Fintype.card D) * H ^ 2) =
      2 * ((Fintype.card D / (2 * Real.pi ^ 2 * Q) + δ) * H ^ 2) := by
    rcases eq_or_ne Q 0 with rfl | hQ
    · simp; field_simp
    · have := Real.pi_ne_zero
      field_simp
  linarith

/-! ## The limits -/

/-- Section 5 of `LOWER.md`. Suppose that for every `δ > 0` and arbitrarily large `m` the lower
rate at small budgets is at least `√(ε / A)` with `A = 1 / (2π²(q - b/m)) + δ`. Then the lower
limit of `h⁻(ε) / √ε` at zero is at least `π √(2q)`, in the form used by `small_budget_limit`. -/
theorem lower_of_covers {P : ℝ → ℝ → ℕ} {q : ℝ} (hq : 0 < q) (b : ℕ)
    (h : ∀ δ > 0, ∃ᶠ m : ℕ in atTop, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      √(ε / (1 / (2 * Real.pi ^ 2 * (q - b / m)) + δ)) ≤ rateInf P ε) :
    ∀ c < Real.pi * √(2 * q), ∀ᶠ ε in 𝓝[>] (0 : ℝ), c ≤ rateInf P ε / √ε := by
  intro c hc
  have hpi := Real.pi_pos
  set F : ℝ × ℝ → ℝ := fun p => √(1 / (1 / (2 * Real.pi ^ 2 * (q - p.1)) + p.2))
  have hF0 : F (0, 0) = Real.pi * √(2 * q) := by
    simp only [F, sub_zero, add_zero, one_div_one_div]
    rw [show 2 * Real.pi ^ 2 * q = Real.pi ^ 2 * (2 * q) by ring, Real.sqrt_mul (by positivity),
      Real.sqrt_sq hpi.le]
  have hcont : ContinuousAt F (0, 0) := by
    refine (Real.continuous_sqrt.continuousAt).comp ?_
    refine ContinuousAt.div continuousAt_const ?_ ?_
    · refine ContinuousAt.add ?_ continuousAt_snd
      refine ContinuousAt.div continuousAt_const (by fun_prop) ?_
      simp only [sub_zero]; positivity
    · simp only [sub_zero, add_zero]; positivity
  have hev := hcont.eventually (lt_mem_nhds (hF0 ▸ hc))
  rw [nhds_prod_eq] at hev
  obtain ⟨pa, hpa, pb, hpb, hab⟩ := eventually_prod_iff.1 hev
  have hpb' : ∀ᶠ δ in 𝓝[>] (0 : ℝ), pb δ := hpb.filter_mono nhdsWithin_le_nhds
  obtain ⟨δ, hδ, hδ0⟩ := (hpb'.and self_mem_nhdsWithin).exists
  have hm : Tendsto (fun m : ℕ => (b : ℝ) / m) atTop (𝓝 0) :=
    tendsto_const_div_atTop_nhds_zero_nat _
  obtain ⟨m, hm1, hm2⟩ := ((h δ hδ0).and_eventually (hm.eventually hpa)).exists
  have hlt : c < F ((b : ℝ) / m, δ) := hab hm2 hδ
  filter_upwards [hm1, self_mem_nhdsWithin] with ε h1 h2
  have hε : 0 < √ε := Real.sqrt_pos.2 h2
  rw [le_div_iff₀ hε]
  refine le_trans ?_ h1
  rw [div_eq_mul_one_div, mul_comm ε, Real.sqrt_mul' _ (le_of_lt h2)]
  gcongr

end GeodesicIntersectionEntropy
