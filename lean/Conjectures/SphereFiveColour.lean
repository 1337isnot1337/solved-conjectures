import Conjectures.SphereFiveNonsing
import Conjectures.SphereFiveLocal
import Mathlib.Topology.Order.LeftRightNhds
import Mathlib.MeasureTheory.Constructions.BorelSpace.Order

/-!
# Four measurable independent sets that cover almost everything
-/

open MeasureTheory Set Topology Filter
open scoped Quaternion

namespace SphereFive

/-- Four pairwise disjoint measurable sets of points, without forbidden pairs, whose union has
full measure. -/
structure Col (m : ℝ) (A : Fin 4 → Set ℍ[ℝ]) : Prop where
  meas : ∀ i, MeasurableSet (A i)
  inv : ∀ i, Inv (A i)
  disj : ∀ i j, i ≠ j → Disjoint (A i) (A j)
  indep : ∀ i, ∀ g ∈ A i, ∀ h ∈ A i, ¬ Forb m g h
  cover : volume (⋃ i, A i)ᶜ = 0

variable {m : ℝ} {A : Fin 4 → Set ℍ[ℝ]}

theorem Inv.mul_iff {S : Set ℍ[ℝ]} (h : Inv S) {g : ℍ[ℝ]} {z : ℂ} (hz : z ≠ 0) :
    g*z ∈ S ↔ g ∈ S := by
  refine ⟨fun H => ?_, fun H => h g H z hz⟩
  have h2 := h _ H z⁻¹ (inv_ne_zero hz)
  rwa [mul_assoc, ← Quaternion.coeComplex_mul, mul_inv_cancel₀ hz, Quaternion.coeComplex_one,
    mul_one] at h2

theorem Inv.compl {S : Set ℍ[ℝ]} (h : Inv S) : Inv Sᶜ :=
  fun _ hg _ hz H => hg ((h.mul_iff hz).mp H)

theorem Inv.iUnion {ι : Sort*} {S : ι → Set ℍ[ℝ]} (h : ∀ i, Inv (S i)) : Inv (⋃ i, S i) := by
  intro g hg z hz
  obtain ⟨i, hi⟩ := mem_iUnion.mp hg
  exact mem_iUnion.mpr ⟨i, h i g hi z hz⟩

theorem ae_ae_W (hm : m ≠ 0) {g : ℍ[ℝ]} (hg : g ≠ 0) {S : Set ℍ[ℝ]} (hS : volume Sᶜ = 0)
    (hi : Inv S) : ∀ᵐ t : ℝ, ∀ᵐ s : ℝ, g*W m t s ∈ S := by
  have h := null_W hm hg hS hi.compl
  rw [Measure.volume_eq_prod] at h
  have h2 : ∀ᵐ x ∂(volume : Measure ℝ).prod volume, g*W m x.1 x.2 ∈ S := by
    rw [ae_iff]; exact h
  exact Measure.ae_ae_of_ae_prod h2

/-- The value `1` on `S` and `-1` elsewhere. -/
noncomputable def sgn (S : Set ℍ[ℝ]) (x : ℍ[ℝ]) : ℝ := by
  classical exact if x ∈ S then 1 else -1

theorem sgn_or (S : Set ℍ[ℝ]) (x : ℍ[ℝ]) : sgn S x = 1 ∨ sgn S x = -1 := by
  unfold sgn; split_ifs <;> simp

theorem sgn_pos {S : Set ℍ[ℝ]} {x : ℍ[ℝ]} (h : x ∈ S) : sgn S x = 1 := by
  unfold sgn; exact ite_eq_left h

theorem sgn_neg {S : Set ℍ[ℝ]} {x : ℍ[ℝ]} (h : x ∉ S) : sgn S x = -1 := by
  unfold sgn; exact ite_eq_right h

theorem mem_of_sgn {S : Set ℍ[ℝ]} {x : ℍ[ℝ]} (h : sgn S x = 1) : x ∈ S := by
  by_contra h2; rw [sgn_neg h2] at h; norm_num at h

theorem not_mem_of_sgn {S : Set ℍ[ℝ]} {x : ℍ[ℝ]} (h : sgn S x = -1) : x ∉ S := by
  intro h2; rw [sgn_pos h2] at h; norm_num at h

theorem measurable_sgn {S : Set ℍ[ℝ]} (hS : MeasurableSet S) : Measurable (sgn S) := by
  classical
  unfold sgn
  exact Measurable.ite hS measurable_const measurable_const

/-- Points of two independent sets at the forbidden distance lie in different sets. -/
theorem Col.opposite (hc : Col m A) {i j : Fin 4} (hij : i ≠ j) {x y : ℍ[ℝ]}
    (hx : x ∈ A i ∪ A j) (hy : y ∈ A i ∪ A j) (h : Forb m x y) : sgn (A i) x = -sgn (A i) y := by
  have d (z : ℍ[ℝ]) (hz : z ∈ A j) : z ∉ A i :=
    fun h => disjoint_left.mp (hc.disj i j hij) h hz
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · exact absurd h (hc.indep i x hx y hy)
  · rw [sgn_pos hx, sgn_neg (d y hy)]; norm_num
  · rw [sgn_neg (d x hx), sgn_pos hy]
  · exact absurd h (hc.indep j x hx y hy)

/-- A point of a set of reals is approached from the left, except for countably many. -/
theorem ae_left (E : Set ℝ) : ∀ᵐ x, x ∈ E → ∀ δ > 0, ∃ y ∈ E, x-δ < y ∧ y < x := by
  have h := (countable_setOfPred_isolated_left_within (s := E)).measure_zero volume
  rw [ae_iff]
  refine measure_mono_null (fun x hx => ?_) h
  rw [mem_ofPred_eq, Classical.not_imp] at hx
  obtain ⟨hx, h2⟩ := hx
  push Not at h2
  obtain ⟨δ, hδ, h2⟩ := h2
  refine ⟨hx, ?_⟩
  rw [← empty_mem_iff_bot, mem_nhdsWithin]
  refine ⟨Ioi (x-δ), isOpen_Ioi, by simpa using hδ, ?_⟩
  rintro y ⟨h3, hy, h4⟩
  exact absurd h4 (not_lt.mpr (h2 y hy h3))

theorem left_seq {E : Set ℝ} {x : ℝ} (h : ∀ δ > 0, ∃ y ∈ E, x-δ < y ∧ y < x) :
    ∃ y : ℕ → ℝ, (∀ n, y n ∈ E ∧ y n < x ∧ 0 < 1+x*y n) ∧
      Tendsto (fun n => (x-y n)/(1+x*y n)) atTop (𝓝 0) := by
  have p (n : ℕ) : 0 < min (1/((n:ℝ)+1)) (1/(|x|+1)) := by positivity
  choose y hy hy1 hy2 using fun n => h _ (p n)
  have ht : Tendsto y atTop (𝓝 x) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le (g := fun n : ℕ => x-1/((n:ℝ)+1))
      (h := fun _ => x) ?_ tendsto_const_nhds (fun n => ?_) (fun n => (hy2 n).le)
    · simpa using (tendsto_const_nhds (x := x)).sub
        (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    · have := min_le_left (1/((n:ℝ)+1)) (1/(|x|+1)); dsimp only; linarith [hy1 n]
  refine ⟨y, fun n => ⟨hy n, hy2 n, ?_⟩, ?_⟩
  · have h1 := min_le_right (1/((n:ℝ)+1)) (1/(|x|+1))
    have h2 : x-y n < 1/(|x|+1) := by linarith [hy1 n]
    rw [lt_div_iff₀ (by positivity)] at h2
    have h3 : x*(x-y n) ≤ |x| * (x-y n) :=
      mul_le_mul_of_nonneg_right (le_abs_self x) (by linarith [hy2 n])
    nlinarith [sq_nonneg x, hy2 n]
  · have h1 : (1:ℝ)+x*x ≠ 0 := by nlinarith [mul_self_nonneg x]
    have := ((tendsto_const_nhds (x := x)).sub ht).div
      ((tendsto_const_nhds (x := (1:ℝ))).add ((tendsto_const_nhds (x := x)).mul ht)) h1
    rw [sub_self, zero_div] at this
    exact this

theorem continuous_coeC : Continuous fun z : ℂ => (z : ℍ[ℝ]) :=
  Quaternion.ofComplex.toLinearMap.continuous_of_finiteDimensional

theorem continuous_K : Continuous fun x : ℝ => ((K x : ℂ) : ℍ[ℝ]) := by
  have h : Continuous fun x : ℝ => (1:ℂ)+x*Complex.I := by fun_prop
  have h2 : (fun x : ℝ => ((K x : ℂ) : ℍ[ℝ])) =
      (fun z : ℂ => (z : ℍ[ℝ])) ∘ fun x : ℝ => (1:ℂ)+x*Complex.I := by
    funext x
    have : K x = (1:ℂ)+x*Complex.I := by apply Complex.ext <;> simp [K]
    simp only [Function.comp_apply, this]
  rw [h2]
  exact continuous_coeC.comp h

theorem continuous_W (m : ℝ) : Continuous fun p : ℝ × ℝ => W m p.1 p.2 :=
  (((continuous_K.comp continuous_fst).mul continuous_const).mul
    (continuous_K.comp continuous_snd)).mul continuous_const

theorem continuous_W_right (m t : ℝ) : Continuous fun s : ℝ => W m t s :=
  ((continuous_const.mul continuous_const).mul continuous_K).mul continuous_const

theorem neg_inv_deriv (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) :
    HasStrictDerivAt (fun s : ℝ => -s⁻¹) ((x^2)⁻¹) x := by
  have hx : x ≠ 0 := hx
  have h2 := (hasStrictDerivAt_inv hx).neg
  rw [neg_neg] at h2
  exact h2

theorem neg_inv_ne (x : ℝ) (hx : x ∈ ({0}ᶜ : Set ℝ)) : (x^2)⁻¹ ≠ 0 := by
  have hx : x ≠ 0 := hx
  positivity

theorem compl_compl_zero : volume ({0}ᶜ : Set ℝ)ᶜ = 0 := by
  rw [compl_compl]; exact measure_singleton 0

theorem measurable_neg_inv : Measurable fun s : ℝ => -s⁻¹ := measurable_inv.neg

theorem neg_inv_null {N : Set ℝ} (hN : volume N = 0) :
    volume ((fun s : ℝ => -s⁻¹) ⁻¹' N) = 0 :=
  null_preimage_real (f' := fun x => (x^2)⁻¹) isOpen_compl_singleton compl_compl_zero
    measurable_neg_inv neg_inv_deriv neg_inv_ne hN

theorem ae_neg_inv {p : ℝ → Prop} (h : ∀ᵐ s, p s) : ∀ᵐ s : ℝ, p (-s⁻¹) := by
  rw [ae_iff] at h ⊢
  exact neg_inv_null h

end SphereFive
