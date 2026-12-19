import Conjectures.RuzsaUniformDensity

/-! The four-term specialization and the original Fourier requirement. -/

noncomputable section
namespace Conjectures.Ruzsa
open Finset Filter
open scoped BigOperators ComplexConjugate Topology

variable {n : ℕ}

private theorem correlate {K : Type*} [Field K] [CharZero K]
    (f g : Cyclic n → K) :
    (𝔼 x, f x) * (𝔼 y, g y) = 𝔼 d, 𝔼 x, f (x+d) * g x := by
  rw [mul_expect, expect_comm]
  apply expect_congr rfl
  intro x _
  rw [← expect_mul]
  exact congrArg (· * g x) (Fintype.expect_equiv (Equiv.addLeft x) (fun d => f (x+d)) f
    (fun _ => rfl)).symm

private theorem four_vertices (f : Cyclic n → ℝ) (x : Cyclic n) (d : Fin 2 → Cyclic n) :
    (∏ ω : Vertex 2, f (vertex (x,d) ω)) =
      (f (x + d 1 + d 0) * f (x + d 1)) * (f (x + d 0) * f x) := by
  let g (p : Bool × Bool) := f (x + ((if p.1 then d 0 else 0) + (if p.2 then d 1 else 0)))
  rw [Fintype.prod_equiv (finTwoArrowEquiv Bool) _ g
    (fun ω => by simp only [vertex, Fin.sum_univ_two]; rfl),
    Fintype.prod_prod_type, Fintype.prod_bool, Fintype.prod_bool, Fintype.prod_bool]
  simp only [g, ite_true, Bool.false_eq_true, ite_false, add_zero, zero_add]
  rw [add_comm (d 0) (d 1), ← add_assoc]
  ring

private def ft (f : Cyclic n → ℝ) (r : Cyclic n) : ℂ :=
  𝔼 x, (f x : ℂ) * ZMod.stdAddChar (x*r)

private def corr (f : Cyclic n → ℝ) (d : Cyclic n) : ℝ := 𝔼 x, f (x+d)*f x

private theorem ft_corr (f : Cyclic n → ℝ) (r : Cyclic n) :
    ((‖ft f r‖^2 : ℝ) : ℂ) = ft (corr f) r := by
  let g (x : Cyclic n) : ℂ := f x * ZMod.stdAddChar (x*r)
  have hc' : conj (𝔼 x, g x) = 𝔼 x, conj (g x) := by
    simp [Fintype.expect_eq_sum_div_card]
  have hn (x : Cyclic n) : ‖ZMod.stdAddChar x‖ = 1 := Circle.norm_coe _
  have hcorr : (𝔼 x, g x) * conj (𝔼 x, g x) =
      𝔼 d, (corr f d : ℂ) * ZMod.stdAddChar (d*r) := by
    rw [hc', correlate]
    apply expect_congr rfl
    intro d _
    unfold corr
    rw [Complex.ofReal_expect, expect_mul]
    apply expect_congr rfl
    intro x _
    have h1 := Complex.mul_conj (ZMod.stdAddChar (x*r))
    rw [Complex.normSq_eq_norm_sq, hn, one_pow, Complex.ofReal_one] at h1
    simp only [g, add_mul, AddChar.map_add_eq_mul, map_mul, Complex.conj_ofReal, Complex.ofReal_mul]
    linear_combination ((f (x+d) : ℂ) * f x * ZMod.stdAddChar (d*r)) * h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hcorr
  exact hcorr

private theorem parseval (f : Cyclic n → ℝ) : (∑ r, ‖ft f r‖^2) = 𝔼 x, (f x)^2 := by
  apply Complex.ofReal_injective
  rw [Complex.ofReal_sum]
  simp only [ft_corr]
  unfold ft
  rw [← expect_sum_comm]
  have hsum (d : Cyclic n) : (∑ r, ZMod.stdAddChar (d*r)) =
      ((if d = 0 then Fintype.card (Cyclic n) else 0 : ℕ) : ℂ) := by
    rw [← AddChar.sum_mulShift d (ZMod.isPrimitive_stdAddChar _)]
    exact sum_congr rfl fun r _ => by rw [mul_comm]
  simp_rw [← mul_sum, hsum]
  rw [Fintype.expect_eq_sum_div_card, sum_eq_single_of_mem (0 : Cyclic n) (mem_univ _)
    (by intro d _ hd; simp [hd])]
  have hn : (Fintype.card (Cyclic n) : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  rw [ite_eq_left (rfl : (0 : Cyclic n) = 0), mul_div_cancel_right₀ _ hn]
  simp [corr, pow_two]

/-- The normalized Fourier coefficient with the positive exponential. -/
def coefficient (A : Finset (Cyclic n)) := ft (ind A)

theorem fourth_moment (A : Finset (Cyclic n)) (α : ℝ) :
    (∑ r : Cyclic n with r ≠ 0, ‖coefficient A r‖^4) ≤ cubeAverage 2 α A := by
  let f (x : Cyclic n) := ind A x - α
  let R := corr f
  have hc (r : Cyclic n) (hr : r ≠ 0) : ft f r = coefficient A r := by
    simp only [ft, f, Complex.ofReal_sub, sub_mul, expect_sub_distrib, ← mul_expect, coefficient]
    rw [Fintype.expect_eq_sum_div_card (f := fun x : Cyclic n => ZMod.stdAddChar (x*r)),
        AddChar.sum_mulShift _ (ZMod.isPrimitive_stdAddChar _)]
    simp [hr]
  have hle : (∑ r : Cyclic n with r ≠ 0, ‖coefficient A r‖^4) ≤ ∑ r, ‖ft R r‖^2 := by
    refine le_trans (le_of_eq (sum_congr rfl (g := fun r => ‖ft R r‖^2) ?_))
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _))
    intro r hr
    rw [← hc r (mem_filter.mp hr).2, show R = corr f from rfl, ← ft_corr,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), ← pow_mul]
  rw [parseval] at hle
  apply hle.trans
  apply le_of_eq
  unfold cubeAverage cubeMoment
  rw [← univ_product_univ, expect_product, expect_comm]
  let G (p : Cyclic n × Cyclic n) := 𝔼 x, (f (x+p.2+p.1) * f (x+p.2)) * (f (x+p.1) * f x)
  have he : (𝔼 d, R d ^ 2) = 𝔼 p, G p := by
    rw [← univ_product_univ, expect_product]
    apply expect_congr rfl
    intro d _
    rw [pow_two]
    exact correlate (fun x => f (x+d)*f x) (fun x => f (x+d)*f x)
  rw [he]
  symm
  apply Fintype.expect_equiv (finTwoArrowEquiv (Cyclic n))
  intro d
  exact expect_congr rfl fun x _ => four_vertices f x d

/-- The original Fourier-uniform formulation. Both variables in the count
run over the entire cyclic group, including zero common differences. -/
def RuzsaProblem : Prop :=
  ∀ b : ℝ, ∀ᶠ α : ℝ in 𝓝[>] 0, ∃ A : ∀ n, Finset (Cyclic n),
    (∀ n, (A n).card = ⌈α * (n+1 : ℕ)⌉₊) ∧
    Tendsto (fun n => ∑ r : Cyclic n with r ≠ 0, ‖coefficient (A n) r‖^4) atTop (𝓝 0) ∧
    (∀ᶠ n in atTop, patternDensity (fun i : Fin 4 => (i.val : ℤ)) (A n) < α ^ b)

theorem ruzsa_of_coloring (h : RuzsaUniform.ColoringTheorem) : RuzsaProblem := by
  let a (_ : Unit) (i : Fin 4) := (i.val : ℤ)
  have hmono : ∀ t, StrictMono (a t) := by
    intro t i j hij
    exact Int.ofNat_lt.mpr hij
  obtain ⟨c,hc,hd⟩ := density_of_coloring h (k := 4) le_rfl a hmono
  intro b
  have ht : Tendsto (fun α : ℝ => Real.log (Real.log (1/α))) (𝓝[>] 0) atTop := by
    simpa [one_div, Function.comp_def] using Real.tendsto_log_atTop.comp
      (Real.tendsto_log_atTop.comp (tendsto_inv_nhdsGT_zero (𝕜 := ℝ)))
  filter_upwards [hd, self_mem_nhdsWithin, (show Set.Iio (1:ℝ) ∈ 𝓝[>] (0:ℝ) from
    nhdsWithin_le_nhds (gt_mem_nhds zero_lt_one)), ht.eventually (eventually_gt_atTop (b/c))]
    with α he ha ha' ht'
  obtain ⟨A,hA,hu,hp,_⟩ := he
  refine ⟨A,hA,?_,?_⟩
  · exact squeeze_zero (fun _ => sum_nonneg fun _ _ => by positivity)
      (fun n => fourth_moment (A n) α) hu
  · have he := Real.rpow_lt_rpow_of_exponent_gt (show 0 < α from ha) (show α < 1 from ha')
      ((div_lt_iff₀' hc).mp ht')
    exact hp.mono fun n hn => (hn ()).trans_lt he

end Conjectures.Ruzsa
