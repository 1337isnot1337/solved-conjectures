import Conjectures.GrinshpanNormalizedFlow

/-!
# Trajectories from the direct radial equation

For each time assume the classical bounds on the square root of f/z
and approximation by terminal maps of radial chains. In logarithmic time
assume the direct PDE almost everywhere. These hypotheses determine the
state, source, velocities and the local payment in the energy argument.
The weights and the boundary and regularity conditions on the potential
remain separate assumptions.
-/

namespace Grinshpan.Flow.Generating
open Finset PowerSeries Filter Radial MeasureTheory
open scoped Topology
noncomputable section

variable {p m : ℕ} {f : ℝ → Series} {t : ℝ} {l : ℂ}

structure LogFlow (f : ℝ → Series) : Prop where
  approximates : ∀ t ≤ 0, ∃ G d, Approximates G d (f t)
  root : ∀ t ≤ 0, ∃ c e, c^2 = quotient (f t) ∧ Root.Hyp c e (coeff 2 (f t) / 2)
  pde : ∀ᵐ t ∂volume, t ≤ (0:ℝ) →
    Regular f t ∧ ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t

theorem LogFlow.normalized (h : LogFlow f) (ht : t ≤ 0) :
    constantCoeff (f t) = 0 ∧ coeff 1 (f t) = 1 := by
  obtain ⟨_,_,ha⟩ := h.approximates t ht
  exact ha.normalized

theorem LogFlow.major (h : LogFlow f) (ht : t ≤ 0) : Major (quotient (f t)) kernel := by
  obtain ⟨c,_,hc,hr⟩ := h.root t ht
  rw [← hc]
  exact hr.direct

theorem LogFlow.alpha (h : LogFlow f) (ht : t ≤ 0) (hp : 0 < p) (j : ℕ) :
    ‖alphaCoeff (f t) p j‖ ≤ 1 := by
  have hm := (h.major ht).pow p j
  rw [kernel,← pow_mul] at hm
  rw [alphaCoeff,norm_div,Complex.norm_real,Real.norm_of_nonneg (Root.positive (by omega) j).le,
    div_le_one (Root.positive (by omega) j)]
  exact hm

private theorem small_total (hp : 0 < p) (hp' : p < 3) :
    ∑ k ∈ range p, coeff p (positiveInverse^(k+1)) = (p.centralBinom:ℝ)/2 := by
  have he : p = 1 ∨ p = 2 := by omega
  have h1 := reflected_power (by decide : 0 < 1) (by decide : 1 ≤ 1)
  have h2 := reflected_power (by decide : 0 < 1) (by decide : 1 ≤ 2)
  have h3 := reflected_power (by decide : 0 < 2) (by decide : 2 ≤ 2)
  rcases he with rfl|rfl
  · rw [sum_range_succ,sum_range_zero,zero_add,h1,show (1:ℕ).centralBinom = 2 by decide]
    norm_num [reflected,Nat.factorial]
  · rw [sum_range_succ,sum_range_succ,sum_range_zero,zero_add,h2,h3,
      show (2:ℕ).centralBinom = 6 by decide]
    norm_num [reflected,Nat.factorial]

/-- Include p = 1 and p = 2, for which the stronger distance estimate is unnecessary. -/
theorem LogFlow.source_norm (h : LogFlow f) (ht : t ≤ 0) (hp : 0 < p) (hl : ‖l‖ = 1) :
    ‖sourceCoeff l (reflectedInverse f t) p‖ ≤ 1 := by
  obtain ⟨_,_,ha⟩ := h.approximates t ht
  by_cases hp' : 3 ≤ p
  · exact (ha.source hp' hl).1
  have hm : Major (reflectedInverse f t) positiveInverse := by
    intro j
    rw [reflectedInverse,coeff_reflect,norm_neg,norm_mul,norm_pow,norm_neg,norm_one,one_pow,one_mul]
    exact ha.major j
  have hpos := Nat.centralBinom_pos p
  rw [sourceCoeff,norm_div,norm_div,Complex.norm_natCast,show ‖(2:ℂ)‖ = 2 by norm_num,
    div_le_one (by positivity),← small_total hp (by omega)]
  refine norm_sum_le_of_le _ fun k _ => ?_
  rw [norm_mul,norm_pow,hl,one_pow,one_mul]
  exact hm.pow _ _

/-- The weights have their own time equation. The endpoint values and
regularity of the resulting potential are specified independently. -/
structure WeightData (a : Parameters) (m : ℕ) (R : ℝ → ℕ → ℂ) (T : ℝ → ℕ → ℝ) : Prop where
  ac : ∀ x ≤ 0, AbsolutelyContinuousOnInterval (potential a m R T) x 0
  initial : Tendsto (potential a m R T) atBot (𝓝 0)
  terminal : ∀ j ≤ m, T 0 j + T 0 (j+1) = ((m-j:ℕ):ℝ) + 1
  steps : ∀ᵐ x ∂volume, x ≤ (0:ℝ) → Weights (T x) m ∧
    ∀ j ≤ m, HasDerivAt (fun s => T s j + T s (j+1)) (a.d j*T x j - a.e j*T x (j+1)) x

private theorem LogFlow.steps (h : LogFlow f) :
    ∀ᵐ t ∂volume, t ≤ (0:ℝ) → Regular f t ∧
      (∀ᶠ x in 𝓝 t, constantCoeff (f x) = 0 ∧ coeff 1 (f x) = 1) ∧
      ∃ l : ℂ, ‖l‖ = 1 ∧ evolve l t f = (1+C l*X)*f t := by
  have hn : ∀ᵐ x ∂volume, x ≠ (0:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [h.pde,hn] with t ht hn h0
  refine ⟨(ht h0).1,?_,(ht h0).2⟩
  filter_upwards [Iio_mem_nhds (lt_of_le_of_ne h0 hn)] with x hx
  exact h.normalized hx.le

/-- Use the unnormalized Koebe masses for the original factors. This
rescales h and w by Cₚ and leaves d, e, q and the recurrence unchanged. -/
def scaledData (hp : 0 < p) : Parameters :=
  let a := directData hp
  let u : ℝ := p.centralBinom
  have hu : 0 < u := by unfold u; exact_mod_cast Nat.centralBinom_pos p
  { a with
    h := fun j => u * a.h j
    w := fun j => u * a.w j
    hp := fun j => mul_pos hu (a.hp j)
    wp := fun j => mul_pos hu (a.wp j)
    first := fun j => by rw [← a.first]; ring
    second := fun j => by rw [mul_left_comm (a.d _),mul_assoc u,a.second]; ring }

variable {T : ℝ → ℕ → ℝ}

/-- The b = 0 trajectory with its original central-binomial factor restored. -/
theorem LogFlow.direct (h : LogFlow f) (hp : 0 < p)
    (w : WeightData (scaledData hp) m (coefficients (directData hp) f p 0) T) :
    Trajectory (scaledData hp) m (coefficients (directData hp) f p 0) T := by
  refine ⟨w.ac,w.initial,w.terminal,?_⟩
  filter_upwards [w.steps,h.steps] with x hw hs hx
  obtain ⟨ht,hT⟩ := hw hx
  obtain ⟨hf,hn,l,hl,hd⟩ := hs hx
  obtain ⟨hr,he⟩ := direct_flow hp hf hn hd hl
  refine ⟨rates (directData hp) f p 0 x,input f p 0 l x,l,fun _ => 0,
    fun j hj => ⟨hr j,hT j hj⟩,he,ht,equal_parameters (fun _ _ => rfl) ?_⟩
  intro j _
  rw [input,Nat.sub_zero,norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) (h.source_norm hx hp hl)).trans (h.alpha hx hp j)

/-- The b = 1 trajectory, with the square-root and source data used by allocation. -/
theorem LogFlow.removed (h : LogFlow f) (hp : 3 ≤ p)
    (w : WeightData (data hp) m (coefficients (data hp) f p 1) T) :
    Analytic p m hp (coefficients (data hp) f p 1) T := by
  refine ⟨w.ac,w.initial,w.terminal,?_⟩
  filter_upwards [w.steps,h.steps] with x hw hs hx
  obtain ⟨ht,hT⟩ := hw hx
  obtain ⟨hf,hn,l,hl,hd⟩ := hs hx
  obtain ⟨hr,he⟩ := one_power_flow hp hf hn hd hl
  obtain ⟨c,e,hc,hce⟩ := h.root x hx
  obtain ⟨_,_,ha⟩ := h.approximates x hx
  exact ⟨rates (data hp) f p 1 x,input f p 1 l x,l,c,e,coeff 2 (f x) / 2,
    alphaCoeff (f x) (p-1),sourceCoeff l (reflectedInverse f x) p,
    fun j hj => ⟨hr j,hT j hj⟩,he,ht,hce,normal_power hp hc,ha.source hp hl,fun _ => rfl⟩

end
end Grinshpan.Flow.Generating
