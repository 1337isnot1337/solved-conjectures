import Conjectures.GrinshpanRadial
import Mathlib.RingTheory.PowerSeries.Substitution

/-!
# Derivation of the inverse radial equation

At s = 1-x the normalized reflected direct chain is G(x)(v) = -wₛ(-v)/s.
The hypothesis below is its equation after clearing the linear denominator.
The proof takes the inverse one coefficient at a time. A finite truncation of
H(x)(G(x)) = X suffices for each degree, both for absolute continuity and for
differentiation. The terminal inverse is the reflected inverse at x = 1.
-/

namespace Grinshpan.Flow.Radial
open Finset PowerSeries MeasureTheory Filter
open scoped Topology Classical
noncomputable section

private abbrev PS := PowerSeries ℂ

/-- A normalized reflected direct chain in the radial variable x. -/
structure Direct (G : ℝ → PowerSeries ℂ) (d : ℝ → ℂ) : Prop where
  initial : G 0 = X
  const : ∀ x ∈ Set.Icc (0:ℝ) 1, constantCoeff (G x) = 0
  linear : ∀ x ∈ Set.Icc (0:ℝ) 1, coeff 1 (G x) = 1
  ac : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (G x)) 0 1
  unit : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 → ‖d x‖ = 1
  pde : ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 →
    (1-C (d x * ((1-x:ℝ):ℂ)) * G x) * velocity G x = -(C (2*d x) * G x^2)

/-- Compositional inverse on normalized series, extended by zero. -/
def rev (f : PowerSeries ℂ) : PowerSeries ℂ :=
  if h : coeff 1 f = 1 then f.substInvOfIsUnit (by rw [h]; exact isUnit_one) else 0

theorem rev_const (f : PS) : constantCoeff (rev f) = 0 := by
  unfold rev
  split <;> simp

theorem rev_left {f : PS} (hz : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    (rev f).subst f = X := by
  rw [rev,dite_eq_left h₁,f.subst_substInvOfIsUnit_left hz]

theorem rev_right {f : PS} (hz : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    f.subst (rev f) = X := by
  rw [rev,dite_eq_left h₁,f.subst_substInvOfIsUnit_right hz]

private theorem truncated {f : PS} (hf : constantCoeff f = 0) (g : PS)
    {k n : ℕ} (hk : k ≤ n) : coeff k (initial f g n) = coeff k (g.subst f) := by
  rw [initial_coeff,coeff_subst' (HasSubst.of_constantCoeff_zero' hf)]
  simp only [smul_eq_mul]
  symm
  apply finsum_eq_sum_of_support_subset
  intro i hi
  apply mem_range.mpr
  by_contra! h
  exact hi (by change coeff i g * coeff k (f^i) = 0; rw [power_zero hf (by omega),mul_zero])

/-- Triangular coefficient recurrence, used also for limits of normalized series. -/
theorem rev_coeff {f : PS} (hf : constantCoeff f = 0) (h₁ : coeff 1 f = 1) (n : ℕ) :
    coeff n X - ∑ i ∈ range n, coeff i (rev f) * coeff n (f^i) = coeff n (rev f) := by
  have he := truncated hf (rev f) (le_refl n)
  rw [rev_left hf h₁,initial_coeff,sum_range_succ,power_diag hf,h₁,one_pow,mul_one] at he
  rw [← he]
  abel

theorem rev_linear {f : PS} (hf : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 1 (rev f) = 1 := by
  rw [← rev_coeff hf h₁ 1]
  simp

theorem rev_quadratic {f : PS} (hf : constantCoeff f = 0) (h₁ : coeff 1 f = 1) :
    coeff 2 (rev f) = -coeff 2 f := by
  rw [← rev_coeff hf h₁ 2]
  simp [sum_range_succ,rev_linear hf h₁,coeff_X]

private theorem const_ac (c : ℂ) : AbsolutelyContinuousOnInterval (fun _ => c) 0 1 :=
  (LipschitzWith.const c).lipschitzOnWith.absolutelyContinuousOnInterval

private theorem sum_ac {ι : Type} (s : Finset ι) (f : ι → ℝ → ℂ)
    (h : ∀ i ∈ s, AbsolutelyContinuousOnInterval (f i) 0 1) :
    AbsolutelyContinuousOnInterval (fun x => ∑ i ∈ s, f i x) 0 1 := by
  induction s using Finset.induction_on with
  | empty => simpa using const_ac 0
  | @insert a s ha ih =>
    simp only [sum_insert ha]
    exact (h a (mem_insert_self _ _)).add (ih fun i hi => h i (mem_insert_of_mem hi))

variable {G H : ℝ → PS} {d : ℝ → ℂ}

private theorem power_ac (h : Direct G d) (n i : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => coeff n ((G x)^i)) 0 1 := by
  induction i generalizing n with
  | zero =>
    simp only [pow_zero]
    exact const_ac _
  | succ i ih =>
    simp only [pow_succ,coeff_mul]
    exact sum_ac _ (fun ab : ℕ × ℕ => fun x =>
      coeff ab.1 (G x ^ i) * coeff ab.2 (G x)) (fun ab _ => (ih ab.1).smul (h.ac ab.2))

theorem Direct.inverse_ac (h : Direct G d) (n : ℕ) :
    AbsolutelyContinuousOnInterval (fun x => coeff n (rev (G x))) 0 1 := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have hs := sum_ac (range n) (fun i => fun x =>
      coeff i (rev (G x)) * coeff n (G x ^ i))
      (fun i hi => (ih i (mem_range.mp hi)).smul (power_ac h n i))
    apply ((const_ac (coeff n X)).sub hs).congr
    rw [Set.uIcc_of_le zero_le_one]
    intro x hx
    exact rev_coeff (h.const x hx) (h.linear x hx) n

private def D (F : ℝ → PS) (U : PS) (x : ℝ) : Prop :=
  ∀ i, HasDerivAt (fun y => coeff i (F y)) (coeff i U) x

variable {U V A B : PS} {x : ℝ}

private theorem D.add (hg : D G U x) (hh : D H V x) :
    D (fun t => G t + H t) (U + V) x := by
  intro i
  simp only [map_add]
  exact (hg i).add (hh i)

private theorem D.mul (hg : D G U x) (hh : D H V x) :
    D (fun t => G t * H t) (U * H x + G x * V) x := by
  intro i
  simp only [map_add,coeff_mul,← sum_add_distrib]
  exact HasDerivAt.fun_sum (fun ab _ => (hg ab.1).mul (hh ab.2))

private theorem D.coeff (hh : D H V x) (k : ℕ) :
    D (fun t => C (PowerSeries.coeff k (H t))) (C (PowerSeries.coeff k V)) x := by
  intro i
  by_cases hi : i = 0
  · simpa only [coeff_C,ite_eq_left hi] using hh k
  simp only [coeff_C,ite_eq_right hi]
  exact hasDerivAt_const _ _

private theorem ae_D (h : ∀ j, AbsolutelyContinuousOnInterval (fun x => coeff j (G x)) 0 1) :
    ∀ᵐ t ∂volume, t ∈ Set.Ioc (0:ℝ) 1 → D G (velocity G t) t := by
  have he : ∀ᵐ t ∂volume, ∀ j, t ∈ Set.uIcc (0:ℝ) 1 →
      DifferentiableAt ℝ (fun y => coeff j (G y)) t :=
    ae_all_iff.mpr fun j => (h j).boundedVariationOn.ae_differentiableAt_of_mem_uIcc
  filter_upwards [he] with t ht hx j
  rw [velocity,coeff_mk]
  exact (ht j (by rw [Set.uIcc_of_le zero_le_one]; exact ⟨hx.1.le,hx.2⟩)).hasDerivAt

private theorem powers (hg : D G U x) (hp : A * U = -(B * G x^2)) (k : ℕ) :
    ∃ T, D (fun t => G t ^ k) T x ∧ A * T = -(G x * B * C (k:ℂ) * G x^k) := by
  induction k with
  | zero =>
    refine ⟨0,?_,by simp⟩
    intro j
    simp only [map_zero,pow_zero]
    exact hasDerivAt_const _ _
  | succ k ih =>
    obtain ⟨T,hd,ht⟩ := ih
    simp only [pow_succ,Nat.cast_succ,map_add,map_one]
    refine ⟨_,hd.mul hg,?_⟩
    linear_combination G x * ht + G x^k * hp

private theorem term (hg : D G U x) (hh : D H V x) (hp : A * U = -(B * G x^2)) (k : ℕ) :
    ∃ T, D (fun t => C (coeff k (H t)) * G t^k) T x ∧
      A * T = A * (C (coeff k V) * G x^k) -
        G x * B * (C (coeff k (euler (H x))) * G x^k) := by
  obtain ⟨T,hd,ht⟩ := powers hg hp k
  refine ⟨_,(hh.coeff k).mul hd,?_⟩
  rw [euler,coeff_mk,map_mul]
  linear_combination C (coeff k (H x)) * ht

private theorem truncated_velocity (hg : D G U x) (hh : D H V x)
    (hp : A * U = -(B * G x^2)) (n : ℕ) :
    ∃ T, D (fun t => initial (G t) (H t) n) T x ∧
      A * T = A * initial (G x) V n - G x * B * initial (G x) (euler (H x)) n := by
  induction n with
  | zero => simpa only [initial,Nat.zero_add,sum_range_one] using term hg hh hp 0
  | succ n ih =>
    obtain ⟨T,hd,ht⟩ := ih
    obtain ⟨S,hs,he⟩ := term hg hh hp (n+1)
    simp only [initial_next]
    refine ⟨_,hd.add hs,?_⟩
    linear_combination ht + he

private theorem product_trunc {f : PS} (hf : constantCoeff f = 0) (a g : PS) (n : ℕ) :
    coeff n (a * g.subst f) = coeff n (a * initial f g n) := by
  rw [coeff_mul,coeff_mul]
  refine sum_congr rfl fun ij hij => ?_
  have := mem_antidiagonal.mp hij
  rw [truncated hf g (show ij.2 ≤ n by omega)]

private theorem substituted (hg : D G U x) (hh : D H V x)
    (hp : A * U = -(B * G x^2))
    (he : ∀ᶠ y in 𝓝 x, constantCoeff (G y) = 0 ∧ (H y).subst (G y) = X) :
    A * V.subst (G x) = G x * B * (euler (H x)).subst (G x) := by
  ext n
  obtain ⟨T,hd,ht⟩ := truncated_velocity hg hh hp n
  have hz (j : ℕ) (hj : j ≤ n) : coeff j T = 0 := by
    apply (hd j).unique
    apply (hasDerivAt_const x (coeff j (X : PS))).congr_of_eventuallyEq
    filter_upwards [he] with y hy
    rw [truncated hy.1 (H y) hj,hy.2]
  have h₀ := he.self_of_nhds.1
  rw [product_trunc h₀,product_trunc h₀,← sub_eq_zero,← map_sub,← ht,coeff_mul]
  exact sum_eq_zero fun ij hij => by
    have := mem_antidiagonal.mp hij
    rw [hz ij.2 (by omega),mul_zero]

private theorem injective {f g : PS} (hf : constantCoeff f = 0) (hg : constantCoeff g = 0)
    (he : f.subst g = X) : Function.Injective (PowerSeries.subst (R := ℂ) f) := by
  intro a b hab
  have h := congrArg (PowerSeries.subst g) hab
  rw [subst_comp_subst_apply (HasSubst.of_constantCoeff_zero' hf)
    (HasSubst.of_constantCoeff_zero' hg),he,X_subst,subst_comp_subst_apply
    (HasSubst.of_constantCoeff_zero' hf) (HasSubst.of_constantCoeff_zero' hg),he,X_subst] at h
  exact h

private theorem transfer {f g : PS} {a b : ℂ} (hf : constantCoeff f = 0)
    (hg : constantCoeff g = 0) (he : f.subst g = X)
    (h : (1-C a*f) * U.subst f = f*C b*V.subst f) : (1-C a*X) * U = X*C b*V := by
  have hs := HasSubst.of_constantCoeff_zero' hf
  let S : PS →ₐ[ℂ] PS := substAlgHom hs
  have sx : S X = f := substAlgHom_X hs
  have sr (Z : PS) : S Z = Z.subst f := by unfold S; rw [coe_substAlgHom]
  have sc (r : ℂ) : S (C r) = C r := by
    rw [sr,subst_C]
    rfl
  apply injective hf hg he
  rw [← sr,← sr,map_mul,map_sub,map_one,map_mul,sc,sx,map_mul,map_mul,sx,sc,sr,sr]
  exact h

private theorem direct_start (h : Direct G d) : rev (G 0) = X := by
  have hs := rev_left (h.const 0 ⟨le_rfl,zero_le_one⟩) (h.linear 0 ⟨le_rfl,zero_le_one⟩)
  rw [h.initial,X_subst] at hs
  rw [h.initial]
  exact hs

private theorem flow (h : Direct G d)
    (hac : ∀ j, AbsolutelyContinuousOnInterval (fun t => coeff j (H t)) 0 1)
    (h₀ : ∀ t ∈ Set.Icc (0:ℝ) 1, constantCoeff (H t) = 0)
    (hl : ∀ t ∈ Set.Icc (0:ℝ) 1, (H t).subst (G t) = X)
    (hr : ∀ t ∈ Set.Icc (0:ℝ) 1, (G t).subst (H t) = X) :
    ∀ᵐ x ∂volume, x ∈ Set.Ioc (0:ℝ) 1 →
      (1-C (d x * ((1-x:ℝ):ℂ))*X) * velocity H x = X * C (2*d x) * euler (H x) := by
  have hn : ∀ᵐ t ∂volume, t ≠ (1:ℝ) := by simp [ae_iff,measure_singleton]
  filter_upwards [h.pde,ae_D h.ac,ae_D hac,hn] with x hp hg hh hn hx
  have he : ∀ᶠ y in 𝓝 x, constantCoeff (G y) = 0 ∧ (H y).subst (G y) = X := by
    filter_upwards [Icc_mem_nhds hx.1 (lt_of_le_of_ne hx.2 hn)] with y hy
    exact ⟨h.const y hy,hl y hy⟩
  have hx' : x ∈ Set.Icc (0:ℝ) 1 := ⟨hx.1.le,hx.2⟩
  apply transfer (h.const x hx') (h₀ x hx') (hr x hx')
  exact substituted (hg hx) (hh hx) (hp hx) he

theorem Direct.inverse (h : Direct G d) : Chain (fun t => rev (G t)) d := by
  refine ⟨direct_start h,fun x _ => rev_const _,fun x hx =>
    rev_linear (h.const x hx) (h.linear x hx),h.inverse_ac,h.unit,?_⟩
  exact flow (H := fun t => rev (G t)) h h.inverse_ac (fun x _ => rev_const _)
    (fun x hx => rev_left (h.const x hx) (h.linear x hx))
    (fun x hx => rev_right (h.const x hx) (h.linear x hx))

/-- The sharp inverse bound at the endpoint of the direct chain. -/
theorem Direct.major (h : Direct G d) : Major (rev (G 1)) positiveInverse :=
  h.inverse.inverse

/-- The parameter in the source estimate is half the quadratic coefficient
of the unreflected direct series. -/
theorem Direct.source {p : ℕ} {l : ℂ} (h : Direct G d) (hp : 3 ≤ p) (hl : ‖l‖ = 1) :
    Source p l (sourceCoeff l (rev (G 1)) p) (-coeff 2 (G 1) / 2) := by
  rw [← rev_quadratic (h.const 1 ⟨zero_le_one,le_rfl⟩) (h.linear 1 ⟨zero_le_one,le_rfl⟩)]
  exact h.inverse.source hp hl

end
end Grinshpan.Flow.Radial
