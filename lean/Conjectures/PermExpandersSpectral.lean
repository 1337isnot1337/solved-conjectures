import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Basic.Complex.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Spectral Bias, Subgroup Projections, Normal Extensions, and Pair Removal

Core operator-theoretic infrastructure for `results/permutation-group-expanders/`
(`tools.md` §§1–2, `README.md` §"Repetitions and the two-sided spectral bound"):
1. Real `L²₀(G)` regular representation bias `HasBias`, complex equivalence `hasBias_iff_hasBiasC`,
   and nonconstant complex eigenvalue bounds `eigenvalue_le_of_hasBias` /
   `finset_eigenvalue_le_of_finsetHasBias`.
2. Invariance under inverses, symmetrization, group isomorphisms, surjective homomorphisms,
   and `bias < 1` implies generation.
3. Even repetition bounds (`repeatEven`): bias `≤ 3/4` for any padding `N ≥ m` of a good list,
   and gap `≥ δ/4` when padding to the next square `a^2 ≤ 4 m`.
4. Orthogonal projections `projInv H` / `projPerp H` for arbitrary subgroups `H ≤ G`
   and the normal extension principle (`normal_extension_bias`,
   `normal_extension_unequal_seven_eighths`).
5. Pair-removal greedy distinct selection (`|G| > 4 m + 2`) and the genuine inverse-closed
   finite set `S = T ∪ T⁻¹` with two-sided spectral bound `(1 + √(3/4)) / 2 < 1` (`README.md`).
-/

namespace PermExpanders

open scoped BigOperators

section InnerProd

variable {G : Type*} [Fintype G]

/-- Standard unnormalized `L²` inner product on `G → ℝ`. -/
def innerProd (f h : G → ℝ) : ℝ :=
  ∑ x : G, f x * h x

/-- Squared `L²` norm on `G → ℝ`. -/
def normSq (f : G → ℝ) : ℝ :=
  innerProd f f

/-- Functions orthogonal to constants (`L²₀(G)`). -/
def IsZeroMean (f : G → ℝ) : Prop :=
  ∑ x : G, f x = 0

/-- Complex zero-mean functions `L²₀(G, ℂ)`. -/
def IsZeroMeanC (f : G → ℂ) : Prop :=
  ∑ x : G, f x = 0

/-- Squared complex `L²` norm on `G → ℂ`. -/
noncomputable def normSqC (f : G → ℂ) : ℝ :=
  ∑ x : G, ‖f x‖ ^ 2

lemma normSq_eq_sum_sq (f : G → ℝ) : normSq f = ∑ x : G, (f x) ^ 2 := by
  simp [normSq, innerProd, sq]

lemma normSq_nonneg (f : G → ℝ) : 0 ≤ normSq f := by
  rw [normSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma normSq_eq_zero_iff (f : G → ℝ) : normSq f = 0 ↔ ∀ x : G, f x = 0 := by
  rw [normSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

lemma innerProd_comm (f h : G → ℝ) : innerProd f h = innerProd h f := by
  simp [innerProd, mul_comm]

lemma innerProd_add_left (f₁ f₂ h : G → ℝ) :
    innerProd (fun x => f₁ x + f₂ x) h = innerProd f₁ h + innerProd f₂ h := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]

lemma innerProd_add_right (f h₁ h₂ : G → ℝ) :
    innerProd f (fun x => h₁ x + h₂ x) = innerProd f h₁ + innerProd f h₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

lemma innerProd_sub_right (f h₁ h₂ : G → ℝ) :
    innerProd f (fun x => h₁ x - h₂ x) = innerProd f h₁ - innerProd f h₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

lemma innerProd_smul_left (c : ℝ) (f h : G → ℝ) :
    innerProd (fun x => c * f x) h = c * innerProd f h := by
  simp [innerProd, mul_assoc, Finset.mul_sum]

lemma normSq_add (f h : G → ℝ) :
    normSq (fun x => f x + h x) = normSq f + 2 * innerProd f h + normSq h := by
  simp only [normSq, innerProd]
  calc
    ∑ x : G, (f x + h x) * (f x + h x)
        = ∑ x : G, (f x * f x + 2 * (f x * h x) + h x * h x) := by
          refine Finset.sum_congr rfl fun _ _ => ?_; ring
    _ = (∑ x : G, f x * f x) + 2 * (∑ x : G, f x * h x) + ∑ x : G, h x * h x := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]

lemma normSq_sub (f h : G → ℝ) :
    normSq (fun x => f x - h x) = normSq f - 2 * innerProd f h + normSq h := by
  simp only [normSq, innerProd]
  calc
    ∑ x : G, (f x - h x) * (f x - h x)
        = ∑ x : G, (f x * f x - 2 * (f x * h x) + h x * h x) := by
          refine Finset.sum_congr rfl fun _ _ => ?_; ring
    _ = (∑ x : G, f x * f x) - 2 * (∑ x : G, f x * h x) + ∑ x : G, h x * h x := by
          simp [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]

lemma normSq_smul (c : ℝ) (f : G → ℝ) :
    normSq (fun x => c * f x) = c ^ 2 * normSq f := by
  simp only [normSq_eq_sum_sq, mul_pow, ← Finset.mul_sum]

/-- Cauchy–Schwarz inequality on `G → ℝ`. -/
lemma innerProd_sq_le (f h : G → ℝ) : (innerProd f h) ^ 2 ≤ normSq f * normSq h := by
  by_cases hf : normSq f = 0
  · have hzero : ∀ x, f x = 0 := (normSq_eq_zero_iff f).mp hf
    have hip : innerProd f h = 0 := by simp [innerProd, hzero]
    rw [hf, hip]; simp
  · have hf_pos : 0 < normSq f := lt_of_le_of_ne (normSq_nonneg f) (Ne.symm hf)
    have hnonneg : 0 ≤ ∑ x : G, (innerProd f h * f x - normSq f * h x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexpand :
        ∑ x : G, (innerProd f h * f x - normSq f * h x) ^ 2 =
          normSq f * (normSq f * normSq h - (innerProd f h) ^ 2) := by
      have h1 :
          ∑ x : G, (innerProd f h * f x - normSq f * h x) ^ 2 =
            (innerProd f h) ^ 2 * (∑ x : G, f x * f x) -
              2 * innerProd f h * normSq f * (∑ x : G, f x * h x) +
              (normSq f) ^ 2 * (∑ x : G, h x * h x) := by
        calc
          ∑ x : G, (innerProd f h * f x - normSq f * h x) ^ 2
              = ∑ x : G, ((innerProd f h) ^ 2 * (f x * f x) -
                  2 * innerProd f h * normSq f * (f x * h x) +
                  (normSq f) ^ 2 * (h x * h x)) := by
                refine Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1]
      change (innerProd f h) ^ 2 * normSq f - 2 * innerProd f h * normSq f * innerProd f h +
          (normSq f) ^ 2 * normSq h = _
      ring
    rw [hexpand] at hnonneg
    nlinarith

lemma abs_innerProd_le_of_normSq {f h : G → ℝ} {a b R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hf : normSq f ≤ a ^ 2 * R) (hh : normSq h ≤ b ^ 2 * R) :
    |innerProd f h| ≤ a * b * R := by
  have hcs := innerProd_sq_le f h
  have hprod : normSq f * normSq h ≤ (a * b * R) ^ 2 := by
    calc
      normSq f * normSq h ≤ (a ^ 2 * R) * (b ^ 2 * R) :=
        mul_le_mul hf hh (normSq_nonneg h) (by positivity)
      _ = (a * b * R) ^ 2 := by ring
  have hsq : (innerProd f h) ^ 2 ≤ (a * b * R) ^ 2 := hcs.trans hprod
  have habR : 0 ≤ a * b * R := by positivity
  rw [abs_le]
  constructor <;> nlinarith

lemma normSq_avg_two_le {u v : G → ℝ} {a b R : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hu : normSq u ≤ a ^ 2 * R) (hv : normSq v ≤ b ^ 2 * R) :
    normSq (fun x => (u x + v x) / 2) ≤ ((a + b) / 2) ^ 2 * R := by
  have hscale :
      normSq (fun x => (u x + v x) / 2) =
        (normSq u + 2 * innerProd u v + normSq v) / 4 := by
    simp only [normSq, innerProd]
    calc
      ∑ x : G, ((u x + v x) / 2) * ((u x + v x) / 2)
          = ∑ x : G, (u x * u x + 2 * (u x * v x) + v x * v x) / 4 := by
            refine Finset.sum_congr rfl fun _ _ => ?_; ring
      _ = (∑ x : G, (u x * u x + 2 * (u x * v x) + v x * v x)) / 4 := by
            rw [Finset.sum_div]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hip : innerProd u v ≤ a * b * R :=
    (le_abs_self _).trans (abs_innerProd_le_of_normSq ha hb hR hu hv)
  rw [hscale]
  nlinarith

lemma normSq_convex_comb_le {u v : G → ℝ} {w₁ w₂ a b R : ℝ}
    (hw₁ : 0 ≤ w₁) (hw₂ : 0 ≤ w₂) (ha : 0 ≤ a) (hb : 0 ≤ b) (hR : 0 ≤ R)
    (hu : normSq u ≤ a ^ 2 * R) (hv : normSq v ≤ b ^ 2 * R) :
    normSq (fun x => w₁ * u x + w₂ * v x) ≤ (w₁ * a + w₂ * b) ^ 2 * R := by
  rw [normSq_add, normSq_smul, normSq_smul, innerProd_smul_left, innerProd_comm,
    innerProd_smul_left, innerProd_comm]
  have hip : innerProd u v ≤ a * b * R :=
    (le_abs_self _).trans (abs_innerProd_le_of_normSq ha hb hR hu hv)
  have h1 : w₁ ^ 2 * normSq u ≤ w₁ ^ 2 * (a ^ 2 * R) :=
    mul_le_mul_of_nonneg_left hu (sq_nonneg _)
  have h2 : w₂ ^ 2 * normSq v ≤ w₂ ^ 2 * (b ^ 2 * R) :=
    mul_le_mul_of_nonneg_left hv (sq_nonneg _)
  have h3 : 2 * (w₁ * (w₂ * innerProd u v)) ≤ 2 * (w₁ * (w₂ * (a * b * R))) := by
    have hw12 : 0 ≤ 2 * w₁ * w₂ := by positivity
    nlinarith
  nlinarith

end InnerProd

section RegularRepresentation

variable {G : Type*} [Group G] [Fintype G]

/-- Left regular action of `g ∈ G` on real-valued functions `G → ℝ`. -/
def regAction (g : G) (f : G → ℝ) : G → ℝ :=
  fun x => f (g⁻¹ * x)

/-- Normalized Cayley averaging operator for a finite list `S : Fin m → G`. -/
noncomputable def cayleyAvg {m : ℕ} (S : Fin m → G) (f : G → ℝ) : G → ℝ :=
  fun x => (∑ i : Fin m, regAction (S i) f x) / (m : ℝ)

/-- Spectral bias bound `b` on `L²₀(G)` for a nonempty generating list `S`. -/
def HasBias {m : ℕ} (S : Fin m → G) (b : ℝ) : Prop :=
  0 < m ∧ 0 ≤ b ∧ ∀ f : G → ℝ, IsZeroMean f → normSq (cayleyAvg S f) ≤ b ^ 2 * normSq f

/-- A good list has bias at most `1 / 2` (`tools.md`). -/
def IsGoodList {m : ℕ} (S : Fin m → G) : Prop :=
  HasBias S (1 / 2)

/-- Complex-valued left regular Cayley average `G → ℂ`. -/
noncomputable def cayleyAvgC {m : ℕ} (S : Fin m → G) (f : G → ℂ) : G → ℂ :=
  fun x => (∑ i : Fin m, f ((S i)⁻¹ * x)) / (m : ℂ)

/-- Complex spectral bias bound `b` on `L²₀(G, ℂ)`. -/
def HasBiasC {m : ℕ} (S : Fin m → G) (b : ℝ) : Prop :=
  0 < m ∧ 0 ≤ b ∧ ∀ f : G → ℂ, IsZeroMeanC f → normSqC (cayleyAvgC S f) ≤ b ^ 2 * normSqC f

/-- Normalized Cayley average over a `Finset G`. -/
noncomputable def cayleyAvgFinset (S : Finset G) (f : G → ℝ) : G → ℝ :=
  fun x => (∑ s ∈ S, regAction s f x) / (S.card : ℝ)

/-- Complex normalized Cayley average over a `Finset G`. -/
noncomputable def cayleyAvgFinsetC (S : Finset G) (f : G → ℂ) : G → ℂ :=
  fun x => (∑ s ∈ S, f (s⁻¹ * x)) / (S.card : ℂ)

/-- Spectral bias bound `b` for a nonempty finite set `S : Finset G`. -/
def FinsetHasBias (S : Finset G) (b : ℝ) : Prop :=
  S.Nonempty ∧ 0 ≤ b ∧
    ∀ f : G → ℝ, IsZeroMean f → normSq (cayleyAvgFinset S f) ≤ b ^ 2 * normSq f

omit [Fintype G] in
lemma regAction_one (f : G → ℝ) : regAction (1 : G) f = f := by
  ext x; simp [regAction]

omit [Fintype G] in
lemma regAction_mul (g₁ g₂ : G) (f : G → ℝ) :
    regAction (g₁ * g₂) f = regAction g₁ (regAction g₂ f) := by
  ext x; simp [regAction, mul_assoc]

lemma regAction_innerProd (g : G) (f h : G → ℝ) :
    innerProd (regAction g f) (regAction g h) = innerProd f h := by
  unfold innerProd regAction
  exact Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ _ (fun _ => rfl)

lemma regAction_normSq (g : G) (f : G → ℝ) : normSq (regAction g f) = normSq f :=
  regAction_innerProd g f f

lemma regAction_zeroMean (g : G) {f : G → ℝ} (hf : IsZeroMean f) :
    IsZeroMean (regAction g f) := by
  unfold IsZeroMean regAction at *
  have h := Fintype.sum_equiv (Equiv.mulLeft g⁻¹) (fun x => f (g⁻¹ * x)) f (fun _ => rfl)
  rw [h]
  exact hf

lemma cayleyAvg_zeroMean {m : ℕ} (S : Fin m → G) {f : G → ℝ} (hf : IsZeroMean f) :
    IsZeroMean (cayleyAvg S f) := by
  unfold IsZeroMean cayleyAvg
  rw [← Finset.sum_div, Finset.sum_comm]
  have hzero : ∀ i : Fin m, ∑ x : G, regAction (S i) f x = 0 :=
    fun i => regAction_zeroMean (S i) hf
  simp [hzero]

lemma cayleyAvg_adjoint {m : ℕ} (S : Fin m → G) (f h : G → ℝ) :
    innerProd (cayleyAvg S f) h = innerProd f (cayleyAvg (fun i => (S i)⁻¹) h) := by
  unfold innerProd cayleyAvg
  calc
    ∑ x : G, ((∑ i : Fin m, regAction (S i) f x) / (m : ℝ)) * h x
        = (∑ x : G, ∑ i : Fin m, regAction (S i) f x * h x) / (m : ℝ) := by
          simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
    _ = (∑ i : Fin m, innerProd (regAction (S i) f) h) / (m : ℝ) := by
          rw [Finset.sum_comm]; rfl
    _ = (∑ i : Fin m, innerProd f (regAction (S i)⁻¹ h)) / (m : ℝ) := by
          congr 1
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← regAction_innerProd (S i)⁻¹, ← regAction_mul, inv_mul_cancel, regAction_one]
    _ = (∑ x : G, ∑ i : Fin m, f x * regAction (S i)⁻¹ h x) / (m : ℝ) := by
          unfold innerProd; rw [Finset.sum_comm]
    _ = ∑ x : G, f x * ((∑ i : Fin m, regAction (S i)⁻¹ h x) / (m : ℝ)) := by
          simp_rw [← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]

/-- Contraction property: `‖T_S f‖₂ ≤ ‖f‖₂` for any nonempty list `S`. -/
lemma cayleyAvg_normSq_le {m : ℕ} (hm : 0 < m) (S : Fin m → G) (f : G → ℝ) :
    normSq (cayleyAvg S f) ≤ normSq f := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hpoint : ∀ x : G,
      (∑ i : Fin m, regAction (S i) f x) ^ 2 ≤
        (m : ℝ) * ∑ i : Fin m, (regAction (S i) f x) ^ 2 := by
    intro x
    have hnn : 0 ≤ ∑ i : Fin m, ∑ j : Fin m,
        (regAction (S i) f x - regAction (S j) f x) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ i : Fin m, ∑ j : Fin m, (regAction (S i) f x - regAction (S j) f x) ^ 2 =
          2 * ((m : ℝ) * ∑ i : Fin m, (regAction (S i) f x) ^ 2 -
            (∑ i : Fin m, regAction (S i) f x) ^ 2) := by
      calc
        ∑ i : Fin m, ∑ j : Fin m, (regAction (S i) f x - regAction (S j) f x) ^ 2
            = ∑ i : Fin m, ∑ j : Fin m,
                ((regAction (S i) f x) ^ 2 - 2 * (regAction (S i) f x * regAction (S j) f x) +
                  (regAction (S j) f x) ^ 2) := by
              refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
        _ = (∑ i : Fin m, ∑ _j : Fin m, (regAction (S i) f x) ^ 2) -
              2 * (∑ i : Fin m, ∑ j : Fin m, regAction (S i) f x * regAction (S j) f x) +
              (∑ _i : Fin m, ∑ j : Fin m, (regAction (S j) f x) ^ 2) := by
              simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
        _ = (m : ℝ) * (∑ i : Fin m, (regAction (S i) f x) ^ 2) -
              2 * (∑ i : Fin m, regAction (S i) f x) ^ 2 +
              (m : ℝ) * (∑ j : Fin m, (regAction (S j) f x) ^ 2) := by
              simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
                ← Finset.mul_sum, ← Finset.sum_mul, sq]
        _ = _ := by ring
    linarith
  rw [normSq_eq_sum_sq]
  calc
    ∑ x : G, (cayleyAvg S f x) ^ 2
        = (∑ x : G, (∑ i : Fin m, regAction (S i) f x) ^ 2) / (m : ℝ) ^ 2 := by
          simp_rw [cayleyAvg, div_pow, ← Finset.sum_div]
    _ ≤ (∑ x : G, (m : ℝ) * ∑ i : Fin m, (regAction (S i) f x) ^ 2) / (m : ℝ) ^ 2 := by
          exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun x _ => hpoint x) (sq_nonneg _)
    _ = (∑ i : Fin m, normSq (regAction (S i) f)) / (m : ℝ) := by
          rw [← Finset.mul_sum, Finset.sum_comm]
          simp only [normSq_eq_sum_sq]
          field_simp
    _ = normSq f := by
          simp only [regAction_normSq, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
            nsmul_eq_mul]
          field_simp

/-- Monotonicity of bias in the upper bound. -/
theorem hasBias_mono {m : ℕ} {S : Fin m → G} {b₁ b₂ : ℝ}
    (hS : HasBias S b₁) (hle : b₁ ≤ b₂) : HasBias S b₂ := by
  rcases hS with ⟨hm, hb₁, hbound⟩
  refine ⟨hm, hb₁.trans hle, fun f hf => ?_⟩
  have hsq : b₁ ^ 2 ≤ b₂ ^ 2 := by nlinarith
  exact (hbound f hf).trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f))

/-- On a trivial (subsingleton) group, `[1]` has bias `0` (hence is good). -/
theorem hasBias_subsingleton [Subsingleton G] : HasBias (fun _ : Fin 1 => (1 : G)) 0 := by
  refine ⟨by omega, le_rfl, fun f hf => ?_⟩
  have hf0 : ∀ x : G, f x = 0 := by
    intro x
    have hsum : ∑ y : G, f y = 0 := hf
    rwa [Fintype.sum_subsingleton _ x] at hsum
  have havg0 : ∀ x : G, cayleyAvg (fun _ : Fin 1 => (1 : G)) f x = 0 := by
    intro x
    simp [cayleyAvg, regAction, hf0]
  rw [normSq_eq_sum_sq]
  simp [havg0]

/-- Real and complex spectral bias on `L²₀(G)` are identical. -/
theorem hasBias_iff_hasBiasC {m : ℕ} (S : Fin m → G) (b : ℝ) :
    HasBias S b ↔ HasBiasC S b := by
  constructor
  · rintro ⟨hm, hb, hbound⟩
    refine ⟨hm, hb, fun f hf => ?_⟩
    let fR : G → ℝ := fun x => (f x).re
    let fI : G → ℝ := fun x => (f x).im
    have hfR : IsZeroMean fR := by
      have := congrArg Complex.re hf
      simpa [IsZeroMean, fR, Complex.re_sum] using this
    have hfI : IsZeroMean fI := by
      have := congrArg Complex.im hf
      simpa [IsZeroMean, fI, Complex.im_sum] using this
    have hnormC : ∀ g : G → ℂ, normSqC g = normSq (fun x => (g x).re) + normSq (fun x => (g x).im) := by
      intro g
      simp only [normSqC, normSq_eq_sum_sq, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Complex.sq_norm, Complex.normSq_apply]
      ring
    have hre : (fun x => (cayleyAvgC S f x).re) = cayleyAvg S fR := by
      ext x
      simp [cayleyAvgC, cayleyAvg, regAction, fR, Complex.re_sum]
    have him : (fun x => (cayleyAvgC S f x).im) = cayleyAvg S fI := by
      ext x
      simp [cayleyAvgC, cayleyAvg, regAction, fI, Complex.im_sum]
    rw [hnormC (cayleyAvgC S f), hnormC f, hre, him]
    have hR := hbound fR hfR
    have hI := hbound fI hfI
    linarith
  · rintro ⟨hm, hb, hbound⟩
    refine ⟨hm, hb, fun f hf => ?_⟩
    let fC : G → ℂ := fun x => (f x : ℂ)
    have hfC : IsZeroMeanC fC := by
      unfold IsZeroMeanC fC
      rw [← Complex.ofReal_sum, hf, Complex.ofReal_zero]
    have hnorm_in : normSqC fC = normSq f := by
      simp [normSqC, normSq_eq_sum_sq, fC, Complex.norm_real, sq_abs]
    have havgC : ∀ x : G, cayleyAvgC S fC x = ((cayleyAvg S f x : ℝ) : ℂ) := by
      intro x
      simp [cayleyAvgC, cayleyAvg, regAction, fC, Complex.ofReal_sum]
    have hnorm_out : normSqC (cayleyAvgC S fC) = normSq (cayleyAvg S f) := by
      simp [normSqC, normSq_eq_sum_sq, havgC, Complex.norm_real, sq_abs]
    have := hbound fC hfC
    rwa [hnorm_out, hnorm_in] at this

/-- Every nonconstant complex eigenvalue `μ` of normalized Cayley adjacency satisfies `‖μ‖ ≤ b`. -/
theorem eigenvalue_le_of_hasBias {m : ℕ} {S : Fin m → G} {b : ℝ}
    (hS : HasBias S b) (f : G → ℂ) (hnonconst : ∃ x y : G, f x ≠ f y)
    (μ : ℂ) (heig : cayleyAvgC S f = fun x => μ * f x) :
    ‖μ‖ ≤ b := by
  have hSC := (hasBias_iff_hasBiasC S b).mp hS
  rcases hSC with ⟨hm, hb0, hbound⟩
  let c : ℂ := (∑ x : G, f x) / (Fintype.card G : ℂ)
  let g : G → ℂ := fun x => f x - c
  have hG_ne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hg_zm : IsZeroMeanC g := by
    unfold IsZeroMeanC g
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    simp only [c]
    field_simp [hG_ne]
    ring
  have havg_const : ∀ x : G, cayleyAvgC S (fun _ => c) x = c := by
    intro x
    simp only [cayleyAvgC, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hm_ne]
  have havg_g : ∀ x : G, cayleyAvgC S g x = μ * g x + (μ - 1) * c := by
    intro x
    have hlin : cayleyAvgC S g x = cayleyAvgC S f x - cayleyAvgC S (fun _ => c) x := by
      simp [cayleyAvgC, g, Finset.sum_sub_distrib, sub_div]
    rw [hlin, heig, havg_const]
    simp only [g]
    ring
  have hsum_avg_g : ∑ x : G, cayleyAvgC S g x = 0 := by
    unfold cayleyAvgC
    rw [← Finset.sum_div, Finset.sum_comm]
    have hinner : ∀ i : Fin m, ∑ x : G, g ((S i)⁻¹ * x) = 0 := fun i => by
      have h := Fintype.sum_equiv (Equiv.mulLeft (S i)⁻¹) (fun x => g ((S i)⁻¹ * x)) g (fun _ => rfl)
      rw [h]
      exact hg_zm
    simp [hinner]
  have hmu_c : (μ - 1) * c = 0 := by
    have h1 : ∑ x : G, (μ * g x + (μ - 1) * c) = 0 := by
      simpa [havg_g] using hsum_avg_g
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, hg_zm, mul_zero, zero_add,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h1
    exact (mul_eq_zero.mp h1).resolve_left hG_ne
  have hg_eig : ∀ x : G, cayleyAvgC S g x = μ * g x := fun x => by
    rw [havg_g x, hmu_c, add_zero]
  have hg_pos : 0 < normSqC g := by
    rcases hnonconst with ⟨x, y, hxy⟩
    have hne : g x ≠ 0 ∨ g y ≠ 0 := by
      by_contra hall
      push Not at hall
      have hx : f x = c := sub_eq_zero.mp hall.1
      have hy : f y = c := sub_eq_zero.mp hall.2
      exact hxy (hx.trans hy.symm)
    rcases hne with hgx | hgy
    · have hle : ‖g x‖ ^ 2 ≤ normSqC g :=
        Finset.single_le_sum (fun z _ => sq_nonneg ‖g z‖) (Finset.mem_univ x)
      have hpos : 0 < ‖g x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgx)
      linarith
    · have hle : ‖g y‖ ^ 2 ≤ normSqC g :=
        Finset.single_le_sum (fun z _ => sq_nonneg ‖g z‖) (Finset.mem_univ y)
      have hpos : 0 < ‖g y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hgy)
      linarith
  have hnorm_eig : normSqC (cayleyAvgC S g) = ‖μ‖ ^ 2 * normSqC g := by
    unfold normSqC
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hg_eig, Complex.norm_mul, mul_pow]
  have hle := hbound g hg_zm
  rw [hnorm_eig] at hle
  have hsq : ‖μ‖ ^ 2 ≤ b ^ 2 := by nlinarith
  nlinarith [norm_nonneg μ]

/-- Taking inverses preserves any spectral bias bound (`tools.md`). -/
theorem hasBias_inv {m : ℕ} {S : Fin m → G} {b : ℝ} (hS : HasBias S b) :
    HasBias (fun i => (S i)⁻¹) b := by
  rcases hS with ⟨hm, hb, hbound⟩
  refine ⟨hm, hb, fun f hf => ?_⟩
  let g := cayleyAvg (fun i => (S i)⁻¹) f
  have hg_zm : IsZeroMean g := cayleyAvg_zeroMean _ hf
  have h1 : normSq g = innerProd f (cayleyAvg S g) := by
    have := cayleyAvg_adjoint S g f
    rw [innerProd_comm] at this
    simpa [normSq, g] using this.symm
  have h2 : (normSq g) ^ 2 ≤ normSq f * normSq (cayleyAvg S g) := by
    rw [h1]
    exact innerProd_sq_le f (cayleyAvg S g)
  have h3 : normSq (cayleyAvg S g) ≤ b ^ 2 * normSq g := hbound g hg_zm
  have h4 : (normSq g) ^ 2 ≤ normSq f * (b ^ 2 * normSq g) :=
    h2.trans (mul_le_mul_of_nonneg_left h3 (normSq_nonneg f))
  by_cases hg0 : normSq g = 0
  · rw [hg0]; exact mul_nonneg (sq_nonneg b) (normSq_nonneg f)
  · have hg_pos : 0 < normSq g := lt_of_le_of_ne (normSq_nonneg g) (Ne.symm hg0)
    nlinarith

/-- Appending inverses preserves any spectral bias bound (`tools.md`). -/
theorem hasBias_append_inv {m : ℕ} {S : Fin m → G} {b : ℝ} (hS : HasBias S b) :
    HasBias (fun i : Fin (m + m) =>
      if h : i.1 < m then S ⟨i.1, h⟩ else (S ⟨i.1 - m, by omega⟩)⁻¹) b := by
  have hinv := hasBias_inv hS
  rcases hS with ⟨hm, hb, hbound⟩
  rcases hinv with ⟨_, _, hbound_inv⟩
  refine ⟨by omega, hb, fun f hf => ?_⟩
  have havg :
      cayleyAvg (fun i : Fin (m + m) =>
          if h : i.1 < m then S ⟨i.1, h⟩ else (S ⟨i.1 - m, by omega⟩)⁻¹) f =
        fun x => (cayleyAvg S f x + cayleyAvg (fun i => (S i)⁻¹) f x) / 2 := by
    ext x
    unfold cayleyAvg
    rw [Fin.sum_univ_add]
    have hleft :
        ∑ i : Fin m, regAction (if h : (Fin.castAdd m i).1 < m then S ⟨(Fin.castAdd m i).1, h⟩
          else (S ⟨(Fin.castAdd m i).1 - m, by omega⟩)⁻¹) f x =
        ∑ i : Fin m, regAction (S i) f x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [i.isLt]
    have hright :
        ∑ i : Fin m, regAction (if h : (Fin.natAdd m i).1 < m then S ⟨(Fin.natAdd m i).1, h⟩
          else (S ⟨(Fin.natAdd m i).1 - m, by omega⟩)⁻¹) f x =
        ∑ i : Fin m, regAction (S i)⁻¹ f x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
    rw [hleft, hright]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  rw [havg]
  have := normSq_avg_two_le hb hb (normSq_nonneg f) (hbound f hf) (hbound_inv f hf)
  simpa using this

/-- Pushing forward a list along a surjective group homomorphism preserves bias (`tools.md`). -/
theorem hasBias_map_surjective {H : Type*} [Group H] [Fintype H]
    (φ : G →* H) (hφ : Function.Surjective φ)
    {m : ℕ} {S : Fin m → G} {b : ℝ} (hS : HasBias S b) :
    HasBias (fun i => φ (S i)) b := by
  classical
  rcases hS with ⟨hm, hb, hbound⟩
  have hfiber : ∀ h : H, (Finset.univ.filter (fun g : G => φ g = h)).card = Fintype.card φ.ker := by
    intro h
    obtain ⟨g₀, rfl⟩ := hφ h
    symm
    rw [← Finset.card_univ]
    refine Finset.card_bij (fun (k : φ.ker) _ => g₀ * (k : G)) ?_ ?_ ?_
    · intro k _
      simp [map_mul, MonoidHom.mem_ker.mp k.2]
    · intro k₁ _ k₂ _ heq
      ext
      exact mul_left_cancel heq
    · intro g hg
      have hgh : φ g = φ g₀ := (Finset.mem_filter.mp hg).2
      refine ⟨⟨g₀⁻¹ * g, ?_⟩, Finset.mem_univ _, by simp⟩
      rw [MonoidHom.mem_ker, map_mul, map_inv, hgh, inv_mul_cancel]
  have hsum_pull : ∀ F : H → ℝ,
      ∑ g : G, F (φ g) = (Fintype.card φ.ker : ℝ) * ∑ h : H, F h := by
    intro F
    rw [← Finset.sum_fiberwise_of_maps_to (g := fun g : G => φ g)
      (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
    refine Finset.sum_congr rfl fun h _ => ?_
    rw [Finset.sum_congr rfl (fun g hg => by rw [(Finset.mem_filter.mp hg).2]),
      Finset.sum_const, nsmul_eq_mul, hfiber h]
  have hker_pos : (0 : ℝ) < (Fintype.card φ.ker : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  refine ⟨hm, hb, fun f hf => ?_⟩
  let pf : G → ℝ := fun g => f (φ g)
  have hpf_zm : IsZeroMean pf := by
    unfold IsZeroMean pf
    rw [hsum_pull f, hf, mul_zero]
  have havg_pull : ∀ g : G, cayleyAvg S pf g = cayleyAvg (fun i => φ (S i)) f (φ g) := by
    intro g
    simp [cayleyAvg, regAction, pf, map_mul, map_inv]
  have hL : normSq (cayleyAvg S pf) =
      (Fintype.card φ.ker : ℝ) * normSq (cayleyAvg (fun i => φ (S i)) f) := by
    simp only [normSq_eq_sum_sq, havg_pull]
    exact hsum_pull (fun h => (cayleyAvg (fun i => φ (S i)) f h) ^ 2)
  have hR : normSq pf = (Fintype.card φ.ker : ℝ) * normSq f := by
    simp only [normSq_eq_sum_sq, pf]
    exact hsum_pull (fun h => (f h) ^ 2)
  have hbnd := hbound pf hpf_zm
  rw [hL, hR] at hbnd
  nlinarith

/-- Any group isomorphism preserves `HasBias`. -/
theorem hasBias_mulEquiv {H : Type*} [Group H] [Fintype H]
    (e : G ≃* H) {m : ℕ} {S : Fin m → G} {b : ℝ} (hS : HasBias S b) :
    HasBias (fun i => e (S i)) b :=
  hasBias_map_surjective e.toMonoidHom e.surjective hS

/-- Any list in a finite group with spectral bias `< 1` generates the entire group (`tools.md`). -/
theorem bias_lt_one_generates {m : ℕ} {S : Fin m → G} {b : ℝ}
    (hS : HasBias S b) (hb1 : b < 1) :
    Subgroup.closure (Set.range S) = ⊤ := by
  classical
  rcases hS with ⟨hm, hb0, hbound⟩
  let H : Subgroup G := Subgroup.closure (Set.range S)
  by_contra hne
  have hlt : (Finset.univ.filter (fun x : G => x ∈ H)).card < Fintype.card G := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨Finset.filter_subset _ _, ?_⟩
    intro heq
    apply hne
    rw [eq_top_iff]
    intro x _
    have hx : x ∈ Finset.univ.filter (fun y : G => y ∈ H) := by
      rw [heq]; exact Finset.mem_univ x
    exact (Finset.mem_filter.mp hx).2
  let cG : ℝ := (Fintype.card G : ℝ)
  let cH : ℝ := ((Finset.univ.filter (fun x : G => x ∈ H)).card : ℝ)
  let f : G → ℝ := fun x => if x ∈ H then cG - cH else -cH
  have hf_zm : IsZeroMean f := by
    unfold IsZeroMean
    have hsplit :
        ∑ x : G, f x =
          (∑ x : G, if x ∈ H then cG else 0) - ∑ _x : G, cH := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x ∈ H <;> simp [f, hx]
    rw [hsplit]
    simp only [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, cG, cH]
    ring
  have hf_fixed : cayleyAvg S f = f := by
    ext x
    unfold cayleyAvg
    have hreg : ∀ i : Fin m, regAction (S i) f x = f x := by
      intro i
      unfold regAction
      have hsi : S i ∈ H := Subgroup.subset_closure ⟨i, rfl⟩
      have hiff : (S i)⁻¹ * x ∈ H ↔ x ∈ H := by
        constructor
        · intro h
          have := H.mul_mem hsi h
          simpa using this
        · intro h
          exact H.mul_mem (H.inv_mem hsi) h
      simp [f, hiff]
    simp only [hreg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hpos : 0 < normSq f := by
    rw [normSq_eq_sum_sq]
    have h1 : (f 1) ^ 2 ≤ ∑ x : G, (f x) ^ 2 :=
      Finset.single_le_sum (fun x _ => sq_nonneg (f x)) (Finset.mem_univ 1)
    have hf1 : 0 < f 1 := by
      simp only [f, H.one_mem, ↓reduceIte, sub_pos, cG, cH]
      exact Nat.cast_lt.mpr hlt
    nlinarith
  have hle : normSq f ≤ b ^ 2 * normSq f := by
    have := hbound f hf_zm
    rwa [hf_fixed] at this
  have hb2 : b ^ 2 < 1 := by nlinarith
  nlinarith

/-- Mean squared displacement identity (`tools.md` §3, `alternating.md`):
for any `f ∈ L²₀(G)`, `∑ g : G, normSq (regAction g f - f) = 2 * |G| * normSq f`. -/
theorem sum_sq_norm_regAction_sub_eq {f : G → ℝ} (hf : IsZeroMean f) :
    ∑ g : G, normSq (fun x => regAction g f x - f x) =
      2 * (Fintype.card G : ℝ) * normSq f := by
  have hsum_ip : ∑ g : G, innerProd (regAction g f) f = 0 := by
    unfold innerProd regAction
    rw [Finset.sum_comm]
    have hinner : ∀ x : G, ∑ g : G, f (g⁻¹ * x) * f x = 0 := fun x => by
      rw [← Finset.sum_mul]
      have h1 : ∑ g : G, f (g⁻¹ * x) = ∑ y : G, f y :=
        Fintype.sum_equiv
          { toFun := fun g => g⁻¹ * x
            invFun := fun y => x * y⁻¹
            left_inv := fun g => by simp
            right_inv := fun y => by simp }
          _ _ (fun _ => rfl)
      rw [h1, hf, zero_mul]
    simp [hinner]
  have hexp : ∀ g : G, normSq (fun x => regAction g f x - f x) =
      2 * normSq f - 2 * innerProd (regAction g f) f := fun g => by
    rw [normSq_sub, regAction_normSq]
    ring
  simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Finset.mul_sum, hsum_ip, mul_zero, sub_zero]
  ring

end RegularRepresentation

section EvenRepetition

variable {G : Type*} [Group G] [Fintype G]

/-- Repeat a list `S : Fin m → G` (`m > 0`) cyclically to length `N`. -/
def repeatEven {m : ℕ} (hm : 0 < m) (S : Fin m → G) (N : ℕ) : Fin N → G :=
  fun i => S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩

/-- General even-repetition bias bound (`tools.md` §§1–2):
repeating `S : Fin m → G` (bias `≤ b ≤ 1`) to length `N ≥ m` gives bias at most
`((N / m * m : ℝ) * b + (N % m : ℝ)) / N`. -/
theorem hasBias_repeatEven {m N : ℕ} (hm : 0 < m) (hN : m ≤ N)
    {S : Fin m → G} {b : ℝ} (hS : HasBias S b) (_hb1 : b ≤ 1) :
    HasBias (repeatEven hm S N)
      ((((N / m) * m : ℕ) : ℝ) / (N : ℝ) * b + ((N % m : ℕ) : ℝ) / (N : ℝ)) := by
  rcases hS with ⟨_, hb0, hbound⟩
  let q := N / m
  let r := N % m
  have hN_eq : q * m + r = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hw1 : 0 ≤ ((q * m : ℕ) : ℝ) / (N : ℝ) := by positivity
  have hw2 : 0 ≤ (r : ℝ) / (N : ℝ) := by positivity
  refine ⟨by omega, by positivity, fun f hf => ?_⟩
  by_cases hr : r = 0
  · have havg : cayleyAvg (repeatEven hm S N) f = cayleyAvg S f := by
      ext x
      have hqm : q * m = N := by omega
      unfold cayleyAvg repeatEven
      have hsum : ∑ i : Fin N, regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x =
          (q : ℝ) * ∑ j : Fin m, regAction (S j) f x := by
        let e : Fin q × Fin m ≃ Fin N :=
          { toFun := fun p => ⟨p.1.1 * m + p.2.1, by
              have h1 : (p.1.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m p.1.isLt
              rw [add_mul, one_mul] at h1
              omega⟩
            invFun := fun i => ⟨⟨i.1 / m, by
              have : i.1 < q * m := by omega
              exact Nat.div_lt_of_lt_mul (by rwa [mul_comm])⟩,
              ⟨i.1 % m, Nat.mod_lt i.1 hm⟩⟩
            left_inv := fun ⟨a, b⟩ => by
              ext
              · dsimp
                rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
              · dsimp
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
            right_inv := fun i => by
              ext; dsimp; exact Nat.div_add_mod' i.1 m }
        rw [← Fintype.sum_equiv e (fun p : Fin q × Fin m => regAction (S p.2) f x)
          (fun i : Fin N => regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x)
          (fun p => by
            dsimp only [e, Equiv.coe_fn_mk]
            have hmod : (p.1.1 * m + p.2.1) % m = p.2.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
            congr 1; congr 1; exact Fin.ext hmod.symm)]
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum, ← hqm]
      have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by
        have : 1 ≤ q := Nat.div_pos hN hm; omega)
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      push_cast
      field_simp
    have hcoeff : ((q * m : ℕ) : ℝ) / (N : ℝ) * b + ((r : ℕ) : ℝ) / (N : ℝ) = b := by
      have hqm : q * m = N := by omega
      simp [hr, hqm, ne_of_gt hN_pos]
    rw [havg, hcoeff]
    exact hbound f hf
  · have hr_pos : 0 < r := Nat.pos_of_ne_zero hr
    let Srem : Fin r → G := fun j => S ⟨j.1, lt_of_lt_of_le j.isLt (Nat.mod_lt N hm).le⟩
    have hsplit : cayleyAvg (repeatEven hm S N) f = fun x =>
        (((q * m : ℕ) : ℝ) / (N : ℝ)) * cayleyAvg S f x +
        ((r : ℝ) / (N : ℝ)) * cayleyAvg Srem f x := by
      ext x
      unfold cayleyAvg repeatEven
      have hsum_split :
          ∑ i : Fin N, regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x =
            (∑ i : Fin (q * m), regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x) +
            (∑ j : Fin r, regAction (Srem j) f x) := by
        let e : Fin (q * m) ⊕ Fin r ≃ Fin N :=
          { toFun := fun s => match s with
              | Sum.inl a => ⟨a.1, by omega⟩
              | Sum.inr b => ⟨q * m + b.1, by omega⟩
            invFun := fun i =>
              if h : i.1 < q * m then Sum.inl ⟨i.1, h⟩
              else Sum.inr ⟨i.1 - q * m, by omega⟩
            left_inv := fun s => by
              cases s with
              | inl a => simp [a.isLt]
              | inr b =>
                have hnot : ¬ q * m + b.1 < q * m := by omega
                simp [hnot]
            right_inv := fun i => by
              by_cases h : i.1 < q * m
              · simp [h]
              · ext; simp [h]; omega }
        rw [← Fintype.sum_equiv e _ _ (fun s => by rfl), Fintype.sum_sum_type]
        congr 1
        refine Finset.sum_congr rfl fun j _ => ?_
        have hmod : (q * m + j.1) % m = j.1 := by
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (lt_of_lt_of_le j.isLt (Nat.mod_lt N hm).le)]
        simp [e, Srem, hmod]
      have hsum_full :
          ∑ i : Fin (q * m), regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x =
            (q : ℝ) * ∑ j : Fin m, regAction (S j) f x := by
        let e : Fin q × Fin m ≃ Fin (q * m) :=
          { toFun := fun p => ⟨p.1.1 * m + p.2.1, by
              have h1 : (p.1.1 + 1) * m ≤ q * m := Nat.mul_le_mul_right m p.1.isLt
              rw [add_mul, one_mul] at h1
              omega⟩
            invFun := fun i => ⟨⟨i.1 / m, Nat.div_lt_of_lt_mul (mul_comm q m ▸ i.isLt)⟩,
              ⟨i.1 % m, Nat.mod_lt i.1 hm⟩⟩
            left_inv := fun ⟨a, b⟩ => by
              ext
              · dsimp
                rw [add_comm, Nat.add_mul_div_right _ _ hm, Nat.div_eq_of_lt b.isLt, zero_add]
              · dsimp
                rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt b.isLt]
            right_inv := fun i => by
              ext; dsimp; exact Nat.div_add_mod' i.1 m }
        rw [← Fintype.sum_equiv e (fun p : Fin q × Fin m => regAction (S p.2) f x)
          (fun i : Fin (q * m) => regAction (S ⟨i.1 % m, Nat.mod_lt i.1 hm⟩) f x)
          (fun p => by
            dsimp only [e, Equiv.coe_fn_mk]
            have hmod : (p.1.1 * m + p.2.1) % m = p.2.1 := by
              rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt p.2.isLt]
            congr 1; congr 1; exact Fin.ext hmod.symm)]
        rw [Fintype.sum_prod_type]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      rw [hsum_split, hsum_full]
      have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hN_ne : (N : ℝ) ≠ 0 := ne_of_gt hN_pos
      push_cast
      field_simp
    rw [hsplit]
    have hrem_le : normSq (cayleyAvg Srem f) ≤ (1 : ℝ) ^ 2 * normSq f := by
      simpa using cayleyAvg_normSq_le hr_pos Srem f
    simpa [mul_one] using normSq_convex_comb_le hw1 hw2 hb0 (by norm_num) (normSq_nonneg f)
      (hbound f hf) hrem_le

/-- Padding a good list (`bias ≤ 1/2`) evenly to ANY length `N ≥ m` gives bias `≤ 3/4`
(`tools.md` §2, `synchronization.md` §1). -/
theorem hasBias_repeatEven_good {m N : ℕ} (hm : 0 < m) (hN : m ≤ N)
    {S : Fin m → G} (hS : IsGoodList S) :
    HasBias (repeatEven hm S N) (3 / 4) := by
  have h := hasBias_repeatEven hm hN hS (by norm_num)
  refine hasBias_mono h ?_
  have hq : 1 ≤ N / m := Nat.div_pos hN hm
  have hrem : N % m < m := Nat.mod_lt N hm
  have hqm_ge : m ≤ (N / m) * m := Nat.le_mul_of_pos_left m hq
  have hN_eq : (N / m) * m + N % m = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hqm_half : (N : ℝ) ≤ 2 * (((N / m) * m : ℕ) : ℝ) := by
    have : N ≤ 2 * ((N / m) * m) := by omega
    exact_mod_cast this
  have hsum_eq : (((N / m) * m : ℕ) : ℝ) + (N % m : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
  rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hN_pos]
  linarith

/-- Padding a list of bias `1 - δ` (`0 ≤ δ ≤ 1`) to the next square `a^2` with `m ≤ a^2 ≤ 4 m`
preserves gap at least `δ / 4` (`tools.md` §1). -/
theorem hasBias_repeatEven_next_square {m a : ℕ} (hm : 0 < m)
    (hle : m ≤ a * a) (hhi : a * a ≤ 4 * m)
    {S : Fin m → G} {δ : ℝ} (hδ0 : 0 ≤ δ) (_hδ1 : δ ≤ 1)
    (hS : HasBias S (1 - δ)) :
    HasBias (repeatEven hm S (a * a)) (1 - δ / 4) := by
  have h := hasBias_repeatEven hm hle hS (by linarith)
  refine hasBias_mono h ?_
  let N := a * a
  have hq : 1 ≤ N / m := Nat.div_pos hle hm
  have hqm_ge : m ≤ (N / m) * m := Nat.le_mul_of_pos_left m hq
  have hN_eq : (N / m) * m + N % m = N := by
    rw [mul_comm]
    exact Nat.div_add_mod N m
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsum_eq : (((N / m) * m : ℕ) : ℝ) + (N % m : ℝ) = (N : ℝ) := by exact_mod_cast hN_eq
  have hqm_quarter : (N : ℝ) ≤ 4 * (((N / m) * m : ℕ) : ℝ) := by
    have : N ≤ 4 * ((N / m) * m) := by omega
    exact_mod_cast this
  change (((N / m) * m : ℕ) : ℝ) / (N : ℝ) * (1 - δ) + (N % m : ℝ) / (N : ℝ) ≤ 1 - δ / 4
  rw [div_mul_eq_mul_div, ← add_div, div_le_iff₀ hN_pos]
  nlinarith

end EvenRepetition

section SubgroupProjectionsBasic

variable {G : Type*} [Group G]

/-- Orthogonal projection onto `H`-invariant functions on `G` (left `H`-action). -/
noncomputable def projInv (H : Subgroup G) [Fintype H] (f : G → ℝ) : G → ℝ :=
  fun x => (∑ h : H, f ((h : G) * x)) / (Fintype.card H : ℝ)

/-- Orthogonal projection onto functions with zero mean on every `H`-coset. -/
noncomputable def projPerp (H : Subgroup G) [Fintype H] (f : G → ℝ) : G → ℝ :=
  fun x => f x - projInv H f x

lemma projInv_mul_left (H : Subgroup G) [Fintype H] (f : G → ℝ) (h₀ : H) (x : G) :
    projInv H f ((h₀ : G) * x) = projInv H f x := by
  unfold projInv
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight h₀) _ _ fun h => ?_
  simp [mul_assoc]

lemma projInv_mul_right (N : Subgroup G) [hN : N.Normal] [Fintype N]
    (f : G → ℝ) (x : G) (n₀ : N) :
    projInv N f (x * (n₀ : G)) = projInv N f x := by
  have hconj : x * (n₀ : G) * x⁻¹ ∈ N := hN.conj_mem n₀ n₀.2 x
  have heq : x * (n₀ : G) = (⟨x * (n₀ : G) * x⁻¹, hconj⟩ : N) * x := by
    simp [mul_assoc]
  rw [heq, projInv_mul_left]

lemma projInv_regAction_comm (N : Subgroup G) [hN : N.Normal] [Fintype N]
    (g : G) (f : G → ℝ) :
    regAction g (projInv N f) = projInv N (regAction g f) := by
  ext x
  unfold regAction projInv
  congr 1
  let e : N ≃ N :=
    { toFun := fun n => ⟨g * (n : G) * g⁻¹, hN.conj_mem n n.2 g⟩
      invFun := fun n => ⟨g⁻¹ * (n : G) * g, by simpa using hN.conj_mem n n.2 g⁻¹⟩
      left_inv := fun n => by ext; simp [mul_assoc]
      right_inv := fun n => by ext; simp [mul_assoc] }
  refine Fintype.sum_equiv e _ _ fun n => ?_
  simp [e, mul_assoc]

lemma projInv_cayleyAvg_comm (N : Subgroup G) [N.Normal] [Fintype N]
    {m : ℕ} (S : Fin m → G) (f : G → ℝ) :
    cayleyAvg S (projInv N f) = projInv N (cayleyAvg S f) := by
  ext x
  unfold cayleyAvg
  have h1 : ∀ i : Fin m, regAction (S i) (projInv N f) x = projInv N (regAction (S i) f) x :=
    fun i => congrFun (projInv_regAction_comm N (S i) f) x
  simp only [h1, projInv, ← Finset.sum_div, div_div]
  rw [Finset.sum_comm, mul_comm]

lemma projPerp_cayleyAvg_comm (N : Subgroup G) [N.Normal] [Fintype N]
    {m : ℕ} (S : Fin m → G) (f : G → ℝ) :
    cayleyAvg S (projPerp N f) = projPerp N (cayleyAvg S f) := by
  ext x
  unfold projPerp cayleyAvg
  have hsub :
      ∑ i : Fin m, regAction (S i) (fun y => f y - projInv N f y) x =
        (∑ i : Fin m, regAction (S i) f x) - ∑ i : Fin m, regAction (S i) (projInv N f) x := by
    rw [← Finset.sum_sub_distrib]; rfl
  rw [hsub, sub_div]
  have hcomm := congrFun (projInv_cayleyAvg_comm N S f) x
  unfold cayleyAvg at hcomm
  linarith

lemma projInv_of_le {H K : Subgroup G} [Fintype H] [Fintype K]
    (hHK : H ≤ K) (f : G → ℝ) :
    projInv H (projInv K f) = projInv K f := by
  ext x
  unfold projInv
  have hterm : ∀ h : H, (∑ k : K, f ((k : G) * ((h : G) * x))) / (Fintype.card K : ℝ) =
      (∑ k : K, f ((k : G) * x)) / (Fintype.card K : ℝ) := fun h =>
    projInv_mul_left K f ⟨h.1, hHK h.2⟩ x
  simp only [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp

lemma cayleyAvg_subgroup_on_projInv (H : Subgroup G) [Fintype H]
    {m : ℕ} (hm : 0 < m) (S₁ : Fin m → H) (f : G → ℝ) :
    cayleyAvg (fun i => (S₁ i : G)) (projInv H f) = projInv H f := by
  ext x
  unfold cayleyAvg regAction
  have hterm : ∀ i : Fin m, projInv H f ((S₁ i : G)⁻¹ * x) = projInv H f x := by
    intro i
    simpa using projInv_mul_left H f (S₁ i)⁻¹ x
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

end SubgroupProjectionsBasic

section SubgroupProjectionsAndNormalExtension

variable {G : Type*} [Group G] [Fintype G]

lemma innerProd_projInv_left (H : Subgroup G) [Fintype H] (f h : G → ℝ) :
    innerProd (projInv H f) h = innerProd (projInv H f) (projInv H h) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card H : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hstep : ∀ a : H,
      innerProd (projInv H f) h = ∑ x : G, projInv H f x * h ((a : G) * x) := by
    intro a
    unfold innerProd
    exact (Fintype.sum_equiv (Equiv.mulLeft (a : G))
      (fun x => projInv H f x * h ((a : G) * x))
      (fun x => projInv H f x * h x)
      (fun x => by
        change projInv H f x * h ((a : G) * x) = projInv H f ((a : G) * x) * h ((a : G) * x)
        rw [projInv_mul_left])).symm
  calc
    innerProd (projInv H f) h
        = (∑ _a : H, innerProd (projInv H f) h) / (Fintype.card H : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
    _ = (∑ a : H, ∑ x : G, projInv H f x * h ((a : G) * x)) / (Fintype.card H : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun a _ => hstep a
    _ = ∑ x : G, projInv H f x * ((∑ a : H, h ((a : G) * x)) / (Fintype.card H : ℝ)) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc]
    _ = innerProd (projInv H f) (projInv H h) := rfl

lemma innerProd_projInv_projPerp (H : Subgroup G) [Fintype H] (f h : G → ℝ) :
    innerProd (projInv H f) (projPerp H h) = 0 := by
  unfold projPerp
  rw [innerProd_sub_right, innerProd_projInv_left, sub_self]

lemma normSq_projInv_add_projPerp (H : Subgroup G) [Fintype H] (f : G → ℝ) :
    normSq f = normSq (projInv H f) + normSq (projPerp H f) := by
  have hf : f = fun x => projInv H f x + projPerp H f x := by
    ext x; simp [projPerp]
  conv_lhs => rw [hf]
  rw [normSq_add, innerProd_projInv_projPerp]
  ring

lemma normSq_projPerp_mono {H K : Subgroup G} [Fintype H] [Fintype K]
    (hHK : H ≤ K) (f : G → ℝ) :
    normSq (projPerp H f) ≤ normSq (projPerp K f) := by
  have h1 := normSq_projInv_add_projPerp H f
  have h2 := normSq_projInv_add_projPerp K f
  have hproj : projInv H (projInv K f) = projInv K f := projInv_of_le hHK f
  have hdiff : normSq (projInv H f) = normSq (projInv K f) +
      normSq (fun x => projInv H f x - projInv K f x) := by
    have hsplit : projInv H f = fun x => projInv K f x + (projInv H f x - projInv K f x) := by
      ext x; ring
    conv_lhs => rw [hsplit]
    rw [normSq_add]
    have h0 : innerProd (projInv K f) (fun x => projInv H f x - projInv K f x) = 0 := by
      rw [innerProd_sub_right]
      have heq : innerProd (projInv K f) (projInv H f) = innerProd (projInv K f) (projInv K f) := by
        calc
          innerProd (projInv K f) (projInv H f)
              = innerProd (projInv H (projInv K f)) (projInv H f) := by rw [hproj]
          _ = innerProd (projInv H (projInv K f)) f := (innerProd_projInv_left H _ _).symm
          _ = innerProd (projInv K f) f := by rw [hproj]
          _ = innerProd (projInv K f) (projInv K f) := innerProd_projInv_left K f f
      rw [heq, sub_self]
    rw [h0]
    ring
  have hnn : 0 ≤ normSq (fun x => projInv H f x - projInv K f x) := normSq_nonneg _
  linarith

/-- For ANY subgroup `H ≤ G` and `h ∈ H`, `‖L_h f - f‖² ≤ 4 ‖projPerp H f‖²`. -/
lemma normSq_regAction_sub_le_four_projPerp (H : Subgroup G) [Fintype H]
    {h : G} (hh : h ∈ H) (f : G → ℝ) :
    normSq (fun x => regAction h f x - f x) ≤ 4 * normSq (projPerp H f) := by
  have hfix : ∀ x : G, regAction h (projInv H f) x = projInv H f x := fun x => by
    unfold regAction
    simpa using projInv_mul_left H f ⟨h⁻¹, H.inv_mem hh⟩ x
  have hrew : (fun x => regAction h f x - f x) =
      fun x => regAction h (projPerp H f) x - projPerp H f x := by
    ext x
    have := hfix x
    simp only [projPerp, regAction] at this ⊢
    linarith
  rw [hrew, normSq_sub, regAction_normSq]
  have hcs := innerProd_sq_le (regAction h (projPerp H f)) (projPerp H f)
  rw [regAction_normSq] at hcs
  have hnn := normSq_nonneg (projPerp H f)
  nlinarith

lemma cayleyAvg_subgroup_on_projPerp (H : Subgroup G) [Fintype H]
    {m : ℕ} {S₁ : Fin m → H} {b₁ : ℝ} (hS₁ : HasBias S₁ b₁) (f : G → ℝ) :
    normSq (cayleyAvg (fun i => (S₁ i : G)) (projPerp H f)) ≤
      b₁ ^ 2 * normSq (projPerp H f) := by
  rcases hS₁ with ⟨_, _, hbound⟩
  have hcoset : ∀ x : G,
      ∑ n : H, (cayleyAvg (fun i => (S₁ i : G)) (projPerp H f) ((n : G) * x)) ^ 2 ≤
        b₁ ^ 2 * ∑ n : H, (projPerp H f ((n : G) * x)) ^ 2 := by
    intro x
    let gx : H → ℝ := fun n => projPerp H f ((n : G) * x)
    have hgx_zm : IsZeroMean gx := by
      unfold IsZeroMean gx projPerp
      rw [Finset.sum_sub_distrib]
      have hconst : ∑ n : H, projInv H f ((n : G) * x) =
          (Fintype.card H : ℝ) * projInv H f x := by
        simp [projInv_mul_left, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, projInv]
      have hcard_ne : (Fintype.card H : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring
    have hgx_avg : ∀ n : H,
        cayleyAvg S₁ gx n = cayleyAvg (fun i => (S₁ i : G)) (projPerp H f) ((n : G) * x) := by
      intro n
      simp [cayleyAvg, regAction, gx, mul_assoc]
    have hb := hbound gx hgx_zm
    simpa [normSq_eq_sum_sq, hgx_avg, gx] using hb
  have hsum :
      ∑ x : G, ∑ n : H, (cayleyAvg (fun i => (S₁ i : G)) (projPerp H f) ((n : G) * x)) ^ 2 ≤
        b₁ ^ 2 * ∑ x : G, ∑ n : H, (projPerp H f ((n : G) * x)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hcoset x
  have hdouble : ∀ F : G → ℝ,
      ∑ x : G, ∑ n : H, F ((n : G) * x) = (Fintype.card H : ℝ) * ∑ x : G, F x := by
    intro F
    rw [Finset.sum_comm]
    have hinner : ∀ n : H, ∑ x : G, F ((n : G) * x) = ∑ x : G, F x := fun n =>
      Fintype.sum_equiv (Equiv.mulLeft (n : G)) _ _ (fun _ => rfl)
    simp [hinner, Finset.sum_const, nsmul_eq_mul]
  have hL := hdouble (fun y => (cayleyAvg (fun i => (S₁ i : G)) (projPerp H f) y) ^ 2)
  have hR := hdouble (fun y => (projPerp H f y) ^ 2)
  rw [hL, hR] at hsum
  simp only [normSq_eq_sum_sq]
  have hcard_pos : (0 : ℝ) < (Fintype.card H : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

/-- For ANY subgroup `H ≤ G` and a list `S₁` in `H` with bias `≤ b₁`,
`‖T_{S₁} f‖² ≤ ‖f‖² - (1 - b₁²) ‖projPerp H f‖²` (`synchronization.md` §1, `alternating.md` §2). -/
theorem cayleyAvg_subgroup_normSq_drop (H : Subgroup G) [Fintype H]
    {m : ℕ} {S₁ : Fin m → H} {b₁ : ℝ} (hS₁ : HasBias S₁ b₁) (f : G → ℝ) :
    normSq (cayleyAvg (fun i => (S₁ i : G)) f) ≤
      normSq f - (1 - b₁ ^ 2) * normSq (projPerp H f) := by
  have hm := hS₁.1
  have hsplit : cayleyAvg (fun i => (S₁ i : G)) f = fun x =>
      projInv H f x + cayleyAvg (fun i => (S₁ i : G)) (projPerp H f) x := by
    ext x
    have h1 := congrFun (cayleyAvg_subgroup_on_projInv H hm S₁ f) x
    simp only [cayleyAvg, regAction, projPerp] at h1 ⊢
    rw [Finset.sum_sub_distrib, sub_div, h1]
    ring
  have horth : innerProd (projInv H f) (cayleyAvg (fun i => (S₁ i : G)) (projPerp H f)) = 0 := by
    rw [innerProd_comm, cayleyAvg_adjoint, innerProd_comm]
    have hinv := cayleyAvg_subgroup_on_projInv H hm (fun i => (S₁ i)⁻¹) f
    have : (fun i => ((S₁ i : G))⁻¹) = fun i => (((S₁ i)⁻¹ : H) : G) := rfl
    rw [this, hinv]
    exact innerProd_projInv_projPerp H f f
  rw [hsplit, normSq_add, horth]
  have hperp := cayleyAvg_subgroup_on_projPerp H hS₁ f
  have hdecomp := normSq_projInv_add_projPerp H f
  linarith

lemma sum_quotient_eq (N : Subgroup G) [Fintype N] [Fintype (G ⧸ N)]
    (F : G ⧸ N → ℝ) :
    ∑ x : G, F (QuotientGroup.mk x) = (Fintype.card N : ℝ) * ∑ q : G ⧸ N, F q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : G => (QuotientGroup.mk x : G ⧸ N))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _), Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  induction q using QuotientGroup.induction_on with
  | H g =>
    have hval :
        ∑ x ∈ Finset.univ.filter (fun x : G => (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk g),
            F (QuotientGroup.mk x) =
          ((Finset.univ.filter (fun x : G => (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk g)).card : ℝ) *
            F (QuotientGroup.mk g) := by
      rw [Finset.sum_congr rfl (fun x hx => by rw [(Finset.mem_filter.mp hx).2])]
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hval]
    congr 1
    norm_cast
    let S := Finset.univ.filter (fun x : G => (QuotientGroup.mk x : G ⧸ N) = QuotientGroup.mk g)
    have hcard : S.card = Fintype.card N := by
      symm
      rw [← Finset.card_univ]
      refine Finset.card_bij (fun (n : N) _ => g * (n : G)) ?_ ?_ ?_
      · intro n _
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [QuotientGroup.eq]
        simp [mul_assoc]
      · intro n₁ _ n₂ _ h
        ext
        exact mul_left_cancel h
      · intro x hx
        simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, QuotientGroup.eq] at hx
        refine ⟨⟨g⁻¹ * x, ?_⟩, Finset.mem_univ _, by simp⟩
        simpa using N.inv_mem hx
    exact hcard

lemma cayleyAvg_quotient_on_projInv (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    {m : ℕ} {S₂ : Fin m → G} {b₂ : ℝ}
    (hS₂ : HasBias (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) b₂)
    {f : G → ℝ} (hf : IsZeroMean f) :
    normSq (cayleyAvg S₂ (projInv N f)) ≤ b₂ ^ 2 * normSq (projInv N f) := by
  rcases hS₂ with ⟨_, _, hbound⟩
  let qf : G ⧸ N → ℝ := fun q =>
    Quotient.liftOn' q (projInv N f) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
      have hba : b = a * (⟨a⁻¹ * b, hmem⟩ : N) := by simp
      change projInv N f a = projInv N f b
      rw [hba, projInv_mul_right])
  have hqf_mk : ∀ x : G, qf (QuotientGroup.mk x) = projInv N f x := fun _ => rfl
  have hcard_pos : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hqf_zm : IsZeroMean qf := by
    unfold IsZeroMean
    have h1 := sum_quotient_eq N qf
    have h2 : ∑ x : G, projInv N f x = 0 := by
      unfold projInv
      rw [← Finset.sum_div, Finset.sum_comm]
      have hinner : ∀ n : N, ∑ x : G, f ((n : G) * x) = 0 := fun n => by
        have h := Fintype.sum_equiv (Equiv.mulLeft (n : G)) (fun x => f ((n : G) * x)) f (fun _ => rfl)
        rw [h]
        exact hf
      simp [hinner]
    simp only [hqf_mk] at h1
    nlinarith
  have havg_mk : ∀ x : G,
      cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf (QuotientGroup.mk x) =
        cayleyAvg S₂ (projInv N f) x := fun _ => rfl
  have hq_bound := hbound qf hqf_zm
  have hL : normSq (cayleyAvg S₂ (projInv N f)) =
      (Fintype.card N : ℝ) * normSq (cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf) := by
    simp only [normSq_eq_sum_sq]
    have := sum_quotient_eq N
      (fun q => (cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf q) ^ 2)
    simpa [havg_mk] using this
  have hR : normSq (projInv N f) = (Fintype.card N : ℝ) * normSq qf := by
    simp only [normSq_eq_sum_sq]
    have := sum_quotient_eq N (fun q => (qf q) ^ 2)
    simpa [hqf_mk] using this
  rw [hL, hR]
  nlinarith

/-- Normal Extension Principle (`tools.md` §2):
Given equal-length lists `S₁` in `N ◁ G` (bias `≤ b₁`) and `S₂` in `G` whose projection to `G ⧸ N`
has bias `≤ b₂`, their concatenation in `G` has bias at most `max ((1 + b₁) / 2) ((1 + b₂) / 2)`. -/
theorem normal_extension_bias (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    {m : ℕ} {S₁ : Fin m → N} {S₂ : Fin m → G} {b₁ b₂ : ℝ}
    (hS₁ : HasBias S₁ b₁)
    (hS₂ : HasBias (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) b₂) :
    HasBias (fun i : Fin (m + m) =>
      if h : i.1 < m then (S₁ ⟨i.1, h⟩ : G) else S₂ ⟨i.1 - m, by omega⟩)
      (max ((1 + b₁) / 2) ((1 + b₂) / 2)) := by
  have hm : 0 < m := hS₁.1
  have hb₁ : 0 ≤ b₁ := hS₁.2.1
  have hb₂ : 0 ≤ b₂ := hS₂.2.1
  let b := max ((1 + b₁) / 2) ((1 + b₂) / 2)
  have hb_nonneg : 0 ≤ b := le_trans (by linarith) (le_max_left _ _)
  let S : Fin (m + m) → G := fun i =>
    if h : i.1 < m then (S₁ ⟨i.1, h⟩ : G) else S₂ ⟨i.1 - m, by omega⟩
  have havg_split : ∀ h : G → ℝ,
      cayleyAvg S h = fun x =>
        (cayleyAvg (fun i => (S₁ i : G)) h x + cayleyAvg S₂ h x) / 2 := by
    intro h
    ext x
    unfold cayleyAvg
    rw [Fin.sum_univ_add]
    have hleft :
        ∑ i : Fin m, regAction (S (Fin.castAdd m i)) h x =
          ∑ i : Fin m, regAction (S₁ i : G) h x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [S, i.isLt]
    have hright :
        ∑ i : Fin m, regAction (S (Fin.natAdd m i)) h x =
          ∑ i : Fin m, regAction (S₂ i) h x := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [S]
    rw [hleft, hright]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    push_cast
    field_simp
    ring
  refine ⟨by omega, hb_nonneg, fun f hf => ?_⟩
  rw [normSq_projInv_add_projPerp N (cayleyAvg S f),
    ← projInv_cayleyAvg_comm N S f, ← projPerp_cayleyAvg_comm N S f,
    normSq_projInv_add_projPerp N f]
  have hInv : normSq (cayleyAvg S (projInv N f)) ≤ ((1 + b₂) / 2) ^ 2 * normSq (projInv N f) := by
    rw [havg_split]
    have h1 : normSq (cayleyAvg (fun i => (S₁ i : G)) (projInv N f)) ≤
        (1 : ℝ) ^ 2 * normSq (projInv N f) := by
      rw [cayleyAvg_subgroup_on_projInv N hm S₁ f]; simp
    have h2 := cayleyAvg_quotient_on_projInv N hS₂ hf
    exact normSq_avg_two_le (by norm_num) hb₂ (normSq_nonneg _) h1 h2
  have hPerp : normSq (cayleyAvg S (projPerp N f)) ≤ ((1 + b₁) / 2) ^ 2 * normSq (projPerp N f) := by
    rw [havg_split]
    have h1 := cayleyAvg_subgroup_on_projPerp N hS₁ f
    have h2 : normSq (cayleyAvg S₂ (projPerp N f)) ≤ (1 : ℝ) ^ 2 * normSq (projPerp N f) := by
      simpa using cayleyAvg_normSq_le hm S₂ (projPerp N f)
    have := normSq_avg_two_le hb₁ (by norm_num) (normSq_nonneg _) h1 h2
    simpa [add_comm] using this
  have hInv_b : ((1 + b₂) / 2) ^ 2 ≤ b ^ 2 := by
    have hle : (1 + b₂) / 2 ≤ b := le_max_right _ _
    have hnn : 0 ≤ (1 + b₂) / 2 := by linarith
    nlinarith
  have hPerp_b : ((1 + b₁) / 2) ^ 2 ≤ b ^ 2 := by
    have hle : (1 + b₁) / 2 ≤ b := le_max_left _ _
    have hnn : 0 ≤ (1 + b₁) / 2 := by linarith
    nlinarith
  have hI' : normSq (cayleyAvg S (projInv N f)) ≤ b ^ 2 * normSq (projInv N f) :=
    hInv.trans (mul_le_mul_of_nonneg_right hInv_b (normSq_nonneg _))
  have hP' : normSq (cayleyAvg S (projPerp N f)) ≤ b ^ 2 * normSq (projPerp N f) :=
    hPerp.trans (mul_le_mul_of_nonneg_right hPerp_b (normSq_nonneg _))
  linarith

/-- Combining arbitrary-length good lists for `N ◁ G` and `G ⧸ N` into a single list
of length `≤ 2 * (m₁ + m₂)` with bias `≤ 7/8` (`tools.md` §2). -/
theorem normal_extension_unequal_seven_eighths (N : Subgroup G) [N.Normal]
    [Fintype N] [Fintype (G ⧸ N)]
    {m₁ m₂ : ℕ} {S₁ : Fin m₁ → N} {S₂ : Fin m₂ → G ⧸ N}
    (hS₁ : IsGoodList S₁) (hS₂ : IsGoodList S₂) :
    ∃ (m : ℕ) (S : Fin m → G), m ≤ 2 * (m₁ + m₂) ∧ HasBias S (7 / 8) := by
  classical
  let M := max m₁ m₂
  have hm₁ : 0 < m₁ := hS₁.1
  have hm₂ : 0 < m₂ := hS₂.1
  let S₁' : Fin M → N := repeatEven hm₁ S₁ M
  let S₂q' : Fin M → G ⧸ N := repeatEven hm₂ S₂ M
  have hS₁' : HasBias S₁' (3 / 4) := hasBias_repeatEven_good hm₁ (le_max_left _ _) hS₁
  have hS₂q' : HasBias S₂q' (3 / 4) := hasBias_repeatEven_good hm₂ (le_max_right _ _) hS₂
  -- Lift each element of `S₂q'` arbitrarily along `QuotientGroup.mk`.
  let lift : G ⧸ N → G := fun q => Classical.choose (QuotientGroup.mk_surjective q)
  have hlift : ∀ q : G ⧸ N, (QuotientGroup.mk (lift q) : G ⧸ N) = q :=
    fun q => Classical.choose_spec (QuotientGroup.mk_surjective q)
  let S₂' : Fin M → G := fun i => lift (S₂q' i)
  have hS₂'_proj : (fun i => (QuotientGroup.mk (S₂' i) : G ⧸ N)) = S₂q' := by
    ext i; exact hlift (S₂q' i)
  have hcomb := normal_extension_bias N hS₁' (hS₂'_proj.symm ▸ hS₂q')
  have hhalf : (1 + (3 / 4 : ℝ)) / 2 = 7 / 8 := by norm_num
  refine ⟨M + M, _, ?_, by simpa [hhalf] using hcomb⟩
  omega

end SubgroupProjectionsAndNormalExtension

section RepetitionsAndTwoSidedGap

variable {G : Type*} [Group G] [Fintype G]

/-- Pair-mean squared bound (`README.md` §"Repetitions and the two-sided spectral bound"). -/
theorem pair_mean_sq_bound {m : ℕ} {S : Fin m → G} {b : ℝ}
    (hS : HasBias S b) {f : G → ℝ} (hf : IsZeroMean f) :
    (∑ i : Fin m, normSq (fun x => (f x + regAction (S i) f x) / 2)) / (m : ℝ) ≤
      ((1 + b) / 2) * normSq f := by
  rcases hS with ⟨hm, hb0, hbound⟩
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hterm : ∀ i : Fin m,
      normSq (fun x => (f x + regAction (S i) f x) / 2) =
        (normSq f + innerProd f (regAction (S i) f)) / 2 := by
    intro i
    have hscale :
        normSq (fun x => (f x + regAction (S i) f x) / 2) =
          (normSq f + 2 * innerProd f (regAction (S i) f) + normSq (regAction (S i) f)) / 4 := by
      simp only [normSq, innerProd]
      calc
        ∑ x : G, ((f x + regAction (S i) f x) / 2) * ((f x + regAction (S i) f x) / 2)
            = ∑ x : G, (f x * f x + 2 * (f x * regAction (S i) f x) +
                regAction (S i) f x * regAction (S i) f x) / 4 := by
              refine Finset.sum_congr rfl fun _ _ => ?_; ring
        _ = (∑ x : G, (f x * f x + 2 * (f x * regAction (S i) f x) +
                regAction (S i) f x * regAction (S i) f x)) / 4 := by
              rw [Finset.sum_div]
        _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hscale, regAction_normSq]
    ring
  have hsum_eq :
      (∑ i : Fin m, normSq (fun x => (f x + regAction (S i) f x) / 2)) / (m : ℝ) =
        (normSq f + innerProd f (cayleyAvg S f)) / 2 := by
    simp_rw [hterm]
    rw [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hip_avg :
        (∑ i : Fin m, innerProd f (regAction (S i) f)) / (m : ℝ) =
          innerProd f (cayleyAvg S f) := by
      unfold innerProd cayleyAvg
      rw [Finset.sum_comm, Finset.sum_div]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [← Finset.mul_sum, mul_div_assoc]
    rw [div_div, mul_comm 2 (m : ℝ), ← div_div, add_div, mul_div_cancel_left₀ _ (ne_of_gt hm_pos),
      hip_avg]
  have hip_le : innerProd f (cayleyAvg S f) ≤ b * normSq f := by
    have h1 : normSq f ≤ (1 : ℝ) ^ 2 * normSq f := by simp
    have h2 : normSq (cayleyAvg S f) ≤ b ^ 2 * normSq f := hbound f hf
    have := abs_innerProd_le_of_normSq (by norm_num) hb0 (normSq_nonneg f) h1 h2
    linarith [(le_abs_self _).trans this]
  rw [hsum_eq]
  linarith

/-- Skipping identities preserves the pair-mean bound (`README.md`). -/
theorem skip_identities_pair_mean_bound {m : ℕ} {S : Fin m → G}
    (hS : IsGoodList S) {f : G → ℝ} (hf : IsZeroMean f)
    (A : Finset (Fin m)) (hA : A.Nonempty)
    (hskip : ∀ i : Fin m, i ∉ A → S i = 1) :
    (∑ i ∈ A, normSq (fun x => (f x + regAction (S i) f x) / 2)) / (A.card : ℝ) ≤
      (3 / 4 : ℝ) * normSq f := by
  have hall := pair_mean_sq_bound hS hf
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hS.1
  have hA_pos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hA.card_pos
  let g : Fin m → ℝ := fun i => normSq (fun x => (f x + regAction (S i) f x) / 2)
  have hsplit : ∑ i : Fin m, g i = (∑ i ∈ A, g i) + ∑ i ∈ Finset.univ \ A, g i := by
    rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset (Finset.subset_univ A)]
  have hcompl : ∑ i ∈ Finset.univ \ A, g i = ((m - A.card : ℕ) : ℝ) * normSq f := by
    have hterm : ∀ i ∈ Finset.univ \ A, g i = normSq f := by
      intro i hi
      have hnot : i ∉ A := (Finset.mem_sdiff.mp hi).2
      have h1 : S i = 1 := hskip i hnot
      simp only [g, h1, regAction_one]
      have : (fun x => (f x + f x) / 2) = f := by ext x; ring
      rw [this]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ A),
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hAle : A.card ≤ m := by simpa using Finset.card_le_univ A
  have hall' : ∑ i : Fin m, g i ≤ (3 / 4 : ℝ) * normSq f * (m : ℝ) := by
    have : ((1 + (1 / 2 : ℝ)) / 2) = 3 / 4 := by norm_num
    rw [this] at hall
    exact (div_le_iff₀ hm_pos).mp hall
  rw [hsplit, hcompl] at hall'
  have hcast : ((m - A.card : ℕ) : ℝ) = (m : ℝ) - (A.card : ℝ) := Nat.cast_sub hAle
  rw [hcast] at hall'
  have hnf : 0 ≤ normSq f := normSq_nonneg f
  have hdiff_nn : 0 ≤ (m : ℝ) - (A.card : ℝ) := by
    have : (A.card : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hAle
    linarith
  rw [div_le_iff₀ hA_pos]
  nlinarith

/-- Two-sided spectral bound for `S = T ∪ T⁻¹` (`README.md`). -/
theorem finset_union_inv_two_sided_gap [DecidableEq G]
    (T : Finset G) {b : ℝ} (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    {f : G → ℝ}
    (hTbound : |∑ t ∈ T, innerProd (regAction t f) f| ≤ b * (T.card : ℝ) * normSq f) :
    let S := T ∪ T.image Inv.inv
    |∑ s ∈ S, innerProd (regAction s f) f| ≤ ((1 + b) / 2) * (S.card : ℝ) * normSq f := by
  intro S
  have hT_sub : T ⊆ S := Finset.subset_union_left
  have hScard_le : (S.card : ℝ) ≤ 2 * (T.card : ℝ) := by
    have h1 : S.card ≤ T.card + (T.image Inv.inv).card := Finset.card_union_le _ _
    have h2 : (T.image Inv.inv).card ≤ T.card := Finset.card_image_le
    exact_mod_cast (by omega : S.card ≤ 2 * T.card)
  have hterm_pos : ∀ s : G, 0 ≤ normSq f + innerProd (regAction s f) f := by
    intro s
    have hcs := innerProd_sq_le (regAction s f) f
    rw [regAction_normSq] at hcs
    have hnn := normSq_nonneg f
    nlinarith
  have hterm_neg : ∀ s : G, 0 ≤ normSq f - innerProd (regAction s f) f := by
    intro s
    have hcs := innerProd_sq_le (regAction s f) f
    rw [regAction_normSq] at hcs
    have hnn := normSq_nonneg f
    nlinarith
  have hupper : ∑ s ∈ S, innerProd (regAction s f) f ≤ ((1 + b) / 2) * (S.card : ℝ) * normSq f := by
    have h1 : ∑ t ∈ T, (normSq f - innerProd (regAction t f) f) ≤
        ∑ s ∈ S, (normSq f - innerProd (regAction s f) f) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun s _ _ => hterm_neg s)
    rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
    have hT_le := (abs_le.mp hTbound).2
    have hnf := normSq_nonneg f
    have hcard_mul : (1 - b) * (S.card : ℝ) * normSq f ≤ (1 - b) * (2 * (T.card : ℝ)) * normSq f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScard_le (by linarith)) hnf
    linarith
  have hlower : -(((1 + b) / 2) * (S.card : ℝ) * normSq f) ≤ ∑ s ∈ S, innerProd (regAction s f) f := by
    have h1 : ∑ t ∈ T, (normSq f + innerProd (regAction t f) f) ≤
        ∑ s ∈ S, (normSq f + innerProd (regAction s f) f) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun s _ _ => hterm_pos s)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
    have hT_ge := (abs_le.mp hTbound).1
    have hnf := normSq_nonneg f
    have hcard_mul : (1 - b) * (S.card : ℝ) * normSq f ≤ (1 - b) * (2 * (T.card : ℝ)) * normSq f :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hScard_le (by linarith)) hnf
    linarith
  exact abs_le.mpr ⟨hlower, hupper⟩

/-- Self-adjoint Rayleigh bound: if `S` is inverse-closed and `|⟨T_S f, f⟩| ≤ μ ‖f‖²` for all
zero-mean `f`, then `FinsetHasBias S μ`! -/
theorem finsetHasBias_of_symmetric_rayleigh [DecidableEq G]
    (S : Finset G) (hSne : S.Nonempty) (hSinv : ∀ s : G, s ∈ S ↔ s⁻¹ ∈ S)
    {μ : ℝ} (hμ0 : 0 ≤ μ)
    (hray : ∀ f : G → ℝ, IsZeroMean f →
      |∑ s ∈ S, innerProd (regAction s f) f| ≤ μ * (S.card : ℝ) * normSq f) :
    FinsetHasBias S μ := by
  refine ⟨hSne, hμ0, fun f hf => ?_⟩
  -- Self-adjointness of `T = cayleyAvgFinset S`:
  let T : (G → ℝ) → (G → ℝ) := cayleyAvgFinset S
  have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hSne.card_pos
  have hT_zm : ∀ u : G → ℝ, IsZeroMean u → IsZeroMean (T u) := by
    intro u hu
    unfold IsZeroMean T cayleyAvgFinset
    rw [← Finset.sum_div, Finset.sum_comm]
    have h0 : ∀ s ∈ S, ∑ x : G, regAction s u x = 0 := fun s _ => regAction_zeroMean s hu
    simp [Finset.sum_eq_zero h0]
  have hT_sym : ∀ u v : G → ℝ, innerProd (T u) v = innerProd u (T v) := by
    intro u v
    unfold innerProd T cayleyAvgFinset
    calc
      ∑ x : G, ((∑ s ∈ S, regAction s u x) / (S.card : ℝ)) * v x
          = (∑ s ∈ S, innerProd (regAction s u) v) / (S.card : ℝ) := by
            simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
            rw [Finset.sum_comm]; rfl
      _ = (∑ s ∈ S, innerProd u (regAction s⁻¹ v)) / (S.card : ℝ) := by
            congr 1
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [← regAction_innerProd s⁻¹, ← regAction_mul, inv_mul_cancel, regAction_one]
      _ = (∑ s ∈ S, innerProd u (regAction s v)) / (S.card : ℝ) := by
            congr 1
            refine Finset.sum_bij (fun s _ => s⁻¹)
              (fun s hs => (hSinv s).mp hs)
              (fun _ _ _ _ h => inv_inj.mp h)
              (fun s hs => ⟨s⁻¹, (hSinv s⁻¹).mpr (by simpa using hs), inv_inv s⟩)
              (fun _ _ => rfl)
      _ = ∑ x : G, u x * ((∑ s ∈ S, regAction s v x) / (S.card : ℝ)) := by
            unfold innerProd
            rw [Finset.sum_comm]
            simp_rw [← Finset.mul_sum, ← mul_div_assoc, ← Finset.sum_div]
  have hT_ray : ∀ u : G → ℝ, IsZeroMean u → |innerProd (T u) u| ≤ μ * normSq u := by
    intro u hu
    have heq : innerProd (T u) u = (∑ s ∈ S, innerProd (regAction s u) u) / (S.card : ℝ) := by
      unfold innerProd T cayleyAvgFinset
      simp_rw [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [heq, abs_div, abs_of_pos hSpos, div_le_iff₀ hSpos]
    linarith [hray u hu]
  -- Polarization for the self-adjoint operator `T`:
  -- For any `t > 0`, `2 * normSq (T f) = ⟨T (t f + T f), t f + T f⟩ / (2 t) - ⟨T (t f - T f), t f - T f⟩ / (2 t)`?
  -- Even simpler: `4 * ⟨T u, v⟩ = ⟨T(u+v), u+v⟩ - ⟨T(u-v), u-v⟩` gives `|⟨T u, v⟩| ≤ (μ / 2) * (‖u‖² + ‖v‖²)`.
  have hpol : ∀ u v : G → ℝ, IsZeroMean u → IsZeroMean v →
      |innerProd (T u) v| ≤ μ * ((normSq u + normSq v) / 2) := by
    intro u v hu hv
    have hadd_zm : IsZeroMean (fun x => u x + v x) := by
      unfold IsZeroMean; rw [Finset.sum_add_distrib, hu, hv, add_zero]
    have hsub_zm : IsZeroMean (fun x => u x - v x) := by
      unfold IsZeroMean; rw [Finset.sum_sub_distrib, hu, hv, sub_zero]
    have hTadd : T (fun x => u x + v x) = fun x => T u x + T v x := by
      ext x; simp [T, cayleyAvgFinset, regAction, Finset.sum_add_distrib, add_div]
    have hTsub : T (fun x => u x - v x) = fun x => T u x - T v x := by
      ext x; simp [T, cayleyAvgFinset, regAction, Finset.sum_sub_distrib, sub_div]
    have hid : 4 * innerProd (T u) v =
        innerProd (T (fun x => u x + v x)) (fun x => u x + v x) -
        innerProd (T (fun x => u x - v x)) (fun x => u x - v x) := by
      rw [hTadd, hTsub, innerProd_add_left, innerProd_add_right, innerProd_add_right]
      have h1 : innerProd (fun x => T u x - T v x) (fun x => u x - v x) =
          innerProd (T u) u - innerProd (T u) v - innerProd (T v) u + innerProd (T v) v := by
        simp only [innerProd]
        calc
          ∑ x : G, (T u x - T v x) * (u x - v x)
              = ∑ x : G, (T u x * u x - T u x * v x - T v x * u x + T v x * v x) := by
                refine Finset.sum_congr rfl fun _ _ => ?_; ring
          _ = _ := by simp [Finset.sum_add_distrib, Finset.sum_sub_distrib]
      rw [h1, hT_sym v u, innerProd_comm v (T u)]
      ring
    have hpar : normSq (fun x => u x + v x) + normSq (fun x => u x - v x) =
        2 * (normSq u + normSq v) := by
      rw [normSq_add, normSq_sub]; ring
    have h1 := hT_ray _ hadd_zm
    have h2 := hT_ray _ hsub_zm
    have habs : |4 * innerProd (T u) v| ≤ μ * (2 * (normSq u + normSq v)) := by
      rw [hid, ← hpar]
      calc
        |innerProd (T (fun x => u x + v x)) (fun x => u x + v x) -
            innerProd (T (fun x => u x - v x)) (fun x => u x - v x)|
            ≤ |innerProd (T (fun x => u x + v x)) (fun x => u x + v x)| +
              |innerProd (T (fun x => u x - v x)) (fun x => u x - v x)| := abs_sub _ _
        _ ≤ μ * normSq (fun x => u x + v x) + μ * normSq (fun x => u x - v x) := add_le_add h1 h2
        _ = μ * (normSq (fun x => u x + v x) + normSq (fun x => u x - v x)) := by ring
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4)] at habs
    linarith
  by_cases hTf0 : normSq (T f) = 0
  · rw [show cayleyAvgFinset S f = T f from rfl, hTf0]
    exact mul_nonneg (sq_nonneg μ) (normSq_nonneg f)
  · have hTf_pos : 0 < normSq (T f) := lt_of_le_of_ne (normSq_nonneg _) (Ne.symm hTf0)
    by_cases hf0 : normSq f = 0
    · have hfz : ∀ x, f x = 0 := (normSq_eq_zero_iff f).mp hf0
      have hTfz : ∀ x, T f x = 0 := fun x => by simp [T, cayleyAvgFinset, regAction, hfz]
      exfalso; exact hTf0 ((normSq_eq_zero_iff (T f)).mpr hTfz)
    · have hf_pos : 0 < normSq f := lt_of_le_of_ne (normSq_nonneg f) (Ne.symm hf0)
      let t : ℝ := Real.sqrt (normSq (T f) / normSq f)
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (div_pos hTf_pos hf_pos)
      have ht_sq : t ^ 2 = normSq (T f) / normSq f := Real.sq_sqrt (le_of_lt (div_pos hTf_pos hf_pos))
      let u : G → ℝ := fun x => t * f x
      let v : G → ℝ := T f
      have hu_zm : IsZeroMean u := by
        unfold IsZeroMean u; rw [← Finset.mul_sum, hf, mul_zero]
      have hv_zm : IsZeroMean v := hT_zm f hf
      have hTu : T u = fun x => t * T f x := by
        ext x; simp [T, cayleyAvgFinset, regAction, u, ← Finset.mul_sum, mul_div_assoc]
      have hbound := hpol u v hu_zm hv_zm
      rw [hTu, innerProd_smul_left, normSq_smul, ht_sq,
        div_mul_cancel₀ _ (ne_of_gt hf_pos)] at hbound
      change |t * normSq (T f)| ≤ μ * ((normSq (T f) + normSq (T f)) / 2) at hbound
      rw [abs_of_pos (mul_pos ht_pos hTf_pos)] at hbound
      have ht_le : t ≤ μ := by nlinarith
      have hsq : t ^ 2 ≤ μ ^ 2 := by nlinarith
      rw [ht_sq, div_le_iff₀ hf_pos] at hsq
      exact hsq

/-- Greedy distinct pair selection (`README.md`):
given `S : Fin m → G` with `|G| > 4 * m + 2`, for every `i` with `S i ≠ 1` we can choose `x_i : G`
such that all `x_i` and `x_i * S i` are pairwise distinct and distinct from `1`. -/
theorem greedy_distinct_pairs [DecidableEq G] {m : ℕ} (S : Fin m → G)
    (hcard : 4 * m + 2 < Fintype.card G) :
    ∃ x : Fin m → G,
      let A : Finset (Fin m) := Finset.univ.filter (fun i => S i ≠ 1)
      (∀ i ∈ A, x i ≠ 1 ∧ x i * S i ≠ 1 ∧ x i ≠ x i * S i) ∧
      (∀ i ∈ A, ∀ j ∈ A, i ≠ j →
        x i ≠ x j ∧ x i ≠ x j * S j ∧ x i * S i ≠ x j ∧ x i * S i ≠ x j * S j) := by
  classical
  -- Construct `x` inductively on `k ≤ m` maintaining pairwise distinctness on `{i < k | S i ≠ 1}`.
  suffices h : ∀ (k : ℕ) (_hkm : k ≤ m),
      ∃ x : Fin k → G,
        (∀ i : Fin k, S ⟨i.1, by omega⟩ ≠ 1 →
          x i ≠ 1 ∧ x i * S ⟨i.1, by omega⟩ ≠ 1 ∧ x i ≠ x i * S ⟨i.1, by omega⟩) ∧
        (∀ i j : Fin k, S ⟨i.1, by omega⟩ ≠ 1 → S ⟨j.1, by omega⟩ ≠ 1 → i ≠ j →
          x i ≠ x j ∧ x i ≠ x j * S ⟨j.1, by omega⟩ ∧
          x i * S ⟨i.1, by omega⟩ ≠ x j ∧ x i * S ⟨i.1, by omega⟩ ≠ x j * S ⟨j.1, by omega⟩) by
    obtain ⟨x, h1, h2⟩ := h m le_rfl
    refine ⟨x, fun i hi => ?_, fun i hi j hj hij => ?_⟩
    · exact h1 i (Finset.mem_filter.mp hi).2
    · exact h2 i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2 hij
  intro k
  induction k with
  | zero =>
    intro _
    exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ k ih =>
    intro hkm
    obtain ⟨x, h1, h2⟩ := ih (by omega)
    let s := S ⟨k, by omega⟩
    -- Build the forbidden set of size ≤ 4 * k + 2 < |G|.
    let prev : Finset G :=
      (Finset.univ.image x) ∪
      (Finset.univ.image (fun i : Fin k => x i * S ⟨i.1, by omega⟩))
    let forb : Finset G :=
      ({1, s⁻¹} : Finset G) ∪ prev ∪ prev.image (fun y => y * s⁻¹)
    have hprev_card : prev.card ≤ 2 * k := by
      calc
        prev.card ≤ (Finset.univ.image x).card +
            (Finset.univ.image (fun i : Fin k => x i * S ⟨i.1, by omega⟩)).card :=
          Finset.card_union_le _ _
        _ ≤ (Finset.univ : Finset (Fin k)).card + (Finset.univ : Finset (Fin k)).card :=
          Nat.add_le_add Finset.card_image_le Finset.card_image_le
        _ = 2 * k := by simp; omega
    have hforb_card : forb.card < Fintype.card G := by
      have h12 : ({1, s⁻¹} : Finset G).card ≤ 2 :=
        (Finset.card_insert_le 1 ({s⁻¹} : Finset G)).trans (by simp)
      have h3 : (prev.image (fun y => y * s⁻¹)).card ≤ prev.card := Finset.card_image_le
      have h4 : forb.card ≤ ({1, s⁻¹} : Finset G).card + prev.card +
          (prev.image (fun y => y * s⁻¹)).card := by
        calc
          forb.card ≤ (({1, s⁻¹} : Finset G) ∪ prev).card +
              (prev.image (fun y => y * s⁻¹)).card := Finset.card_union_le _ _
          _ ≤ ({1, s⁻¹} : Finset G).card + prev.card +
              (prev.image (fun y => y * s⁻¹)).card :=
            Nat.add_le_add_right (Finset.card_union_le _ _) _
      omega
    have hex : ∃ y : G, y ∉ forb := by
      by_contra hall
      push Not at hall
      have : Finset.univ ⊆ forb := fun y _ => hall y
      have hle := Finset.card_le_card this
      rw [Finset.card_univ] at hle
      omega
    obtain ⟨y, hy⟩ := hex
    let x' : Fin (k + 1) → G := fun i =>
      if hi : i.1 < k then x ⟨i.1, hi⟩ else y
    have hy1 : y ≠ 1 := fun h => hy (by simp [forb, h])
    have hys1 : y * s ≠ 1 := fun h => hy (by
      have : y = s⁻¹ := eq_inv_of_mul_eq_one_left h
      simp [forb, this])
    have hy_not_prev : ∀ z ∈ prev, y ≠ z ∧ y * s ≠ z := by
      intro z hz
      refine ⟨fun h => hy (by simp [forb, h, hz]), fun h => hy ?_⟩
      have hys : y = z * s⁻¹ := eq_mul_inv_of_mul_eq h
      simp only [forb, Finset.mem_union, Finset.mem_image]
      exact Or.inr ⟨z, hz, hys.symm⟩
    refine ⟨x', fun i hi => ?_, fun i j hi hj hij => ?_⟩
    · by_cases hik : i.1 < k
      · simpa [x', hik] using h1 ⟨i.1, hik⟩ hi
      · have hik_eq : i.1 = k := by omega
        simp only [x', hik, ↓reduceDIte]
        have hsne : s ≠ 1 := by simpa [s, hik_eq] using hi
        refine ⟨hy1, by simpa [s, hik_eq] using hys1, fun h => hsne ?_⟩
        have : y * 1 = y * s := by simpa [s, hik_eq] using h
        exact (mul_left_cancel this).symm
    · by_cases hik : i.1 < k <;> by_cases hjk : j.1 < k
      · have hne : (⟨i.1, hik⟩ : Fin k) ≠ ⟨j.1, hjk⟩ := by
          intro h; apply hij; exact Fin.ext (congrArg (Fin.val : Fin k → ℕ) h)
        simpa [x', hik, hjk] using h2 ⟨i.1, hik⟩ ⟨j.1, hjk⟩ hi hj hne
      · have hj_eq : j.1 = k := by omega
        simp only [x', hik, hjk, ↓reduceDIte]
        have hx_in : x ⟨i.1, hik⟩ ∈ prev :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hxs_in : x ⟨i.1, hik⟩ * S ⟨i.1, by omega⟩ ∈ prev :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hA := hy_not_prev _ hx_in
        have hB := hy_not_prev _ hxs_in
        refine ⟨hA.1.symm, ?_, hB.1.symm, ?_⟩
        · simpa [s, hj_eq] using hA.2.symm
        · simpa [s, hj_eq] using hB.2.symm
      · have hi_eq : i.1 = k := by omega
        simp only [x', hik, hjk, ↓reduceDIte]
        have hx_in : x ⟨j.1, hjk⟩ ∈ prev :=
          Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hxs_in : x ⟨j.1, hjk⟩ * S ⟨j.1, by omega⟩ ∈ prev :=
          Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        have hA := hy_not_prev _ hx_in
        have hB := hy_not_prev _ hxs_in
        refine ⟨hA.1, hB.1, ?_, ?_⟩
        · simpa [s, hi_eq] using hA.2
        · simpa [s, hi_eq] using hB.2
      · exfalso; apply hij; exact Fin.ext (by omega)

/-- **Genuine Symmetric Set Theorem (`README.md`):**
Any good list `S : Fin m → G` (`IsGoodList S`) produces a nonempty inverse-closed finite set
`T_sym : Finset G` with `T_sym.card ≤ 4 * m + 2` and two-sided spectral bias at most
`(1 + √(3 / 4)) / 2 < 1` (and strictly `< 19 / 20`). -/
theorem good_list_to_symmetric_set [DecidableEq G] {m : ℕ} {S : Fin m → G}
    (hS : IsGoodList S) :
    ∃ Tsym : Finset G,
      Tsym.Nonempty ∧
      (∀ x : G, x ∈ Tsym ↔ x⁻¹ ∈ Tsym) ∧
      Tsym.card ≤ 4 * m + 2 ∧
      FinsetHasBias Tsym ((1 + Real.sqrt (3 / 4)) / 2) := by
  classical
  have hb_pos : 0 ≤ (1 + Real.sqrt (3 / 4)) / 2 := by positivity
  by_cases hsmall : Fintype.card G ≤ 4 * m + 2
  · -- Take the whole group `Finset.univ`, which has bias `0`.
    refine ⟨Finset.univ, Finset.univ_nonempty, fun _ => by simp, by simpa using hsmall,
      Finset.univ_nonempty, hb_pos, fun f hf => ?_⟩
    have hzero : cayleyAvgFinset (Finset.univ : Finset G) f = 0 := by
      ext x
      unfold cayleyAvgFinset regAction
      have hsum : ∑ s : G, f (s⁻¹ * x) = 0 := by
        have h := Fintype.sum_equiv
          { toFun := fun s => s⁻¹ * x
            invFun := fun y => x * y⁻¹
            left_inv := fun s => by simp
            right_inv := fun y => by simp }
          (fun s : G => f (s⁻¹ * x)) f (fun _ => rfl)
        rw [h]
        exact hf
      simp [hsum]
    rw [hzero]
    have : normSq (0 : G → ℝ) = 0 := by simp [normSq, innerProd]
    rw [this]
    exact mul_nonneg (sq_nonneg _) (normSq_nonneg f)
  · push Not at hsmall
    obtain ⟨x, h1, h2⟩ := greedy_distinct_pairs S hsmall
    let A : Finset (Fin m) := Finset.univ.filter (fun i => S i ≠ 1)
    have hAne : A.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      have hall1 : ∀ i : Fin m, S i = 1 := by
        intro i
        by_contra hne
        have : i ∈ A := Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩
        rw [hemp] at this
        simp at this
      have hgen := bias_lt_one_generates hS (by norm_num)
      have hcard1 : Fintype.card G = 1 := by
        have hsub : ∀ g : G, g = 1 := by
          intro g
          have hmem : g ∈ Subgroup.closure (Set.range S) := by rw [hgen]; trivial
          refine Subgroup.closure_induction (p := fun y _ => y = 1) ?_ rfl ?_ ?_ hmem
          · rintro _ ⟨i, rfl⟩; exact hall1 i
          · rintro _ _ _ _ rfl rfl; simp
          · rintro _ _ rfl; simp
        exact Fintype.card_eq_one_iff.mpr ⟨1, hsub⟩
      omega
    -- Form `T = {x i | i ∈ A} ∪ {x i * S i | i ∈ A}` of exact cardinality `2 * A.card`.
    let T₁ : Finset G := A.image x
    let T₂ : Finset G := A.image (fun i => x i * S i)
    let T : Finset G := T₁ ∪ T₂
    have hT₁_inj : Set.InjOn x (A : Set (Fin m)) := by
      intro i hi j hj heq
      by_contra hij
      exact (h2 i hi j hj hij).1 heq
    have hT₂_inj : Set.InjOn (fun i => x i * S i) (A : Set (Fin m)) := by
      intro i hi j hj heq
      by_contra hij
      exact (h2 i hi j hj hij).2.2.2 heq
    have hdisj : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro g hg1 hg2
      rcases Finset.mem_image.mp hg1 with ⟨i, hi, rfl⟩
      rcases Finset.mem_image.mp hg2 with ⟨j, hj, heq⟩
      by_cases hij : i = j
      · subst hij; exact (h1 i hi).2.2 heq.symm
      · exact (h2 i hi j hj hij).2.1 heq.symm
    have hTcard : T.card = 2 * A.card := by
      rw [Finset.card_union_of_disjoint hdisj, Finset.card_image_of_injOn hT₁_inj,
        Finset.card_image_of_injOn hT₂_inj]
      ring
    have hTne : T.Nonempty := by
      rcases hAne with ⟨i, hi⟩
      exact ⟨x i, Finset.mem_union_left _ (Finset.mem_image_of_mem _ hi)⟩
    let Tsym : Finset G := T ∪ T.image Inv.inv
    have hTsym_ne : Tsym.Nonempty := hTne.mono Finset.subset_union_left
    have hTsym_inv : ∀ g : G, g ∈ Tsym ↔ g⁻¹ ∈ Tsym := by
      intro g
      simp only [Tsym, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro (h | ⟨y, hy, rfl⟩)
        · exact Or.inr ⟨g, h, rfl⟩
        · exact Or.inl (by simpa using hy)
      · rintro (h | ⟨y, hy, heq⟩)
        · exact Or.inr ⟨g⁻¹, h, inv_inv g⟩
        · exact Or.inl (by rw [show g = y by simpa using (congrArg Inv.inv heq).symm]; exact hy)
    have hTsym_card : Tsym.card ≤ 4 * m + 2 := by
      have h1 : Tsym.card ≤ T.card + (T.image Inv.inv).card := Finset.card_union_le _ _
      have h2 : (T.image Inv.inv).card ≤ T.card := Finset.card_image_le
      have h3 : A.card ≤ m := by simpa using Finset.card_le_univ A
      omega
    refine ⟨Tsym, hTsym_ne, hTsym_inv, hTsym_card, ?_⟩
    refine finsetHasBias_of_symmetric_rayleigh Tsym hTsym_ne hTsym_inv hb_pos fun f hf => ?_
    -- Show `|∑ t ∈ T, ⟨L_t f, f⟩| ≤ √(3/4) * |T| * ‖f‖²`.
    have hT_bound : |∑ t ∈ T, innerProd (regAction t f) f| ≤
        Real.sqrt (3 / 4) * (T.card : ℝ) * normSq f := by
      have hsumT : ∑ t ∈ T, innerProd (regAction t f) f =
          2 * ∑ i ∈ A, innerProd (regAction (x i) (fun z => (f z + regAction (S i) f z) / 2)) f := by
        rw [Finset.sum_union hdisj, Finset.sum_image hT₁_inj, Finset.sum_image hT₂_inj,
          ← Finset.sum_add_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hlin : ∀ z : G,
            regAction (x i) (fun w => (f w + regAction (S i) f w) / 2) z =
              (regAction (x i) f z + regAction (x i * S i) f z) / 2 := by
          intro z
          simp [regAction, mul_inv_rev, mul_assoc]
        simp_rw [innerProd, hlin]
        calc
          ∑ z : G, regAction (x i) f z * f z + ∑ z : G, regAction (x i * S i) f z * f z
              = ∑ z : G, (regAction (x i) f z * f z + regAction (x i * S i) f z * f z) :=
                (Finset.sum_add_distrib).symm
          _ = 2 * ∑ z : G, ((regAction (x i) f z + regAction (x i * S i) f z) / 2) * f z := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun z _ => ?_; ring
      -- Bound each term by Cauchy–Schwarz + unitarity of `regAction (x i)`.
      let r : Fin m → ℝ := fun i =>
        Real.sqrt (normSq (fun z => (f z + regAction (S i) f z) / 2))
      have hterm : ∀ i ∈ A,
          |innerProd (regAction (x i) (fun z => (f z + regAction (S i) f z) / 2)) f| ≤
            r i * Real.sqrt (normSq f) := by
        intro i _
        have hcs := innerProd_sq_le
          (regAction (x i) (fun z => (f z + regAction (S i) f z) / 2)) f
        rw [regAction_normSq] at hcs
        have hprod : (r i * Real.sqrt (normSq f)) ^ 2 =
            normSq (fun z => (f z + regAction (S i) f z) / 2) * normSq f := by
          rw [mul_pow, Real.sq_sqrt (normSq_nonneg _), Real.sq_sqrt (normSq_nonneg _)]
        rw [← hprod] at hcs
        have hnn : 0 ≤ r i * Real.sqrt (normSq f) := by positivity
        rw [abs_le]
        constructor <;> nlinarith
      have hsum_abs : |∑ i ∈ A, innerProd (regAction (x i)
            (fun z => (f z + regAction (S i) f z) / 2)) f| ≤
          (∑ i ∈ A, r i) * Real.sqrt (normSq f) := by
        calc
          |∑ i ∈ A, innerProd (regAction (x i) (fun z => (f z + regAction (S i) f z) / 2)) f|
              ≤ ∑ i ∈ A, |innerProd (regAction (x i)
                  (fun z => (f z + regAction (S i) f z) / 2)) f| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ i ∈ A, r i * Real.sqrt (normSq f) := Finset.sum_le_sum hterm
          _ = (∑ i ∈ A, r i) * Real.sqrt (normSq f) := (Finset.sum_mul _ _ _).symm
      -- Cauchy–Schwarz on `∑_{i ∈ A} r i`: `(∑ r i)^2 ≤ |A| * ∑ (r i)^2`.
      have hcsA : (∑ i ∈ A, r i) ^ 2 ≤ (A.card : ℝ) * ∑ i ∈ A, (r i) ^ 2 := by
        have hnn : 0 ≤ ∑ i ∈ A, ∑ j ∈ A, (r i - r j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hexp : ∑ i ∈ A, ∑ j ∈ A, (r i - r j) ^ 2 =
            2 * ((A.card : ℝ) * ∑ i ∈ A, (r i) ^ 2 - (∑ i ∈ A, r i) ^ 2) := by
          calc
            ∑ i ∈ A, ∑ j ∈ A, (r i - r j) ^ 2
                = ∑ i ∈ A, ∑ j ∈ A, ((r i) ^ 2 - 2 * (r i * r j) + (r j) ^ 2) := by
                  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_; ring
            _ = (∑ i ∈ A, ∑ _j ∈ A, (r i) ^ 2) - 2 * (∑ i ∈ A, ∑ j ∈ A, r i * r j) +
                (∑ _i ∈ A, ∑ j ∈ A, (r j) ^ 2) := by
                  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
            _ = (A.card : ℝ) * ∑ i ∈ A, (r i) ^ 2 - 2 * (∑ i ∈ A, r i) ^ 2 +
                (A.card : ℝ) * ∑ j ∈ A, (r j) ^ 2 := by
                  simp only [Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
            _ = _ := by ring
        linarith
      have hskip := skip_identities_pair_mean_bound hS hf A hAne
        (fun i hi => by
          by_contra hne
          exact hi (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩))
      have hApos : (0 : ℝ) < (A.card : ℝ) := Nat.cast_pos.mpr hAne.card_pos
      have hr_sq : ∑ i ∈ A, (r i) ^ 2 =
          ∑ i ∈ A, normSq (fun z => (f z + regAction (S i) f z) / 2) :=
        Finset.sum_congr rfl fun i _ => Real.sq_sqrt (normSq_nonneg _)
      have hsum_r_sq : (∑ i ∈ A, r i) ^ 2 ≤ (3 / 4 : ℝ) * (A.card : ℝ) ^ 2 * normSq f := by
        have h1 : ∑ i ∈ A, (r i) ^ 2 ≤ (3 / 4 : ℝ) * normSq f * (A.card : ℝ) := by
          rw [hr_sq]; exact (div_le_iff₀ hApos).mp hskip
        have h2 := mul_le_mul_of_nonneg_left h1 hApos.le
        nlinarith
      have hsum_r : ∑ i ∈ A, r i ≤ Real.sqrt (3 / 4) * (A.card : ℝ) * Real.sqrt (normSq f) := by
        have hnn_lhs : 0 ≤ ∑ i ∈ A, r i := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
        have hnn_rhs : 0 ≤ Real.sqrt (3 / 4) * (A.card : ℝ) * Real.sqrt (normSq f) := by positivity
        have hsq_rhs : (Real.sqrt (3 / 4) * (A.card : ℝ) * Real.sqrt (normSq f)) ^ 2 =
            (3 / 4 : ℝ) * (A.card : ℝ) ^ 2 * normSq f := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (normSq_nonneg _)]
        nlinarith
      rw [hsumT, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2), hTcard]
      push_cast
      have hsqf : Real.sqrt (normSq f) * Real.sqrt (normSq f) = normSq f :=
        Real.mul_self_sqrt (normSq_nonneg _)
      calc
        2 * |∑ i ∈ A, innerProd (regAction (x i) (fun z => (f z + regAction (S i) f z) / 2)) f|
            ≤ 2 * ((∑ i ∈ A, r i) * Real.sqrt (normSq f)) := by linarith
        _ ≤ 2 * ((Real.sqrt (3 / 4) * (A.card : ℝ) * Real.sqrt (normSq f)) *
              Real.sqrt (normSq f)) := by
            gcongr
        _ = Real.sqrt (3 / 4) * (2 * (A.card : ℝ)) * (Real.sqrt (normSq f) * Real.sqrt (normSq f)) := by
            ring
        _ = Real.sqrt (3 / 4) * (2 * (A.card : ℝ)) * normSq f := by rw [hsqf]
    have hsqrt_le : Real.sqrt (3 / 4) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    exact finset_union_inv_two_sided_gap T (Real.sqrt_nonneg _) hsqrt_le hT_bound

/-- Equivalence between `FinsetHasBias S b` and `HasBias` on the enumeration of `S`,
plus the nonconstant complex eigenvalue bound for a `Finset G` (`README.md`). -/
theorem finset_eigenvalue_le_of_finsetHasBias [DecidableEq G]
    {S : Finset G} {b : ℝ} (hS : FinsetHasBias S b)
    (f : G → ℂ) (hnonconst : ∃ x y : G, f x ≠ f y)
    (μ : ℂ) (heig : cayleyAvgFinsetC S f = fun x => μ * f x) :
    ‖μ‖ ≤ b := by
  let e : Fin S.card ≃ {s : G // s ∈ S} := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
  let Slist : Fin S.card → G := fun i => (e i).1
  have hlist_eq : ∀ g : G → ℝ, cayleyAvg Slist g = cayleyAvgFinset S g := by
    intro g
    ext x
    unfold cayleyAvg cayleyAvgFinset Slist
    congr 1
    rw [Fintype.sum_equiv e (fun i => regAction (e i).1 g x)
      (fun s : {s : G // s ∈ S} => regAction s.1 g x) (fun _ => rfl)]
    exact Finset.sum_coe_sort S (fun s => regAction s g x)
  have hlist_eqC : ∀ g : G → ℂ, cayleyAvgC Slist g = cayleyAvgFinsetC S g := by
    intro g
    ext x
    unfold cayleyAvgC cayleyAvgFinsetC Slist
    congr 1
    rw [Fintype.sum_equiv e (fun i => g ((e i).1⁻¹ * x))
      (fun s : {s : G // s ∈ S} => g (s.1⁻¹ * x)) (fun _ => rfl)]
    exact Finset.sum_coe_sort S (fun s => g (s⁻¹ * x))
  have hbias : HasBias Slist b :=
    ⟨hS.1.card_pos, hS.2.1, fun g hg => by rw [hlist_eq]; exact hS.2.2 g hg⟩
  exact eigenvalue_le_of_hasBias hbias f hnonconst μ (by rw [hlist_eqC]; exact heig)

end RepetitionsAndTwoSidedGap

end PermExpanders
