import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Card
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Bias bounds and the cost of grouping levels

For finite groups this file controls regular averaging, passage to inverses,
a normal extension, and the cost of removing repeated elements. It proves
the linear recurrence for positive recursive sizes and a generator lower
bound for elementary abelian groups. It does not construct the full lists.
-/

namespace PermutationGroupExpanders

open scoped BigOperators

section RegularRepresentation

variable {G : Type*} [Group G] [Fintype G]

/-- Left regular action of `g ∈ G` on real-valued functions `G → ℝ`. -/
def regAction (g : G) (f : G → ℝ) : G → ℝ :=
  fun x => f (g⁻¹ * x)

/-- Standard unnormalized `L²` inner product on `G → ℝ`. -/
def innerProd (f h : G → ℝ) : ℝ :=
  ∑ x : G, f x * h x

/-- Squared `L²` norm on `G → ℝ`. -/
def normSq (f : G → ℝ) : ℝ :=
  innerProd f f

/-- Functions orthogonal to constants (`L²₀(G)`). -/
def IsZeroMean (f : G → ℝ) : Prop :=
  ∑ x : G, f x = 0

/-- Normalized Cayley averaging operator for a finite list `S : Fin m → G`. -/
noncomputable def cayleyAvg {m : ℕ} (S : Fin m → G) (f : G → ℝ) : G → ℝ :=
  fun x => (∑ i : Fin m, regAction (S i) f x) / (m : ℝ)

/-- Spectral bias bound `b` on `L²₀(G)` for a nonempty generating list `S`. -/
def HasBias {m : ℕ} (S : Fin m → G) (b : ℝ) : Prop :=
  0 < m ∧ 0 ≤ b ∧ ∀ f : G → ℝ, IsZeroMean f → normSq (cayleyAvg S f) ≤ b ^ 2 * normSq f

/-- A good list has bias at most `1/2`. -/
def IsGoodList {m : ℕ} (S : Fin m → G) : Prop :=
  HasBias S (1 / 2)

omit [Group G] in
lemma normSq_eq_sum_sq (f : G → ℝ) : normSq f = ∑ x : G, (f x) ^ 2 := by
  simp [normSq, innerProd, sq]

omit [Group G] in
lemma normSq_nonneg (f : G → ℝ) : 0 ≤ normSq f := by
  rw [normSq_eq_sum_sq]
  exact Finset.sum_nonneg fun _ _ => sq_nonneg _

omit [Group G] in
lemma normSq_eq_zero_iff (f : G → ℝ) : normSq f = 0 ↔ ∀ x : G, f x = 0 := by
  rw [normSq_eq_sum_sq, Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)]
  simp

omit [Group G] in
lemma innerProd_comm (f h : G → ℝ) : innerProd f h = innerProd h f := by
  simp [innerProd, mul_comm]

omit [Group G] in
lemma innerProd_add_left (f₁ f₂ h : G → ℝ) :
    innerProd (fun x => f₁ x + f₂ x) h = innerProd f₁ h + innerProd f₂ h := by
  simp [innerProd, add_mul, Finset.sum_add_distrib]

omit [Group G] in
lemma innerProd_add_right (f h₁ h₂ : G → ℝ) :
    innerProd f (fun x => h₁ x + h₂ x) = innerProd f h₁ + innerProd f h₂ := by
  simp [innerProd, mul_add, Finset.sum_add_distrib]

omit [Group G] in
lemma innerProd_sub_right (f h₁ h₂ : G → ℝ) :
    innerProd f (fun x => h₁ x - h₂ x) = innerProd f h₁ - innerProd f h₂ := by
  simp [innerProd, mul_sub, Finset.sum_sub_distrib]

omit [Group G] in
lemma normSq_add (f h : G → ℝ) :
    normSq (fun x => f x + h x) = normSq f + 2 * innerProd f h + normSq h := by
  simp only [normSq, innerProd]
  calc
    ∑ x : G, (f x + h x) * (f x + h x)
        = ∑ x : G, (f x * f x + 2 * (f x * h x) + h x * h x) := by
          refine Finset.sum_congr rfl fun x _ => ?_; ring
    _ = (∑ x : G, f x * f x) + 2 * (∑ x : G, f x * h x) + ∑ x : G, h x * h x := by
          simp [Finset.sum_add_distrib, Finset.mul_sum]

omit [Group G] in
/-- Cauchy-Schwarz inequality on `G → ℝ`. -/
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
                refine Finset.sum_congr rfl fun x _ => ?_; ring
          _ = _ := by
                simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.mul_sum]
      rw [h1]
      change (innerProd f h) ^ 2 * normSq f - 2 * innerProd f h * normSq f * innerProd f h +
          (normSq f) ^ 2 * normSq h = _
      ring
    rw [hexpand] at hnonneg
    nlinarith

omit [Group G] in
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

omit [Group G] in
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
            refine Finset.sum_congr rfl fun x _ => ?_; ring
      _ = (∑ x : G, (u x * u x + 2 * (u x * v x) + v x * v x)) / 4 := by
            rw [Finset.sum_div]
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hip : innerProd u v ≤ a * b * R :=
    (le_abs_self _).trans (abs_innerProd_le_of_normSq ha hb hR hu hv)
  rw [hscale]
  nlinarith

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
  exact (Fintype.sum_equiv (Equiv.mulLeft g⁻¹) _ f (fun _ => rfl)).trans hf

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
          simp only [cayleyAvg, div_pow, ← Finset.sum_div]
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
  · rw [hg0]; exact mul_nonneg (sq_nonneg _) (normSq_nonneg _)
  · have hg_pos : 0 < normSq g := lt_of_le_of_ne (normSq_nonneg g) (Ne.symm hg0)
    nlinarith

/-- Appending inverses to a list preserves any spectral bias bound (`tools.md`). -/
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

/-- **Theorem (`tools.md` §1):** Any list in a finite group with spectral bias `< 1`
generates the entire group. -/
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

end RegularRepresentation

section GapAmplification

/-- **Derandomized squaring contraction inequality (`tools.md`):**
For expander parameter `τ ∈ [0, 1]` and mean norms `x, y ∈ [0, b]` (`b ≤ 1`),
`x * y + τ * √(1 - x²) * √(1 - y²) ≤ τ + (1 - τ) * (x² + y²) / 2 ≤ τ + (1 - τ) * b²`. -/
theorem amplification_step_bound {τ x y b : ℝ}
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1)
    (hx0 : 0 ≤ x) (hxb : x ≤ b) (hy0 : 0 ≤ y) (hyb : y ≤ b) (hb1 : b ≤ 1) :
    x * y + τ * Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤
      τ + (1 - τ) * ((x ^ 2 + y ^ 2) / 2) ∧
    τ + (1 - τ) * ((x ^ 2 + y ^ 2) / 2) ≤ τ + (1 - τ) * b ^ 2 := by
  have hx1 : x ^ 2 ≤ 1 := by nlinarith
  have hy1 : y ^ 2 ≤ 1 := by nlinarith
  have hxy : x * y ≤ (x ^ 2 + y ^ 2) / 2 := by nlinarith [sq_nonneg (x - y)]
  have hsq : Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) ≤
      ((1 - x ^ 2) + (1 - y ^ 2)) / 2 := by
    have hdiff := sq_nonneg (Real.sqrt (1 - x ^ 2) - Real.sqrt (1 - y ^ 2))
    rw [sub_sq, Real.sq_sqrt (by linarith), Real.sq_sqrt (by linarith)] at hdiff
    linarith
  constructor
  · nlinarith
  · have hxb2 : x ^ 2 ≤ b ^ 2 := by nlinarith
    have hyb2 : y ^ 2 ≤ b ^ 2 := by nlinarith
    nlinarith

/-- **Gap growth factor (`tools.md`):** With `τ = 1/10` and `b > 1/2`, one round
multiplies the spectral gap `1 - b` by at least `27 / 20`. -/
theorem amplification_gap_growth {b : ℝ} (hb_low : 1 / 2 < b) (hb_hi : b ≤ 1) :
    1 - ((1 / 10 : ℝ) + (1 - 1 / 10) * b ^ 2) ≥ (27 / 20 : ℝ) * (1 - b) := by
  nlinarith

end GapAmplification

section NormalExtension

variable {G : Type*} [Group G] [Fintype G]

/-- Orthogonal projection onto `N`-invariant functions on `G`. -/
noncomputable def projInv (N : Subgroup G) [Fintype N] (f : G → ℝ) : G → ℝ :=
  fun x => (∑ n : N, f ((n : G) * x)) / (Fintype.card N : ℝ)

/-- Orthogonal projection onto functions with zero mean on every `N`-coset. -/
noncomputable def projPerp (N : Subgroup G) [Fintype N] (f : G → ℝ) : G → ℝ :=
  fun x => f x - projInv N f x

omit [Fintype G] in
lemma projInv_mul_left (N : Subgroup G) [Fintype N] (f : G → ℝ) (n₀ : N) (x : G) :
    projInv N f ((n₀ : G) * x) = projInv N f x := by
  unfold projInv
  congr 1
  refine Fintype.sum_equiv (Equiv.mulRight n₀) _ _ fun n => ?_
  simp [mul_assoc]

omit [Fintype G] in
lemma projInv_mul_right (N : Subgroup G) [hN : N.Normal] [Fintype N]
    (f : G → ℝ) (x : G) (n₀ : N) :
    projInv N f (x * (n₀ : G)) = projInv N f x := by
  have hconj : x * (n₀ : G) * x⁻¹ ∈ N := hN.conj_mem n₀ n₀.2 x
  have heq : x * (n₀ : G) = (⟨x * (n₀ : G) * x⁻¹, hconj⟩ : N) * x := by
    simp [mul_assoc]
  rw [heq, projInv_mul_left]

omit [Fintype G] in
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

omit [Fintype G] in
lemma projInv_cayleyAvg_comm (N : Subgroup G) [N.Normal] [Fintype N]
    {m : ℕ} (S : Fin m → G) (f : G → ℝ) :
    cayleyAvg S (projInv N f) = projInv N (cayleyAvg S f) := by
  ext x
  unfold cayleyAvg
  have h1 : ∀ i : Fin m, regAction (S i) (projInv N f) x = projInv N (regAction (S i) f) x :=
    fun i => congrFun (projInv_regAction_comm N (S i) f) x
  simp only [h1]
  simp only [projInv, ← Finset.sum_div]
  rw [Finset.sum_comm]
  ring

omit [Fintype G] in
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

lemma innerProd_projInv_left (N : Subgroup G) [Fintype N] (f h : G → ℝ) :
    innerProd (projInv N f) h = innerProd (projInv N f) (projInv N h) := by
  have hcard_pos : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  have hcard_ne : (Fintype.card N : ℝ) ≠ 0 := ne_of_gt hcard_pos
  have hstep : ∀ n : N,
      innerProd (projInv N f) h = ∑ x : G, projInv N f x * h ((n : G) * x) := by
    intro n
    unfold innerProd
    symm
    exact Fintype.sum_equiv (Equiv.mulLeft (n : G)) _ _ fun x => by
      change projInv N f x * h (n * x) = projInv N f (n * x) * h (n * x)
      rw [projInv_mul_left]
  calc
    innerProd (projInv N f) h
        = (∑ _n : N, innerProd (projInv N f) h) / (Fintype.card N : ℝ) := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          field_simp
    _ = (∑ n : N, ∑ x : G, projInv N f x * h ((n : G) * x)) / (Fintype.card N : ℝ) := by
          congr 1; exact Finset.sum_congr rfl fun n _ => hstep n
    _ = ∑ x : G, projInv N f x * ((∑ n : N, h ((n : G) * x)) / (Fintype.card N : ℝ)) := by
          rw [Finset.sum_comm, Finset.sum_div]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, mul_div_assoc]
    _ = innerProd (projInv N f) (projInv N h) := rfl

lemma innerProd_projInv_projPerp (N : Subgroup G) [Fintype N] (f h : G → ℝ) :
    innerProd (projInv N f) (projPerp N h) = 0 := by
  unfold projPerp
  rw [innerProd_sub_right, innerProd_projInv_left, sub_self]

lemma normSq_projInv_add_projPerp (N : Subgroup G) [Fintype N] (f : G → ℝ) :
    normSq f = normSq (projInv N f) + normSq (projPerp N f) := by
  have hf : f = fun x => projInv N f x + projPerp N f x := by
    ext x; simp [projPerp]
  conv_lhs => rw [hf]
  rw [normSq_add, innerProd_projInv_projPerp]
  ring

omit [Fintype G] in
lemma cayleyAvg_normal_on_projInv (N : Subgroup G) [Fintype N]
    {m : ℕ} (hm : 0 < m) (S₁ : Fin m → N) (f : G → ℝ) :
    cayleyAvg (fun i => (S₁ i : G)) (projInv N f) = projInv N f := by
  ext x
  unfold cayleyAvg regAction
  have hterm : ∀ i : Fin m, projInv N f ((S₁ i : G)⁻¹ * x) = projInv N f x := by
    intro i
    simpa using projInv_mul_left N f (S₁ i)⁻¹ x
  simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp

lemma cayleyAvg_normal_on_projPerp (N : Subgroup G) [Fintype N]
    {m : ℕ} {S₁ : Fin m → N} {b₁ : ℝ} (hS₁ : HasBias S₁ b₁) (f : G → ℝ) :
    normSq (cayleyAvg (fun i => (S₁ i : G)) (projPerp N f)) ≤
      b₁ ^ 2 * normSq (projPerp N f) := by
  rcases hS₁ with ⟨_, _, hbound⟩
  have hcoset : ∀ x : G,
      ∑ n : N, (cayleyAvg (fun i => (S₁ i : G)) (projPerp N f) ((n : G) * x)) ^ 2 ≤
        b₁ ^ 2 * ∑ n : N, (projPerp N f ((n : G) * x)) ^ 2 := by
    intro x
    let gx : N → ℝ := fun n => projPerp N f ((n : G) * x)
    have hgx_zm : IsZeroMean gx := by
      unfold IsZeroMean gx projPerp
      rw [Finset.sum_sub_distrib]
      have hconst : ∑ n : N, projInv N f ((n : G) * x) =
          (Fintype.card N : ℝ) * projInv N f x := by
        simp [projInv_mul_left, Finset.sum_const, nsmul_eq_mul]
      rw [hconst, projInv]
      have hcard_ne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      field_simp
      ring
    have hgx_avg : ∀ n : N,
        cayleyAvg S₁ gx n = cayleyAvg (fun i => (S₁ i : G)) (projPerp N f) ((n : G) * x) := by
      intro n
      simp [cayleyAvg, regAction, gx, mul_assoc]
    have hb := hbound gx hgx_zm
    simpa [normSq_eq_sum_sq, hgx_avg, gx] using hb
  have hsum :
      ∑ x : G, ∑ n : N, (cayleyAvg (fun i => (S₁ i : G)) (projPerp N f) ((n : G) * x)) ^ 2 ≤
        b₁ ^ 2 * ∑ x : G, ∑ n : N, (projPerp N f ((n : G) * x)) ^ 2 := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hcoset x
  have hdouble : ∀ F : G → ℝ, ∑ x : G, ∑ n : N, F ((n : G) * x) = (Fintype.card N : ℝ) * ∑ x : G, F x := by
    intro F
    rw [Finset.sum_comm]
    have hinner : ∀ n : N, ∑ x : G, F ((n : G) * x) = ∑ x : G, F x := fun n =>
      Fintype.sum_equiv (Equiv.mulLeft (n : G)) _ _ (fun _ => rfl)
    simp [hinner, Finset.sum_const, nsmul_eq_mul]
  rw [hdouble (fun x => (cayleyAvg (fun i => (S₁ i : G)) (projPerp N f) x) ^ 2),
    hdouble (fun x => (projPerp N f x) ^ 2)] at hsum
  simp only [normSq_eq_sum_sq]
  have hcard_pos : (0 : ℝ) < (Fintype.card N : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
  nlinarith

lemma sum_quotient_eq (N : Subgroup G) [Fintype N] [Fintype (G ⧸ N)]
    (F : G ⧸ N → ℝ) :
    ∑ x : G, F (QuotientGroup.mk x) = (Fintype.card N : ℝ) * ∑ q : G ⧸ N, F q := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun x : G => (QuotientGroup.mk x : G ⧸ N))
    (t := Finset.univ) (fun _ _ => Finset.mem_univ _)]
  rw [Finset.mul_sum]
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
  let qf : G ⧸ N → ℝ :=
    fun X => Quotient.liftOn' X (projInv N f) (fun a b hab => by
      have hmem : a⁻¹ * b ∈ N := QuotientGroup.leftRel_apply.mp hab
      have hba : b = a * (⟨a⁻¹ * b, hmem⟩ : N) := by simp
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
        exact (Fintype.sum_equiv (Equiv.mulLeft (n : G)) _ f (fun _ => rfl)).trans hf
      simp [hinner]
    simp only [hqf_mk] at h1
    nlinarith
  have havg_mk : ∀ x : G,
      cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf (QuotientGroup.mk x) =
        cayleyAvg S₂ (projInv N f) x := by
    intro x
    simp only [cayleyAvg, regAction]
    congr 1
  have hq_bound := hbound qf hqf_zm
  have hL : normSq (cayleyAvg S₂ (projInv N f)) =
      (Fintype.card N : ℝ) * normSq (cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf) := by
    simp only [normSq_eq_sum_sq]
    have := sum_quotient_eq N (fun q => (cayleyAvg (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) qf q) ^ 2)
    simpa [havg_mk] using this
  have hR : normSq (projInv N f) = (Fintype.card N : ℝ) * normSq qf := by
    simp only [normSq_eq_sum_sq]
    have := sum_quotient_eq N (fun q => (qf q) ^ 2)
    simpa [hqf_mk] using this
  rw [hL, hR]
  nlinarith

/-- **Theorem (`tools.md` §2, Normal Extension Principle):**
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
      rw [cayleyAvg_normal_on_projInv N hm S₁ f]; simp
    have h2 := cayleyAvg_quotient_on_projInv N hS₂ hf
    exact normSq_avg_two_le (by norm_num) hb₂ (normSq_nonneg _) h1 h2
  have hPerp : normSq (cayleyAvg S (projPerp N f)) ≤ ((1 + b₁) / 2) ^ 2 * normSq (projPerp N f) := by
    rw [havg_split]
    have h1 := cayleyAvg_normal_on_projPerp N hS₁ f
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

/-- Corollary (`tools.md` §2): Combining lists of bias `≤ 3/4` for `N ◁ G` and `G ⧸ N`
gives bias at most `7/8` on `G`. -/
theorem normal_extension_seven_eighths (N : Subgroup G) [N.Normal] [Fintype N] [Fintype (G ⧸ N)]
    {m : ℕ} {S₁ : Fin m → N} {S₂ : Fin m → G}
    (hS₁ : HasBias S₁ (3 / 4))
    (hS₂ : HasBias (fun i => (QuotientGroup.mk (S₂ i) : G ⧸ N)) (3 / 4)) :
    HasBias (fun i : Fin (m + m) =>
      if h : i.1 < m then (S₁ ⟨i.1, h⟩ : G) else S₂ ⟨i.1 - m, by omega⟩) (7 / 8) := by
  have h := normal_extension_bias N hS₁ hS₂
  have hmax : max ((1 + (3 / 4 : ℝ)) / 2) ((1 + (3 / 4 : ℝ)) / 2) = 7 / 8 := by norm_num
  simpa only [hmax] using h

end NormalExtension

section RepetitionsAndTwoSidedGap

variable {G : Type*} [Group G] [Fintype G]

/-- **Pair-mean squared bound (`README.md` §"Repetitions and the two-sided spectral bound"):**
For a list `S` with bias `≤ b` (in particular `b = 1/2`), the mean of `‖(f + ρ(sᵢ) f)/2‖²`
over `i` is at most `((1 + b) / 2) * ‖f‖²` (which is `(3 / 4) * ‖f‖²` for `b = 1/2`). -/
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

/-- **Skipping identities preserves the pair-mean bound (`README.md`):**
Since identity entries contribute `‖f‖²`, removing them can only decrease the mean square
below `(3/4) * ‖f‖²`. -/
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

/-- **Two-sided spectral bound for `S = T ∪ T⁻¹` (`README.md`):**
For any nonempty finite set `T ⊆ G` with mean inner-product bias `≤ b` (`0 ≤ b ≤ 1`),
the genuine symmetric set `S = T ∪ T⁻¹` has two-sided spectral bound `≤ (1 + b) / 2`
(i.e. gap at least `(1 - b) / 2` on both sides). -/
theorem finset_union_inv_two_sided_gap [DecidableEq G]
    (T : Finset G) (_hT : T.Nonempty) {b : ℝ} (_hb0 : 0 ≤ b) (hb1 : b ≤ 1)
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
    linarith only [h1, hT_le,
      mul_le_mul_of_nonneg_right hScard_le (mul_nonneg (sub_nonneg.mpr hb1) hnf)]
  have hlower : -(((1 + b) / 2) * (S.card : ℝ) * normSq f) ≤ ∑ s ∈ S, innerProd (regAction s f) f := by
    have h1 : ∑ t ∈ T, (normSq f + innerProd (regAction t f) f) ≤
        ∑ s ∈ S, (normSq f + innerProd (regAction s f) f) :=
      Finset.sum_le_sum_of_subset_of_nonneg hT_sub (fun s _ _ => hterm_pos s)
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib,
      Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at h1
    have hT_ge := (abs_le.mp hTbound).1
    have hnf := normSq_nonneg f
    linarith only [h1, hT_ge,
      mul_le_mul_of_nonneg_right hScard_le (mul_nonneg (sub_nonneg.mpr hb1) hnf)]
  exact abs_le.mpr ⟨hlower, hupper⟩

end RepetitionsAndTwoSidedGap

section LinearRecurrence

/-- **Balanced level-grouping linear recurrence (`README.md`):**
If `2^a ≥ 2 C` and each stage `n ≥ 1` either terminates with cost `≤ B n` or recurses on
`1 ≤ n' ≤ n / 2^a` with `T(n) ≤ C B n + C T(n')`, then `T(n) ≤ 2 C B n` for all `n ≥ 1`. -/
theorem balanced_level_recurrence {C B a : ℕ} (hC : 1 ≤ C) (ha : 2 * C ≤ 2 ^ a)
    {T : ℕ → ℕ}
    (hstep : ∀ n : ℕ, 1 ≤ n →
      T n ≤ B * n ∨ ∃ n' : ℕ, 1 ≤ n' ∧ n' < n ∧ n' ≤ n / 2 ^ a ∧ T n ≤ C * B * n + C * T n') :
    ∀ n : ℕ, 1 ≤ n → T n ≤ 2 * C * B * n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    rcases hstep n hn with hbase | ⟨n', hpos, hlt, hdiv, hrec⟩
    · calc
        T n ≤ B * n := hbase
        _ = 1 * (B * n) := by ring
        _ ≤ (2 * C) * (B * n) := Nat.mul_le_mul_right _ (by omega)
        _ = 2 * C * B * n := by ring
    · have hih : T n' ≤ 2 * C * B * n' := ih n' hlt hpos
      have hmul_div : 2 * C * n' ≤ n := by
        calc
          2 * C * n' ≤ 2 ^ a * n' := Nat.mul_le_mul_right n' ha
          _ ≤ 2 ^ a * (n / 2 ^ a) := Nat.mul_le_mul_left _ hdiv
          _ ≤ n := Nat.mul_div_le n (2 ^ a)
      calc
        T n ≤ C * B * n + C * T n' := hrec
        _ ≤ C * B * n + C * (2 * C * B * n') := Nat.add_le_add_left (Nat.mul_le_mul_left C hih) _
        _ = C * B * n + C * B * (2 * C * n') := by ring
        _ ≤ C * B * n + C * B * n := Nat.add_le_add_left (Nat.mul_le_mul_left (C * B) hmul_div) _
        _ = 2 * C * B * n := by ring

end LinearRecurrence

section SharpnessLowerBound

/-- **Lower bound (`README.md`):** An elementary abelian 2-group `(ℤ/2ℤ)^k`
(realized inside `Sym(n)` via `k = ⌊n/2⌋` disjoint swaps) requires at least `k` generators. -/
theorem elementary_abelian_min_generators {k : ℕ} (S : Finset (Fin k → ZMod 2))
    (hgen : AddSubgroup.closure (S : Set (Fin k → ZMod 2)) = ⊤) :
    k ≤ S.card := by
  classical
  let φ : Finset S → (Fin k → ZMod 2) := fun A => ∑ s ∈ A, (s : Fin k → ZMod 2)
  have hsurj : Function.Surjective φ := by
    intro x
    have hx : x ∈ AddSubgroup.closure (S : Set (Fin k → ZMod 2)) := by rw [hgen]; trivial
    refine AddSubgroup.closure_induction
      (p := fun y _ => ∃ A : Finset S, φ A = y) ?_ ?_ ?_ ?_ hx
    · intro y hy
      refine ⟨{⟨y, hy⟩}, ?_⟩
      simp [φ]
    · exact ⟨∅, by simp [φ]⟩
    · rintro y z _ _ ⟨A, rfl⟩ ⟨B, rfl⟩
      refine ⟨symmDiff A B, ?_⟩
      have hchar : ∀ v : Fin k → ZMod 2, v + v = 0 := fun v => by
        ext i; exact CharTwo.add_self_eq_zero (v i)
      have hsd : φ A + φ B = φ (symmDiff A B) := by
        have h1 : φ A = φ (A \ B) + φ (A ∩ B) := by
          simp only [φ]
          rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
        have h2 : φ B = φ (B \ A) + φ (A ∩ B) := by
          simp only [φ]
          rw [Finset.inter_comm, ← Finset.sum_union (Finset.disjoint_sdiff_inter _ _),
            Finset.sdiff_union_inter]
        have h3 : φ (symmDiff A B) = φ (A \ B) + φ (B \ A) := by
          simp only [φ, symmDiff_def, Finset.sup_eq_union]
          apply Finset.sum_union
          exact Finset.disjoint_left.mpr fun _ ha hb =>
            (Finset.mem_sdiff.mp ha).2 (Finset.mem_sdiff.mp hb).1
        rw [h1, h2, h3]
        calc
          φ (A \ B) + φ (A ∩ B) + (φ (B \ A) + φ (A ∩ B))
              = φ (A \ B) + φ (B \ A) + (φ (A ∩ B) + φ (A ∩ B)) := by abel
          _ = φ (A \ B) + φ (B \ A) := by rw [hchar, add_zero]
      exact hsd.symm
    · rintro y _ ⟨A, rfl⟩
      refine ⟨A, ?_⟩
      ext i
      exact (CharTwo.neg_eq _).symm
  have hcard := Fintype.card_le_of_surjective φ hsurj
  simp only [Fintype.card_pi, Finset.card_univ, Fintype.card_fin, ZMod.card, Finset.prod_const,
    Fintype.card_finset, Fintype.card_coe] at hcard
  exact (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp hcard

end SharpnessLowerBound

end PermutationGroupExpanders
