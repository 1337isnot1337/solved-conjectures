import Conjectures.PropertyBProb
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Finite product probability

Additions to `Conjectures.PropertyBProb`: functions of one coordinate, products of probability
spaces, a variance bound and a bounded difference inequality.
-/

namespace StrongColorability

open Finset PropertyB

section Basic
variable {V α : Type} [Fintype V] [DecidableEq V] [Fintype α] {w : V → α → ℝ}

lemma Ex_coord (hw : IsProb w) (v : V) (g : α → ℝ) :
    Ex w (fun ω => g (ω v)) = ∑ a, w v a * g a := by
  have h := Ex_prod (w := w) fun u a => if u = v then g a else 1
  have e : (fun ω : V → α => ∏ u, if u = v then g (ω u) else 1) = fun ω => g (ω v) := by
    funext ω
    rw [prod_ite_eq' univ v fun u => g (ω u)]
    simp
  rw [e] at h
  rw [h, prod_eq_single v]
  · simp
  · intro u _ hu
    simp [hu, hw.total]
  · simp

lemma Ex_mono_supp (hw : IsProb w) {f g : (V → α) → ℝ} (h : ∀ ω, wt w ω ≠ 0 → f ω ≤ g ω) :
    Ex w f ≤ Ex w g := by
  refine sum_le_sum fun ω _ => ?_
  by_cases h0 : wt w ω = 0
  · rw [h0, zero_mul, zero_mul]
  · exact mul_le_mul_of_nonneg_left (h ω h0) (wt_nonneg hw ω)

omit [DecidableEq V] [Fintype α] in
lemma wt_ne_zero {ω : V → α} (h : wt w ω ≠ 0) (v : V) : w v (ω v) ≠ 0 :=
  fun h0 => h (prod_eq_zero (mem_univ v) h0)

lemma Ex_mul_const (c : ℝ) (f : (V → α) → ℝ) : Ex w (fun ω => f ω * c) = Ex w f * c := by
  simp only [Ex, sum_mul, mul_assoc]

/-- Resampling one coordinate does not change an expectation. -/
lemma Ex_resample (hw : IsProb w) (v : V) (g : (V → α) → ℝ) :
    Ex w (fun ω => ∑ a, w v a * g (Function.update ω v a)) = Ex w g := by
  let e : (V → α) × α → (V → α) × α := fun p => (Function.update p.1 v p.2, p.1 v)
  have inv : Function.Involutive e := by
    intro p
    refine Prod.ext ?_ ?_ <;> simp [e]
  have hwt : ∀ p : (V → α) × α, wt w (Function.update p.1 v p.2) * w v (p.1 v) =
      wt w p.1 * w v p.2 := by
    intro p
    unfold wt
    rw [← mul_prod_erase _ _ (mem_univ v), ← mul_prod_erase univ (fun u => w u (p.1 u)) (mem_univ v)]
    have : ∏ u ∈ univ.erase v, w u (Function.update p.1 v p.2 u) =
        ∏ u ∈ univ.erase v, w u (p.1 u) := prod_congr rfl fun u hu => by
      rw [Function.update_of_ne (ne_of_mem_erase hu)]
    rw [this, Function.update_self]
    ring
  calc Ex w (fun ω => ∑ a, w v a * g (Function.update ω v a))
      = ∑ p : (V → α) × α, wt w p.1 * w v p.2 * g (Function.update p.1 v p.2) := by
        rw [Fintype.sum_prod_type]
        exact sum_congr rfl fun ω _ => by rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
    _ = ∑ p : (V → α) × α, wt w p.1 * w v p.2 * g p.1 := by
        refine Fintype.sum_bijective e inv.bijective _ _ fun p => ?_
        rw [← hwt]
    _ = Ex w g := by
        rw [Fintype.sum_prod_type]
        refine sum_congr rfl fun ω _ => ?_
        calc ∑ a, wt w ω * w v a * g ω = wt w ω * g ω * ∑ a, w v a := by
              rw [mul_sum]; exact sum_congr rfl fun a _ => by ring
          _ = _ := by rw [hw.total, mul_one]

/-- The variance of a sum of independent centered terms. -/
lemma Ex_sq_sum (hw : IsProb w) (S : Finset V) (g : V → α → ℝ)
    (h0 : ∀ v ∈ S, ∑ a, w v a * g v a = 0) :
    Ex w (fun ω => (∑ v ∈ S, g v (ω v)) ^ 2) = ∑ v ∈ S, ∑ a, w v a * g v a ^ 2 := by
  have e : ∀ ω : V → α, (∑ v ∈ S, g v (ω v)) ^ 2 =
      ∑ u ∈ S, ∑ v ∈ S, g u (ω u) * g v (ω v) := fun ω => by rw [sq, sum_mul_sum]
  simp only [e, Ex_sum]
  refine sum_congr rfl fun u hu => ?_
  rw [sum_eq_single_of_mem u hu]
  · have := Ex_coord hw u fun a => g u a * g u a
    rw [this]
    exact sum_congr rfl fun a _ => by rw [sq]
  · intro v hv hne
    rw [Ex_mul_of_disjoint hw (S := {u}) (T := {v}) (f := fun ω => g u (ω u))
      (g := fun ω => g v (ω v)), Ex_coord hw u, h0 u hu, zero_mul]
    · exact fun ω ω' h => by simp only [h u (mem_singleton_self u)]
    · exact fun ω ω' h => by simp only [h v (mem_singleton_self v)]
    · simpa using hne.symm

/-! ### Bounded differences -/

lemma exp_mean_le {p : α → ℝ} (hp : ∀ a, 0 ≤ p a) (h1 : ∑ a, p a = 1) {g : α → ℝ} {B l : ℝ}
    (hl : 0 ≤ l) (hlB : l * B ≤ 1) (hg : ∀ a b, |g a - g b| ≤ B) :
    ∑ a, p a * Real.exp (l * g a) ≤ Real.exp (l ^ 2 * B ^ 2) * Real.exp (l * ∑ a, p a * g a) := by
  set m := ∑ a, p a * g a with hm
  have dev : ∀ a, |g a - m| ≤ B := by
    intro a
    have : g a - m = ∑ b, p b * (g a - g b) := by
      simp only [mul_sub, sum_sub_distrib, ← sum_mul, h1, one_mul, hm]
    rw [this]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    calc _ ≤ ∑ b, p b * B := sum_le_sum fun b _ => by
            rw [abs_mul, abs_of_nonneg (hp b)]
            exact mul_le_mul_of_nonneg_left (hg a b) (hp b)
      _ = B := by rw [← sum_mul, h1, one_mul]
  have pt : ∀ a, Real.exp (l * (g a - m)) ≤ 1 + l * (g a - m) + l ^ 2 * B ^ 2 := by
    intro a
    have h2 : |l * (g a - m)| ≤ l * B := by
      rw [abs_mul, abs_of_nonneg hl]; exact mul_le_mul_of_nonneg_left (dev a) hl
    have h3 := (abs_le.1 (Real.abs_exp_sub_one_sub_id_le (h2.trans hlB))).2
    have h4 : (l * (g a - m)) ^ 2 ≤ (l * B) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) h2 2
    nlinarith
  have e : ∀ a, p a * Real.exp (l * g a) =
      Real.exp (l * m) * (p a * Real.exp (l * (g a - m))) := fun a => by
    rw [mul_sub, Real.exp_sub]
    field_simp
  rw [sum_congr rfl fun a _ => e a, ← mul_sum, mul_comm (Real.exp (l ^ 2 * B ^ 2))]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine le_trans (sum_le_sum fun a _ => mul_le_mul_of_nonneg_left (pt a) (hp a)) ?_
  have : ∑ a, p a * (1 + l * (g a - m) + l ^ 2 * B ^ 2) = 1 + l ^ 2 * B ^ 2 := by
    have h5 : ∀ a, p a * (1 + l * (g a - m) + l ^ 2 * B ^ 2) =
        (1 - l * m + l ^ 2 * B ^ 2) * p a + l * (p a * g a) := fun a => by ring
    rw [sum_congr rfl fun a _ => h5 a, sum_add_distrib, ← mul_sum, ← mul_sum, h1, ← hm]
    ring
  rw [this]
  linarith [Real.add_one_le_exp (l ^ 2 * B ^ 2)]

lemma Ex_exp_le (hw : IsProb w) {B l : ℝ} (hl : 0 ≤ l) (hlB : l * B ≤ 1) (S : Finset V)
    {f : (V → α) → ℝ} (dep : DependsOnSet f S)
    (osc : ∀ ω v a b, |f (Function.update ω v a) - f (Function.update ω v b)| ≤ B) :
    Ex w (fun ω => Real.exp (l * f ω)) ≤ Real.exp (l * Ex w f + S.card * (l ^ 2 * B ^ 2)) := by
  induction S using Finset.induction_on generalizing f with
  | empty =>
    rcases isEmpty_or_nonempty (V → α) with h | ⟨⟨ω₀⟩⟩
    · simp only [Ex, univ_eq_empty, sum_empty]; exact (Real.exp_pos _).le
    have e : f = fun _ => f ω₀ := funext fun ω => dep ω ω₀ (by simp)
    rw [e, Ex_const hw, Ex_const hw]; simp
  | insert v S hv ih =>
    let g : (V → α) → ℝ := fun ω => ∑ a, w v a * f (Function.update ω v a)
    have gdep : DependsOnSet g S := by
      intro ω ω' h
      refine sum_congr rfl fun a _ => ?_
      congr 1
      refine dep _ _ fun u hu => ?_
      by_cases huv : u = v
      · rw [huv, Function.update_self, Function.update_self]
      · rw [Function.update_of_ne huv, Function.update_of_ne huv]
        exact h u (mem_of_mem_insert_of_ne hu huv)
    have gosc : ∀ ω u a b, |g (Function.update ω u a) - g (Function.update ω u b)| ≤ B := by
      intro ω u a b
      have : g (Function.update ω u a) - g (Function.update ω u b) =
          ∑ c, w v c * (f (Function.update (Function.update ω u a) v c) -
            f (Function.update (Function.update ω u b) v c)) := by
        simp only [g, mul_sub, sum_sub_distrib]
      rw [this]
      refine (abs_sum_le_sum_abs _ _).trans ?_
      calc _ ≤ ∑ c, w v c * B := sum_le_sum fun c _ => by
              rw [abs_mul, abs_of_nonneg (hw.nonneg v c)]
              refine mul_le_mul_of_nonneg_left ?_ (hw.nonneg v c)
              by_cases huv : u = v
              · subst huv
                rw [Function.update_idem, Function.update_idem, sub_self, abs_zero]
                exact (abs_nonneg _).trans (osc ω u a b)
              · rw [Function.update_comm huv, Function.update_comm huv]
                exact osc _ u a b
        _ = B := by rw [← sum_mul, hw.total, one_mul]
    rw [← Ex_resample hw v]
    have step : ∀ ω : V → α, ∑ a, w v a * Real.exp (l * f (Function.update ω v a)) ≤
        Real.exp (l ^ 2 * B ^ 2) * Real.exp (l * g ω) := fun ω =>
      exp_mean_le (hw.nonneg v) (hw.total v) hl hlB fun a b => osc ω v a b
    refine (Ex_mono hw step).trans ?_
    rw [Ex_const_mul]
    refine (mul_le_mul_of_nonneg_left (ih gdep gosc) (Real.exp_pos _).le).trans_eq ?_
    rw [← Real.exp_add, Ex_resample hw v f, card_insert_of_notMem hv]
    push_cast
    congr 1
    ring

/-- **Bounded differences**, lower tail. -/
theorem lower_tail (hw : IsProb w) {B l t : ℝ} (hl : 0 ≤ l) (hlB : l * B ≤ 1)
    {f : (V → α) → ℝ}
    (osc : ∀ ω v a b, |f (Function.update ω v a) - f (Function.update ω v b)| ≤ B) :
    Pr w {ω | f ω < Ex w f - t} ≤ Real.exp (Fintype.card V * (l ^ 2 * B ^ 2) - l * t) := by
  classical
  have h1 := Ex_exp_le hw hl hlB univ (f := fun ω => - f ω) (fun ω ω' h => by
    rw [funext fun v => h v (mem_univ v)]) fun ω v a b => by
      rw [neg_sub_neg, abs_sub_comm]; exact osc ω v a b
  have neg : Ex w (fun ω => - f ω) = - Ex w f := by
    simp only [Ex, mul_neg, sum_neg_distrib]
  rw [neg, card_univ] at h1
  have h2 : Pr w {ω | f ω < Ex w f - t} ≤
      Ex w fun ω => Real.exp (l * (Ex w f - t)) * Real.exp (l * (- f ω)) := by
    refine Ex_mono hw fun ω => ?_
    split_ifs with h
    · rw [← Real.exp_add]
      refine Real.one_le_exp ?_
      have h : f ω < Ex w f - t := h
      nlinarith
    · positivity
  rw [Ex_const_mul] at h2
  refine (h2.trans (mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le)).trans_eq ?_
  rw [← Real.exp_add]
  congr 1
  ring

end Basic

/-! ### Products of probability spaces -/

section Product
variable {V α β κ : Type} [Fintype V] [DecidableEq V] [Fintype α] [Fintype β] [Fintype κ]
  [DecidableEq κ]

/-- Two independent inputs at every index. -/
def pairW (w : V → α → ℝ) (u : V → β → ℝ) : V → α × β → ℝ := fun v p => w v p.1 * u v p.2

/-- A family of independent inputs at every index. -/
def piW (w : V → κ → α → ℝ) : V → (κ → α) → ℝ := fun v => wt (w v)

omit [Fintype V] [DecidableEq V] in
lemma pairW_prob {w : V → α → ℝ} {u : V → β → ℝ} (hw : IsProb w) (hu : IsProb u) :
    IsProb (pairW w u) where
  nonneg := fun v p => mul_nonneg (hw.nonneg _ _) (hu.nonneg _ _)
  total := fun v => by
    simp only [pairW, Fintype.sum_prod_type, ← mul_sum, hu.total, mul_one, hw.total]

omit [Fintype V] [DecidableEq V] in
lemma piW_prob {w : V → κ → α → ℝ} (hw : ∀ v, IsProb (w v)) : IsProb (piW w) where
  nonneg := fun v p => wt_nonneg (hw v) p
  total := fun v => by
    have := Ex_const (hw v) 1
    simp only [Ex, mul_one] at this
    exact this

lemma Ex_pairW (w : V → α → ℝ) (u : V → β → ℝ) (f : (V → α × β) → ℝ) :
    Ex (pairW w u) f = Ex w fun x => Ex u fun y => f fun v => (x v, y v) := by
  simp only [Ex, mul_sum]
  rw [← Fintype.sum_prod_type']
  refine Fintype.sum_equiv (Equiv.arrowProdEquivProdArrow V (fun _ => α) fun _ => β) _ _ fun ω => ?_
  simp only [wt, pairW, prod_mul_distrib, mul_assoc]
  rfl

lemma Ex_piW (w : V → κ → α → ℝ) (f : (V → κ → α) → ℝ) :
    Ex (piW w) f = Ex (fun p : V × κ => w p.1 p.2) fun x => f fun v k => x (v, k) := by
  refine Fintype.sum_equiv (Equiv.curry V κ α).symm _ _ fun ω => ?_
  simp only [wt, piW, Fintype.prod_prod_type]
  rfl

end Product
end StrongColorability
