import Conjectures.SudakovDegenerateRamsey.Process
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset

/-!
# Moments of the defects in the random process

The rules of the process may themselves be random. We take a finite weighted family of rules in
which the ratio of an element `x` is `Γ max(1, ω x)`, where the defect `ω x` depends on the values of
at most `m` other elements. If the defects have small high moments for independent uniform values
then they have bounded moments in the process.
-/

namespace SudakovDegenerateRamsey

open Finset

open scoped Classical

noncomputable section

set_option linter.unusedSectionVars false

variable {V ι Λ : Type*} [Fintype ι] [Fintype Λ]

/-- A finite weighted family of processes with defects. -/
structure Family (V ι Λ : Type*) where
  /-- the weights -/
  w : Λ → ℝ
  /-- the rules -/
  P : Λ → Rules V ι
  /-- the defects -/
  ω : Λ → ι → (ι → V) → ℝ
  /-- the elements on which a defect depends -/
  N : ι → Finset ι
  /-- the constant in the ratios -/
  Γ : ℝ
  /-- bound for the number of elements on which a defect depends -/
  m : ℕ

namespace Family

variable (Q : Family V ι Λ)

/-- The general conditions. -/
structure Valid : Prop where
  w_nonneg : ∀ l, 0 ≤ Q.w l
  w_sum : ∑ l, Q.w l ≤ 1
  P_valid : ∀ l, (Q.P l).Valid
  ω_nonneg : ∀ l x φ, 0 ≤ Q.ω l x φ
  ω_dep : ∀ l x φ ψ, (∀ i ∈ Q.N x, φ i = ψ i) → Q.ω l x φ = Q.ω l x ψ
  ρ_eq : ∀ l x φ, (Q.P l).ρ x φ = Q.Γ * max 1 (Q.ω l x φ)
  N_card : ∀ x, #(Q.N x) ≤ Q.m
  m_pos : 1 ≤ Q.m
  Γ_ge : 1 ≤ Q.Γ

/-- The total mean of a test for the neutralized set `I`. -/
def tot (I : Finset ι) (φ : ι → V) (F : Λ → (ι → V) → ℝ) : ℝ :=
  ∑ l, Q.w l * (Q.P l).mean I φ (F l)

variable {Q}

lemma Valid.tot_mono (hQ : Q.Valid) {I : Finset ι} {φ : ι → V} {F G : Λ → (ι → V) → ℝ}
    (h : ∀ l ψ, (Q.P l).Reach I (Fintype.card ι) univ φ ψ → F l ψ ≤ G l ψ) :
    Q.tot I φ F ≤ Q.tot I φ G :=
  sum_le_sum fun l _ => mul_le_mul_of_nonneg_left (Rules.run_mono (h l)) (hQ.w_nonneg l)

lemma Valid.tot_const_le (hQ : Q.Valid) (I : Finset ι) (φ : ι → V) {c : ℝ} (hc : 0 ≤ c) :
    Q.tot I φ (fun _ _ => c) ≤ c := by
  have : Q.tot I φ (fun _ _ => c) = (∑ l, Q.w l) * c := by
    rw [tot, sum_mul]
    exact sum_congr rfl fun l _ => by rw [Rules.mean, (hQ.P_valid l).run_const]
  rw [this]; exact mul_le_of_le_one_left hc hQ.w_sum

lemma tot_add (I : Finset ι) (φ : ι → V) (F G : Λ → (ι → V) → ℝ) :
    Q.tot I φ (fun l ψ => F l ψ + G l ψ) = Q.tot I φ F + Q.tot I φ G := by
  simp only [tot, Rules.mean, Rules.run_add, mul_add, sum_add_distrib]

lemma tot_mul_left (I : Finset ι) (φ : ι → V) (c : ℝ) (F : Λ → (ι → V) → ℝ) :
    Q.tot I φ (fun l ψ => c * F l ψ) = c * Q.tot I φ F := by
  simp only [tot, Rules.mean, Rules.run_mul_left, mul_sum]
  exact sum_congr rfl fun l _ => by ring

lemma tot_sum {α : Type*} (I : Finset ι) (φ : ι → V) (s : Finset α)
    (F : α → Λ → (ι → V) → ℝ) :
    Q.tot I φ (fun l ψ => ∑ a ∈ s, F a l ψ) = ∑ a ∈ s, Q.tot I φ (F a) := by
  simp only [tot, Rules.mean, Rules.run_sum, mul_sum]
  exact sum_comm

/-- The high powers of the truncated defect. -/
def big (Q : Family V ι Λ) (x : ι) (l : Λ) (ψ : ι → V) : ℝ := max 1 (Q.ω l x ψ) ^ (2 * Q.m)

lemma big_nonneg (x : ι) (l : Λ) (ψ : ι → V) : 0 ≤ Q.big x l ψ := by unfold big; positivity

/-- A product of ratios is controlled by the sum of the high powers. -/
lemma Valid.prod_ρ_sq_le (hQ : Q.Valid) {J : Finset ι} (hJ : #J ≤ Q.m) (l : Λ) (ψ : ι → V) :
    (∏ x ∈ J, (Q.P l).ρ x ψ) ^ 2 ≤ Q.Γ ^ (2 * Q.m) * (1 + ∑ x ∈ J, Q.big x l ψ) := by
  have h1 : ∏ x ∈ J, (Q.P l).ρ x ψ = Q.Γ ^ #J * ∏ x ∈ J, max 1 (Q.ω l x ψ) := by
    simp only [hQ.ρ_eq, prod_mul_distrib, prod_const]
  have h2 : (∏ x ∈ J, max 1 (Q.ω l x ψ)) ^ 2 ≤ 1 + ∑ x ∈ J, Q.big x l ψ := by
    rcases J.eq_empty_or_nonempty with rfl | hJn
    · simp
    obtain ⟨y, hy, hmax⟩ := exists_max_image J (fun x => max 1 (Q.ω l x ψ)) hJn
    have h3 : ∏ x ∈ J, max 1 (Q.ω l x ψ) ≤ max 1 (Q.ω l y ψ) ^ #J :=
      (prod_le_prod₀ (fun x _ => zero_le_one.trans (le_max_left _ _)) hmax).trans
        (by rw [prod_const])
    calc _ ≤ (max 1 (Q.ω l y ψ) ^ #J) ^ 2 := by gcongr
      _ = max 1 (Q.ω l y ψ) ^ (2 * #J) := by rw [← pow_mul, mul_comm]
      _ ≤ Q.big y l ψ := pow_le_pow_right₀ (le_max_left _ _) (by omega)
      _ ≤ ∑ x ∈ J, Q.big x l ψ := single_le_sum (fun x _ => big_nonneg x l ψ) hy
      _ ≤ _ := by linarith
  have h3 : Q.Γ ^ (2 * #J) ≤ Q.Γ ^ (2 * Q.m) := pow_le_pow_right₀ hQ.Γ_ge (by omega)
  have h4 : 0 ≤ Q.Γ := zero_le_one.trans hQ.Γ_ge
  rw [h1, mul_pow, ← pow_mul, mul_comm _ 2]
  gcongr

/-- A test of few values, compared with independent uniform values. -/
lemma Valid.tot_le (hQ : Q.Valid) {v : ℝ} (hv0 : 0 ≤ v) {φ : ι → V}
    (hv : ∀ I x, Q.tot I φ (Q.big x) ≤ v) (I : Finset ι) {J : Finset ι} (hJ : #J ≤ Q.m)
    {F : Λ → (ι → V) → ℝ} (hF : ∀ l ψ, 0 ≤ F l ψ)
    (hdep : ∀ l y z, (∀ i ∈ J, y i = z i) → F l y = F l z) {κ : ℝ} (hκ : 0 < κ) :
    Q.tot I φ F ≤ (κ * (∑ l, Q.w l * pavg (Q.P l).T (fun ψ => F l ψ ^ 2)) +
      Q.Γ ^ (2 * Q.m) * (1 + Q.m * v) / κ) / 2 := by
  have hdisj : Disjoint I (J \ I) := disjoint_sdiff
  have hJ' : #(J \ I) ≤ Q.m := (card_le_card sdiff_subset).trans hJ
  have h1 : Q.tot I φ F ≤ Q.tot (I ∪ (J \ I)) φ
      (fun l ψ => F l ψ * ∏ x ∈ J \ I, (Q.P l).ρ x ψ) :=
    sum_le_sum fun l _ => mul_le_mul_of_nonneg_left ((hQ.P_valid l).mean_le hdisj φ (hF l))
      (hQ.w_nonneg l)
  have h2 : Q.tot (I ∪ (J \ I)) φ (fun l ψ => F l ψ * ∏ x ∈ J \ I, (Q.P l).ρ x ψ) ≤
      Q.tot (I ∪ (J \ I)) φ (fun l ψ => κ / 2 * F l ψ ^ 2 +
        Q.Γ ^ (2 * Q.m) / (2 * κ) * (1 + ∑ x ∈ J \ I, Q.big x l ψ)) := by
    refine hQ.tot_mono fun l ψ _ => ?_
    have h3 := hQ.prod_ρ_sq_le hJ' l ψ
    set b := ∏ x ∈ J \ I, (Q.P l).ρ x ψ
    have h4 : 0 ≤ (κ * F l ψ - b) ^ 2 := sq_nonneg _
    have h5 : F l ψ * b ≤ κ / 2 * F l ψ ^ 2 + b ^ 2 / (2 * κ) := by
      rw [div_mul_eq_mul_div, div_add_div _ _ (by norm_num) (by positivity), le_div_iff₀ (by positivity)]
      nlinarith
    have h6 : b ^ 2 / (2 * κ) ≤ Q.Γ ^ (2 * Q.m) * (1 + ∑ x ∈ J \ I, Q.big x l ψ) / (2 * κ) := by
      gcongr
    calc _ ≤ _ := h5
      _ ≤ _ := by rw [div_mul_eq_mul_div (Q.Γ ^ (2 * Q.m))]; linarith
  refine h1.trans (h2.trans ?_)
  rw [tot_add, tot_mul_left, tot_mul_left, tot_add, tot_sum]
  have hΓ : 0 ≤ Q.Γ := zero_le_one.trans hQ.Γ_ge
  have h3 : Q.tot (I ∪ (J \ I)) φ (fun l ψ => F l ψ ^ 2) =
      ∑ l, Q.w l * pavg (Q.P l).T (fun ψ => F l ψ ^ 2) :=
    sum_congr rfl fun l _ => by
      rw [(hQ.P_valid l).mean_eq_pavg (J := J) (by
        intro x hx; by_cases h : x ∈ I <;> simp [h, hx]) φ fun y z h => by
          change F l y ^ 2 = F l z ^ 2
          rw [hdep l y z h]]
  have h4 : ∑ x ∈ J \ I, Q.tot (I ∪ (J \ I)) φ (Q.big x) ≤ Q.m * v := by
    refine (sum_le_sum fun x _ => hv _ x).trans ?_
    rw [sum_const, nsmul_eq_mul]
    gcongr
  have h5 := hQ.tot_const_le (I ∪ (J \ I)) φ (zero_le_one (α := ℝ))
  rw [h3]
  have h6 : Q.Γ ^ (2 * Q.m) / (2 * κ) * (Q.tot (I ∪ (J \ I)) φ (fun _ _ => 1) +
      ∑ x ∈ J \ I, Q.tot (I ∪ (J \ I)) φ (Q.big x)) ≤
      Q.Γ ^ (2 * Q.m) / (2 * κ) * (1 + Q.m * v) := by gcongr
  refine (add_le_add_right h6 _).trans (le_of_eq ?_)
  field_simp

/-- **Bounded moments.** If the powers `ω^(4m)` have small means for independent uniform values,
then the powers `ω^(2m)` have means at most `4` in every partly neutralized process. -/
theorem Valid.tot_big_le (hQ : Q.Valid) (φ : ι → V) {μ : ℝ}
    (hμ : ∀ x, ∑ l, Q.w l * pavg (Q.P l).T (fun ψ => Q.ω l x ψ ^ (4 * Q.m)) ≤ μ)
    (hsmall : Q.Γ ^ (2 * Q.m) * Q.m * μ ≤ 1) (I : Finset ι) (x : ι) :
    Q.tot I φ (Q.big x) ≤ 4 := by
  obtain ⟨p, -, hp⟩ := exists_max_image (univ : Finset (Finset ι × ι))
    (fun p => Q.tot p.1 φ (Q.big p.2)) ⟨(I, x), mem_univ _⟩
  set v := Q.tot p.1 φ (Q.big p.2)
  have hv : ∀ I x, Q.tot I φ (Q.big x) ≤ v := fun I x => hp (I, x) (mem_univ _)
  have hv0 : 0 ≤ v := sum_nonneg fun l _ => mul_nonneg (hQ.w_nonneg l)
    (Rules.run_nonneg fun ψ _ => big_nonneg _ l ψ)
  refine (hv I x).trans ?_
  have hm : (1 : ℝ) ≤ Q.m := by exact_mod_cast hQ.m_pos
  have hΓ : 0 < Q.Γ := one_pos.trans_le hQ.Γ_ge
  set κ := Q.Γ ^ (2 * Q.m) * Q.m
  have hκ : 0 < κ := by positivity
  have h1 := hQ.tot_le hv0 hv p.1 (hQ.N_card p.2) (F := fun l ψ => Q.ω l p.2 ψ ^ (2 * Q.m))
    (fun l ψ => pow_nonneg (hQ.ω_nonneg l _ ψ) _)
    (fun l y z h => by rw [hQ.ω_dep l p.2 y z h]) hκ
  have h2 : v ≤ 1 + Q.tot p.1 φ (fun l ψ => Q.ω l p.2 ψ ^ (2 * Q.m)) := by
    refine le_trans (hQ.tot_mono (G := fun l ψ => 1 + Q.ω l p.2 ψ ^ (2 * Q.m)) fun l ψ _ => ?_) ?_
    · have h0 := pow_nonneg (hQ.ω_nonneg l p.2 ψ) (2 * Q.m)
      unfold big
      rcases le_total 1 (Q.ω l p.2 ψ) with h | h
      · rw [max_eq_right h]; linarith
      · rw [max_eq_left h, one_pow]; linarith
    · rw [tot_add]
      have := hQ.tot_const_le p.1 φ (zero_le_one (α := ℝ))
      linarith
  have h3 : ∑ l, Q.w l * pavg (Q.P l).T (fun ψ => (Q.ω l p.2 ψ ^ (2 * Q.m)) ^ 2) ≤ μ := by
    refine le_trans (le_of_eq ?_) (hμ p.2)
    refine sum_congr rfl fun l _ => ?_
    congr 2; ext ψ; rw [← pow_mul]; congr 1; ring
  have h4 : κ * ∑ l, Q.w l * pavg (Q.P l).T (fun ψ => (Q.ω l p.2 ψ ^ (2 * Q.m)) ^ 2) ≤ 1 :=
    (mul_le_mul_of_nonneg_left h3 hκ.le).trans hsmall
  have h5 : Q.Γ ^ (2 * Q.m) * (1 + Q.m * v) / κ ≤ 1 + v := by
    rw [div_le_iff₀ hκ]
    have : 0 < Q.Γ ^ (2 * Q.m) := by positivity
    calc _ ≤ Q.Γ ^ (2 * Q.m) * (Q.m + Q.m * v) := by gcongr
      _ = _ := by simp only [κ]; ring
  linarith

end Family

end

end SudakovDegenerateRamsey
