import Conjectures.CompoundTraceAssignmentSolver
import Conjectures.CompoundTraceScalingBits
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! Confidence amplification for the permanent reduction. One trial
returns all the grid estimates, possibly dependent. Only the repetitions
of that entire trial are independent. -/

namespace CompoundTrace.Amplification
open Finset

abbrev Samples (m : ℕ) := Fin (2*m+1)

private def lower (m : ℕ) (v : Samples m → ℚ) (i : Samples m) :=
  univ.filter fun j => v j ≤ v i

private def candidates (m : ℕ) (v : Samples m → ℚ) :=
  univ.filter fun i => m < (lower m v i).card

private theorem candidates_ne (m : ℕ) (v : Samples m → ℚ) : (candidates m v).Nonempty := by
  obtain ⟨i,hi,hmax⟩ := exists_max_image univ v univ_nonempty
  refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
  have h : lower m v i = univ := filter_true_of_mem hmax
  rw [h,card_univ,Fintype.card_fin]
  omega

def median (m : ℕ) (v : Samples m → ℚ) : ℚ :=
  (candidates m v).inf' (candidates_ne m v) v

theorem median_mem (m : ℕ) (v : Samples m → ℚ) : ∃ i, median m v = v i := by
  obtain ⟨i,_,h⟩ := exists_mem_eq_inf' (candidates_ne m v) v
  exact ⟨i,h⟩

noncomputable section
open scoped Classical

private theorem majority {m : ℕ} (v : Samples m → ℚ) (a b : ℚ)
    (hbad : ¬(a ≤ median m v ∧ median m v ≤ b)) :
    m+1 ≤ (univ.filter fun i => ¬(a ≤ v i ∧ v i ≤ b)).card := by
  by_contra hf
  let S := univ.filter fun i => a ≤ v i ∧ v i ≤ b
  have hs : m < S.card := by
    have hall := card_filter_add_card_filter_not (s:=univ) (fun i => a ≤ v i ∧ v i ≤ b)
    rw [card_univ,Fintype.card_fin] at hall
    unfold S
    omega
  apply hbad
  constructor
  · obtain ⟨i,hi,he⟩ := exists_mem_eq_inf' (candidates_ne m v) v
    have hc : m < (lower m v i).card := (mem_filter.mp hi).2
    change a ≤ (candidates m v).inf' _ v
    rw [he]
    by_contra! hh
    have hd : Disjoint S (lower m v i) := by
      refine disjoint_left.mpr fun j hj hji => ?_
      exact hh.not_ge ((mem_filter.mp hj).2.1.trans (mem_filter.mp hji).2)
    have h := card_le_univ (S ∪ lower m v i)
    rw [card_union_of_disjoint hd,Fintype.card_fin] at h
    omega
  obtain ⟨i,hi,hmax⟩ := exists_max_image S v (card_pos.mp (by omega))
  have hsub : S ⊆ lower m v i := fun j hj => mem_filter.mpr ⟨mem_univ _,hmax j hj⟩
  have hc : i ∈ candidates m v :=
    mem_filter.mpr ⟨mem_univ _,hs.trans_le (card_le_card hsub)⟩
  exact (inf'_le v hc).trans (mem_filter.mp hi).2.2

variable {Ω : Type} [Fintype Ω] {p : Ω → ℝ} {m r : ℕ}

def independent (p : Ω → ℝ) (m : ℕ) (ω : Samples m → Ω) := ∏ i, p (ω i)

theorem independent_law (h : Law p) (m : ℕ) : Law (independent p m) := by
  refine ⟨fun ω => prod_nonneg fun i _ => h.nn (ω i),?_⟩
  simpa only [h.total,prod_const_one,independent] using
    (Fintype.prod_sum (fun _ : Samples m => p)).symm

private def weight (A : Ω → Prop) (x : Ω) : ℝ := if ¬A x then 3 else 1

private theorem moment (h : Law p) (A : Ω → Prop) (ha : 3/4 ≤ chance p A) :
    ∑ x, weight A x * p x ≤ 3/2 := by
  have he : ∑ x, weight A x * p x = 3 * chance p (fun x => ¬A x) + chance p A := by
    rw [chance,chance,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    by_cases hx : A x <;> simp [weight,hx]
  rw [he]
  linarith [chance_not h A]

private theorem moment_bound (h : Law p) (A : Ω → Prop) (ha : 3/4 ≤ chance p A)
    (F : (Samples m → Ω) → Prop)
    (hf : ∀ ω, F ω → m+1 ≤ (univ.filter fun i => ¬A (ω i)).card) :
    chance (independent p m) F * 3^(m+1) ≤ (3/2:ℝ)^(2*m+1) := by
  have hnn (x : Ω) : 0 ≤ weight A x := by unfold weight; split <;> norm_num
  have hh := independent_law h m
  unfold chance
  rw [sum_mul]
  calc
    _ ≤ ∑ ω : Samples m → Ω, ∏ i, (weight A (ω i) * p (ω i)) := by
      apply sum_le_sum
      intro ω _
      rw [prod_mul_distrib,mul_comm]
      by_cases he : F ω
      · rw [ite_eq_left he]
        have hw : (3:ℝ)^((univ.filter fun i => ¬A (ω i)).card) = ∏ i, weight A (ω i) := by
          rw [← prod_const,prod_filter]
          rfl
        rw [← hw]
        exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) (hf ω he)) (hh.nn ω)
      rw [ite_eq_right he,mul_zero]
      exact mul_nonneg (prod_nonneg fun _ _ => hnn _) (hh.nn ω)
    _ = (∑ x, weight A x * p x)^(2*m+1) := by
      rw [← Fintype.prod_sum (fun _ : Samples m => fun x => weight A x * p x),
        prod_const,card_univ,Fintype.card_fin]
    _ ≤ _ := pow_le_pow_left₀ (sum_nonneg fun x _ => mul_nonneg (hnn x) (h.nn x)) (moment h A ha) _

private theorem geometric (r : ℕ) :
    (3/2:ℝ)^(2*(3*r)+1) ≤ 1 / (2:ℝ)^r * 3^(3*r+1) := by
  rw [show 2*(3*r) = 6*r by omega,pow_succ,pow_mul,pow_succ (3:ℝ),pow_mul (3:ℝ)]
  calc
    _ ≤ ((3:ℝ)^3 / 2)^r * 3 :=
      mul_le_mul (pow_le_pow_left₀ (by norm_num) (by norm_num) _) (by norm_num)
        (by positivity) (by positivity)
    _ = _ := by rw [div_pow]; ring

theorem median_success (h : Law p) (r : ℕ) (z : Ω → ℚ) (a b : ℚ)
    (hz : 3/4 ≤ chance p (fun x => a ≤ z x ∧ z x ≤ b)) :
    1 - 1/(2:ℝ)^r ≤ chance (independent p (3*r))
      (fun ω => a ≤ median (3*r) (z ∘ ω) ∧ median (3*r) (z ∘ ω) ≤ b) := by
  let E (ω : Samples (3*r) → Ω) := a ≤ median (3*r) (z ∘ ω) ∧ median (3*r) (z ∘ ω) ≤ b
  have hb := moment_bound h _ hz (fun ω => ¬ E ω) (fun ω hω => by
    convert majority (z ∘ ω) a b hω using 1
    congr 1
    ext i
    simp)
  have hf := le_of_mul_le_mul_right (hb.trans (geometric r)) (by positivity)
  change 1 - 1/(2:ℝ)^r ≤ chance (independent p (3*r)) E
  linarith [chance_not (independent_law h (3*r)) E]

def estimates {J : Type} (r : ℕ) (z : Ω → J → ℚ) (ω : Samples (3*r) → Ω) (a : J) :=
  median (3*r) (fun i => z (ω i) a)

omit [Fintype Ω] in
theorem reply_bits {n b t B : ℕ} {z : Ω → Grid n b t → ℚ}
    (hz : ∀ x, ReplyBits (z x) B) (r : ℕ) (ω : Samples (3*r) → Ω) :
    ReplyBits (estimates r z ω) B := by
  intro a
  obtain ⟨i,hi⟩ := median_mem (3*r) (fun i => z (ω i) a)
  unfold estimates
  rw [hi]
  exact hz (ω i) a

theorem trial_count {δ : ℝ} (M : ℕ) (hr : 1 / (2:ℝ)^r ≤ δ) :
    Fintype.card (Samples (3 * confidenceExponent M δ)) ≤ 6*(r+1+M.size)+1 := by
  rw [Fintype.card_fin]
  have := confidence_bits M hr
  omega

variable {I : Type} [LinearOrder I] [Fintype I] {Q : I → I → ℚ} {ε : ℚ} {δ : ℝ}

/-- A fixed success probability of 3/4 per query suffices. No independence
between different queries within a trial is required. The sampler supplying
these probabilities is still an input. -/
theorem fixed_error_reduction (hQ : ∀ i j, 0 ≤ Q i j) (k : Degree I)
    (he : 0 < ε) (h1 : ε < 1) (hd : 0 < δ) (hp : Law p)
    (z : Ω → Schedule Q ε → ℚ)
    (hz : ∀ a : Schedule Q ε, 3/4 ≤ chance p (fun x => Succeeds (request Q ε a) (z x a))) :
    let r := confidenceExponent (Fintype.card (Schedule Q ε)) δ
    let e := (AssignmentSolver.solve Q).e
    let out := fun ω => approximation Q ε k e (estimates r z ω)
    (∀ ω, 0 ≤ out ω) ∧
    (rho (lift Q) k = 0 → ∀ ω, out ω = 0) ∧
    1-δ ≤ chance (independent p (3*r)) (fun ω => Close ε (rho (lift Q) k) (out ω)) := by
  let r := confidenceExponent (Fintype.card (Schedule Q ε)) δ
  apply dyadic_reduction hQ k he h1 hd _ (AssignmentSolver.solve Q).optimal
    (independent_law hp (3*r)) (estimates r z)
  intro a
  exact median_success hp r (fun x => z x a) _ _ (hz a)

end
end CompoundTrace.Amplification
