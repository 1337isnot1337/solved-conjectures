import Conjectures.ChromaticTuranSecondLayer.Engine

/-!
# The first two coefficients of the resolvent
-/

set_option linter.unusedSectionVars false

namespace ChromaticTuranSecondLayer

open Finset
open scoped Classical

/-- The second coefficient, up to sign, as a function of integer invariants. -/
def form (g k X Y E2 ED D2 : ℝ) : ℝ :=
  (1 - g) ^ 2 * X + 2 * ((1 - g) * (1 - 2 * g)) * Y + (1 - 2 * g) ^ 2 * k
    - g * ((1 - g) ^ 2 * E2 + 2 * ((1 - g) * (1 - 2 * g)) * ED + (1 - 2 * g) ^ 2 * D2)

variable {C ι : Type*} [Fintype C] [Fintype ι]

/-- The value `β` on exceptional cells and `b` on regular cells. -/
noncomputable def val (E : Finset C) (b β : ℝ) (c : C) : ℝ := if c ∈ E then β else b

/-- A blown-up graph with ordinary cells `o`, exceptional cells `E` missing two parts each, part sizes
`P`, part degrees `d`, twice the number of missing cross pairs `M2` and gain `J`. -/
structure Shape (H : SimpleGraph C) (o : ι → C) (w : C → ℕ) (E : Finset C) (k : ℕ) (P : ι → ℕ)
    (d : ι → ℕ) (M2 J : ℤ) : Prop where
  two : ∀ c, ∑ i, nb H c (o i) = if c ∈ E then 2 else 1
  ortho : ∀ i j, nb H (o i) (o j) = if i = j then 1 else 0
  non : ∀ b β : ℝ, nonadj H (fun c => w c * val E b β c)
    = b ^ 2 * (∑ i, (P i : ℝ) ^ 2 + M2) + 2 * (b * β) * (∑ i, (P i : ℝ) * d i - J) + β ^ 2 * k
  row : ∀ (i : ι) (b β : ℝ), ∑ c, nb H (o i) c * (w c * val E b β c) = b * P i + β * d i
  mass : ∀ b β : ℝ, ∑ c, w c * val E b β c = b * ∑ i, (P i : ℝ) + β * k

/-- The multiplicities with `p` taken away from every ordinary cell. -/
noncomputable def corr (o : ι → C) (w : C → ℕ) (p : ℕ) (c : C) : ℝ :=
  w c - p * ∑ i, if o i = c then (1 : ℝ) else 0

lemma corr_spec (o : ι → C) (w : C → ℕ) (p : ℕ) (f : C → ℝ) :
    ∑ c, (w c : ℝ) * f c = p * ∑ i, f (o i) + ∑ c, corr o w p c * f c := by
  have h1 : ∑ c, (p * ∑ i, if o i = c then (1 : ℝ) else 0) * f c = p * ∑ i, f (o i) := by
    simp only [mul_assoc, ← mul_sum, sum_mul]
    rw [sum_comm]; simp
  simp only [corr, sub_mul, sum_sub_distrib, h1]; ring

namespace Shape

variable {H : SimpleGraph C} {o : ι → C} {w : C → ℕ} {E : Finset C} {k : ℕ} {P d : ι → ℕ}
  {M2 J : ℤ} (h : Shape H o w E k P d M2 J) (p : ℕ) (g : ℝ)

include h

lemma o_notMem (i : ι) : o i ∉ E := by
  intro hi
  have h1 := h.two (o i)
  rw [ite_eq_left hi] at h1
  simp [h.ortho] at h1

lemma lead_eq : lead H o g = val E (1 - g) (1 - 2 * g) := by
  funext c
  rw [lead, h.two, val]; split_ifs <;> ring

lemma corr_row (i : ι) (b β : ℝ) :
    ∑ c, nb H (o i) c * (corr o w p c * val E b β c) = b * (P i - p) + β * d i := by
  have h1 := corr_spec o w p fun c => nb H (o i) c * val E b β c
  have h2 := h.row i b β
  rw [sum_congr rfl fun c _ => show nb H (o i) c * (w c * val E b β c)
    = w c * (nb H (o i) c * val E b β c) by ring, h1] at h2
  have h3 : ∑ j, nb H (o i) (o j) * val E b β (o j) = b := by
    simp [h.ortho, val, h.o_notMem]
  rw [h3] at h2
  rw [sum_congr rfl fun c _ => show nb H (o i) c * (corr o w p c * val E b β c)
    = corr o w p c * (nb H (o i) c * val E b β c) by ring]
  linarith

lemma corr_non (b β : ℝ) : nonadj H (fun c => corr o w p c * val E b β c)
    = b ^ 2 * (∑ i, ((P i : ℝ) - p) ^ 2 + M2)
      + 2 * (b * β) * (∑ i, ((P i : ℝ) - p) * d i - J) + β ^ 2 * k := by
  have hnon : ∀ f : C → ℝ, nonadj H f = ∑ c, ∑ c', nb H c c' * (f c * f c') := fun f => by
    unfold nonadj nb
    exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by split_ifs <;> ring
  have h1 : ∀ f : C → ℝ, ∑ c, ∑ c', nb H c c' * ((w c * f c) * (w c' * f c'))
      = ∑ c, ∑ c', nb H c c' * ((corr o w p c * f c) * (corr o w p c' * f c'))
        + 2 * (p * ∑ i, f (o i) * ∑ c, nb H (o i) c * (w c * f c))
        - p ^ 2 * ∑ i, ∑ j, f (o i) * f (o j) * nb H (o i) (o j) := by
    intro f
    have a1 : ∑ c, ∑ c', nb H c c' * ((w c * f c) * (w c' * f c'))
        = p * ∑ i, f (o i) * ∑ c, nb H (o i) c * (w c * f c)
          + ∑ c, corr o w p c * (f c * ∑ c', nb H c c' * (w c' * f c')) := by
      rw [← corr_spec o w p fun c => f c * ∑ c', nb H c c' * (w c' * f c')]
      refine sum_congr rfl fun c _ => ?_
      rw [mul_sum, mul_sum]; exact sum_congr rfl fun c' _ => by ring
    have a2 : ∀ c, ∑ c', nb H c c' * (w c' * f c') = p * ∑ i, nb H c (o i) * f (o i)
        + ∑ c', nb H c c' * (corr o w p c' * f c') := by
      intro c
      rw [sum_congr rfl fun c' _ => show nb H c c' * (w c' * f c') = w c' * (nb H c c' * f c') by ring,
        corr_spec o w p]
      congr 1; exact sum_congr rfl fun c' _ => by ring
    have a3 : ∑ i, f (o i) * ∑ c, nb H (o i) c * (w c * f c)
        = p * ∑ i, ∑ j, f (o i) * f (o j) * nb H (o i) (o j)
          + ∑ c, corr o w p c * (f c * ∑ i, nb H c (o i) * f (o i)) := by
      simp only [a2, mul_add, sum_add_distrib]
      congr 1
      · simp only [mul_sum]; exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      · simp only [mul_sum]
        rw [sum_comm]
        exact sum_congr rfl fun c _ => sum_congr rfl fun i _ => by rw [nb_comm H (o i) c]; ring
    have a4 : ∑ c, corr o w p c * (f c * ∑ c', nb H c c' * (w c' * f c'))
        = p * ∑ c, corr o w p c * (f c * ∑ i, nb H c (o i) * f (o i))
          + ∑ c, ∑ c', nb H c c' * ((corr o w p c * f c) * (corr o w p c' * f c')) := by
      rw [mul_sum, ← sum_add_distrib]
      refine sum_congr rfl fun c _ => ?_
      rw [a2, mul_add, mul_add]
      congr 1
      · ring
      · simp only [mul_sum]; exact sum_congr rfl fun c' _ => by ring
    rw [a1, a4]
    linear_combination (-(p : ℝ)) * a3
  have h2 := h1 (val E b β)
  rw [← hnon fun c => w c * val E b β c, ← hnon fun c => corr o w p c * val E b β c, h.non] at h2
  have h3 : ∀ i, val E b β (o i) = b := fun i => by simp [val, h.o_notMem]
  simp only [h.row, h3, h.ortho, mul_ite, mul_one, mul_zero, sum_ite_eq, mem_univ, ite_true] at h2
  have e1 : ∑ i, b * (b * (P i : ℝ) + β * d i) = b ^ 2 * ∑ i, (P i : ℝ) + b * β * ∑ i, (d i : ℝ) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib]; exact sum_congr rfl fun i _ => by ring
  have e2 : ∑ i, ((P i : ℝ) - p) ^ 2 = ∑ i, (P i : ℝ) ^ 2 - 2 * p * ∑ i, (P i : ℝ)
      + Fintype.card ι * p ^ 2 := by
    rw [mul_sum, ← sum_sub_distrib, ← nsmul_eq_mul, ← card_univ, ← sum_const, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have e3 : ∑ i, ((P i : ℝ) - p) * d i = ∑ i, (P i : ℝ) * d i - p * ∑ i, (d i : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e1] at h2
  simp only [sum_const, card_univ, nsmul_eq_mul] at h2
  rw [e2, e3]
  linarith

/-- The first coefficient depends only on the totals. -/
theorem coef_zero : coef H o (corr o w p) g 0
    = (1 - g) ^ 2 * (∑ i, (P i : ℝ) - Fintype.card ι * p) + (1 - 2 * g) ^ 2 * k := by
  have h1 := corr_spec o w p (val E ((1 - g) ^ 2) ((1 - 2 * g) ^ 2))
  have h2 : ∑ i, val E ((1 - g) ^ 2) ((1 - 2 * g) ^ 2) (o i) = Fintype.card ι * (1 - g) ^ 2 := by
    simp [val, h.o_notMem]
  rw [h.mass, h2] at h1
  have h3 : coef H o (corr o w p) g 0
      = ∑ c, corr o w p c * val E ((1 - g) ^ 2) ((1 - 2 * g) ^ 2) c := by
    unfold coef
    rw [h.lead_eq]
    refine sum_congr rfl fun c _ => ?_
    simp only [Function.iterate_zero, id_eq, val]
    split_ifs <;> ring
  rw [h3]; linarith

/-- **The second coefficient.** -/
theorem coef_one : coef H o (corr o w p) g 1 = - form g k (∑ i, ((P i : ℝ) - p) ^ 2 + M2)
      (∑ i, ((P i : ℝ) - p) * d i - J) (∑ i, ((P i : ℝ) - p) ^ 2) (∑ i, ((P i : ℝ) - p) * d i)
      (∑ i, (d i : ℝ) ^ 2) := by
  have h1 : coef H o (corr o w p) g 1
      = - (nonadj H (fun c => corr o w p c * lead H o g c)
        - g * ∑ i, (∑ c, nb H (o i) c * (corr o w p c * lead H o g c)) ^ 2) := by
    have hnon : ∀ f : C → ℝ, nonadj H f = ∑ c, ∑ c', nb H c c' * (f c * f c') := fun f => by
      unfold nonadj nb
      exact sum_congr rfl fun c _ => sum_congr rfl fun c' _ => by split_ifs <;> ring
    obtain ⟨f, hf⟩ : ∃ f : C → ℝ, ∀ c, f c = corr o w p c * lead H o g c := ⟨_, fun _ => rfl⟩
    have h2 : coef H o (corr o w p) g 1 = - ∑ c, ∑ c', ker H o g c c' * (f c * f c') := by
      unfold coef
      rw [← sum_neg_distrib]
      refine sum_congr rfl fun c _ => ?_
      simp only [Function.iterate_one, op]
      rw [mul_neg, neg_inj, mul_sum]
      exact sum_congr rfl fun c' _ => by rw [hf, hf]; ring
    have h3 : ∑ i, (∑ c, nb H (o i) c * f c) ^ 2
        = ∑ c, ∑ c', (∑ i, nb H c (o i) * nb H (o i) c') * (f c * f c') := by
      simp only [sq, sum_mul]
      rw [sum_comm]
      refine sum_congr rfl fun c _ => ?_
      simp only [mul_sum]
      rw [sum_comm]
      exact sum_congr rfl fun c' _ => sum_congr rfl fun i _ => by rw [nb_comm H (o i) c]; ring
    simp only [← hf]
    rw [h2, hnon, h3, neg_inj, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun c _ => ?_
    rw [mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun c' _ => by unfold ker; ring
  rw [h1, h.lead_eq]
  simp only [h.corr_row]
  rw [h.corr_non, form]
  have h4 : ∑ i, ((1 - g) * ((P i : ℝ) - p) + (1 - 2 * g) * d i) ^ 2
      = (1 - g) ^ 2 * ∑ i, ((P i : ℝ) - p) ^ 2
        + 2 * ((1 - g) * (1 - 2 * g)) * ∑ i, ((P i : ℝ) - p) * d i
        + (1 - 2 * g) ^ 2 * ∑ i, (d i : ℝ) ^ 2 := by
    rw [mul_sum, mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [h4]

end Shape

end ChromaticTuranSecondLayer
