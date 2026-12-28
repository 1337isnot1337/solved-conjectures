import Conjectures.StabbingTrianglesFlats.Minors
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.Prod

/-!
# Few critical ranks

This is Section 3 of `results/stabbing-triangles-flats/PROOF.md`. The scales are the powers
`A ^ (N * (r + 1))`, so the constant `K` of the written proof is `A ^ N`. The real shift `θ`
of the written proof becomes a residue `t` modulo `N`, found by the pigeonhole principle
(`exists_shift`). A rank `r` is critical if a difference of logarithms of minors lies between
`A ^ (N * r + t + 1)` and `A ^ (N * (r + 1) + t)`; there are at most `2 d - 2` critical ranks
(`exists_critical_bound`).
-/

namespace StabbingTrianglesFlats

open Finset

/-- For some residue `t` no number `D x` lies in an interval
`[A ^ (N * q + t), A ^ (N * q + t + 1))`. -/
lemma exists_shift {α : Type*} [Fintype α] (D : α → ℝ) {A : ℝ} (hA : 1 < A) {N : ℕ}
    (hN : Fintype.card α + 3 ≤ N) :
    ∃ t, 1 ≤ t ∧ t + 2 ≤ N ∧
      ∀ x q, ¬ (A ^ (N * q + t) ≤ D x ∧ D x < A ^ (N * q + t + 1)) := by
  by_contra! hcon
  have h : ∀ τ : Fin (Fintype.card α + 1), ∃ x q,
      A ^ (N * q + (τ + 1)) ≤ D x ∧ D x < A ^ (N * q + (τ + 1) + 1) := fun τ =>
    hcon (τ + 1) (by omega) (by omega)
  choose x q hx using h
  have hinj : Function.Injective x := by
    intro τ τ' he
    have h1 := hx τ
    have h2 := hx τ'
    rw [he] at h1
    have e1 := (pow_lt_pow_iff_right₀ hA).1 (h1.1.trans_lt h2.2)
    have e2 := (pow_lt_pow_iff_right₀ hA).1 (h2.1.trans_lt h1.2)
    have e : N * q τ + (τ + 1) = N * q τ' + (τ' + 1) := by omega
    have m1 := congrArg (· % N) e
    simp only [Nat.mul_add_mod] at m1
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at m1
    ext; omega
  have := Fintype.card_le_of_injective x hinj
  simp at this

/-- The logarithm of the absolute minor of `c a` and `c b`. -/
noncomputable def lw (c : ℕ → ℝ × ℝ) (a b : ℕ) : ℝ := Real.log |br (c a) (c b)|

/-- **Lemma 5.** For large `A` at most `2 d - 2` ranks are critical. -/
lemma exists_critical_bound {d : ℕ} (hd : 2 ≤ d) :
    ∃ A₀ : ℝ, ∀ A : ℝ, A₀ < A → 1 ≤ A → ∀ (N t : ℕ) (c : ℕ → ℝ × ℝ),
      (∀ a b, a < b → b ≤ d → br (c a) (c b) ≠ 0) → ∀ C : Finset ℕ,
      (∀ r ∈ C, ∃ a b a' b', a < b ∧ b ≤ d ∧ a' < b' ∧ b' ≤ d ∧
        A ^ (N * r + t + 1) ≤ |lw c a b - lw c a' b'| ∧
        |lw c a b - lw c a' b'| < A ^ (N * (r + 1) + t)) →
      C.card ≤ 2 * d - 2 := by
  obtain ⟨Λ, hΛ, hrel⟩ := exists_bounded_relation (Fin d ⊕ Fin (d - 1)) (m := 2 * d - 1)
    (by simp; omega) (by omega)
  have hlogd : 0 ≤ Real.log d := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
  refine ⟨((2 * d - 1 : ℕ) : ℝ) * (Λ * (1 + Real.log d)), ?_⟩
  intro A hA hA1 N t c hc C hC
  by_contra! hcard
  obtain ⟨E, y, f, hE⟩ := exists_parameters hd c hc
  let r := C.orderEmbOfCardLe (k := 2 * d - 1) (by omega)
  have hr : ∀ s, r s ∈ C := fun s => C.orderEmbOfCardLe_mem _ s
  choose a b a' b' h1 h2 h3 h4 h5 h6 using fun s => hC (r s) (hr s)
  obtain ⟨g, T, g1, g2, g3, g4⟩ := hrel (fun s => E (a s) (b s)) (fun s => E (a' s) (b' s)) f
    (fun s => ⟨(hE _ _ (h1 s) (h2 s)).1, (hE _ _ (h3 s) (h4 s)).1⟩)
  let x : Fin (2 * d - 1) → ℝ := fun s =>
    lw c (a s) (b s) - lw c (a' s) (b' s)
  let e : Fin (2 * d - 1) → ℝ := fun s =>
    x s - (∑ i ∈ E (a s) (b s), y i - ∑ i ∈ E (a' s) (b' s), y i)
  have he : ∀ s, |e s| ≤ Real.log d := by
    intro s
    obtain ⟨-, p1, p2⟩ := hE _ _ (h1 s) (h2 s)
    obtain ⟨-, p3, p4⟩ := hE _ _ (h3 s) (h4 s)
    rw [abs_le]
    constructor <;> simp only [e, x, lw] <;> linarith
  have hsum : ∑ s, g s * x s = ∑ s, g s * e s := by
    have := g4 y
    simp only [e, mul_sub, sum_sub_distrib] at this ⊢
    linarith
  set W : ℝ := A ^ (N * r T + t)
  have hW : 1 ≤ W := one_le_pow₀ hA1
  have hx : x T = ∑ s, g s * e s - ∑ s ∈ univ.erase T, g s * x s := by
    rw [← hsum, ← add_sum_erase _ _ (mem_univ T), g1]; ring
  have hsmall : ∀ s ∈ univ.erase T, |g s * x s| ≤ Λ * W := by
    intro s hs
    rcases lt_or_gt_of_ne (ne_of_mem_erase hs) with h | h
    · rw [abs_mul]
      refine mul_le_mul (g3 s) ?_ (abs_nonneg _) hΛ
      refine (h6 s).le.trans (pow_le_pow_right₀ hA1 ?_)
      have : r s < r T := r.strictMono h
      have := Nat.mul_le_mul_left N (Nat.succ_le_of_lt this)
      simp only [Nat.succ_eq_add_one] at this
      omega
    · rw [g2 s h]; simp; positivity
  have s1 : |∑ s, g s * e s| ≤ ((2 * d - 1 : ℕ) : ℝ) * (Λ * Real.log d) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ (Λ * Real.log d) fun s _ => ?_).trans (by simp [nsmul_eq_mul])
    rw [abs_mul]
    exact mul_le_mul (g3 s) (he s) (abs_nonneg _) hΛ
  have s2 : |∑ s ∈ univ.erase T, g s * x s| ≤ ((2 * d - 1 : ℕ) : ℝ) * (Λ * W) := by
    refine (abs_sum_le_sum_abs _ _).trans ?_
    refine (sum_le_card_nsmul _ _ _ hsmall).trans ?_
    rw [nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    exact_mod_cast (card_le_univ _).trans (by simp)
  have hup : |x T| ≤ ((2 * d - 1 : ℕ) : ℝ) * (Λ * (1 + Real.log d)) * W := by
    have h7 : |x T| ≤ |∑ s, g s * e s| + |∑ s ∈ univ.erase T, g s * x s| := by
      rw [hx]; exact abs_sub _ _
    have h8 : ((2 * d - 1 : ℕ) : ℝ) * (Λ * Real.log d) ≤
        ((2 * d - 1 : ℕ) : ℝ) * (Λ * Real.log d) * W :=
      le_mul_of_one_le_right (by positivity) hW
    calc _ ≤ _ := h7
      _ ≤ ((2 * d - 1 : ℕ) : ℝ) * (Λ * Real.log d) * W + ((2 * d - 1 : ℕ) : ℝ) * (Λ * W) :=
        add_le_add (s1.trans h8) s2
      _ = _ := by ring
  have hlow : A * W ≤ |x T| := by
    have := h5 T
    rwa [pow_succ, mul_comm] at this
  have := mul_lt_mul_of_pos_right hA (by linarith : 0 < W)
  linarith

end StabbingTrianglesFlats
