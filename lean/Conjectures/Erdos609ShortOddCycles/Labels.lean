import Conjectures.Erdos609ShortOddCycles.Graph
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Field

/-!
# Erdős 609: signed labels

Section 3 and the scalar part of Section 4 of `results/erdos-609-short-odd-cycles/PROOF.md`,
for one colour class `G` and the parameter `p` (so that `q = p²`).

* `pw G p b x z = p^{d_b(x,z)}` (zero if there is no walk of parity `b`);
* `pf G p b x z = s(d_b(x,z)) p^{d_b(x,z)}`;
* `mu G p x z = max(pw false, pw true)`, the square root of the larger summand of `b_{xz}`;
* `uv G p lv x z = X_z (q^{d_+} - q^{d_-})` and `Fv G p lv b x z = √X_z s(d_b) q^{d_b/2}`,
  with `X_z = 4^{lv z}`.

`uv_edge` is the identity `u_x(z) + u_y(z) = β (f_+(x,z) f_-(y,z) + f_-(x,z) f_+(y,z))`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open Finset SimpleGraph

section Labels

variable {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (p : ℝ) (lv : V → ℕ)

open Classical in
/-- `p^{d_b(x,z)}`, or `0` if `z` is not reachable from `x` by a walk of parity `b`. -/
noncomputable def pw (b : Bool) (x z : V) : ℝ := if PR G b x z then p ^ pd G b x z else 0

open Classical in
/-- `s(d_b(x,z)) p^{d_b(x,z)}`, or `0`. -/
noncomputable def pf (b : Bool) (x z : V) : ℝ :=
  if PR G b x z then sgn (pd G b x z) * p ^ pd G b x z else 0

/-- `max(p^{d_+(x,z)}, p^{d_-(x,z)})`. -/
noncomputable def mu (x z : V) : ℝ := max (pw G p false x z) (pw G p true x z)

/-- The signed label `u_x(z) = X_z (p^{2 d_+(x,z)} - p^{2 d_-(x,z)})`, `X_z = 4^{lv z}`. -/
noncomputable def uv (x z : V) : ℝ := ((2 : ℝ) ^ lv z) ^ 2 * (pw G p false x z ^ 2 - pw G p true x z ^ 2)

/-- `f_b(x,z) = 2^{lv z} s(d_b(x,z)) p^{d_b(x,z)}`. -/
noncomputable def Fv (b : Bool) (x z : V) : ℝ := (2 : ℝ) ^ lv z * pf G p b x z

variable {G p}

theorem pf_sq (b : Bool) (x z : V) : pf G p b x z ^ 2 = pw G p b x z ^ 2 := by
  unfold pf pw
  split_ifs
  · rw [mul_pow, sq (sgn _), sgn_mul_self, one_mul]
  · rfl

theorem Fv_sq (b : Bool) (x z : V) :
    Fv G p lv b x z ^ 2 = ((2 : ℝ) ^ lv z) ^ 2 * pw G p b x z ^ 2 := by
  rw [Fv, mul_pow, pf_sq]

theorem pw_nonneg (hp : 0 ≤ p) (b : Bool) (x z : V) : 0 ≤ pw G p b x z := by
  unfold pw; split_ifs <;> positivity

theorem pw_le_one (hp : 0 ≤ p) (hp1 : p ≤ 1) (b : Bool) (x z : V) : pw G p b x z ≤ 1 := by
  unfold pw; split_ifs
  · exact pow_le_one₀ hp hp1
  · exact zero_le_one

theorem mu_nonneg (hp : 0 ≤ p) (x z : V) : 0 ≤ mu G p x z :=
  le_max_of_le_left (pw_nonneg hp _ _ _)

theorem mu_self (hp : 0 ≤ p) (hp1 : p ≤ 1) (x : V) : mu G p x x = 1 := by
  have h0 : pw G p false x x = 1 := by
    obtain ⟨h1, h2⟩ := PR_self (G := G) x
    simp [pw, h1, h2]
  rw [mu, h0]
  exact max_eq_left (pw_le_one hp hp1 _ _ _)

/-- The scalar identity along an edge. -/
theorem pw_edge (hp : 0 < p) {x y : V} (h : G.Adj x y) (z : V) :
    pw G p false x z ^ 2 - pw G p true y z ^ 2 =
      (1 - p ^ 2) / p * (pf G p false x z * pf G p true y z) := by
  by_cases hx : PR G false x z
  · have hy : PR G true y z := (PR_adj (b := false) h).mp hx
    have hde := pd_adj (b := false) h hx
    simp only [Bool.not_false] at hde
    have e1 := (pd_spec hx).1
    have e2 := (pd_spec hy).1
    simp only [pw, pf, hx, hy, ite_true]
    rw [sq_sub_sq hp e1 e2 hde]
    ring
  · have hy : ¬ PR G true y z := fun hy => hx ((PR_adj (b := false) h).mpr hy)
    simp [pw, pf, hx, hy]

theorem uv_edge (hp : 0 < p) {x y : V} (h : G.Adj x y) (z : V) :
    uv G p lv x z + uv G p lv y z = (1 - p ^ 2) / p *
      (Fv G p lv true x z * Fv G p lv false y z + Fv G p lv false x z * Fv G p lv true y z) := by
  have h1 := pw_edge hp h z
  have h2 := pw_edge hp h.symm z
  unfold uv Fv
  linear_combination ((2 : ℝ) ^ lv z) ^ 2 * h1 + ((2 : ℝ) ^ lv z) ^ 2 * h2

/-- Without odd cycles of length at most `2T`, one of the two distances exceeds `T`. -/
theorem pw_small (hp : 0 ≤ p) (hp1 : p ≤ 1) {T : ℕ}
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → 2 * T < c.length) (x z : V) :
    pw G p false x z ^ 2 ≤ p ^ (2 * T) ∨ pw G p true x z ^ 2 ≤ p ^ (2 * T) := by
  have key : ∀ b, PR G b x z → T ≤ pd G b x z → pw G p b x z ^ 2 ≤ p ^ (2 * T) := by
    intro b hb hT
    simp only [pw, hb, ite_true]
    rw [← pow_mul, mul_comm]
    exact pow_le_pow_of_le_one hp hp1 (by omega)
  by_cases h0 : PR G false x z
  · by_cases h1 : PR G true x z
    · have := pd_sum_gt hno h0 h1
      by_cases hT : T ≤ pd G false x z
      · exact Or.inl (key false h0 hT)
      · exact Or.inr (key true h1 (by omega))
    · right; simp only [pw, h1, ite_false]; nlinarith [pow_nonneg hp (2 * T)]
  · left; simp only [pw, h0, ite_false]; nlinarith [pow_nonneg hp (2 * T)]

end Labels

/-- If one of `a, b` is at most `δ`, then `a + b ≤ max a b + δ` and
`|a - b| ≥ max a b - δ`. -/
theorem max_min_aux {a b δ : ℝ} (h : a ≤ δ ∨ b ≤ δ) :
    a + b ≤ max a b + δ ∧ max a b - δ ≤ |a - b| := by
  rcases le_total a b with hab | hab
  · rw [max_eq_right hab, abs_sub_comm, abs_of_nonneg (by linarith)]
    rcases h with h | h <;> constructor <;> linarith
  · rw [max_eq_left hab, abs_of_nonneg (by linarith)]
    rcases h with h | h <;> constructor <;> linarith

/-- The row estimate `R_x ≤ 2 Y_x` of Section 3, with an additive error `s`. -/
theorem row_est {V : Type*} [Fintype V] [Nonempty V] (a s : V → ℝ) (ha : ∀ z, 0 ≤ a z)
    (hs0 : ∀ z, 0 ≤ s z) (hs : ∑ z, s z ≤ 1 / 4) (x0 : V) (hx0 : 1 ≤ a x0) (n : ℝ)
    (hn : ∀ z, a z - s z ≤ n) :
    0 < n ∧ (∑ z, a z + ∑ z, s z) / (2 * n) ≤ (∑ z, a z) / univ.sup' univ_nonempty a := by
  obtain ⟨z0, -, hz0⟩ := Finset.exists_mem_eq_sup' (univ_nonempty (α := V)) a
  set M := univ.sup' univ_nonempty a
  have hM1 : 1 ≤ M := hx0.trans (Finset.le_sup' a (mem_univ x0))
  have hsz : s z0 ≤ 1 / 4 := (Finset.single_le_sum (fun z _ => hs0 z) (mem_univ z0)).trans hs
  have hnM : M - 1 / 4 ≤ n := by have := hn z0; rw [← hz0] at this; linarith
  have hn0 : 0 < n := by linarith
  have hSM : M ≤ ∑ z, a z := by
    rw [hz0]; exact Finset.single_le_sum (fun z _ => ha z) (mem_univ z0)
  refine ⟨hn0, ?_⟩
  rw [div_le_div_iff₀ (by positivity) (by linarith)]
  have hS0 : 0 ≤ ∑ z, s z := Finset.sum_nonneg fun z _ => hs0 z
  nlinarith [mul_le_mul_of_nonneg_left hnM (by linarith : (0 : ℝ) ≤ ∑ z, a z),
    mul_le_mul_of_nonneg_left hs (by linarith : (0 : ℝ) ≤ M),
    mul_le_mul_of_nonneg_left hSM (by linarith : (0 : ℝ) ≤ M - 3 / 4)]

end Erdos609ShortOddCycles
