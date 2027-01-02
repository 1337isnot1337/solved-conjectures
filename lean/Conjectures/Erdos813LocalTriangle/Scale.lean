import Conjectures.Erdos813LocalTriangle.Weights
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-!
# Selecting centers at one scale

The written proof uses `q = A^(1/8)`, parameters `H` and `B` and scales `λ`. Here `H = g^48`,
`B = g` and `λ = μ^6`, which makes all exponents integers.
-/

open Finset Classical

noncomputable section

namespace Erdos813LocalTriangle

universe u
variable {V : Type u} [Fintype V] {G : SimpleGraph V} {A : ℕ}

/-- Solving the inequalities behind equation (10). -/
theorem solve_three {N B L σ K a b S : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (hK : 0 ≤ K) (h1 : a ^ 2 ≤ N * B * (a + L * b)) (h2 : b ^ 2 ≤ S * a)
    (h3 : S ≤ N * σ) (h4 : 4 * B ^ 2 * L ^ 2 * σ ≤ K ^ 3) : a ≤ N * (2 * B + K) := by
  by_contra hc
  rw [not_le] at hc
  have hNK : 0 ≤ N * K := by positivity
  have hNB : 0 ≤ N * B := by positivity
  have h5 : 2 * (N * B) < a := by nlinarith
  have h6 : N * K < a := by nlinarith
  have ha0 : 0 < a := lt_of_le_of_lt hNK h6
  have h7 : a ^ 2 ≤ 2 * (N * B * L * b) := by nlinarith
  have h8 : a ^ 4 ≤ 4 * (N * B * L) ^ 2 * b ^ 2 := by
    calc a ^ 4 = (a ^ 2) ^ 2 := by ring
      _ ≤ (2 * (N * B * L * b)) ^ 2 := by gcongr
      _ = _ := by ring
  have h9 : a ^ 4 ≤ (N * K) ^ 3 * a := by
    calc a ^ 4 ≤ 4 * (N * B * L) ^ 2 * b ^ 2 := h8
      _ ≤ 4 * (N * B * L) ^ 2 * (N * σ * a) := by
          gcongr
          exact h2.trans (by gcongr)
      _ = N ^ 3 * (4 * B ^ 2 * L ^ 2 * σ) * a := by ring
      _ ≤ N ^ 3 * K ^ 3 * a := by gcongr
      _ = _ := by ring
  have h10 : a ^ 3 ≤ (N * K) ^ 3 := by
    refine le_of_mul_le_mul_right ?_ ha0
    calc a ^ 3 * a = a ^ 4 := by ring
      _ ≤ _ := h9
  exact absurd h10 (not_le.2 (by gcongr))

/-- Solving a quadratic inequality. -/
theorem solve_two {N B E J K a : ℝ} (hN : 0 < N) (ha : 0 ≤ a) (hB : 0 ≤ B) (hK : 0 ≤ K)
    (h1 : a ^ 2 ≤ N * B * (a + E)) (h3 : E ≤ N * J) (h4 : 2 * B * J ≤ K ^ 2) :
    a ≤ N * (2 * B + K) := by
  by_contra hc
  rw [not_le] at hc
  have hNK : 0 ≤ N * K := by positivity
  have hNB : 0 ≤ N * B := by positivity
  have h5 : 2 * (N * B) < a := by nlinarith
  have h6 : N * K < a := by nlinarith
  have h7 : a ^ 2 ≤ 2 * (N * B * E) := by nlinarith
  have h8 : a ^ 2 ≤ (N * K) ^ 2 := by
    calc a ^ 2 ≤ 2 * (N * B * E) := h7
      _ ≤ 2 * (N * B * (N * J)) := by gcongr
      _ = N ^ 2 * (2 * B * J) := by ring
      _ ≤ N ^ 2 * K ^ 2 := by gcongr
      _ = _ := by ring
  exact absurd h8 (not_le.2 (by gcongr))

/-- The square sum over a collection of rows bounds their number. -/
theorem card_rows_le (G : SimpleGraph V) (X R : V → Finset V) (hR : ∀ v, R v ⊆ nb G v) (θ : ℝ)
    (hθ : 0 ≤ θ) (h : ∀ v, ∀ u ∈ R v, θ ≤ tt X v u) :
    ((∑ v, #(R v) : ℕ) : ℝ) * θ ^ 2 ≤ TT G X := by
  unfold TT
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun v _ => ?_
  calc (#(R v) : ℝ) * θ ^ 2 = ∑ u ∈ R v, θ ^ 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ u ∈ R v, (tt X v u : ℝ) ^ 2 := by gcongr with u hu; exact h v u hu
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg (hR v) fun _ _ _ => by positivity

/-- Equation (10) in the form used here. -/
theorem Good.pairs_bound (h : Good G A) {X : V → Finset V} (R : V → Finset V) {L : ℕ}
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {N σ Λ K : ℝ} (hN : N = Fintype.card V) (hN0 : 0 < N)
    (hΛ : (L : ℝ) ≤ Λ) (hK : 0 ≤ K) (hs : ((∑ v, #(R v) : ℕ) : ℝ) ≤ N * σ)
    (hc : 4 * ((A : ℝ) ^ 3) ^ 2 * Λ ^ 2 * σ ≤ K ^ 3) :
    (P2 G X R : ℝ) ≤ N * (2 * (A : ℝ) ^ 3 + K) := by
  refine solve_three (L := Λ) (b := P1 G X R) (S := ((∑ v, #(R v) : ℕ) : ℝ)) hN0
    (Nat.cast_nonneg _) (by positivity) hK ?_ (by exact_mod_cast P1_sq_le G X R) hs hc
  have h1 := (h.tips_two X R).trans (Nat.mul_le_mul_left _
    (Nat.add_le_add_left (E2_le_weight G X R L hL) _))
  have h2 : (P2 G X R : ℝ) ^ 2 ≤ Fintype.card V * (A : ℝ) ^ 3 * (P2 G X R + L * P1 G X R) := by
    exact_mod_cast h1
  rw [hN]
  refine h2.trans ?_
  gcongr

/-- The ordered edges of one scale. -/
def scaleRows (G : SimpleGraph V) (X : V → Finset V) (p A : ℕ) (q g μ : ℝ) (v : V) : Finset V :=
  (nb G v).filter fun u => p * tt X v u ≤ 4 * A ∧ 2 ≤ tt X v u ∧
    q ^ 4 * g ^ 12 / (64 * μ ^ 6) ≤ tt X v u ∧ (tt X v u : ℝ) ≤ q ^ 4 * g ^ 12 / μ ^ 6

/-- Equation (14): the number of edges among the rows of one scale. -/
theorem Good.scale_edges (h : Good G A) {X : V → Finset V} (hX : ∀ u, X u ⊆ nb G u) {p L : ℕ}
    (hL : ∀ u, ∀ z ∈ X u, LL G X u z ≤ L) {q g μ N : ℝ} (hq : 1 ≤ q) (hg : 1 ≤ g) (hμ : 1 ≤ μ)
    (hA : (A : ℝ) = q ^ 8) (hN : N = Fintype.card V) (hN0 : 0 < N)
    (hΛ : (L : ℝ) ≤ q ^ 7 * g ^ 49) (hT : (TT G X : ℝ) ≤ N * (q ^ 18 * g ^ 48)) :
    ((∑ v, ∑ u ∈ scaleRows G X p A q g μ v,
      #(nb G u ∩ scaleRows G X p A q g μ v) : ℕ) : ℝ) * (q ^ 4 * g ^ 12 / (64 * μ ^ 6)) ^ 2 ≤
      N * (824 * (q ^ 24 * g ^ 82 * μ ^ 8)) := by
  set R := scaleRows G X p A q g μ with hRdef
  set θ := q ^ 4 * g ^ 12 / (64 * μ ^ 6) with hθ
  have hμ0 : 0 < μ := by linarith
  have hq0 : 0 < q := by linarith
  have hg0 : 0 < g := by linarith
  have hθ0 : 0 < θ := by positivity
  have hRn : ∀ v, R v ⊆ nb G v := fun v => filter_subset _ _
  have hmem : ∀ v u, u ∈ R v ↔ u ∈ nb G v ∧ p * tt X v u ≤ 4 * A ∧ 2 ≤ tt X v u ∧
      θ ≤ tt X v u ∧ (tt X v u : ℝ) ≤ q ^ 4 * g ^ 12 / μ ^ 6 := fun v u => mem_filter
  have hsym : ∀ u v, u ∈ R v → v ∈ R u := by
    intro u v hu
    rw [hmem] at hu ⊢
    rw [tt_comm X u v]
    exact ⟨mem_nb.2 (mem_nb.1 hu.1).symm, hu.2⟩
  have hs : ((∑ v, #(R v) : ℕ) : ℝ) ≤ N * (4096 * (q ^ 10 * g ^ 24 * μ ^ 12)) := by
    have h1 := (card_rows_le G X R hRn θ hθ0.le fun v u hu => ((hmem v u).1 hu).2.2.2.1).trans hT
    refine le_of_mul_le_mul_right (h1.trans (le_of_eq ?_)) (pow_pos hθ0 2)
    rw [hθ]; field_simp; norm_num
  have hP2 := h.pairs_bound R hL (σ := 4096 * (q ^ 10 * g ^ 24 * μ ^ 12))
    (K := 32 * (q ^ 24 * g ^ 41 * μ ^ 4)) hN hN0 hΛ (by positivity) hs (by
      rw [hA]
      calc 4 * ((q ^ 8) ^ 3) ^ 2 * (q ^ 7 * g ^ 49) ^ 2 * (4096 * (q ^ 10 * g ^ 24 * μ ^ 12))
          = 16384 * (q ^ 72 * g ^ 122 * μ ^ 12) := by ring
        _ ≤ 32768 * (q ^ 72 * g ^ 123 * μ ^ 12) := by
            gcongr
            · norm_num
            · norm_num
        _ = _ := by ring)
  have hP2' : (P2 G X R : ℝ) ≤ N * (34 * (q ^ 24 * g ^ 41 * μ ^ 4)) := by
    refine hP2.trans ?_
    gcongr
    have : q ^ 24 * 1 * 1 ≤ q ^ 24 * g ^ 41 * μ ^ 4 := by
      gcongr <;> exact one_le_pow₀ ‹_›
    rw [hA]
    calc _ = 2 * (q ^ 24 * 1 * 1) + 32 * (q ^ 24 * g ^ 41 * μ ^ 4) := by ring
      _ ≤ _ := by linarith
  have hP1 : (P1 G X R : ℝ) ≤ N * (400 * (q ^ 17 * g ^ 33 * μ ^ 8)) := by
    refine le_of_sq_le_sq ?_ (by positivity)
    have h1 : (P1 G X R : ℝ) ^ 2 ≤ ((∑ v, #(R v) : ℕ) : ℝ) * P2 G X R := by
      exact_mod_cast P1_sq_le G X R
    calc _ ≤ _ := h1
      _ ≤ (N * (4096 * (q ^ 10 * g ^ 24 * μ ^ 12))) * (N * (34 * (q ^ 24 * g ^ 41 * μ ^ 4))) := by
          gcongr
      _ = N ^ 2 * (139264 * (q ^ 34 * g ^ 65 * μ ^ 16)) := by ring
      _ ≤ N ^ 2 * (160000 * (q ^ 34 * g ^ 66 * μ ^ 16)) := by
          gcongr
          · norm_num
          · norm_num
      _ = _ := by ring
  have hmain := h.edges_among hX R hRn hsym L hL
  have hlow : ((∑ v, ∑ u ∈ R v, #(nb G u ∩ R v) : ℕ) : ℝ) * (θ ^ 2 / 2) ≤
      ((∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) : ℕ) : ℝ) := by
    push_cast
    rw [sum_mul]
    refine sum_le_sum fun v _ => ?_
    rw [sum_mul]
    refine sum_le_sum fun u _ => ?_
    rw [← nsmul_eq_mul, ← sum_const]
    refine sum_le_sum fun w hw => ?_
    have hw := (hmem v w).1 (mem_inter.1 hw).2
    rw [Nat.cast_sub (by omega)]
    have h2 : (2 : ℝ) ≤ tt X v w := by exact_mod_cast hw.2.2.1
    have h3 := hw.2.2.2.1
    push_cast
    nlinarith
  have hup : ((∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) : ℕ) : ℝ) ≤
      N * (412 * (q ^ 24 * g ^ 82 * μ ^ 8)) := by
    have h1 : ((∑ v, ∑ u ∈ R v, ∑ w ∈ nb G u ∩ R v, tt X v w * (tt X v w - 1) : ℕ) : ℝ) ≤
        L * P1 G X R + 12 * L * (A : ℝ) ^ 2 * N := by
      rw [hN]; exact_mod_cast hmain
    refine h1.trans ?_
    calc (L : ℝ) * P1 G X R + 12 * L * (A : ℝ) ^ 2 * N
        ≤ (q ^ 7 * g ^ 49) * (N * (400 * (q ^ 17 * g ^ 33 * μ ^ 8))) +
          12 * (q ^ 7 * g ^ 49) * (q ^ 8) ^ 2 * N := by rw [hA]; gcongr
      _ = N * (400 * (q ^ 24 * g ^ 82 * μ ^ 8)) + N * (12 * (q ^ 23 * g ^ 49 * 1)) := by ring
      _ ≤ N * (400 * (q ^ 24 * g ^ 82 * μ ^ 8)) + N * (12 * (q ^ 24 * g ^ 82 * μ ^ 8)) := by
          gcongr
          · norm_num
          · norm_num
          · exact one_le_pow₀ hμ
      _ = _ := by ring
  nlinarith

end Erdos813LocalTriangle
