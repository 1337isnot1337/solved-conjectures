module

public import Conjectures.AbreuBrondaniAdjacencyNG
public import Mathlib.Data.Nat.Dist

/-!
# The equality case of the adjacency Nordhaus–Gaddum bound

Let `λ₂(G)` be the second-largest adjacency eigenvalue of `G`, counted with multiplicity.  The
module `Conjectures.AbreuBrondaniAdjacencyNG` proves `λ₂(G) + λ₂(Gᶜ) ≤ -1 + √(n²/2 - n + 1)` for
every finite simple graph `G` on `n ≥ 2` vertices, the inequality of Conjecture 17 of Abreu,
Brondani, de Lima and Oliveira, and shows that every four-class path blow-up with classes of equal
size attains it.  This module proves that no other graph does.

* `equality_iff`: equality holds if and only if `n = 4t` for some `t ≥ 1` and `G` is isomorphic to
  `pathBlowup t`.
* `sharp_bound`: the inequality and its equality case for graphs on `Fin n`, with the path blow-up
  described by labels in `Fin 4`.
* `seidel_spread_sq_eq_iff`: the Seidel matrices of order `n ≥ 2` of maximum spread are exactly the
  two-block matrices whose block sizes differ by at most one.

## Outline of the proof

Let `S` be a Seidel matrix and let `w, z` be unit vectors.  Then `wᵀSw - zᵀSz` is the sum of
`S i j * (w i * w j - z i * z j)` over all `i, j`.  There is a switched threshold matrix `T` whose
off-diagonal entries have the signs of the nonzero coefficients `w i * w j - z i * z j`
(`exists_threshold`).  So `T` gives at least the value of `S`, and if the two values agree, then
`T = S` wherever the coefficient is nonzero (`comparison`).

Suppose that `S` has order `n ≥ 4` and that `wᵀSw - zᵀSz` is the maximum `√M_n`, where
`M_n = (n-2)² + 4⌊n²/4⌋`.  Then `T` attains it as well.  Since `T` has no eigenvalue in the open
interval `(-1, 1)`, its trace identities force all but two of its eigenvalues to be `±1`.  It
follows that `w` and `z` are eigenvectors of `T`, and that `T² - I` is a linear combination of `wwᵀ`
and `zzᵀ` (`spread_equality`).  So every `3 × 3` minor of `T² - I` is zero, which leaves at most two
blocks (`exists_twoBlock`).  The written proof takes this step from a classification theorem of
Haemers and Topcu.  On a two-block matrix no coefficient `w i * w j - z i * z j` with `i ≠ j`
vanishes (`quotient_algebra`), hence `S = T` (`twoBlock_of_extremal`).

If `G` attains equality in the adjacency bound, then its Seidel matrix attains the maximum for unit
vectors `w` and `z` that are orthogonal to the all-ones vector.  They span the same plane as the two
signed block indicators, so the switching signs sum to zero on each block
(`balanced_twoBlock_of_equality`).  The two signs on the two blocks give the four classes of the
path blow-up (`exists_labelling_of_twoBlock`).
-/

@[expose] public section

namespace AbreuBrondaniEqualityCase

open Matrix Finset AbreuBrondaniAdjacencyNG
open scoped BigOperators

variable {V : Type*} [Fintype V] [DecidableEq V]

/-! ## The threshold completion -/

/-- For any two real vectors `w, z` there is a switched threshold matrix `T = thrV e σ c` such that
`T i j * (w i * w j - z i * z j) ≥ 0` for all `i, j`.  The construction is the one inside the proof
of `AbreuBrondaniAdjacencyNG.seidel_bilinear_bound`, for `p = w + z` and `q = w - z`.  It is
repeated here because that theorem states only the resulting inequality. -/
lemma exists_threshold (w z : V → ℝ) :
    ∃ (e : Fin (Fintype.card V) ≃ V) (σ : V → ℝ) (c : ℕ → ℝ),
      (∀ i, σ i = 1 ∨ σ i = -1) ∧ (∀ k, c k = 1 ∨ c k = -1) ∧
      ∀ i j, 0 ≤ thrV e σ c i j * (w i * w j - z i * z j) := by
  classical
  set p : V → ℝ := fun i => w i + z i with hp
  set q : V → ℝ := fun i => w i - z i with hq
  set σ : V → ℝ := fun i => if 0 ≤ p i then 1 else -1 with hσdef
  have hσ : ∀ i, σ i = 1 ∨ σ i = -1 := fun i => by
    simp only [hσdef]; split_ifs <;> simp
  have hσp : ∀ i, σ i * p i = |p i| := fun i => by
    simp only [hσdef]; split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  have hσq : ∀ i, |σ i * q i| = |q i| := fun i => by
    rw [abs_mul]; rcases hσ i with h | h <;> rw [h] <;> simp
  set key : V → ℝ := fun i => |q i| / (|p i| + |q i|)
  set e0 : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  set e : Fin (Fintype.card V) ≃ V := (Tuple.sort (key ∘ e0)).trans e0
  have hmono : Monotone (fun k => key (e k)) := Tuple.monotone_sort (key ∘ e0)
  set c : ℕ → ℝ := fun l => if h : l < Fintype.card V then
    (if 0 ≤ σ (e ⟨l, h⟩) * q (e ⟨l, h⟩) then 1 else -1) else 1 with hcdef
  have hc : ∀ l, c l = 1 ∨ c l = -1 := fun l => by
    simp only [hcdef]; split_ifs <;> simp
  have hcq : ∀ l : Fin (Fintype.card V), c l.val * (σ (e l) * q (e l)) = |q (e l)| := fun l => by
    simp only [hcdef, l.isLt, dite_true, Fin.eta]
    rw [← hσq (e l)]
    split_ifs with h
    · rw [abs_of_nonneg h, one_mul]
    · rw [abs_of_neg (lt_of_not_ge h)]; ring
  refine ⟨e, σ, c, hσ, hc, ?_⟩
  have hord : ∀ k l : Fin (Fintype.card V), k < l →
      0 ≤ thrV e σ c (e k) (e l) * (w (e k) * w (e l) - z (e k) * z (e l)) := by
    intro k l hkl
    have hT : thrV e σ c (e k) (e l) = σ (e k) * σ (e l) * c l.val := by
      simp only [thrV, e.injective.ne (ne_of_lt hkl), ↓reduceIte, e.symm_apply_apply]
      rw [max_eq_right (le_of_lt (Fin.lt_def.mp hkl))]
    have hcr := key_cross _ _ _ _ (abs_nonneg (p (e k))) (abs_nonneg (q (e k)))
      (abs_nonneg (p (e l))) (abs_nonneg (q (e l))) (hmono (le_of_lt hkl))
    have h2 : -|q (e k)| ≤ c l.val * (σ (e k) * q (e k)) := by
      have : |c l.val * (σ (e k) * q (e k))| = |q (e k)| := by
        rw [abs_mul, hσq]; rcases hc l.val with h | h <;> rw [h] <;> simp
      rw [← this]; exact neg_abs_le _
    have hid : 2 * (σ (e k) * σ (e l) * c l.val * (w (e k) * w (e l) - z (e k) * z (e l))) =
        (σ (e k) * p (e k)) * (c l.val * (σ (e l) * q (e l))) +
        (σ (e l) * p (e l)) * (c l.val * (σ (e k) * q (e k))) := by
      simp only [hp, hq]; ring
    rw [hσp, hσp, hcq l] at hid
    rw [hT]
    nlinarith [mul_le_mul_of_nonneg_left h2 (abs_nonneg (p (e l)))]
  intro i j
  obtain ⟨k, rfl⟩ := e.surjective i
  obtain ⟨l, rfl⟩ := e.surjective j
  rcases lt_trichotomy k l with h | h | h
  · exact hord k l h
  · subst h; simp [thrV]
  · have := hord l k h
    rwa [thrV_symm, mul_comm (w (e l)), mul_comm (z (e l))] at this

omit [DecidableEq V] in
/-- The difference of two quadratic forms of the same matrix, written entry by entry. -/
lemma quad_sub_eq_sum (D : Matrix V V ℝ) (w z : V → ℝ) :
    w ⬝ᵥ (D *ᵥ w) - z ⬝ᵥ (D *ᵥ z) = ∑ i, ∑ j, D i j * (w i * w j - z i * z j) := by
  simp only [dotProduct, Matrix.mulVec, Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

omit [DecidableEq V] in
/-- Let `S` have entries of absolute value at most one, and let every entry of `T` be `±1` or equal
to the entry of `S`, with `T i j * (w i * w j - z i * z j) ≥ 0`.  Then
`wᵀSw - zᵀSz ≤ wᵀTw - zᵀTz`, and if the two sides are equal, then `T i j = S i j` wherever
`w i * w j - z i * z j ≠ 0`. -/
lemma comparison {S T : Matrix V V ℝ} (hS : ∀ i j, |S i j| ≤ 1)
    (hT : ∀ i j, (T i j = 1 ∨ T i j = -1) ∨ T i j = S i j) (w z : V → ℝ)
    (hsign : ∀ i j, 0 ≤ T i j * (w i * w j - z i * z j)) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) ≤ w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z) ∧
      (w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z) ≤ w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) →
        ∀ i j, w i * w j - z i * z j ≠ 0 → T i j = S i j) := by
  have hnn : ∀ i j, 0 ≤ (T i j - S i j) * (w i * w j - z i * z j) := by
    intro i j
    rcases hT i j with h | h
    · exact pair_nonneg _ _ _ h (hS i j) (hsign i j)
    · rw [h, sub_self, zero_mul]
  have hsum : ∑ i, ∑ j, (T i j - S i j) * (w i * w j - z i * z j) =
      (w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z)) - (w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)) := by
    simp only [quad_sub_eq_sum, sub_mul, Finset.sum_sub_distrib]
  have hrow : ∀ i, 0 ≤ ∑ j, (T i j - S i j) * (w i * w j - z i * z j) := fun i =>
    Finset.sum_nonneg fun j _ => hnn i j
  have h0 := Finset.sum_nonneg fun i (_ : i ∈ Finset.univ) => hrow i
  refine ⟨by linarith, fun hle i j hij => ?_⟩
  have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => hrow i).mp
    (le_antisymm (by linarith) h0) i (Finset.mem_univ i)
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hnn i j).mp h1 j (Finset.mem_univ j)
  exact sub_eq_zero.mp ((mul_eq_zero.mp h2).resolve_right hij)

/-! ## Equality in the spread estimate -/

/-- The equality case of `AbreuBrondaniAdjacencyNG.spread_sq_le_Mn`, by the argument of its proof.
Let `n ≥ 2` real numbers have absolute value at least one, sum zero and square sum `n(n-1)`.  If the
squared difference of two of them reaches `M_n`, then all the others are `±1`, and the sum of these
two has absolute value at most one. -/
lemma sq_eq_one_of_spread_eq (μ : V → ℝ) (hn : 2 ≤ Fintype.card V) (heig : ∀ k, 1 ≤ |μ k|)
    (hsq : ∑ k, μ k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, μ k = 0) (kM km : V) (hk : kM ≠ km)
    (hmax : Mn (Fintype.card V) ≤ (μ kM - μ km) ^ 2) :
    (∀ k, k ≠ kM → k ≠ km → μ k ^ 2 = 1) ∧ (μ kM + μ km) ^ 2 ≤ 1 := by
  set n := Fintype.card V
  set F := (Finset.univ.erase kM).erase km
  have hkmF : km ∈ Finset.univ.erase kM := Finset.mem_erase.mpr ⟨Ne.symm hk, Finset.mem_univ _⟩
  have hcard : F.card = n - 2 := by
    rw [Finset.card_erase_of_mem hkmF, Finset.card_erase_of_mem (Finset.mem_univ _),
      Finset.card_univ]; omega
  have split : ∀ g : V → ℝ, ∑ k, g k = g kM + (g km + ∑ k ∈ F, g k) := by
    intro g
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ kM), ← Finset.add_sum_erase _ _ hkmF]
  -- `E` is the total excess of the other absolute values over one, and `δ` that of the squares
  set E := ∑ k ∈ F, (|μ k| - 1)
  set δ := ∑ k ∈ F, (μ k ^ 2 - 1) with hδ
  have hE0 : 0 ≤ E := Finset.sum_nonneg fun k _ => by linarith [heig k]
  have hEδ : 2 * E ≤ δ := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun k _ => by nlinarith [sq_abs (μ k), heig k]
  have hsum : (μ kM + μ km) ^ 2 + 2 * δ ≤ Kc n - Mn n := by
    have h1 : ∑ k ∈ F, μ k ^ 2 = ((n : ℝ) - 2) + δ := by
      rw [hδ, Finset.sum_sub_distrib, Finset.sum_const, hcard, nsmul_eq_mul, mul_one,
        Nat.cast_sub hn]
      push_cast; ring
    have h2 := hsq
    rw [split fun k => μ k ^ 2, h1] at h2
    simp only [Kc]
    nlinarith
  suffices hE : E ≤ 0 by
    refine ⟨fun k h1 h2 => ?_, ?_⟩
    · have hkF : k ∈ F := Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
      have h := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => by linarith [heig k]).mp
        (le_antisymm hE hE0) k hkF
      rw [← sq_abs, show |μ k| = 1 by linarith, one_pow]
    · have : Kc n - Mn n ≤ 1 := by
        rcases Nat.even_or_odd n with h | h
        · rw [Mn_even h]; norm_num
        · rw [Mn_odd h]; linarith
      linarith
  rcases Nat.even_or_odd n with he | ho
  · rw [Mn_even he] at hsum
    nlinarith [sq_nonneg (μ kM + μ km)]
  · -- odd order: there are an odd number of others, so their signs do not sum to zero
    rw [Mn_odd ho] at hsum
    set sg : V → ℝ := fun k => if 0 ≤ μ k then 1 else -1 with hsg
    have ha : 1 ≤ |∑ k ∈ F, sg k| := one_le_abs_sum_signs F μ (by
      rw [hcard]; obtain ⟨t, ht⟩ := ho; exact ⟨t - 1, by omega⟩)
    have hb : |∑ k ∈ F, sg k * (|μ k| - 1)| ≤ E := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ => ?_)
      rw [abs_mul, abs_of_nonneg (by linarith [heig k] : 0 ≤ |μ k| - 1)]
      simp only [hsg]; split_ifs <;> simp
    have hab : μ kM + μ km = -(∑ k ∈ F, sg k + ∑ k ∈ F, sg k * (|μ k| - 1)) := by
      have h1 : ∑ k ∈ F, μ k = ∑ k ∈ F, sg k + ∑ k ∈ F, sg k * (|μ k| - 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [hsg]; split_ifs with h
        · rw [abs_of_nonneg h]; ring
        · rw [abs_of_neg (lt_of_not_ge h)]; ring
      have h2 := htr
      rw [split μ, h1] at h2
      linarith
    set a := ∑ k ∈ F, sg k
    set b := ∑ k ∈ F, sg k * (|μ k| - 1)
    by_contra hE
    push Not at hE
    by_cases hE1 : E ≤ 1
    · have h1 : 1 - E ≤ |a + b| := by
        have := abs_sub_abs_le_abs_sub a (-b)
        rw [sub_neg_eq_add, abs_neg] at this
        linarith
      have h2 : (1 - E) ^ 2 ≤ (μ kM + μ km) ^ 2 := by
        rw [hab, neg_sq, ← sq_abs (a + b)]
        exact pow_le_pow_left₀ (by linarith) h1 2
      nlinarith
    · nlinarith [sq_nonneg (μ kM + μ km)]

/-- A unit vector whose Rayleigh quotient equals an eigenvalue that lies strictly above all the
others (`s = 1`) or strictly below all the others (`s = -1`) is, up to sign, the corresponding
vector of the eigenbasis. -/
lemma extreme_vec {T : Matrix V V ℝ} (hT : T.IsHermitian) (k₀ : V) (s : ℝ)
    (hsep : ∀ k, k ≠ k₀ → 0 < s * (hT.eigenvalues k₀ - hT.eigenvalues k)) (w : V → ℝ)
    (hw : w ⬝ᵥ w = 1) (hq : w ⬝ᵥ (T *ᵥ w) = hT.eigenvalues k₀) :
    T *ᵥ w = hT.eigenvalues k₀ • w ∧ ∀ i j, w i * w j = ev hT k₀ i * ev hT k₀ j := by
  have hsum : ∑ k, s * (hT.eigenvalues k₀ - hT.eigenvalues k) * (w ⬝ᵥ ev hT k) ^ 2 = 0 := by
    have h1 := parseval hT w w
    have h2 := quad_expand hT w w
    rw [hw] at h1
    rw [hq] at h2
    have h3 : ∑ k, s * (hT.eigenvalues k₀ - hT.eigenvalues k) * (w ⬝ᵥ ev hT k) ^ 2 =
        s * (hT.eigenvalues k₀ * ∑ k, (w ⬝ᵥ ev hT k) * (w ⬝ᵥ ev hT k) -
          ∑ k, hT.eigenvalues k * (w ⬝ᵥ ev hT k) * (w ⬝ᵥ ev hT k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [h3, ← h1, ← h2]; ring
  have hzero : ∀ k, k ≠ k₀ → w ⬝ᵥ ev hT k = 0 := by
    intro k hk
    have h := (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => ?_)).mp hsum k (Finset.mem_univ k)
    · have := (mul_eq_zero.mp h).resolve_left (ne_of_gt (hsep k hk))
      exact pow_eq_zero_iff (two_ne_zero) |>.mp this
    · by_cases hk' : k = k₀
      · rw [hk']; simp
      · exact mul_nonneg (hsep k hk').le (sq_nonneg _)
  have hexp : w = (w ⬝ᵥ ev hT k₀) • ev hT k₀ := by
    have h := ev_expand hT w
    rwa [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hzero k hk, zero_smul])
      (fun h => absurd (Finset.mem_univ _) h)] at h
  have hone : (w ⬝ᵥ ev hT k₀) * (w ⬝ᵥ ev hT k₀) = 1 := by
    have h := parseval hT w w
    rw [Finset.sum_eq_single k₀ (fun k _ hk => by rw [hzero k hk, zero_mul])
      (fun h => absurd (Finset.mem_univ _) h), hw] at h
    exact h.symm
  set a := w ⬝ᵥ ev hT k₀
  refine ⟨?_, fun i j => ?_⟩
  · rw [hexp, mulVec_smul, ev_mulVec, smul_comm]
  · rw [hexp]
    simp only [Pi.smul_apply, smul_eq_mul]
    linear_combination (ev hT k₀ i * ev hT k₀ j) * hone

/-- The dot product of two rows of a real symmetric matrix, in terms of its eigenbasis. -/
lemma row_dot_row {T : Matrix V V ℝ} (hT : T.IsHermitian) (i j : V) :
    T i ⬝ᵥ T j = ∑ k, hT.eigenvalues k ^ 2 * (ev hT k i * ev hT k j) := by
  have h : ∀ i k, T i ⬝ᵥ ev hT k = hT.eigenvalues k * ev hT k i := fun i k => by
    simpa [Matrix.mulVec] using congrFun (ev_mulVec hT k) i
  rw [parseval hT]
  exact Finset.sum_congr rfl fun k _ => by rw [h, h]; ring

/-- **Equality in the spread bound.**  Let `T` be a real symmetric matrix of order `n ≥ 4` whose
eigenvalues have absolute value at least one, sum zero and square sum `n(n-1)`.  If two unit
vectors satisfy `wᵀTw - zᵀTz ≥ √M_n`, then `w` and `z` are eigenvectors for eigenvalues `M > 1` and
`m < -1` with `|M + m| ≤ 1`, and `T² = I + (M² - 1) wwᵀ + (m² - 1) zzᵀ`. -/
lemma spread_equality {T : Matrix V V ℝ} (hT : T.IsHermitian)
    (heig : ∀ k, 1 ≤ |hT.eigenvalues k|)
    (hsq : ∑ k, hT.eigenvalues k ^ 2 = (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1))
    (htr : ∑ k, hT.eigenvalues k = 0) (hn : 4 ≤ Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1)
    (hge : Real.sqrt (Mn (Fintype.card V)) ≤ w ⬝ᵥ (T *ᵥ w) - z ⬝ᵥ (T *ᵥ z)) :
    ∃ M m : ℝ, 1 < M ∧ m < -1 ∧ (M + m) ^ 2 ≤ 1 ∧ T *ᵥ w = M • w ∧ T *ᵥ z = m • z ∧
      ∀ i j, T i ⬝ᵥ T j = (if i = j then 1 else 0) +
        ((M ^ 2 - 1) * (w i * w j) + (m ^ 2 - 1) * (z i * z j)) := by
  set μ := hT.eigenvalues with hμ
  have hnR : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  -- `M_n > 16`, so the two extreme eigenvalues are far apart
  have hMn : 16 < Mn (Fintype.card V) := by
    rcases Nat.even_or_odd (Fintype.card V) with h | h
    · rw [Mn_even h, Kc]; nlinarith
    · rw [Mn_odd h, Kc]; nlinarith
  have hsqrt : 4 < Real.sqrt (Mn (Fintype.card V)) :=
    Real.lt_sqrt_of_sq_lt (by linarith)
  have hne : (Finset.univ : Finset V).Nonempty := by
    rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
  obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ μ hne
  obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ μ hne
  have hray := rayleigh_bounds hT kM km (fun k => hkM k (Finset.mem_univ _))
    (fun k => hkm k (Finset.mem_univ _))
  have hrw := (hray w).2
  have hrz := (hray z).1
  rw [hw, mul_one, ← hμ] at hrw
  rw [hz, mul_one, ← hμ] at hrz
  have hk : kM ≠ km := by
    intro h; rw [h] at hrw; linarith
  have hspread : Mn (Fintype.card V) ≤ (μ kM - μ km) ^ 2 := by
    rw [← Real.sq_sqrt (by linarith : 0 ≤ Mn (Fintype.card V))]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2
  obtain ⟨hone, hopp⟩ := sq_eq_one_of_spread_eq μ (by omega) heig hsq htr kM km hk hspread
  have hle := spread_sq_le_Mn μ (by omega) heig hsq htr kM km hk
  have hdiff : μ kM - μ km = Real.sqrt (Mn (Fintype.card V)) := by
    rw [← le_antisymm hle hspread, Real.sqrt_sq (by linarith)]
  have hsmall := abs_le.mp
    (abs_le_of_sq_le_sq (by linarith : (μ kM + μ km) ^ 2 ≤ 1 ^ 2) zero_le_one)
  have hM1 : 1 < μ kM := by linarith [hsmall.1]
  have hm1 : μ km < -1 := by linarith [hsmall.2]
  have hmid : ∀ k, k ≠ kM → k ≠ km → μ k ≤ 1 ∧ -1 ≤ μ k := fun k h1 h2 => by
    have := hone k h1 h2
    constructor <;> nlinarith
  obtain ⟨hTw, hwij⟩ := extreme_vec hT kM 1 (fun k hk => by
    rw [← hμ]
    by_cases hk' : k = km
    · rw [hk']; linarith
    · linarith [(hmid k hk hk').1]) w hw (by rw [← hμ]; linarith)
  obtain ⟨hTz, hzij⟩ := extreme_vec hT km (-1) (fun k hk => by
    rw [← hμ]
    by_cases hk' : k = kM
    · rw [hk']; linarith
    · linarith [(hmid k hk' hk).2]) z hz (by rw [← hμ]; linarith)
  refine ⟨μ kM, μ km, hM1, hm1, hopp, hTw, hTz, fun i j => ?_⟩
  have h1 : ∑ k, (μ k ^ 2 - 1) * (ev hT k i * ev hT k j) =
      (μ kM ^ 2 - 1) * (ev hT kM i * ev hT kM j) + (μ km ^ 2 - 1) * (ev hT km i * ev hT km j) :=
    Fintype.sum_eq_add kM km hk fun k hk => by rw [hone k hk.1 hk.2, sub_self, zero_mul]
  have h2 : T i ⬝ᵥ T j = ∑ k, ev hT k i * ev hT k j +
      ∑ k, (μ k ^ 2 - 1) * (ev hT k i * ev hT k j) := by
    rw [row_dot_row hT, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h2, ev_rows hT i j, h1, hwij, hzij]

/-! ## The block structure of an extremal threshold matrix -/

/-- `S` is a two-block matrix: its diagonal is zero and, up to the switching signs `τ` and the
overall sign `ε`, its off-diagonal entries are `1` between two elements of `B` and `-1` otherwise.
For `τ = 1` and `ε = 1`, switching the complement of `B` changes the entries between `B` and its
complement to `1`.  This gives the matrix `T₀` of the written proof, which is
`AbreuBrondaniAdjacencyNG.blockSeidel p q` when `B` has `p` elements and its complement has `q`. -/
def IsTwoBlock (S : Matrix V V ℝ) (B : Finset V) (τ : V → ℝ) (ε : ℝ) : Prop :=
  (∀ i, τ i = 1 ∨ τ i = -1) ∧ (ε = 1 ∨ ε = -1) ∧ (∀ i, S i i = 0) ∧
    ∀ i j, i ≠ j → S i j = ε * (τ i * τ j) * (if i ∈ B ∧ j ∈ B then 1 else -1)

/-- The product of two rows of a switched threshold matrix.  The set `I` collects the positions,
other than `i` and `j`, at which the two unswitched rows have opposite signs. -/
lemma thrV_row_dot {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (i j : Fin n) (hij : i ≠ j) (I : Finset ℕ)
    (hI : I ⊆ Finset.range n) (hiI : i.val ∉ I) (hjI : j.val ∉ I)
    (h : ∀ l < n, l ≠ i.val → l ≠ j.val →
      c (max i.val l) * c (max j.val l) = if l ∈ I then -1 else 1) :
    thrV e σ c (e i) ⬝ᵥ thrV e σ c (e j) =
      σ (e i) * σ (e j) * ((n : ℝ) - 2 - 2 * (I.card : ℝ)) := by
  have hσ2 : ∀ x, σ x * σ x = 1 := fun x => by rcases hσ x with h | h <;> rw [h] <;> norm_num
  have hterm : ∀ l : Fin n, thrV e σ c (e i) (e l) * thrV e σ c (e j) (e l) =
      σ (e i) * σ (e j) * (1 - (if i.val = l.val then 1 else 0) -
        (if j.val = l.val then 1 else 0) - 2 * (if l.val ∈ I then 1 else 0)) := by
    intro l
    by_cases h1 : i = l
    · subst h1
      have : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
      simp [thrV, hiI, this]
    by_cases h2 : j = l
    · subst h2
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      simp [thrV, hjI, this]
    have h1' : i.val ≠ l.val := fun h => h1 (Fin.ext h)
    have h2' : j.val ≠ l.val := fun h => h2 (Fin.ext h)
    have hl := h l.val l.isLt (Ne.symm h1') (Ne.symm h2')
    simp only [thrV, e.injective.ne h1, e.injective.ne h2, ↓reduceIte, e.symm_apply_apply, h1',
      h2', sub_zero]
    have : σ (e i) * σ (e l) * c (max i.val l.val) * (σ (e j) * σ (e l) * c (max j.val l.val)) =
        σ (e i) * σ (e j) * (c (max i.val l.val) * c (max j.val l.val)) := by
      linear_combination (σ (e i) * σ (e j) * (c (max i.val l.val) * c (max j.val l.val))) *
        hσ2 (e l)
    rw [this, hl]
    split_ifs <;> ring
  rw [dotProduct, ← e.sum_comp, Finset.sum_congr rfl fun l _ => hterm l, ← Finset.mul_sum,
    Fin.sum_univ_eq_sum_range (fun k => (1 : ℝ) - (if i.val = k then 1 else 0) -
      (if j.val = k then 1 else 0) - 2 * (if k ∈ I then 1 else 0)) n]
  congr 1
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
    Finset.sum_ite_eq, Finset.sum_ite_eq, Finset.sum_ite_mem, Finset.inter_eq_right.mpr hI]
  simp only [Finset.mem_range, i.isLt, j.isLt, ↓reduceIte, Finset.sum_const, Finset.card_range,
    nsmul_eq_mul, mul_one]
  ring

/-- For a diagonal bilinear form on the plane, the Gram determinant of any three vectors is zero. -/
lemma plane_gram (a b w₁ z₁ w₂ z₂ w₃ z₃ : ℝ) :
    (a * (w₁ * w₁) + b * (z₁ * z₁)) * (a * (w₂ * w₂) + b * (z₂ * z₂)) *
        (a * (w₃ * w₃) + b * (z₃ * z₃)) +
      2 * (a * (w₁ * w₂) + b * (z₁ * z₂)) * (a * (w₁ * w₃) + b * (z₁ * z₃)) *
        (a * (w₂ * w₃) + b * (z₂ * z₃)) -
      (a * (w₁ * w₁) + b * (z₁ * z₁)) * (a * (w₂ * w₃) + b * (z₂ * z₃)) ^ 2 -
      (a * (w₂ * w₂) + b * (z₂ * z₂)) * (a * (w₁ * w₃) + b * (z₁ * z₃)) ^ 2 -
      (a * (w₃ * w₃) + b * (z₃ * z₃)) * (a * (w₁ * w₂) + b * (z₁ * z₂)) ^ 2 = 0 := by
  ring

/-- **A second sign change is at the last position.**  Let `T` be a switched threshold matrix of
order `n` for which `T² - I` has the form `κ₁ wwᵀ + κ₂ zzᵀ`.  If the sign sequence `c`, read from
position `1`, first changes at position `a` and changes again at position `r`, then `r = n - 1`.
Indeed, the determinant of `T² - I` on the positions `0, a, r` is `16 (a - 1) (r - a) (n - 1 - r)`,
and it is zero because `T² - I` has rank at most two. -/
lemma second_change_last {n : ℕ} (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ k, c k = 1 ∨ c k = -1) (κ₁ κ₂ : ℝ) (w z : V → ℝ)
    (hT2 : ∀ i j, thrV e σ c i ⬝ᵥ thrV e σ c j =
      (if i = j then 1 else 0) + (κ₁ * (w i * w j) + κ₂ * (z i * z j)))
    (hdiag : ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (n : ℝ) - 1)
    (a r : ℕ) (ha : 2 ≤ a) (har : a < r) (hr : r < n)
    (hc1 : ∀ k, 1 ≤ k → k < a → c k = c 1) (hc2 : ∀ k, a ≤ k → k < r → c k = -c 1)
    (hc3 : c r = c 1) : r = n - 1 := by
  have hc11 : ∀ k, c k * c k = 1 := fun k => by rcases hc k with h | h <;> rw [h] <;> norm_num
  have hσ2 : ∀ x, σ x * σ x = 1 := fun x => by rcases hσ x with h | h <;> rw [h] <;> norm_num
  set i0 : Fin n := ⟨0, by omega⟩ with hi0
  set ia : Fin n := ⟨a, by omega⟩ with hia
  set ir : Fin n := ⟨r, hr⟩ with hir
  have h0a : i0 ≠ ia := fun h => by simp [hi0, hia, Fin.ext_iff] at h; omega
  have h0r : i0 ≠ ir := fun h => by simp [hi0, hir, Fin.ext_iff] at h; omega
  have har' : ia ≠ ir := fun h => by simp [hia, hir, Fin.ext_iff] at h; omega
  -- the three row products
  have g0a := thrV_row_dot e σ c hσ i0 ia h0a (Finset.Ico 1 a)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hi0]) (by simp [hia]) (by
      intro l hl h1 h2
      simp only [hi0, hia, Finset.mem_Ico] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [max_eq_right (Nat.zero_le _), max_eq_left (by omega), hc1 l (by omega) h,
          hc2 a le_rfl har, ite_eq_left ⟨by omega, h⟩, mul_neg, hc11]
      · rw [max_eq_right (Nat.zero_le _), max_eq_right (by omega), ite_eq_right (by omega), hc11])
  have g0r := thrV_row_dot e σ c hσ i0 ir h0r (Finset.Ico a r)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hi0]; omega) (by simp [hir]) (by
      intro l hl h1 h2
      simp only [hi0, hir, Finset.mem_Ico] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [max_eq_right (Nat.zero_le _), max_eq_left (by omega), hc3]
        by_cases h3 : l < a
        · rw [hc1 l (by omega) h3, ite_eq_right (by omega), hc11]
        · rw [hc2 l (by omega) h, ite_eq_left ⟨by omega, h⟩, neg_mul, hc11]
      · rw [max_eq_right (Nat.zero_le _), max_eq_right (by omega), ite_eq_right (by omega), hc11])
  have gar := thrV_row_dot e σ c hσ ia ir har' ((Finset.range r).erase a)
    (fun k hk => by simp at hk ⊢; omega) (by simp [hia]) (by simp [hir]) (by
      intro l hl h1 h2
      simp only [hia, hir, Finset.mem_erase, Finset.mem_range] at h1 h2 ⊢
      rcases lt_or_gt_of_ne h2 with h | h
      · rw [hc2 (max a l) (le_max_left _ _) (by omega), max_eq_left (by omega), hc3,
          ite_eq_left ⟨h1, h⟩, neg_mul, hc11]
      · rw [max_eq_right (by omega), max_eq_right (by omega), ite_eq_right (by omega), hc11])
  rw [Nat.card_Ico] at g0a g0r
  rw [Finset.card_erase_of_mem (Finset.mem_range.mpr har), Finset.card_range] at gar
  have hdiag' : ∀ i, κ₁ * (w i * w i) + κ₂ * (z i * z i) = (n : ℝ) - 2 := fun i => by
    have h1 := hT2 i i
    rw [hdiag, ite_eq_left rfl] at h1
    linarith
  have hoff : ∀ i j, i ≠ j → κ₁ * (w i * w j) + κ₂ * (z i * z j) =
      thrV e σ c i ⬝ᵥ thrV e σ c j := fun i j h => by
    rw [hT2, ite_eq_right h, zero_add]
  have hg := plane_gram κ₁ κ₂ (w (e i0)) (z (e i0)) (w (e ia)) (z (e ia)) (w (e ir)) (z (e ir))
  rw [hdiag', hdiag', hdiag', hoff _ _ (e.injective.ne h0a), hoff _ _ (e.injective.ne h0r),
    hoff _ _ (e.injective.ne har'), g0a, g0r, gar] at hg
  have ha1 : ((a - 1 : ℕ) : ℝ) = a - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr1 : ((r - 1 : ℕ) : ℝ) = r - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hra : ((r - a : ℕ) : ℝ) = r - a := by rw [Nat.cast_sub (by omega)]
  rw [ha1, hr1, hra] at hg
  -- the switching signs cancel in the determinant
  have s0 := hσ2 (e i0)
  have sa := hσ2 (e ia)
  have sr := hσ2 (e ir)
  have hxyu : (σ (e i0) * σ (e ia)) * (σ (e i0) * σ (e ir)) * (σ (e ia) * σ (e ir)) = 1 := by
    linear_combination (σ (e ia) * σ (e ia) * (σ (e ir) * σ (e ir))) * s0 +
      (σ (e ir) * σ (e ir)) * sa + sr
  have hx2 : (σ (e i0) * σ (e ia)) ^ 2 = 1 := by
    linear_combination (σ (e ia) * σ (e ia)) * s0 + sa
  have hy2 : (σ (e i0) * σ (e ir)) ^ 2 = 1 := by
    linear_combination (σ (e ir) * σ (e ir)) * s0 + sr
  have hu2 : (σ (e ia) * σ (e ir)) ^ 2 = 1 := by
    linear_combination (σ (e ir) * σ (e ir)) * sa + sr
  have hfac : 16 * (((a : ℝ) - 1) * ((r : ℝ) - a)) * ((n : ℝ) - 1 - r) = 0 := by
    linear_combination hg -
      2 * ((n : ℝ) - 2 - 2 * (a - 1)) * (n - 2 - 2 * (r - a)) * (n - 2 - 2 * (r - 1)) * hxyu +
      ((n : ℝ) - 2) * (n - 2 - 2 * (r - 1)) ^ 2 * hu2 +
      ((n : ℝ) - 2) * (n - 2 - 2 * (r - a)) ^ 2 * hy2 +
      ((n : ℝ) - 2) * (n - 2 - 2 * (a - 1)) ^ 2 * hx2
  have haR : (2 : ℝ) ≤ a := by exact_mod_cast ha
  have harR : (a : ℝ) < r := by exact_mod_cast har
  have hpos : 0 < 16 * (((a : ℝ) - 1) * ((r : ℝ) - a)) :=
    mul_pos (by norm_num) (mul_pos (by linarith) (by linarith))
  have hlast := (mul_eq_zero.mp hfac).resolve_left (ne_of_gt hpos)
  have hlast' : (n : ℝ) = ((r + 1 : ℕ) : ℝ) := by push_cast; linarith
  have : n = r + 1 := by exact_mod_cast hlast'
  omega

/-- **Two-block form.**  A switched threshold matrix `T` of order `n ≥ 2` for which `T² - I` has
the form `κ₁ wwᵀ + κ₂ zzᵀ` is a two-block matrix.  In the proof `B` is the set of vertices before
the first sign change, or the set of all vertices if there is none.  A second sign change can only
occur at the last vertex, and is removed by reversing the switching sign of that vertex. -/
lemma exists_twoBlock {n : ℕ} (hn : 2 ≤ n) (e : Fin n ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ k, c k = 1 ∨ c k = -1) (κ₁ κ₂ : ℝ) (w z : V → ℝ)
    (hT2 : ∀ i j, thrV e σ c i ⬝ᵥ thrV e σ c j =
      (if i = j then 1 else 0) + (κ₁ * (w i * w j) + κ₂ * (z i * z j)))
    (hdiag : ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (n : ℝ) - 1) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock (thrV e σ c) B τ ε := by
  classical
  have hentry : ∀ i j, i ≠ j →
      thrV e σ c i j = σ i * σ j * c (max (e.symm i).val (e.symm j).val) := fun i j h => by
    simp only [thrV, h, ↓reduceIte]
  have hzero : ∀ i, thrV e σ c i i = 0 := fun i => by simp [thrV]
  have hne : ∀ i j, i ≠ j → (e.symm i).val ≠ (e.symm j).val := fun i j h h' =>
    h (e.symm.injective (Fin.ext h'))
  have hopp : ∀ x y : ℝ, (x = 1 ∨ x = -1) → (y = 1 ∨ y = -1) → x ≠ y → x = -y := by
    rintro x y (rfl | rfl) (rfl | rfl) h <;> simp_all
  by_cases h1 : ∃ k, 1 ≤ k ∧ k < n ∧ c k ≠ c 1
  · set a := Nat.find h1 with ha
    obtain ⟨ha1, han, hca⟩ := Nat.find_spec h1
    rw [← ha] at ha1 han hca
    have hc1 : ∀ k, 1 ≤ k → k < a → c k = c 1 := fun k hk hka => by
      by_contra hne
      exact Nat.find_min h1 hka ⟨hk, hka.trans han, hne⟩
    have ha2 : 2 ≤ a := by
      rcases Nat.lt_or_ge a 2 with h | h
      · have : a = 1 := by omega
        exact absurd (by rw [this]) hca
      · exact h
    have hca' : c a = -c 1 := hopp _ _ (hc a) (hc 1) hca
    set B : Finset V := Finset.univ.filter fun i => (e.symm i).val < a with hB
    have hmem : ∀ i, i ∈ B ↔ (e.symm i).val < a := fun i => by simp [hB]
    by_cases h2 : ∃ k, a ≤ k ∧ k < n ∧ c k ≠ c a
    · set r := Nat.find h2 with hr
      obtain ⟨har, hrn, hcr⟩ := Nat.find_spec h2
      rw [← hr] at har hrn hcr
      have hc2 : ∀ k, a ≤ k → k < r → c k = -c 1 := fun k hk hkr => by
        by_contra hne
        exact Nat.find_min h2 hkr ⟨hk, hkr.trans hrn, fun h => hne (h.trans hca')⟩
      have har' : a < r := lt_of_le_of_ne har fun h => hcr (by rw [← h])
      have hc3 : c r = c 1 := by
        rw [hopp _ _ (hc r) (hc a) hcr, hca', neg_neg]
      have hlast := second_change_last e σ c hσ hc κ₁ κ₂ w z hT2 hdiag a r ha2 har' hrn hc1 hc2 hc3
      refine ⟨B, fun i => if (e.symm i).val = r then -σ i else σ i, c 1, fun i => ?_, hc 1,
        hzero, fun i j hij => ?_⟩
      · dsimp only
        split_ifs
        · rcases hσ i with h | h <;> rw [h] <;> simp
        · exact hσ i
      · have hpos := hne i j hij
        have hi := (e.symm i).isLt
        have hj := (e.symm j).isLt
        rw [hentry i j hij]
        simp only [hmem]
        by_cases hmax : max (e.symm i).val (e.symm j).val < a
        · rw [hc1 _ (by omega) hmax, ite_eq_right (by omega), ite_eq_right (by omega),
            ite_eq_left (by omega)]
          ring
        · rw [ite_eq_right (c := (e.symm i).val < a ∧ (e.symm j).val < a) (by omega)]
          by_cases hmr : max (e.symm i).val (e.symm j).val = r
          · rw [hmr, hc3]
            by_cases hir : (e.symm i).val = r
            · rw [ite_eq_left hir, ite_eq_right (by omega)]; ring
            · rw [ite_eq_right hir, ite_eq_left (by omega)]; ring
          · rw [hc2 _ (by omega) (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
            ring
    · have hc2 : ∀ k, a ≤ k → k < n → c k = -c 1 := fun k hk hkn => by
        by_contra hne
        exact h2 ⟨k, hk, hkn, fun h => hne (h.trans hca')⟩
      refine ⟨B, σ, c 1, hσ, hc 1, hzero, fun i j hij => ?_⟩
      have hpos := hne i j hij
      have hi := (e.symm i).isLt
      have hj := (e.symm j).isLt
      rw [hentry i j hij]
      simp only [hmem]
      by_cases hmax : max (e.symm i).val (e.symm j).val < a
      · rw [hc1 _ (by omega) hmax, ite_eq_left (by omega)]; ring
      · rw [hc2 _ (by omega) (by omega), ite_eq_right (by omega)]; ring
  · refine ⟨Finset.univ, σ, c 1, hσ, hc 1, hzero, fun i j hij => ?_⟩
    have hpos := hne i j hij
    have hi := (e.symm i).isLt
    have hj := (e.symm j).isLt
    have hck : c (max (e.symm i).val (e.symm j).val) = c 1 := by
      by_contra h
      exact h1 ⟨_, by omega, by omega, h⟩
    rw [hentry i j hij, hck]
    simp only [Finset.mem_univ, and_self, ↓reduceIte]
    ring

/-! ## The quotient on the two blocks -/

/-- The vector with entries `τ i * α` on the block `B` and `τ i * β` on its complement. -/
def twoBlockVec (B : Finset V) (τ : V → ℝ) (α β : ℝ) : V → ℝ :=
  fun i => τ i * (if i ∈ B then α else β)

/-- The dot product of two such vectors. -/
lemma twoBlockVec_dot {B : Finset V} {τ : V → ℝ} (hτ : ∀ i, τ i = 1 ∨ τ i = -1)
    (α β γ δ : ℝ) :
    twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ =
      (B.card : ℝ) * (α * γ) + (Bᶜ.card : ℝ) * (β * δ) := by
  have hterm : ∀ i, twoBlockVec B τ α β i * twoBlockVec B τ γ δ i =
      if i ∈ B then α * γ else β * δ := fun i => by
    unfold twoBlockVec
    rcases hτ i with h | h <;> rw [h] <;> split_ifs <;> ring
  rw [dotProduct, ← Finset.sum_add_sum_compl B]
  congr 1
  · rw [Finset.sum_congr rfl fun i hi => (hterm i).trans (ite_eq_left hi), Finset.sum_const,
      nsmul_eq_mul]
  · rw [Finset.sum_congr rfl fun i hi =>
      (hterm i).trans (ite_eq_right (Finset.mem_compl.mp hi)), Finset.sum_const, nsmul_eq_mul]

/-- The sum of the entries, in terms of the sums of the switching signs on the two blocks. -/
lemma twoBlockVec_sum (B : Finset V) (τ : V → ℝ) (α β : ℝ) :
    ∑ i, twoBlockVec B τ α β i = (∑ i ∈ B, τ i) * α + (∑ i ∈ Bᶜ, τ i) * β := by
  rw [← Finset.sum_add_sum_compl B, Finset.sum_mul, Finset.sum_mul]
  congr 1
  · exact Finset.sum_congr rfl fun i hi => by rw [twoBlockVec, ite_eq_left hi]
  · exact Finset.sum_congr rfl fun i hi => by
      rw [twoBlockVec, ite_eq_right (Finset.mem_compl.mp hi)]

/-- The action of a two-block matrix on a vector, in terms of the two block sums. -/
lemma IsTwoBlock.mulVec_apply {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (w : V → ℝ) (i : V) :
    (S *ᵥ w) i = ε * τ i * (if i ∈ B then
      ∑ j ∈ B, τ j * w j - ∑ j ∈ Bᶜ, τ j * w j - τ i * w i else
      -(∑ j ∈ B, τ j * w j) - ∑ j ∈ Bᶜ, τ j * w j + τ i * w i) := by
  obtain ⟨hτ, -, hS0, hS⟩ := h
  have hterm : ∀ j, S i j * w j =
      ε * τ i * ((if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) * (τ j * w j)) -
        (if i = j then ε * τ i * ((if i ∈ B then 1 else -1) * (τ i * w i)) else 0) := by
    intro j
    by_cases h : i = j
    · subst h; simp [hS0]
    · rw [hS i j h, ite_eq_right h]; ring
  rw [Matrix.mulVec, dotProduct, Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_sub_distrib,
    Finset.sum_ite_eq, ite_eq_left (Finset.mem_univ i), ← Finset.mul_sum,
    ← Finset.sum_add_sum_compl B]
  by_cases hi : i ∈ B
  · rw [Finset.sum_congr rfl fun j hj => show (if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) *
        (τ j * w j) = τ j * w j by simp [hi, hj],
      Finset.sum_congr (s₁ := Bᶜ) rfl fun j hj => show (if i ∈ B ∧ j ∈ B then (1 : ℝ) else -1) *
        (τ j * w j) = -(τ j * w j) by simp [Finset.mem_compl.mp hj],
      Finset.sum_neg_distrib, ite_eq_left hi, ite_eq_left hi]
    ring
  · simp only [hi, false_and, ↓reduceIte, neg_mul, one_mul, Finset.sum_neg_distrib]
    ring

/-- A two-block matrix with blocks of sizes `s` and `s'` acts on the vectors `twoBlockVec B τ α β`
as the quotient matrix `ε [[s - 1, -s'], [-s, 1 - s']]` acts on `(α, β)`. -/
lemma IsTwoBlock.mulVec_twoBlockVec {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (α β : ℝ) :
    S *ᵥ twoBlockVec B τ α β =
      twoBlockVec B τ (ε * (((B.card : ℝ) - 1) * α - (Bᶜ.card : ℝ) * β))
        (ε * (-((B.card : ℝ) * α) - ((Bᶜ.card : ℝ) - 1) * β)) := by
  have hv : ∀ i, τ i * twoBlockVec B τ α β i = if i ∈ B then α else β := fun i => by
    unfold twoBlockVec
    rcases h.1 i with h | h <;> rw [h] <;> ring
  funext i
  rw [h.mulVec_apply, Finset.sum_congr rfl fun j hj => (hv j).trans (ite_eq_left hj),
    Finset.sum_congr (s₁ := Bᶜ) rfl fun j hj =>
      (hv j).trans (ite_eq_right (Finset.mem_compl.mp hj)),
    Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, hv]
  unfold twoBlockVec
  split_ifs <;> ring

/-- An eigenvector of a two-block matrix for an eigenvalue `lam` with `lam² > 1` is constant on each
block up to the switching signs, and the two constants form an eigenvector of the quotient
matrix. -/
lemma IsTwoBlock.eigvec {S : Matrix V V ℝ} {B : Finset V} {τ : V → ℝ} {ε : ℝ}
    (h : IsTwoBlock S B τ ε) (lam : ℝ) (hlam : 1 < lam ^ 2) (w : V → ℝ)
    (hw : S *ᵥ w = lam • w) :
    ∃ α β : ℝ, w = twoBlockVec B τ α β ∧
      lam * α = ε * (((B.card : ℝ) - 1) * α - (Bᶜ.card : ℝ) * β) ∧
      lam * β = ε * (-((B.card : ℝ) * α) - ((Bᶜ.card : ℝ) - 1) * β) := by
  have hε := h.2.1
  have hτ2 : ∀ x, τ x * τ x = 1 := fun x => by rcases h.1 x with h | h <;> rw [h] <;> norm_num
  set A := ∑ j ∈ B, τ j * w j with hA
  set A' := ∑ j ∈ Bᶜ, τ j * w j with hA'
  have hrow : ∀ i, lam * w i = ε * τ i * (if i ∈ B then A - A' - τ i * w i else
      -A - A' + τ i * w i) := fun i => by
    rw [← h.mulVec_apply, hw, Pi.smul_apply, smul_eq_mul]
  have hne1 : lam + ε ≠ 0 := fun h => by
    rw [show lam = -ε by linarith] at hlam
    rcases hε with h | h <;> rw [h] at hlam <;> norm_num at hlam
  have hne2 : lam - ε ≠ 0 := fun h => by
    rw [show lam = ε by linarith] at hlam
    rcases hε with h | h <;> rw [h] at hlam <;> norm_num at hlam
  set α := ε * (A - A') / (lam + ε) with hα
  set β := ε * (-A - A') / (lam - ε) with hβ
  have hWα : ∀ i ∈ B, τ i * w i = α := fun i hi => by
    have h1 := hrow i
    rw [ite_eq_left hi] at h1
    rw [hα, eq_div_iff hne1]
    linear_combination τ i * h1 + ε * (A - A' - τ i * w i) * hτ2 i
  have hWβ : ∀ i ∈ Bᶜ, τ i * w i = β := fun i hi => by
    have h1 := hrow i
    rw [ite_eq_right (Finset.mem_compl.mp hi)] at h1
    rw [hβ, eq_div_iff hne2]
    linear_combination τ i * h1 + ε * (-A - A' + τ i * w i) * hτ2 i
  have hAα : A = (B.card : ℝ) * α := by
    rw [hA, Finset.sum_congr rfl hWα, Finset.sum_const, nsmul_eq_mul]
  have hAβ : A' = (Bᶜ.card : ℝ) * β := by
    rw [hA', Finset.sum_congr rfl hWβ, Finset.sum_const, nsmul_eq_mul]
  have hαeq : α * (lam + ε) = ε * (A - A') := by rw [hα, div_mul_cancel₀ _ hne1]
  have hβeq : β * (lam - ε) = ε * (-A - A') := by rw [hβ, div_mul_cancel₀ _ hne2]
  rw [hAα, hAβ] at hαeq hβeq
  refine ⟨α, β, ?_, by linear_combination hαeq, by linear_combination hβeq⟩
  funext i
  rw [twoBlockVec]
  split_ifs with hi
  · rw [← hWα i hi]
    linear_combination (-(w i)) * hτ2 i
  · rw [← hWβ i (Finset.mem_compl.mpr hi)]
    linear_combination (-(w i)) * hτ2 i

/-- The algebra of the quotient matrix.  Let `(α, β)` and `(γ, δ)` be eigenvectors of
`ε [[s - 1, -s'], [-s, 1 - s']]` for `M` and `m`, orthonormal with respect to the weights `s, s'`.
Then they are linearly independent, and the trace gives `s - s' = ε (M + m)`.  Unless `s + s' = 2`,
the numbers `α² - γ²`, `β² - δ²` and `αβ - γδ` are nonzero; up to sign these are the entries of
`wwᵀ - zzᵀ` for the corresponding vectors `w` and `z` of the two-block matrix. -/
lemma quotient_algebra {s s' α β γ δ M m ε : ℝ} (hε : ε = 1 ∨ ε = -1)
    (h₁ : M * α = ε * ((s - 1) * α - s' * β)) (h₂ : M * β = ε * (-(s * α) - (s' - 1) * β))
    (h₃ : m * γ = ε * ((s - 1) * γ - s' * δ)) (h₄ : m * δ = ε * (-(s * γ) - (s' - 1) * δ))
    (hw : s * (α * α) + s' * (β * β) = 1) (hz : s * (γ * γ) + s' * (δ * δ) = 1)
    (hwz : s * (α * γ) + s' * (β * δ) = 0) :
    α * δ - β * γ ≠ 0 ∧ s - s' = ε * (M + m) ∧ (s + s' ≠ 2 →
      α * α - γ * γ ≠ 0 ∧ β * β - δ * δ ≠ 0 ∧ α * β - γ * δ ≠ 0) := by
  have hε2 : ε * ε = 1 := by rcases hε with h | h <;> rw [h] <;> norm_num
  have hdet : s * s' * (α * δ - β * γ) ^ 2 = 1 := by
    have : s * s' * (α * δ - β * γ) ^ 2 = (s * (α * α) + s' * (β * β)) *
        (s * (γ * γ) + s' * (δ * δ)) - (s * (α * γ) + s' * (β * δ)) ^ 2 := by ring
    rw [this, hw, hz, hwz]; norm_num
  have hD0 : α * δ - β * γ ≠ 0 := fun h => by rw [h] at hdet; norm_num at hdet
  have hs0 : s ≠ 0 := fun h => by rw [h] at hdet; norm_num at hdet
  -- the eigen-equations multiplied by `ε`
  have e₁ : (s - 1) * α - s' * β = ε * M * α := by
    linear_combination (-ε) * h₁ - ((s - 1) * α - s' * β) * hε2
  have e₂ : -(s * α) - (s' - 1) * β = ε * M * β := by
    linear_combination (-ε) * h₂ - (-(s * α) - (s' - 1) * β) * hε2
  have e₃ : (s - 1) * γ - s' * δ = ε * m * γ := by
    linear_combination (-ε) * h₃ - ((s - 1) * γ - s' * δ) * hε2
  have e₄ : -(s * γ) - (s' - 1) * δ = ε * m * δ := by
    linear_combination (-ε) * h₄ - (-(s * γ) - (s' - 1) * δ) * hε2
  have hts : s - s' = ε * (M + m) := mul_right_cancel₀ hD0 (by
    linear_combination δ * e₁ - γ * e₂ + α * e₄ - β * e₃)
  refine ⟨hD0, hts, fun hs => ?_⟩
  -- the columns are orthonormal as well
  have k₁ : s * (α * δ - β * γ) * α = δ := by linear_combination δ * hw - β * hwz
  have k₂ : s' * (α * δ - β * γ) * β = -γ := by linear_combination (-γ) * hw + α * hwz
  have k₃ : s * (α * δ - β * γ) * γ = -β := by linear_combination (-β) * hz + δ * hwz
  have k₄ : s' * (α * δ - β * γ) * δ = α := by linear_combination α * hz - γ * hwz
  have c₁ : s * (α * α + γ * γ) = 1 := mul_right_cancel₀ hD0 (by
    linear_combination α * k₁ + γ * k₃)
  have c₂ : s' * (β * β + δ * δ) = 1 := mul_right_cancel₀ hD0 (by
    linear_combination β * k₂ + δ * k₄)
  have c₃ : α * β + γ * δ = 0 := by
    have : (s * (α * δ - β * γ)) * (α * β + γ * δ) = 0 := by
      linear_combination β * k₁ + δ * k₃
    exact (mul_eq_zero.mp this).resolve_left (mul_ne_zero hs0 hD0)
  refine ⟨fun h => hs ?_, fun h => hs ?_, fun h => one_ne_zero (α := ℝ) ?_⟩
  · linear_combination (-(2 * (s - 1) - ε * (M + m))) * c₁ + 2 * s * α * e₁ + 2 * s * γ * e₃ +
      2 * s * s' * c₃ + s * ε * (M - m) * h - hts
  · linear_combination (-2 * (s' - 1) - ε * (M + m)) * c₂ - 2 * s' * β * e₂ - 2 * s' * δ * e₄ -
      2 * s * s' * c₃ - s' * ε * (M - m) * h + hts
  · linear_combination (-1 : ℝ) * c₂ - β * e₁ - δ * e₃ + ((s - 1) - ε * (M + m) / 2) * c₃ -
      ε * (M - m) / 2 * h

/-! ## Seidel matrices of maximum spread -/

/-- The spectral data of a switched threshold matrix of order `n ≥ 2`: every eigenvalue has absolute
value at least one, the eigenvalues have sum zero and square sum `n(n-1)`, and every row has squared
length `n - 1`.  The statements on the eigenvalues occur inside the proof of
`AbreuBrondaniAdjacencyNG.thrV_spread`, which states only the resulting inequality. -/
lemma thrV_spectrum (e : Fin (Fintype.card V) ≃ V) (σ : V → ℝ) (c : ℕ → ℝ)
    (hσ : ∀ i, σ i = 1 ∨ σ i = -1) (hc : ∀ j, c j = 1 ∨ c j = -1) (hn : 2 ≤ Fintype.card V) :
    (∀ k, 1 ≤ |(thrV_isHermitian e σ c).eigenvalues k|) ∧
      ∑ k, (thrV_isHermitian e σ c).eigenvalues k = 0 ∧
      ∑ k, (thrV_isHermitian e σ c).eigenvalues k ^ 2 =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) ∧
      ∀ i, thrV e σ c i ⬝ᵥ thrV e σ c i = (Fintype.card V : ℝ) - 1 := by
  have hT := thrV_isHermitian e σ c
  have hrow : ∀ i, ∑ j, thrV e σ c i j ^ 2 = (Fintype.card V : ℝ) - 1 := by
    intro i
    have : ∀ j : V, thrV e σ c i j ^ 2 = 1 - (if i = j then 1 else 0) := by
      intro j; rw [thrV_sq e σ c hσ hc]; split_ifs <;> norm_num
    rw [Finset.sum_congr rfl fun j _ => this j, Finset.sum_sub_distrib, Finset.sum_ite_eq]
    simp
  refine ⟨fun k => ?_, ?_, ?_, fun i => ?_⟩
  · by_contra hk
    push Not at hk
    have h0 := thrV_eig_zero e σ c hσ hc hn (ev hT k) (hT.eigenvalues k) hk (ev_mulVec hT k)
    have h1 := ev_orth hT k k
    rw [h0] at h1
    simp at h1
  · have := hT.trace_eq_sum_eigenvalues
    simp only [Matrix.trace, Matrix.diag, thrV, ↓reduceIte, Finset.sum_const_zero] at this
    simpa using this.symm
  · rw [sum_eigenvalues_sq hT, Finset.sum_congr rfl fun i _ => hrow i, Finset.sum_const,
      nsmul_eq_mul, Finset.card_univ]
  · rw [← hrow i, dotProduct]
    exact Finset.sum_congr rfl fun j _ => by ring

/-- The bilinear form of a real symmetric matrix is symmetric. -/
lemma dot_mulVec_comm {T : Matrix V V ℝ} (hT : T.IsHermitian) (x y : V → ℝ) :
    x ⬝ᵥ (T *ᵥ y) = y ⬝ᵥ (T *ᵥ x) := by
  rw [quad_expand hT x y, quad_expand hT y x]
  exact Finset.sum_congr rfl fun k _ => by ring

/-- **The extremal Seidel matrices.**  Let `S` be a Seidel matrix of order `n ≥ 4` and let `w, z` be
unit vectors for which `wᵀSw - zᵀSz` reaches `√M_n`, its largest possible value.  Then `S` is a
two-block matrix whose block sizes differ by at most one, and `w` and `z` are linearly independent
combinations of the two block indicators, up to the switching signs. -/
theorem twoBlock_of_extremal {S : Matrix V V ℝ} (hS : IsSeidel S) (hn : 4 ≤ Fintype.card V)
    (w z : V → ℝ) (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1)
    (hge : Real.sqrt (Mn (Fintype.card V)) ≤ w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z)) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε α β γ δ : ℝ), IsTwoBlock S B τ ε ∧
      ((B.card : ℝ) - Bᶜ.card) ^ 2 ≤ 1 ∧ w = twoBlockVec B τ α β ∧ z = twoBlockVec B τ γ δ ∧
      α * δ - β * γ ≠ 0 := by
  -- the threshold completion attains the same value
  obtain ⟨e, σ, c, hσ, hc, hsign⟩ := exists_threshold w z
  set T := thrV e σ c with hTdef
  have hT := thrV_isHermitian e σ c
  have hTpm : ∀ i j, i ≠ j → T i j = 1 ∨ T i j = -1 := fun i j h => by
    have := thrV_sq e σ c hσ hc i j
    rw [ite_eq_right h, sq] at this
    exact mul_self_eq_one_iff.mp this
  have hTd : ∀ i, T i i = 0 := fun i => by simp [hTdef, thrV]
  have hTS : IsSeidel T := ⟨thrV_symm e σ c, hTd, hTpm⟩
  obtain ⟨hST, hback⟩ := comparison (S := S) (T := T) hS.abs_le (fun i j => by
    by_cases h : i = j
    · right; rw [h, hTd, hS.2.1]
    · exact Or.inl (hTpm i j h)) w z hsign
  have hTle := seidel_quad_diff T hTS.1 hTS.2.1 hTS.abs_le (by omega) w z hw hz
  have hagree := hback (hTle.trans hge)
  -- its spectral structure and its block form
  obtain ⟨heig, htr, hsq, hdiag⟩ := thrV_spectrum e σ c hσ hc (by omega)
  obtain ⟨M, m, hM, hm, hMm, hTw, hTz, hT2⟩ :=
    spread_equality hT heig hsq htr hn w z hw hz (hge.trans hST)
  obtain ⟨B, τ, ε, hB⟩ := exists_twoBlock (by omega) e σ c hσ hc _ _ w z hT2 hdiag
  obtain ⟨α, β, rfl, hα, hβ⟩ := hB.eigvec M (by nlinarith) w hTw
  obtain ⟨γ, δ, rfl, hγ, hδ⟩ := hB.eigvec m (by nlinarith) z hTz
  have hτ := hB.1
  have hwz : twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ = 0 := by
    have h := dot_mulVec_comm hT (twoBlockVec B τ α β) (twoBlockVec B τ γ δ)
    rw [← hTdef, hTw, hTz, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      dotProduct_comm (twoBlockVec B τ γ δ)] at h
    have : (M - m) * (twoBlockVec B τ α β ⬝ᵥ twoBlockVec B τ γ δ) = 0 := by linarith
    exact (mul_eq_zero.mp this).resolve_left (by linarith)
  rw [twoBlockVec_dot hτ] at hw hz hwz
  obtain ⟨hD, hs, hcoef⟩ := quotient_algebra hB.2.1 hα hβ hγ hδ hw hz hwz
  have hcard : (B.card : ℝ) + Bᶜ.card = Fintype.card V := by
    exact_mod_cast Finset.card_add_card_compl B
  have hnR : (4 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  obtain ⟨c1, c2, c3⟩ := hcoef (by rw [hcard]; linarith)
  refine ⟨B, τ, ε, α, β, γ, δ, ⟨hτ, hB.2.1, hS.2.1, fun i j hij => ?_⟩, ?_, rfl, rfl, hD⟩
  · -- no coefficient vanishes, so `S` is its own threshold completion
    rw [← hB.2.2.2 i j hij]
    refine (hagree i j ?_).symm
    have hττ : τ i * τ j ≠ 0 := by
      rcases hτ i with h | h <;> rcases hτ j with h' | h' <;> rw [h, h'] <;> norm_num
    have hfac : ∀ a b a' b' : ℝ, τ i * a * (τ j * b) - τ i * a' * (τ j * b') =
        τ i * τ j * (a * b - a' * b') := fun a b a' b' => by ring
    simp only [twoBlockVec, hfac]
    refine mul_ne_zero hττ ?_
    split_ifs
    · exact c1
    · exact c3
    · rwa [mul_comm β, mul_comm δ]
    · exact c2
  · rw [hs, mul_pow]
    rcases hB.2.1 with h | h <;> rw [h] <;> linarith

/-- Every Seidel matrix of order two or three is a two-block matrix whose block sizes differ by at
most one. -/
lemma twoBlock_of_card_le_three {S : Matrix V V ℝ} (hS : IsSeidel S)
    (h2 : 2 ≤ Fintype.card V) (h3 : Fintype.card V ≤ 3) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock S B τ ε ∧
      B.card ≤ Bᶜ.card + 1 ∧ Bᶜ.card ≤ B.card + 1 := by
  obtain ⟨hsym, hdiag, hpm⟩ := hS
  rcases (by omega : Fintype.card V = 2 ∨ Fintype.card V = 3) with h | h
  · obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans h)
    have hmem : ∀ i, i = x ∨ i = y := fun i => by simpa [huniv] using Finset.mem_univ i
    have hcard : ({x} : Finset V)ᶜ.card = 1 := by
      rw [Finset.card_compl, h, Finset.card_singleton]
    refine ⟨{x}, fun _ => 1, -S x y, ⟨fun _ => Or.inl rfl, ?_, hdiag, fun i j hij => ?_⟩, ?_, ?_⟩
    · rcases hpm x y hxy with h | h <;> rw [h] <;> simp
    · rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;>
        first
        | exact absurd (hi.trans hj.symm) hij
        | rw [hi, hj]; simp [hsym y x, hxy.symm]
    all_goals have := Finset.card_singleton x; omega
  · obtain ⟨x, y, z, hxy, hxz, hyz, huniv⟩ := Finset.card_eq_three.mp (Finset.card_univ.trans h)
    have hmem : ∀ i, i = x ∨ i = y ∨ i = z := fun i => by simpa [huniv] using Finset.mem_univ i
    have hcard : ({x, y} : Finset V)ᶜ.card = 1 := by
      rw [Finset.card_compl, h, Finset.card_pair hxy]
    refine ⟨{x, y}, fun i => if i = x then 1 else if i = y then S x z * S y z else -(S x y * S y z),
      S x y * S x z * S y z, ⟨fun i => ?_, ?_, hdiag, fun i j hij => ?_⟩, ?_, ?_⟩
    · beta_reduce
      rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
        rcases hpm y z hyz with h3 | h3 <;> rw [h1, h2, h3] <;> split_ifs <;> norm_num
    · rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
        rcases hpm y z hyz with h3 | h3 <;> rw [h1, h2, h3] <;> norm_num
    · rcases hmem i with hi | hi | hi <;> rcases hmem j with hj | hj | hj <;>
        first
        | exact absurd (hi.trans hj.symm) hij
        | rw [hi, hj]
          rcases hpm x y hxy with h1 | h1 <;> rcases hpm x z hxz with h2 | h2 <;>
            rcases hpm y z hyz with h3 | h3 <;>
            simp [hsym y x, hsym z x, hsym z y, h1, h2, h3, hxy.symm, hxz.symm, hyz.symm]
    all_goals have := Finset.card_pair hxy; omega

/-- `M_n` in terms of two block sizes that differ by at most one. -/
lemma Mn_of_balanced {s s' : ℕ} (h : s ≤ s' + 1) (h' : s' ≤ s + 1) :
    Mn (s + s') = ((s : ℝ) + s' - 2) ^ 2 + 4 * (s * s') := by
  have hdiv : (s + s') ^ 2 / 4 = s * s' := by
    rcases (by omega : s = s' ∨ s = s' + 1 ∨ s' = s + 1) with rfl | rfl | rfl
    · rw [show (s + s) ^ 2 = 4 * (s * s) by ring, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [show (s' + 1 + s') ^ 2 = 4 * ((s' + 1) * s') + 1 by ring]; omega
    · rw [show (s + (s + 1)) ^ 2 = 4 * (s * (s + 1)) + 1 by ring]; omega
  rw [Mn, hdiv]; push_cast; ring

/-- **Classification of the Seidel matrices of maximum spread.**  By
`AbreuBrondaniAdjacencyNG.seidel_spread_sq_le` the squared difference of any two eigenvalues of a
Seidel matrix of order `n ≥ 2` is at most `M_n = (n-2)² + 4⌊n²/4⌋`.  Two eigenvalues attain this
value if and only if the matrix is a two-block matrix whose block sizes differ by at most one.  This
holds for every `n ≥ 2`, even or odd; at orders two and three all Seidel matrices have this form. -/
theorem seidel_spread_sq_eq_iff {S : Matrix V V ℝ} (hS : IsSeidel S) (hH : S.IsHermitian)
    (hn : 2 ≤ Fintype.card V) :
    (∃ k l, (hH.eigenvalues k - hH.eigenvalues l) ^ 2 =
        ((Fintype.card V : ℝ) - 2) ^ 2 + 4 * ((Fintype.card V ^ 2 / 4 : ℕ) : ℝ)) ↔
      ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock S B τ ε ∧
        B.card ≤ Bᶜ.card + 1 ∧ Bᶜ.card ≤ B.card + 1 := by
  constructor
  · rintro ⟨k, l, hkl⟩
    rcases Nat.lt_or_ge (Fintype.card V) 4 with h4 | h4
    · exact twoBlock_of_card_le_three hS hn (by omega)
    -- choose the order of the two eigenvalues
    obtain ⟨k, l, hle, hkl⟩ : ∃ k l, hH.eigenvalues l ≤ hH.eigenvalues k ∧
        (hH.eigenvalues k - hH.eigenvalues l) ^ 2 = Mn (Fintype.card V) := by
      rcases le_total (hH.eigenvalues l) (hH.eigenvalues k) with h | h
      · exact ⟨k, l, h, hkl⟩
      · exact ⟨l, k, h, by rw [← neg_sub, neg_sq]; exact hkl⟩
    have hunit : ∀ k, ev hH k ⬝ᵥ ev hH k = 1 := fun k => by simpa using ev_orth hH k k
    have hq : ∀ k, ev hH k ⬝ᵥ (S *ᵥ ev hH k) = hH.eigenvalues k := fun k => by
      rw [ev_mulVec, dotProduct_smul, hunit, smul_eq_mul, mul_one]
    obtain ⟨B, τ, ε, -, -, -, -, hB, hs, -⟩ :=
      twoBlock_of_extremal hS h4 (ev hH k) (ev hH l) (hunit k) (hunit l) (by
        rw [hq, hq, ← hkl, Real.sqrt_sq (by linarith)])
    have h := abs_le.mp (abs_le_of_sq_le_sq (by linarith :
      ((B.card : ℝ) - Bᶜ.card) ^ 2 ≤ 1 ^ 2) zero_le_one)
    refine ⟨B, τ, ε, hB, ?_, ?_⟩
    · have : (B.card : ℝ) ≤ ((Bᶜ.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.2]
      exact_mod_cast this
    · have : (Bᶜ.card : ℝ) ≤ ((B.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.1]
      exact_mod_cast this
  · rintro ⟨B, τ, ε, hB, h, h'⟩
    have hcard := Finset.card_add_card_compl B
    have hMn := Mn_of_balanced h h'
    rw [hcard] at hMn
    have hsR : (1 : ℝ) ≤ B.card := by exact_mod_cast (by omega : 1 ≤ B.card)
    have hsR' : (1 : ℝ) ≤ Bᶜ.card := by exact_mod_cast (by omega : 1 ≤ Bᶜ.card)
    have hε2 : ε * ε = 1 := by rcases hB.2.1 with h | h <;> rw [h] <;> norm_num
    set s := (B.card : ℝ)
    set s' := (Bᶜ.card : ℝ)
    have hne : (Finset.univ : Finset V).Nonempty := by
      rw [Finset.univ_nonempty_iff, ← Fintype.card_pos_iff]; omega
    obtain ⟨kM, -, hkM⟩ := Finset.exists_max_image Finset.univ hH.eigenvalues hne
    obtain ⟨km, -, hkm⟩ := Finset.exists_min_image Finset.univ hH.eigenvalues hne
    -- every root of the quotient lies between the extreme eigenvalues
    have hroot : ∀ θ : ℝ, (ε * θ - (s - 1)) * (ε * θ + (s' - 1)) = s * s' →
        hH.eigenvalues km ≤ θ ∧ θ ≤ hH.eigenvalues kM := by
      intro θ hθ
      set x := twoBlockVec B τ s' (s - 1 - ε * θ) with hx
      have hSx : S *ᵥ x = θ • x := by
        rw [hx, hB.mulVec_twoBlockVec]
        funext i
        simp only [twoBlockVec, Pi.smul_apply, smul_eq_mul]
        split_ifs
        · linear_combination (τ i * θ * s') * hε2
        · linear_combination (ε * τ i) * hθ + (τ i * θ * (s - 1 - ε * θ)) * hε2
      have hxx : 0 < x ⬝ᵥ x := by
        rw [hx, twoBlockVec_dot hB.1]
        have h1 : 0 < s * (s' * s') := by positivity
        have h2 : 0 ≤ s' * ((s - 1 - ε * θ) * (s - 1 - ε * θ)) :=
          mul_nonneg (by linarith) (mul_self_nonneg _)
        linarith
      have hr := rayleigh_bounds hH kM km (fun k => hkM k (Finset.mem_univ _))
        (fun k => hkm k (Finset.mem_univ _)) x
      rw [hSx, dotProduct_smul, smul_eq_mul] at hr
      exact ⟨le_of_mul_le_mul_right hr.1 hxx, le_of_mul_le_mul_right hr.2 hxx⟩
    set ρ := Real.sqrt (Mn (Fintype.card V))
    have hMn0 : 0 ≤ Mn (Fintype.card V) := by unfold Mn; positivity
    have hρ2 : ρ ^ 2 = Mn (Fintype.card V) := Real.sq_sqrt hMn0
    have hup := (hroot ((ε * (s - s') + ρ) / 2) (by
      rw [hMn] at hρ2
      linear_combination hρ2 / 4 + ((s - s') ^ 2 / 4 * (ε * ε + 1) + (s - s') * ε * ρ / 2 +
        ρ ^ 2 / 4 - (s - s') ^ 2 / 2) * hε2)).2
    have hlow := (hroot ((ε * (s - s') - ρ) / 2) (by
      rw [hMn] at hρ2
      linear_combination hρ2 / 4 + ((s - s') ^ 2 / 4 * (ε * ε + 1) - (s - s') * ε * ρ / 2 +
        ρ ^ 2 / 4 - (s - s') ^ 2 / 2) * hε2)).1
    refine ⟨kM, km, le_antisymm (seidel_spread_sq_le hS hH hn kM km) ?_⟩
    change Mn (Fintype.card V) ≤ _
    rw [← hρ2]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (by linarith) 2

/-! ## Equality in the adjacency bound -/

/-- On two vertices, two unit vectors orthogonal to the all-ones vector agree up to sign, so the
quadratic form of any matrix takes the same value on both. -/
lemma quad_eq_of_card_two (hn : Fintype.card V = 2) (S : Matrix V V ℝ) (w z : V → ℝ)
    (hw : w ⬝ᵥ w = 1) (hz : z ⬝ᵥ z = 1) (hw0 : ∑ i, w i = 0) (hz0 : ∑ i, z i = 0) :
    w ⬝ᵥ (S *ᵥ w) - z ⬝ᵥ (S *ᵥ z) = 0 := by
  obtain ⟨x, y, hxy, huniv⟩ := Finset.card_eq_two.mp (Finset.card_univ.trans hn)
  have hprod : ∀ u : V → ℝ, u ⬝ᵥ u = 1 → ∑ i, u i = 0 →
      u x * u x = 1 / 2 ∧ u x * u y = -(1 / 2) ∧ u y * u y = 1 / 2 := by
    intro u h1 h2
    rw [dotProduct, huniv, Finset.sum_pair hxy] at h1
    rw [huniv, Finset.sum_pair hxy] at h2
    have h3 : u y = -u x := by linarith
    rw [h3] at h1 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  obtain ⟨a1, a2, a3⟩ := hprod w hw hw0
  obtain ⟨b1, b2, b3⟩ := hprod z hz hz0
  rw [quad_sub_eq_sum, huniv, Finset.sum_pair hxy, Finset.sum_pair hxy, Finset.sum_pair hxy,
    mul_comm (w y) (w x), mul_comm (z y) (z x), a1, a2, a3, b1, b2, b3]
  ring

/-- **Equality forces a balanced two-block Seidel matrix.**  If a graph `G` on `n ≥ 2` vertices
satisfies `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`, then its Seidel matrix is a two-block matrix, the
two blocks have the same size, and the switching signs sum to zero on each block. -/
theorem balanced_twoBlock_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V)
    (heq : lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)) :
    ∃ (B : Finset V) (τ : V → ℝ) (ε : ℝ), IsTwoBlock (seidel G) B τ ε ∧
      B.card = Bᶜ.card ∧ ∑ i ∈ B, τ i = 0 ∧ ∑ i ∈ Bᶜ, τ i = 0 := by
  have heven := even_of_equality G hn heq
  have hnR : (2 : ℝ) ≤ Fintype.card V := by exact_mod_cast hn
  have hKc : Real.sqrt (Mn (Fintype.card V)) =
      2 * Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
    rw [Mn_even heven, Kc, show 2 * (Fintype.card V : ℝ) ^ 2 - 4 * Fintype.card V + 4 =
      2 ^ 2 * ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) by ring,
      Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
  -- unit vectors orthogonal to `1` that bound the two second eigenvalues
  obtain ⟨z, hz1, hz0, hzA⟩ := exists_unit_perp (adjMatrix_isHermitian G) hn fun _ => 1
  obtain ⟨w, hw1, hw0, hwA⟩ := exists_unit_perp (adjMatrix_isHermitian Gᶜ) hn fun _ => 1
  have hsz : ∑ i, z i = 0 := by rw [← hz0]; simp [dotProduct]
  have hsw : ∑ i, w i = 0 := by rw [← hw0]; simp [dotProduct]
  have hge : Real.sqrt (Mn (Fintype.card V)) ≤
      w ⬝ᵥ (seidel G *ᵥ w) - z ⬝ᵥ (seidel G *ᵥ z) := by
    have h1 := two_quad _ _ _ (adj_entry G) z
    have h2 := two_quad _ _ _ (compl_adj_entry G) w
    rw [hsz, hz1] at h1
    rw [hsw, hw1] at h2
    unfold lambda2 at heq
    rw [hKc]
    linarith
  -- order two is impossible
  have hn2 : Fintype.card V ≠ 2 := fun h => by
    rw [quad_eq_of_card_two h _ w z hw1 hz1 hsw hsz, hKc, h] at hge
    norm_num at hge
  have hn4 : 4 ≤ Fintype.card V := by obtain ⟨k, hk⟩ := heven; omega
  obtain ⟨B, τ, ε, α, β, γ, δ, hB, hs, rfl, rfl, hD⟩ :=
    twoBlock_of_extremal (seidel_isSeidel G) hn4 w z hw1 hz1 hge
  rw [twoBlockVec_sum] at hsw hsz
  refine ⟨B, τ, ε, hB, ?_, ?_, ?_⟩
  · have h := abs_le.mp (abs_le_of_sq_le_sq (by linarith :
      ((B.card : ℝ) - Bᶜ.card) ^ 2 ≤ 1 ^ 2) zero_le_one)
    have h1 : (B.card : ℝ) ≤ ((Bᶜ.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.2]
    have h2 : (Bᶜ.card : ℝ) ≤ ((B.card + 1 : ℕ) : ℝ) := by push_cast; linarith [h.1]
    have h1 : B.card ≤ Bᶜ.card + 1 := by exact_mod_cast h1
    have h2 : Bᶜ.card ≤ B.card + 1 := by exact_mod_cast h2
    have h3 := Finset.card_add_card_compl B
    obtain ⟨k, hk⟩ := heven
    omega
  · refine (mul_eq_zero.mp (?_ : (∑ i ∈ B, τ i) * (α * δ - β * γ) = 0)).resolve_right hD
    linear_combination δ * hsw - β * hsz
  · refine (mul_eq_zero.mp (?_ : (∑ i ∈ Bᶜ, τ i) * (α * δ - β * γ) = 0)).resolve_right hD
    linear_combination α * hsz - γ * hsw

/-! ## The four classes -/

/-- `lab` labels the vertices of `G` by the four positions of a path: every label is used exactly
`t` times, any two vertices with consecutive labels are adjacent, two distinct vertices that share
the label `0` or share the label `3` are adjacent, and there are no other edges. -/
def IsPathLabelling (G : SimpleGraph V) (t : ℕ) (lab : V → Fin 4) : Prop :=
  (∀ a, (Finset.univ.filter fun i => lab i = a).card = t) ∧
    ∀ i j, G.Adj i j ↔ i ≠ j ∧ ((lab i = lab j ∧ (lab i = 0 ∨ lab i = 3)) ∨
      (lab i).val + 1 = (lab j).val ∨ (lab j).val + 1 = (lab i).val)

omit [DecidableEq V] in
/-- A graph has a path labelling with classes of size `t` exactly when it is isomorphic to
`pathBlowup t`. -/
lemma exists_labelling_iff_iso (G : SimpleGraph V) (t : ℕ) :
    (∃ lab, IsPathLabelling G t lab) ↔ Nonempty (G ≃g pathBlowup t) := by
  constructor
  · rintro ⟨lab, hcard, hadj⟩
    have hfib : ∀ a, Fintype.card {i // lab i = a} = t := fun a => by
      rw [Fintype.card_subtype]; exact hcard a
    set f : V ≃ Fin 4 × Fin t := (Equiv.sigmaFiberEquiv lab).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun a => Fintype.equivFinOfCardEq (hfib a))
    have hfst : ∀ i, (f i).1 = lab i := fun i => rfl
    refine ⟨⟨f, fun {i j} => ?_⟩⟩
    rw [hadj]
    simp only [pathBlowup, hfst, ne_eq, f.injective.eq_iff]
  · rintro ⟨f⟩
    refine ⟨fun i => (f i).1, fun a => ?_, fun i j => ?_⟩
    · have h1 : (Finset.univ.filter fun i => (f i).1 = a).card =
          (Finset.univ.filter fun x : Fin 4 × Fin t => x.1 = a).card :=
        Finset.card_bij (fun i _ => f i) (fun i hi => by simpa using hi)
          (fun i _ j _ h => f.injective h)
          (fun x hx => ⟨f.symm x, by simpa using hx, by simp⟩)
      have h2 : (Finset.univ.filter fun x : Fin 4 × Fin t => x.1 = a) =
          ({a} : Finset (Fin 4)) ×ˢ (Finset.univ : Finset (Fin t)) := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product,
          Finset.mem_singleton, and_true]
      rw [h1, h2, Finset.card_product]; simp
    · have hij : f i = f j ↔ i = j := f.injective.eq_iff
      rw [← f.map_adj_iff, ne_eq, ← hij]
      rfl

omit [Fintype V] in
/-- Two distinct vertices are adjacent exactly when their Seidel entry is `-1`. -/
lemma adj_iff_seidel (G : SimpleGraph V) [DecidableRel G.Adj] {i j : V} (h : i ≠ j) :
    G.Adj i j ↔ seidel G i j = -1 := by
  unfold seidel
  by_cases ha : G.Adj i j
  · simp [h, ha]
  · simp only [h, ha, ↓reduceIte, false_iff]; norm_num

/-- **Reading off the path.**  If the Seidel matrix of `G` is a two-block matrix with blocks of
equal size and switching signs that sum to zero on each block, then `G` has a path labelling.
For `ε = 1` the path is `(Bᶜ, +), (B, +), (B, -), (Bᶜ, -)`; for `ε = -1` it is
`(B, +), (Bᶜ, -), (Bᶜ, +), (B, -)`. -/
lemma exists_labelling_of_twoBlock (G : SimpleGraph V) [DecidableRel G.Adj] (B : Finset V)
    (τ : V → ℝ) (ε : ℝ) (hB : IsTwoBlock (seidel G) B τ ε) (hcard : B.card = Bᶜ.card)
    (h₁ : ∑ i ∈ B, τ i = 0) (h₂ : ∑ i ∈ Bᶜ, τ i = 0) :
    ∃ (t : ℕ) (lab : V → Fin 4), IsPathLabelling G t lab := by
  classical
  obtain ⟨hτ, hε, -, hS⟩ := hB
  -- in each block as many signs are `1` as `-1`
  have hsum : ∀ C : Finset V, ∑ i ∈ C, τ i = 0 →
      (C.filter fun i => τ i = 1).card = (C.filter fun i => ¬ τ i = 1).card := by
    intro C hC
    have h : ∑ i ∈ C, τ i = ∑ i ∈ C, (if τ i = 1 then (1 : ℝ) else -1) :=
      Finset.sum_congr rfl fun i _ => by
        rcases hτ i with h | h
        · simp [h]
        · rw [h]; norm_num
    rw [h, Finset.sum_ite, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul] at hC
    have : ((C.filter fun i => τ i = 1).card : ℝ) = (C.filter fun i => ¬ τ i = 1).card := by
      linarith
    exact_mod_cast this
  have hB₁ := hsum B h₁
  have hB₂ := hsum Bᶜ h₂
  have cB₁ := Finset.card_filter_add_card_filter_not (s := B) (fun i => τ i = 1)
  have cB₂ := Finset.card_filter_add_card_filter_not (s := Bᶜ) (fun i => τ i = 1)
  refine ⟨(B.filter fun i => τ i = 1).card, fun i =>
    if ε = 1 then (if i ∈ B then (if τ i = 1 then 1 else 2) else (if τ i = 1 then 0 else 3))
    else (if i ∈ B then (if τ i = 1 then 0 else 3) else (if τ i = 1 then 2 else 1)), ?_, ?_⟩
  · -- the four classes have the same size
    have key : ∀ (C : Finset V) (P : V → Prop) [DecidablePred P] (g : V → Fin 4) (a : Fin 4),
        (∀ i, g i = a ↔ i ∈ C ∧ P i) →
        (Finset.univ.filter fun i => g i = a).card = (C.filter fun i => P i).card := by
      intro C P _ g a h
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, h]
    intro a
    rcases hε with h | h
    · simp only [h, ↓reduceIte]
      fin_cases a
      · rw [key Bᶜ (fun i => τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => τ i = 1)]
        intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
    · have h' : ¬ ε = 1 := by rw [h]; norm_num
      simp only [h', ↓reduceIte]
      fin_cases a
      · rw [key B (fun i => τ i = 1)]
        intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key Bᶜ (fun i => τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
      · rw [key B (fun i => ¬ τ i = 1)]
        · omega
        · intro i; by_cases hi : i ∈ B <;> by_cases ht : τ i = 1 <;> simp [hi, ht]
  · intro i j
    by_cases hij : i = j
    · subst hij; simp
    rw [adj_iff_seidel G hij, hS i j hij]
    have h1 : ¬ (-1 : ℝ) = 1 := by norm_num
    have h2 : ¬ (1 : ℝ) = -1 := by norm_num
    by_cases hi : i ∈ B <;> by_cases hj : j ∈ B <;> rcases hτ i with hti | hti <;>
      rcases hτ j with htj | htj <;> rcases hε with h | h <;>
      simp [hij, hi, hj, hti, htj, h, h1, h2]

/-! ## Invariance under isomorphism -/

section Iso

variable {W : Type*} [Fintype W] [DecidableEq W]

/-- `lambda2` is invariant under graph isomorphism, because the two adjacency matrices have the same
characteristic polynomial and hence the same sorted list of eigenvalues.  The argument is that of
`NormalizedNordhausGaddum.lambda2_comap`, for normalized Laplacians, in this package. -/
lemma lambda2_congr {G : SimpleGraph V} {H : SimpleGraph W} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (f : G ≃g H) (hV : 2 ≤ Fintype.card V) (hW : 2 ≤ Fintype.card W) :
    lambda2 G hV = lambda2 H hW := by
  have hcp : (G.adjMatrix ℝ).charpoly = (H.adjMatrix ℝ).charpoly := by
    rw [← f.reindex_adjMatrix ℝ]; exact (charpoly_reindex f.toEquiv _).symm
  have hL : List.ofFn (adjMatrix_isHermitian G).eigenvalues₀ =
      List.ofFn (adjMatrix_isHermitian H).eigenvalues₀ := by
    rw [← (adjMatrix_isHermitian G).sort_roots_charpoly_eq_eigenvalues₀,
      ← (adjMatrix_isHermitian H).sort_roots_charpoly_eq_eigenvalues₀, hcp]
  have h1 := congrArg (fun L : List ℝ => L[1]?) hL
  simpa [lambda2, List.getElem?_ofFn, show 1 < Fintype.card V from hV,
    show 1 < Fintype.card W from hW] using h1

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
/-- An isomorphism of graphs is an isomorphism of their complements. -/
def complIso {G : SimpleGraph V} {H : SimpleGraph W} (f : G ≃g H) : Gᶜ ≃g Hᶜ where
  toEquiv := f.toEquiv
  map_rel_iff' := by
    intro a b
    simp [SimpleGraph.compl_adj, f.map_adj_iff]

end Iso

/-! ## The equality case -/

omit [DecidableEq V] in
/-- A graph isomorphic to `pathBlowup t` has `4t` vertices. -/
lemma card_eq_of_iso {G : SimpleGraph V} {t : ℕ} (f : G ≃g pathBlowup t) :
    Fintype.card V = 4 * t := by
  rw [Fintype.card_congr f.toEquiv, pb_card]

/-- **Necessity of the equality case.**  If a graph `G` on `n ≥ 2` vertices satisfies
`λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)`, then `n = 4t` for some `t ≥ 1` and `G` is isomorphic to the
four-class path blow-up with classes of size `t`. -/
theorem iso_pathBlowup_of_equality (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V)
    (heq : lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1)) :
    ∃ t : ℕ, 1 ≤ t ∧ Fintype.card V = 4 * t ∧ Nonempty (G ≃g pathBlowup t) := by
  obtain ⟨B, τ, ε, hB, hcard, h₁, h₂⟩ := balanced_twoBlock_of_equality G hn heq
  obtain ⟨t, hlab⟩ := exists_labelling_of_twoBlock G B τ ε hB hcard h₁ h₂
  obtain ⟨f⟩ := (exists_labelling_iff_iso G t).mp hlab
  have h := card_eq_of_iso f
  exact ⟨t, by omega, h, ⟨f⟩⟩

/-- **Sufficiency of the equality case.**  Every graph on `n ≥ 2` vertices that is isomorphic to
`pathBlowup t` attains equality.  This is `AbreuBrondaniAdjacencyNG.pathBlowup_equality`,
transported along the isomorphism. -/
theorem equality_of_iso_pathBlowup (G : SimpleGraph V) [DecidableRel G.Adj]
    (hn : 2 ≤ Fintype.card V) (t : ℕ) (f : G ≃g pathBlowup t) :
    lambda2 G hn + lambda2 Gᶜ hn =
      -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) := by
  have h := card_eq_of_iso f
  have ht : 1 ≤ t := by omega
  rw [lambda2_congr f hn (pb_two_le t ht), lambda2_congr (complIso f) hn (pb_two_le t ht),
    pathBlowup_equality t ht, Fintype.card_congr f.toEquiv]

/-- **The equality case of Conjecture 17 of Abreu–Brondani–de Lima–Oliveira.**  For every finite
simple graph `G` on `n ≥ 2` vertices, `λ₂(G) + λ₂(Gᶜ) = -1 + √(n²/2 - n + 1)` if and only if
`n = 4t` for some `t ≥ 1` and `G` is isomorphic to `pathBlowup t`: the path on four vertices with
each end vertex replaced by a clique of size `t`, each inner vertex by an independent set of size
`t`, and consecutive classes completely joined. -/
theorem equality_iff (G : SimpleGraph V) [DecidableRel G.Adj] (hn : 2 ≤ Fintype.card V) :
    lambda2 G hn + lambda2 Gᶜ hn =
        -1 + Real.sqrt ((Fintype.card V : ℝ) ^ 2 / 2 - Fintype.card V + 1) ↔
      ∃ t : ℕ, 1 ≤ t ∧ Fintype.card V = 4 * t ∧ Nonempty (G ≃g pathBlowup t) :=
  ⟨iso_pathBlowup_of_equality G hn, fun ⟨t, _, _, ⟨f⟩⟩ => equality_of_iso_pathBlowup G hn t f⟩

/-! ## The statement with labels in `Fin 4`

The definitions `adjacency`, `secondLargest`, `target` and `BalancedPathBlowup` and the statement of
`sharp_bound` are those of the prove2.me mission for this theorem
(`integrations/prove2me/missions/abreu-brondani-adjacency-nordhaus-gaddum/goal.lean`), restated in
this namespace. -/

/-- The real adjacency matrix of a graph on `Fin n`. -/
noncomputable def adjacency {n : ℕ} (G : SimpleGraph (Fin n)) : Matrix (Fin n) (Fin n) ℝ := by
  classical
  exact fun i j => if G.Adj i j then 1 else 0

/-- The real adjacency matrix is symmetric. -/
theorem adjacencyHermitian {n : ℕ} (G : SimpleGraph (Fin n)) :
    (adjacency G).IsHermitian := by
  classical
  ext i j
  have h : G.Adj j i ↔ G.Adj i j := G.adj_comm j i
  simp [Matrix.conjTranspose_apply, adjacency, h]

/-- The second-largest adjacency eigenvalue, counted with multiplicity: the entry at index `1` of
Mathlib's nonincreasing list of eigenvalues. -/
noncomputable def secondLargest {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) : ℝ :=
  (adjacencyHermitian G).eigenvalues₀ ⟨1, by simpa using (show 1 < n by omega)⟩

/-- The bound `-1 + √(n²/2 - n + 1)`. -/
noncomputable def target (n : ℕ) : ℝ := -1 + Real.sqrt ((n : ℝ)^2 / 2 - n + 1)

/-- `4 ∣ n`, and the vertices of `G` have labels in `Fin 4`, each used `n / 4` times, such that two
vertices are adjacent exactly when their labels differ by one, or they are distinct and share the
label `0` or share the label `3`. -/
def BalancedPathBlowup {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  4 ∣ n ∧ ∃ labels : Fin n → Fin 4, (∀ a, Nat.card {i // labels i = a} = n / 4) ∧
    ∀ i j, G.Adj i j ↔
      Nat.dist (labels i).val (labels j).val = 1 ∨
      (i ≠ j ∧ labels i = labels j ∧ (labels i = 0 ∨ labels i = 3))

/-- For graphs on `Fin n`, `secondLargest` is `AbreuBrondaniAdjacencyNG.lambda2`. -/
lemma secondLargest_eq {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    secondLargest hn G = lambda2 G (by simpa using hn) := by
  have hcongr : ∀ {A B : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) (hB : B.IsHermitian),
      A = B → hA.eigenvalues₀ = hB.eigenvalues₀ := by
    rintro A B hA hB rfl; rfl
  have h : adjacency G = G.adjMatrix ℝ := by
    ext i j
    by_cases ha : G.Adj i j <;> simp [adjacency, SimpleGraph.adjMatrix_apply, ha]
  unfold secondLargest lambda2
  rw [hcongr (adjacencyHermitian G) (adjMatrix_isHermitian G) h]

/-- The labelling condition says that `n = 4t` for some `t` and that `G` is isomorphic to
`pathBlowup t`. -/
lemma balancedPathBlowup_iff {n : ℕ} (G : SimpleGraph (Fin n)) :
    BalancedPathBlowup G ↔ ∃ t : ℕ, n = 4 * t ∧ Nonempty (G ≃g pathBlowup t) := by
  have hdist : ∀ a b : ℕ, Nat.dist a b = 1 ↔ a + 1 = b ∨ b + 1 = a := fun a b => by
    unfold Nat.dist; omega
  have hadj : ∀ (lab : Fin n → Fin 4) (i j : Fin n),
      (Nat.dist (lab i).val (lab j).val = 1 ∨
        (i ≠ j ∧ lab i = lab j ∧ (lab i = 0 ∨ lab i = 3))) ↔
      i ≠ j ∧ ((lab i = lab j ∧ (lab i = 0 ∨ lab i = 3)) ∨
        (lab i).val + 1 = (lab j).val ∨ (lab j).val + 1 = (lab i).val) := by
    intro lab i j
    rw [hdist]
    by_cases hij : i = j
    · subst hij; simp
    · simp only [ne_eq, hij, not_false_eq_true, true_and]; tauto
  have hcard : ∀ (lab : Fin n → Fin 4) (a : Fin 4),
      Nat.card {i // lab i = a} = (Finset.univ.filter fun i => lab i = a).card := fun lab a => by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  constructor
  · rintro ⟨⟨t, rfl⟩, lab, h1, h2⟩
    refine ⟨t, rfl, (exists_labelling_iff_iso G t).mp ⟨lab, fun a => ?_, fun i j => ?_⟩⟩
    · rw [← hcard, h1, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [h2, hadj]
  · rintro ⟨t, rfl, hf⟩
    obtain ⟨lab, h1, h2⟩ := (exists_labelling_iff_iso G t).mpr hf
    refine ⟨⟨t, rfl⟩, lab, fun a => ?_, fun i j => ?_⟩
    · rw [hcard, h1, Nat.mul_div_cancel_left _ (by norm_num)]
    · rw [h2, hadj]

/-- **Conjecture 17 of Abreu–Brondani–de Lima–Oliveira: the bound and its equality case.**  For
every simple graph `G` on `Fin n`, `n ≥ 2`, the second-largest adjacency eigenvalues of `G` and `Gᶜ`
sum to at most `-1 + √(n²/2 - n + 1)`, with equality exactly when `4 ∣ n` and `G` is the four-class
path blow-up with classes of size `n / 4`. -/
theorem sharp_bound (n : ℕ) (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    secondLargest hn G + secondLargest hn Gᶜ ≤ target n ∧
    (secondLargest hn G + secondLargest hn Gᶜ = target n ↔ BalancedPathBlowup G) := by
  classical
  have hn' : 2 ≤ Fintype.card (Fin n) := by simpa using hn
  have htarget : target n =
      -1 + Real.sqrt ((Fintype.card (Fin n) : ℝ) ^ 2 / 2 - Fintype.card (Fin n) + 1) := by
    rw [target, Fintype.card_fin]
  rw [secondLargest_eq hn G, secondLargest_eq hn Gᶜ, htarget, balancedPathBlowup_iff]
  refine ⟨lambda2_add_lambda2_compl_le G hn', (equality_iff G hn').trans ?_⟩
  rw [Fintype.card_fin]
  exact ⟨fun ⟨t, _, h, hf⟩ => ⟨t, h, hf⟩, fun ⟨t, h, hf⟩ => ⟨t, by omega, h, hf⟩⟩

end AbreuBrondaniEqualityCase
