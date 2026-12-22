import Conjectures.ChaeLeeThreefoldSumsets.Main
import Mathlib.GroupTheory.Perm.Cycle.Type

/-!
# A counterexample to Chae and Lee's Conjecture 5.1

Chae and Lee (arXiv:2610.08629v2) write `f_k(Γ)` for the largest integer `f` such that every
subset of the finite abelian group `Γ` of size at least `|Γ| - f` is a `k`-fold sumset `kA`.
Their Conjecture 5.1 asserts `f_k(Γ) = Θ̃(|Γ|^{1/k})` for every `k ≥ 2` when `Γ` has no nonzero
element of order dividing `k`.

This file proves, for every odd `k ≥ 3` and every elementary abelian `2`-group `Γ` of
sufficiently large order `n`, the lower bound `n^{2/(k+1)} ≤ C (log n)^C f_k(Γ)`.  Since
`2/(k+1) > 1/k`, the conjectured upper bound fails, and the conjecture is false.
-/

namespace ChaeLeeThreefoldSumsets

open Finset
open scoped Pointwise

section Defs

variable (k : ℕ) (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ]

/-- Every subset of `Γ` with at least `|Γ| - f` elements equals `k • A` for some `A ⊆ Γ`. -/
def LargeSetsAreSumsets (f : ℕ) : Prop :=
  ∀ S : Finset Γ, Fintype.card Γ - f ≤ S.card → ∃ A : Finset Γ, k • A = S

open Classical in
/-- The threshold `f_k(Γ)`: the largest `f ≤ |Γ|` for which every subset of size at least
`|Γ| - f` is a `k`-fold sumset.  (Values `f ≥ |Γ|` all describe the same property.) -/
noncomputable def fk : ℕ := Nat.findGreatest (LargeSetsAreSumsets k Γ) (Fintype.card Γ)

theorem le_fk {f : ℕ} (hf : f ≤ Fintype.card Γ) (h : LargeSetsAreSumsets k Γ f) : f ≤ fk k Γ := by
  classical
  unfold fk
  convert Nat.le_findGreatest hf h

end Defs

/-- Chae–Lee Conjecture 5.1, `f_k(Γ) = Θ̃(n^{1/k})`, stated with constants depending only on `k`
and for all groups of sufficiently large order. -/
def ChaeLeeConjecture51 : Prop :=
  ∀ k : ℕ, 2 ≤ k → ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ,
    ∀ (Γ : Type) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ],
      (∀ x : Γ, k • x = 0 → x = 0) → N ≤ Fintype.card Γ →
        (Fintype.card Γ : ℝ) ^ ((1:ℝ) / k) ≤ C * Real.log (Fintype.card Γ) ^ C * fk k Γ ∧
        (fk k Γ : ℝ) ≤ C * (Fintype.card Γ : ℝ) ^ ((1:ℝ) / k) * Real.log (Fintype.card Γ) ^ C

lemma mem_nsmul_iff {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] (A : Finset G)
    (j : ℕ) (x : G) : x ∈ j • A ↔ x ∈ foldSum j A := by
  induction j generalizing x with
  | zero =>
    rw [zero_nsmul, mem_foldSum]
    simp only [Finset.mem_zero, Finset.univ_eq_empty, Finset.sum_empty]
    constructor
    · rintro rfl; exact ⟨Fin.elim0, fun i => i.elim0, rfl⟩
    · rintro ⟨_, _, h⟩; exact h.symm
  | succ j ih =>
    rw [succ_nsmul, Finset.mem_add]
    constructor
    · rintro ⟨y, hy, a, ha, rfl⟩
      exact foldSum_add ((ih y).1 hy) (subset_foldSum_one A ha)
    · intro hx
      obtain ⟨a, ha, rfl⟩ := mem_foldSum.1 hx
      refine ⟨∑ i : Fin j, a (Fin.castSucc i), (ih _).2 (mem_foldSum.2 ⟨_, fun i => ha _, rfl⟩),
        a (Fin.last j), ha _, ?_⟩
      rw [Fin.sum_univ_castSucc]

lemma nsmul_eq_of_foldSum {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G] {A S : Finset G}
    {j : ℕ} (h : foldSum j A = S) : j • A = S := by
  ext x; rw [mem_nsmul_iff, h]

/-- **Few holes give a sumset in exponent-two groups.** For every odd `k ≥ 3` there are
constants `c, E, N` such that, whenever `Γ` has exponent two and order `2^s` with `s ≥ N`,
every `S ⊆ Γ` whose complement has at most `2^{2s/(k+1)} / (s + c)^E` elements is `k • A`
for some `A ⊆ Γ`. -/
theorem sumset_of_few_holes_exponent_two (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ c E N : ℕ, ∀ s ≥ N, ∀ (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ],
      (∀ x : Γ, x + x = 0) → Fintype.card Γ = 2 ^ s → ∀ S : Finset Γ,
        (Sᶜ.card : ℝ) * ((s + c : ℕ) : ℝ) ^ E ≤ (2:ℝ) ^ (2 * (s:ℝ) / (k + 1)) →
        ∃ A : Finset Γ, k • A = S := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  have hev : Even r := by rw [Nat.odd_add_one] at hodd; exact Nat.not_odd_iff_even.1 hodd
  obtain ⟨N, hN⟩ := binary_holes r hr hev
  refine ⟨uZero r, eT r, N, fun s hs Γ _ _ _ h2 hcard S hS => ?_⟩
  have : ExpTwo Γ := ⟨h2⟩
  have e : ((r + 1 : ℕ) : ℝ) + 1 = r + 2 := by push_cast; ring
  rw [e] at hS
  obtain ⟨A, hA⟩ := hN s hs Γ hcard Sᶜ hS
  exact ⟨A, nsmul_eq_of_foldSum (hA.trans (by ext x; simp))⟩

/-- **Main lower bound.** For every odd `k ≥ 3` there is a constant `C` such that every group of
exponent two (an `𝔽₂`-vector space) of sufficiently large order `n` satisfies
`n^{2/(k+1)} ≤ C (log n)^C f_k(Γ)`. -/
theorem fk_lower_exponent_two (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) :
    ∃ C : ℕ, 0 < C ∧ ∃ N : ℕ, ∀ (Γ : Type*) [AddCommGroup Γ] [Fintype Γ] [DecidableEq Γ],
      (∀ x : Γ, x + x = 0) → N ≤ Fintype.card Γ →
        (Fintype.card Γ : ℝ) ^ ((2:ℝ) / (k + 1)) ≤ C * Real.log (Fintype.card Γ) ^ C * fk k Γ := by
  obtain ⟨r, rfl⟩ : ∃ r, k = r + 1 := ⟨k - 1, by omega⟩
  have hr : 2 ≤ r := by omega
  have hev : Even r := by rw [Nat.odd_add_one] at hodd; exact Nat.not_odd_iff_even.1 hodd
  set c := uZero r with hc
  set E := eT r with hE
  obtain ⟨N1, hN1⟩ := binary_holes r hr hev
  have hr2 : (0:ℝ) < r + 2 := by positivity
  obtain ⟨N2, hN2⟩ := eventually_poly_le (E + 1) c (b := 2 / (r + 2)) (by positivity)
  refine ⟨2 * 3 ^ E, by positivity, 2 ^ (N1 + N2 + c + 2), fun Γ _ _ _ h2 hN => ?_⟩
  have : ExpTwo Γ := ⟨h2⟩
  -- the order is a power of two
  obtain ⟨s, hs⟩ : ∃ s, Fintype.card Γ = 2 ^ s := by
    have : ∀ p : ℕ, p.Prime → p ∣ Fintype.card Γ → p = 2 := by
      intro p hp hdvd
      have := Fact.mk hp
      obtain ⟨x, hx⟩ := exists_prime_addOrderOf_dvd_card p hdvd
      have : addOrderOf x ∣ 2 := addOrderOf_dvd_of_nsmul_eq_zero (by rw [two_nsmul]; exact h2 x)
      rw [hx] at this
      exact (Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).1 this
    exact ⟨_, Nat.eq_prime_pow_of_unique_prime_dvd Fintype.card_ne_zero (fun hp hd => this _ hp hd)⟩
  have hsN : N1 + N2 + c + 2 ≤ s := by
    rw [hs] at hN
    exact (Nat.pow_le_pow_iff_right (by norm_num)).1 hN
  set U := s + c with hU
  set H2 : ℝ := (2:ℝ) ^ (2 * (s:ℝ) / (r + 2)) with hH2
  have hU2 : 2 ≤ U := by omega
  have hU1 : (1:ℝ) ≤ U := by exact_mod_cast (by omega : 1 ≤ U)
  have hUp : (0:ℝ) < U := by linarith
  have hUE : (0:ℝ) < (U:ℝ) ^ E := by positivity
  set F := ⌊H2 / (U:ℝ) ^ E⌋₊ with hF
  have hFle : (F:ℝ) * (U:ℝ) ^ E ≤ H2 := by
    rw [← le_div_iff₀ hUE]; exact Nat.floor_le (by positivity)
  have hH2n : H2 ≤ 2 ^ s := by
    rw [hH2, ← Real.rpow_natCast]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
    rw [div_le_iff₀ hr2]; have : (0:ℝ) ≤ s := Nat.cast_nonneg s; nlinarith
  have hFn : F ≤ Fintype.card Γ := by
    have : (F:ℝ) ≤ 2 ^ s := by
      refine le_trans ?_ hH2n
      exact le_trans (le_mul_of_one_le_right (Nat.cast_nonneg _) (one_le_pow₀ hU1)) hFle
    rw [hs]; exact_mod_cast this
  have hlarge : LargeSetsAreSumsets (r + 1) Γ F := by
    intro S hS
    have hT : (Sᶜ.card : ℝ) * ((s + uZero r : ℕ) : ℝ) ^ eT r ≤ (2:ℝ) ^ (2 * (s:ℝ) / (r + 2)) := by
      have h1 : Sᶜ.card ≤ F := by rw [Finset.card_compl]; omega
      have h1' : (Sᶜ.card : ℝ) ≤ F := by exact_mod_cast h1
      refine le_trans ?_ hFle
      exact mul_le_mul_of_nonneg_right h1' (by positivity)
    obtain ⟨A, hA⟩ := hN1 s (by omega) Γ hs Sᶜ hT
    refine ⟨A, nsmul_eq_of_foldSum (hA.trans ?_)⟩
    ext x; simp
  have hfk : (F:ℝ) ≤ fk (r + 1) Γ := by exact_mod_cast le_fk (r + 1) Γ hFn hlarge
  -- size of `F`
  have hpoly := hN2 s (by omega)
  have hpoly' : (U:ℝ) ^ E * U ≤ H2 := by
    rw [hH2, ← pow_succ]; convert hpoly using 2; ring
  have h2UE : 2 * (U:ℝ) ^ E ≤ H2 := by
    refine le_trans ?_ hpoly'
    rw [mul_comm]; gcongr; exact_mod_cast hU2
  have hFlow : H2 ≤ 2 * (U:ℝ) ^ E * F := by
    have h1 : H2 / (U:ℝ) ^ E < F + 1 := Nat.lt_floor_add_one _
    have h2 : 2 ≤ H2 / (U:ℝ) ^ E := by rw [le_div_iff₀ hUE]; linarith
    have h3 : H2 / (U:ℝ) ^ E ≤ 2 * F := by linarith
    rw [div_le_iff₀ hUE] at h3; linarith
  -- logarithms
  have hlog : Real.log (Fintype.card Γ) = s * Real.log 2 := by
    rw [hs]; push_cast; rw [Real.log_pow]
  have hl2 := Real.log_two_gt_d9
  have hUlog : (U:ℝ) ≤ 3 * Real.log (Fintype.card Γ) := by
    rw [hlog]
    have : (U:ℝ) ≤ 2 * s := by exact_mod_cast (by omega : U ≤ 2 * s)
    have hs0 : (0:ℝ) ≤ s := Nat.cast_nonneg s
    nlinarith
  have hlog1 : 1 ≤ Real.log (Fintype.card Γ) := by
    rw [hlog]
    have : (2:ℝ) ≤ s := by exact_mod_cast (by omega : 2 ≤ s)
    nlinarith
  have hEC : E ≤ 2 * 3 ^ E := by
    have := Nat.lt_pow_self (n := E) (by norm_num : 1 < 3); omega
  have hn : (Fintype.card Γ : ℝ) ^ ((2:ℝ) / (((r + 1 : ℕ) : ℝ) + 1)) = H2 := by
    rw [hs, hH2]; push_cast
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
    congr 1; ring
  rw [hn]
  calc H2 ≤ 2 * (U:ℝ) ^ E * F := hFlow
    _ ≤ 2 * (3 * Real.log (Fintype.card Γ)) ^ E * fk (r + 1) Γ := by gcongr
    _ = (2 * 3 ^ E : ℕ) * Real.log (Fintype.card Γ) ^ E * fk (r + 1) Γ := by push_cast; ring
    _ ≤ (2 * 3 ^ E : ℕ) * Real.log (Fintype.card Γ) ^ (2 * 3 ^ E) * fk (r + 1) Γ := by
        have := pow_le_pow_right₀ hlog1 hEC
        gcongr

/-- **For every odd `k ≥ 3`, the upper bound of Conjecture 5.1 fails on binary vector spaces.**
For every constant `C` and every threshold `N`, some `𝔽₂ˢ` of order at least `N` has
`f_k(𝔽₂ˢ) > C n^{1/k} (log n)^C`. -/
theorem fk_upper_bound_fails (k : ℕ) (hk : 3 ≤ k) (hodd : Odd k) (C : ℝ) (N : ℕ) :
    ∃ s : ℕ, N ≤ Fintype.card (Bin s) ∧
      C * (Fintype.card (Bin s) : ℝ) ^ ((1:ℝ) / k) * Real.log (Fintype.card (Bin s)) ^ C
        < fk k (Bin s) := by
  obtain ⟨C', hC', N', hN'⟩ := fk_lower_exponent_two k hk hodd
  set B := |C| with hB
  set a : ℝ := C' + B with ha
  set δ : ℝ := 2 / (k + 1) - 1 / k with hδ
  have hk0 : (0:ℝ) < k := by exact_mod_cast (by omega : 0 < k)
  have hδ0 : 0 < δ := by
    rw [hδ, sub_pos, div_lt_div_iff₀ hk0 (by positivity)]
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    nlinarith
  have hK : (0:ℝ) < C' * B + 1 := by positivity
  obtain ⟨x0, hx0⟩ := Filter.eventually_atTop.1
    ((isLittleO_log_rpow_rpow_atTop a hδ0).bound (inv_pos.2 hK))
  set s := N + N' + ⌈x0⌉₊ + 2 with hs
  have hsn : s < 2 ^ s := Nat.lt_two_pow_self
  refine ⟨s, by rw [bin_card]; omega, ?_⟩
  by_contra hcon
  push Not at hcon
  have hlow := hN' (Bin s) (fun x => bin_add_self x) (by rw [bin_card]; omega)
  rw [bin_card] at hcon hlow
  set n : ℝ := ((2 ^ s : ℕ) : ℝ) with hn
  have hn4 : (4:ℝ) ≤ n := by
    rw [hn]; exact_mod_cast (show 4 ≤ 2 ^ s from le_trans (by norm_num) (Nat.pow_le_pow_right
      (by norm_num) (show 2 ≤ s by omega)))
  have hn0 : 0 < n := by linarith
  have hlog1 : 1 ≤ Real.log n := by
    rw [Real.le_log_iff_exp_le hn0]
    have := Real.exp_one_lt_d9; linarith
  have hlogp : 0 < Real.log n := by linarith
  have hx : x0 ≤ n := by
    have h1 : (⌈x0⌉₊ : ℝ) ≤ s := by exact_mod_cast (by omega : ⌈x0⌉₊ ≤ s)
    have h2 : (s : ℝ) ≤ n := by rw [hn]; exact_mod_cast hsn.le
    linarith [Nat.le_ceil x0]
  have hbound := hx0 n hx
  rw [Real.norm_of_nonneg (Real.rpow_nonneg hlogp.le _),
    Real.norm_of_nonneg (Real.rpow_nonneg hn0.le _)] at hbound
  -- the upper bound with `|C|`
  have hup : (fk k (Bin s) : ℝ) ≤ B * n ^ ((1:ℝ) / k) * Real.log n ^ B := by
    refine hcon.trans ?_
    have h1 : C ≤ B := le_abs_self C
    have h2 : Real.log n ^ C ≤ Real.log n ^ B := Real.rpow_le_rpow_of_exponent_le hlog1 h1
    have h3 : 0 ≤ n ^ ((1:ℝ) / k) := Real.rpow_nonneg hn0.le _
    have h4 : 0 ≤ Real.log n ^ C := Real.rpow_nonneg hlogp.le _
    have hB0 : 0 ≤ B := abs_nonneg C
    calc C * n ^ ((1:ℝ) / k) * Real.log n ^ C ≤ B * n ^ ((1:ℝ) / k) * Real.log n ^ C := by gcongr
      _ ≤ _ := by gcongr
  have hchain : n ^ ((2:ℝ) / (k + 1)) ≤
      (C' : ℝ) * B * Real.log n ^ a * n ^ ((1:ℝ) / k) := by
    refine hlow.trans ?_
    rw [ha, Real.rpow_add hlogp, ← Real.rpow_natCast (Real.log n) C']
    have h0 : 0 ≤ (C':ℝ) * Real.log n ^ (C':ℝ) := by positivity
    calc (C':ℝ) * Real.log n ^ (C':ℝ) * fk k (Bin s)
        ≤ (C':ℝ) * Real.log n ^ (C':ℝ) * (B * n ^ ((1:ℝ) / k) * Real.log n ^ B) :=
          mul_le_mul_of_nonneg_left hup h0
      _ = _ := by ring
  have hsplit : n ^ ((2:ℝ) / (k + 1)) = n ^ δ * n ^ ((1:ℝ) / k) := by
    rw [← Real.rpow_add hn0, hδ]; congr 1; ring
  rw [hsplit] at hchain
  have hpos : 0 < n ^ ((1:ℝ) / k) := Real.rpow_pos_of_pos hn0 _
  have h5 : n ^ δ ≤ (C':ℝ) * B * Real.log n ^ a := le_of_mul_le_mul_right (by linarith) hpos
  have hnd : 0 < n ^ δ := Real.rpow_pos_of_pos hn0 _
  have h6 : (C':ℝ) * B * Real.log n ^ a ≤ (C' * B) * ((C' * B + 1)⁻¹ * n ^ δ) := by
    rw [mul_assoc (C':ℝ)]
    have : 0 ≤ (C':ℝ) * B := by positivity
    rw [← mul_assoc (C':ℝ) B]
    exact mul_le_mul_of_nonneg_left hbound this
  have h7 : (C' * B) * ((C' * B + 1)⁻¹ * n ^ δ) < n ^ δ := by
    have hK1 : (C' * B : ℝ) * (C' * B + 1)⁻¹ < 1 := by
      rw [← div_eq_mul_inv, div_lt_one hK]; linarith
    calc (C' * B) * ((C' * B + 1)⁻¹ * n ^ δ) = ((C' * B : ℝ) * (C' * B + 1)⁻¹) * n ^ δ := by ring
      _ < 1 * n ^ δ := mul_lt_mul_of_pos_right hK1 hnd
      _ = n ^ δ := one_mul _
  linarith

/-- **Chae–Lee Conjecture 5.1 is false.** -/
theorem chaeLee_conjecture_5_1_false : ¬ ChaeLeeConjecture51 := by
  intro h
  obtain ⟨C, _, N, hN⟩ := h 3 (by norm_num)
  obtain ⟨s, hs, hlt⟩ := fk_upper_bound_fails 3 (by norm_num) (by decide) C N
  have h3 : ∀ x : Bin s, 3 • x = 0 → x = 0 := fun x hx => by
    rwa [bin_nsmul, ite_eq_right (by decide)] at hx
  have := (hN (Bin s) h3 hs).2
  push_cast at this hlt
  linarith

end ChaeLeeThreefoldSumsets

