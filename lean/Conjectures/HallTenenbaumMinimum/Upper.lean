import Conjectures.HallTenenbaumMinimum.UpperAux
import Conjectures.HallTenenbaumMinimum.Lower

/-!
# Hall–Tenenbaum minimum: the upper comparison

`upper_comparison` is the upper half of the comparison theorem of `SIEVE.md`: the integers with a
large power of a small prime are discarded (`discard_bound`), every other integer is assigned
its first successful cutoff `Y_j = x ^ (1 / (2 ^ j U))` and its record, and the bound for each
cutoff (`block_bound`) carries the saving `e ^ (-2 ^ j U)`.
-/

namespace HallTenenbaumMinimum

open Finset Filter
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- One cutoff of the upper comparison. -/
theorem cutoff_bound [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {E : ℕ} (hE : SieveBound (Fintype.card ι) E) {K : ℕ}
    (hK : ∀ i, ∀ p : ℕ, p.Prime → ∀ ν : ℕ, 1 ≤ f i (p ^ ν) ∧ f i (p ^ ν) ≤ ((ν : ℝ) + 1) ^ K)
    {h : ι → ℕ} (hh : Function.Injective h) {P : ℕ} (hP16 : 16 ≤ P)
    (hPk : 2 * Fintype.card ι ≤ P) (hPh : ∀ i, h i < P) {c₁ : ℝ}
    (hmert : ∀ Y : ℝ, 4 ≤ Y → Real.log (Real.log Y) - c₁ ≤ ∑ p ∈ pool P Y, 1 / (p : ℝ) ∧
      ∑ p ∈ pool P Y, 1 / (p : ℝ) ≤ Real.log (Real.log Y) + c₁)
    {η H : ℝ} (hη : 0 < η) (hH : 0 ≤ H) (hPH : 4 * H ≤ Real.log P) {ℓ : ℕ}
    (hηH : η * H = 2 * (K * ℓ : ℕ) + 2) {Cw Z : ℝ}
    (hCw : ∀ S : Finset ℕ, ∑ e ∈ S, wfun (K * ℓ) e * (1 / 2) ^ e ≤ Cw)
    (hZ : ∀ S : Finset ℕ, (∀ n ∈ S, 1 ≤ n) → ∑ n ∈ S, √(n : ℝ) / (n : ℝ) ^ 2 ≤ Z)
    {F : (ι → ℝ) → ℝ} {D : ℝ} (hF : TestFunction F D) (hD : D ≤ 2 ^ ℓ) {CG : ℝ}
    (hG : Growth (powFn F b) (2 ^ ℓ) CG) {Ksh : ℝ} (hKsh0 : 0 ≤ Ksh)
    (hKsh : ∀ L : ℝ, 1 ≤ L → ∀ μ : ℝ, 0 ≤ μ →
      μ ≤ L + (c₁ + (2 * H * Real.exp H + 2 * Fintype.card ι * (1 + H * Real.exp H))) →
      Real.exp (-(Fintype.card ι * L)) * ∑' m : ι → ℕ, (∏ i, μ ^ m i / (m i).factorial) *
        powFn F b m ≤ Ksh * poissonMean (fun _ => L) (powFn F b))
    {x U δ : ℝ} (hx : 4 ≤ x) (hL : 1 ≤ Real.log (Real.log x)) (hU : 1 ≤ U)
    (hY0P : (P : ℝ) ≤ cut x U 0) (hY0η : cut x U 0 ^ 2 ≤ x ^ η)
    (hlog : (Fintype.card ι * c₁ + (Fintype.card ι : ℝ) ^ 2) +
      Fintype.card ι * Real.log (Real.log x) ≤ (δ - E / U - 5 * η) * Real.log x)
    {u v : ℕ} (huv : u ≤ v) (hxv : x ^ δ ≤ (v : ℝ) - u)
    (hvx : ∀ i, ((v + h i : ℕ) : ℝ) ≤ x ^ 2) (j : ℕ) :
    ∑ n ∈ ((Ioc u v).filter (fun n => ¬ x ^ η < smoothPart h (Nat.primesLE (P ^ 2)) n)).filter
        (fun n => jIdx h P x U η n = j), F (fun i => f i (n + h i)) ≤
      3 * Real.exp (Fintype.card ι * c₁) *
        ((1 + Fintype.card ι * Cw) ^ (P + 1) *
          Real.exp (8 * Fintype.card ι * Cw * Z + 8 * Fintype.card ι * Real.exp (2 * H))) * Ksh *
        (2 ^ ℓ * Real.exp (η * H * U) * (Fintype.card ι).factorial) *
        (((v : ℝ) - u) * poissonMean (fun _ => Real.log (Real.log x)) (powFn F b)) *
        Real.exp (-(2 ^ j * U)) := by
  set k := Fintype.card ι with hk
  set N := ((Ioc u v).filter (fun n => ¬ x ^ η < smoothPart h (Nat.primesLE (P ^ 2)) n)).filter
    (fun n => jIdx h P x U η n = j) with hN
  set M := poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) with hM
  have hM0 : 0 ≤ M := hG.zero_nonneg.trans (hG.zero_le_mean (by linarith))
  have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
  have hCw0 : 0 ≤ Cw := le_trans (by simp) (hCw ∅)
  have hx1 : 1 < x := by linarith
  set Kc := (1 + (k : ℝ) * Cw) ^ (P + 1) * Real.exp (8 * k * Cw * Z + 8 * k * Real.exp (2 * H))
    with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  rcases N.eq_empty_or_nonempty with hne | ⟨n₀, hn₀⟩
  · rw [hne, sum_empty]; positivity
  have hc : ∀ n ∈ N, _ := fun n hn => by
    obtain ⟨⟨hn1, hn2⟩, hn3⟩ := mem_filter.1 hn |>.imp_left mem_filter.1
    have hnx : ∀ i, ((n + h i : ℕ) : ℝ) ≤ x ^ 2 := fun i => le_trans
      (by exact_mod_cast Nat.add_le_add_right (mem_Ioc.1 hn1).2 _) (hvx i)
    have hE' : ∀ i, n + h i ≤ v + univ.sup h := fun i =>
      Nat.add_le_add (mem_Ioc.1 hn1).2 (le_sup (f := h) (mem_univ i))
    exact record_conditions hf hK hh hP16 hPh hF hD hx1 hU hη hH hY0P hY0η hn1 hnx
      (v + univ.sup h) hE' (not_lt.1 hn2) hn3
  set V := 2 ^ j * U with hV
  have hUV : U ≤ V := by
    rw [hV]; nlinarith [show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num)]
  have hV1 : 1 ≤ V := le_trans hU hUV
  have hYP : (P : ℝ) ≤ Real.exp (Real.log x / V) := (hc n₀ hn₀).1
  have hY4 : 4 ≤ Real.exp (Real.log x / V) :=
    le_trans (by exact_mod_cast (show 4 ≤ P by omega)) hYP
  have hX₅ := error_le (k := k) (E := E) (by omega) hPk (fun Y hY => (hmert Y hY).2) hx1 hU hUV
    hlog hY4 hxv
  have key := block_bound (x := x) (V := V) hE hh hP16 hPk hPh hmert hH hPH hCw hZ hG hKsh hx hL
    hV1 hYP (v + univ.sup h) huv N (fun n => F (fun i => f i (n + h i)))
    (fun n => recOf h (cut x U j) (winExp h P x η (cut x U j) j n) n) (X₅ := x ^ (5 * η))
    (c₀ := 2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * V)))
    (S₀ := Real.exp (η * H * U) * Real.exp (-(η * H * V))) hX₅ (by positivity) (by positivity)
    (fun n hn => by
      obtain ⟨-, h1, h2, h3, h4, h5, h6⟩ := hc n hn
      exact ⟨h1, h2, h3, h4, h5, h6⟩)
  have hsave := saving_le k (K * ℓ) ℓ (U := U) hηH (by linarith : (0 : ℝ) ≤ V)
  refine key.trans ?_
  calc 3 * Real.exp (k * c₁) * Kc * Ksh *
        ((2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * V))) *
          (Real.exp (η * H * U) * Real.exp (-(η * H * V)))) * (((v : ℝ) - u) * V ^ k * M)
      = 3 * Real.exp (k * c₁) * Kc * Ksh * (((v : ℝ) - u) * M) *
        ((2 ^ ℓ * Real.exp (((K * ℓ : ℕ) : ℝ) * (2 * V))) *
          (Real.exp (η * H * U) * Real.exp (-(η * H * V))) * V ^ k) := by ring
    _ ≤ 3 * Real.exp (k * c₁) * Kc * Ksh * (((v : ℝ) - u) * M) *
        (2 ^ ℓ * Real.exp (η * H * U) * k.factorial * Real.exp (-V)) := by gcongr
    _ = _ := by ring

/-- **Upper comparison.** For distinct nonnegative shifts and `x ^ δ ≤ v - u`, with all shifted
integers at most `x ^ 2`, the sum of `F (f₁ (n + h₁), …, f_k (n + h_k))` over `(u, v]` is at most
a constant times `(v - u) E F(b ^ Z)` with Poisson variables of mean `log log x`. -/
theorem upper_comparison [Nonempty ι] {f : ι → ArithmeticFunction ℝ} {b : ι → ℝ} {B : ℝ}
    (hf : MultData f b B) {h : ι → ℕ} (hh : Function.Injective h) {δ : ℝ} (hδ : 0 < δ) (ℓ : ℕ) :
    ∃ C x₀ : ℝ, 0 < C ∧ 1 < x₀ ∧ ∀ (F : (ι → ℝ) → ℝ) (D : ℝ), TestFunction F D → D ≤ 2 ^ ℓ →
      ∀ x : ℝ, x₀ ≤ x → ∀ u v : ℕ, u ≤ v → x ^ δ ≤ (v : ℝ) - u →
      (∀ i, ((v + h i : ℕ) : ℝ) ≤ x ^ 2) →
      ∑ n ∈ Ioc u v, F (fun i => f i (n + h i)) ≤
        C * ((v : ℝ) - u) * poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) := by
  set k := Fintype.card ι with hk
  obtain ⟨E, hE⟩ := sieve_two_sided k
  obtain ⟨K, hK⟩ := hf.exists_pow
  obtain ⟨Cw, hCw0, hCw⟩ := exists_wfun_bound (K * ℓ)
  obtain ⟨Z, hZ⟩ := exists_sqrt_bound
  obtain ⟨CG, hCG⟩ := growth_powFn hf.one_lt ℓ
  set η := δ / 16 with hηdef
  have hη : 0 < η := by positivity
  set H := (2 * ((K * ℓ : ℕ) : ℝ) + 2) / η with hHdef
  have hH : 0 ≤ H := by positivity
  have hηH : η * H = 2 * ((K * ℓ : ℕ) : ℝ) + 2 := by rw [hHdef]; field_simp
  set P := 16 + 2 * k + (univ.sup h + 1) + ⌈Real.exp (4 * H)⌉₊ with hPdef
  have hP16 : 16 ≤ P := by omega
  have hPk : 2 * k ≤ P := by omega
  have hPh : ∀ i, h i < P := fun i => by
    have := le_sup (f := h) (mem_univ i); omega
  have hPH : 4 * H ≤ Real.log P := by
    have h1 : Real.exp (4 * H) ≤ P := by
      refine (Nat.le_ceil _).trans ?_
      exact_mod_cast (show ⌈Real.exp (4 * H)⌉₊ ≤ P by omega)
    have := Real.log_le_log (Real.exp_pos _) h1
    rwa [Real.log_exp] at this
  obtain ⟨c₁, hc₁, hmert⟩ := sum_inv_pool_bounds P
  obtain ⟨Ksh, hKsh0, hKsh⟩ := Growth.shift (ι := ι) (A := 2 ^ ℓ) (C := CG) (by positivity)
    (c₁ + (2 * H * Real.exp H + 2 * k * (1 + H * Real.exp H))) (by positivity)
  set U := 1 + 2 / η + 4 * E / δ with hUdef
  have hU : 1 ≤ U := by have : 0 ≤ 2 / η + 4 * E / δ := by positivity
                        linarith
  have hEU : (E : ℝ) / U ≤ δ / 4 := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 4 * (E : ℝ) / δ ≤ U := by
      have : 0 ≤ 1 + 2 / η := by positivity
      linarith
    rw [div_le_iff₀ hδ] at h1
    linarith
  have h2U : 2 / U ≤ η := by
    rw [div_le_iff₀ (by linarith)]
    have h1 : 2 / η ≤ U := by
      have : 0 ≤ 1 + 4 * E / δ := by positivity
      linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  set c' := δ - E / U - 5 * η with hc'
  have hc'0 : 0 < c' := by rw [hc', hηdef]; linarith
  obtain ⟨Cd, hCd0, hCd⟩ := discard_bound hf h ℓ (Nat.primesLE (P ^ 2))
    (fun p hp => (Nat.mem_primesLE.1 hp).2) hη
  have hev : ∀ᶠ t : ℝ in atTop, ((k * c₁ + (k : ℝ) ^ 2) + k * Real.log t ≤ c' * t) ∧
      U * Real.log P ≤ t ∧ Real.exp 1 ≤ t ∧ Real.log 4 ≤ t := by
    filter_upwards [eventually_log_le (k * c₁ + (k : ℝ) ^ 2) k hc'0,
      eventually_ge_atTop (U * Real.log P), eventually_ge_atTop (Real.exp 1),
      eventually_ge_atTop (Real.log 4)] with t h1 h2 h3 h4
    exact ⟨h1, h2, h3, h4⟩
  obtain ⟨x₀, hx₀, hx₀'⟩ := exists_log_ge hev
  set B₀ := 3 * Real.exp (k * c₁) * ((1 + k * Cw) ^ (P + 1) *
      Real.exp (8 * k * Cw * Z + 8 * k * Real.exp (2 * H))) * Ksh *
      (2 ^ ℓ * Real.exp (η * H * U) * k.factorial) with hB₀
  have hB₀0 : 0 ≤ B₀ := by positivity
  refine ⟨Cd + B₀, x₀, by positivity, hx₀, fun F D hF hD x hx u v huv hxv hvx => ?_⟩
  obtain ⟨hl1, hl2, hl3, hl4⟩ := hx₀' x hx
  have hx0 : 0 < x := by linarith
  have hxe : Real.exp (Real.log x) = x := Real.exp_log hx0
  have hx4 : 4 ≤ x := by
    have := Real.exp_le_exp.2 hl4
    rwa [Real.exp_log (by norm_num), hxe] at this
  have hx1 : 1 ≤ x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hL : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hl3
    rwa [Real.log_exp] at this
  have hG := hCG F D hF hD
  set M := poissonMean (fun _ => Real.log (Real.log x)) (powFn F b) with hM
  have hF1 : F (fun _ => 1) ≤ M := by
    have h1 := hG.zero_le_mean (L := Real.log (Real.log x)) (by linarith)
    simpa [powFn] using h1
  have hvu : 0 ≤ (v : ℝ) - u := le_trans (by positivity) hxv
  have hY0P : (P : ℝ) ≤ cut x U 0 := by
    unfold cut
    rw [pow_zero, one_mul]
    have hP0 : (0 : ℝ) < P := by exact_mod_cast (show 0 < P by omega)
    rw [← Real.exp_log hP0]
    apply Real.exp_le_exp.2
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hY0η : cut x U 0 ^ 2 ≤ x ^ η := by
    unfold cut
    rw [pow_zero, one_mul, ← Real.exp_nat_mul, Real.rpow_def_of_pos hx0]
    apply Real.exp_le_exp.2
    push_cast
    rw [mul_div_assoc', div_le_iff₀ (by linarith)]
    have : 2 ≤ η * U := by rwa [div_le_iff₀ (by linarith)] at h2U
    nlinarith
  have hxη : x ^ η ≤ (v : ℝ) - u :=
    le_trans (Real.rpow_le_rpow_of_exponent_le hx1 (by rw [hηdef]; linarith)) hxv
  have hlog : (k * c₁ + (k : ℝ) ^ 2) + k * Real.log (Real.log x) ≤
      (δ - E / U - 5 * η) * Real.log x := hl1
  -- the split
  rw [← sum_filter_add_sum_filter_not (Ioc u v)
    (fun n => x ^ η < smoothPart h (Nat.primesLE (P ^ 2)) n)]
  have hdisc := hCd F D hF hD x hx1 u v huv hxη hvx
  set N₀ := (Ioc u v).filter (fun n => ¬ x ^ η < smoothPart h (Nat.primesLE (P ^ 2)) n)
  set J := ⌈Real.log x⌉₊ + 1
  have hmaps : ∀ n ∈ N₀, jIdx h P x U η n ∈ range J := fun n _ =>
    mem_range.2 (Nat.lt_succ_of_le (jIdx_le (by omega) hx1 hU hη.le h n))
  rw [← sum_fiberwise_of_maps_to hmaps]
  have hcut : ∀ j ∈ range J, ∑ n ∈ N₀.filter (fun n => jIdx h P x U η n = j),
      F (fun i => f i (n + h i)) ≤ B₀ * (((v : ℝ) - u) * M) * Real.exp (-(2 ^ j * U)) :=
    fun j _ => cutoff_bound hf hE hK hh hP16 hPk hPh hmert hη hH hPH hηH hCw hZ hF hD hG hKsh0.le
      (hKsh _ hG) hx4 hL hU hY0P hY0η hlog huv hxv hvx j
  have hsum := sum_le_sum hcut
  rw [← mul_sum] at hsum
  have hexp := sum_exp_cutoffs_le hU J
  have hM0 : 0 ≤ M := hG.zero_nonneg.trans (hG.zero_le_mean (by linarith))
  calc _ ≤ Cd * ((v : ℝ) - u) * F (fun _ => 1) + B₀ * (((v : ℝ) - u) * M) := add_le_add hdisc
        (hsum.trans (mul_le_of_le_one_right (mul_nonneg hB₀0 (mul_nonneg hvu hM0)) hexp))
    _ ≤ Cd * ((v : ℝ) - u) * M + B₀ * (((v : ℝ) - u) * M) := by gcongr
    _ = _ := by ring

end HallTenenbaumMinimum
