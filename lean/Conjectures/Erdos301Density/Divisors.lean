import Mathlib.Tactic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Misc
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecificLimits.Basic
import Conjectures.Erdos301Density.Basic

/-!
# Erdős 301 density: divisor factors, bases and their densities

* `Dfac M = ∏_{p^e ∥ M} (1 - 1/p) / (1 - p^{-e-1})`, and `Dfac M * ∑_{a ∣ M} 1/a = 1`;
* every positive integer is uniquely `b * a` with `a ∣ M` and `b` a base for `M`;
* the bases for `M` have natural density `Dfac M`.
-/

namespace Erdos301Density

open Finset Filter Topology

/-- The density factor `D_M` of the written proof. -/
noncomputable def Dfac (M : ℕ) : ℝ :=
  ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) / (1 - (1 / (p : ℝ)) ^ (M.factorization p + 1))

/-- `∑_{a ∣ M} 1/a`. -/
noncomputable def sigmaInv (M : ℕ) : ℝ := ∑ a ∈ M.divisors, 1 / (a : ℝ)

/-- The arithmetic function `n ↦ 1/n`. -/
noncomputable def recipAF : ArithmeticFunction ℝ := ⟨fun n => 1 / (n : ℝ), by simp⟩

theorem recipAF_apply (n : ℕ) : recipAF n = 1 / (n : ℝ) := rfl

theorem recipAF_mult : recipAF.IsMultiplicative := by
  refine ⟨by simp [recipAF_apply], ?_⟩
  intro m n _
  simp only [recipAF_apply]
  push_cast
  rw [one_div_mul_one_div]

theorem sigmaInv_eq_prod (M : ℕ) (hM : M ≠ 0) :
    sigmaInv M = ∏ p ∈ M.primeFactors,
      ∑ i ∈ Finset.range (M.factorization p + 1), (1 / (p : ℝ)) ^ i := by
  have hmul : (recipAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)).IsMultiplicative :=
    recipAF_mult.mul ArithmeticFunction.isMultiplicative_zeta.natCast
  have h1 : sigmaInv M = (recipAF * (ArithmeticFunction.zeta : ArithmeticFunction ℝ)) M := by
    rw [ArithmeticFunction.coe_mul_zeta_apply]
    rfl
  rw [h1, hmul.multiplicative_factorization _ hM, Finsupp.prod, Nat.support_factorization]
  apply Finset.prod_congr rfl
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  rw [ArithmeticFunction.coe_mul_zeta_apply, Nat.sum_divisors_prime_pow hpp]
  apply Finset.sum_congr rfl
  intro i _
  rw [recipAF_apply]
  push_cast
  rw [one_div_pow]

theorem Dfac_mul_sigmaInv (M : ℕ) (hM : M ≠ 0) : Dfac M * sigmaInv M = 1 := by
  rw [sigmaInv_eq_prod M hM, Dfac, ← Finset.prod_mul_distrib]
  apply Finset.prod_eq_one
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  set x : ℝ := 1 / p
  have hx0 : 0 < x := by positivity
  have hx1 : x < 1 := by simp only [x]; rw [div_lt_one (by linarith)]; linarith
  set k := M.factorization p + 1
  have hxk : x ^ k < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  rw [geom_sum_eq hx1.ne]
  have h1 : x - 1 ≠ 0 := by linarith
  have h2 : 1 - x ^ k ≠ 0 := by linarith
  field_simp
  ring

theorem Dfac_pos (M : ℕ) : 0 < Dfac M := by
  apply Finset.prod_pos
  intro p hp
  have hpp := Nat.prime_of_mem_primeFactors hp
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
  have hx0 : 0 < 1 / (p : ℝ) := by positivity
  have hx1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
  have : (1 / (p : ℝ)) ^ (M.factorization p + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
  apply div_pos <;> linarith

theorem sigmaInv_pos (M : ℕ) (hM : M ≠ 0) : 0 < sigmaInv M := by
  have h := Dfac_mul_sigmaInv M hM
  have := Dfac_pos M
  by_contra hc
  have hc' := le_of_not_gt hc
  nlinarith

/-- Lower bound for `Dfac` by the product of `1 - 1/p` over its prime factors. -/
theorem prod_le_Dfac (M : ℕ) :
    ∏ p ∈ M.primeFactors, (1 - 1 / (p : ℝ)) ≤ Dfac M := by
  apply Finset.prod_le_prod₀
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hx1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    linarith
  · intro p hp
    have hpp := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    have hx0 : 0 < 1 / (p : ℝ) := by positivity
    have hx1 : 1 / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
    have h3 : 0 < (1 / (p : ℝ)) ^ (M.factorization p + 1) := by positivity
    have h4 : (1 / (p : ℝ)) ^ (M.factorization p + 1) < 1 := pow_lt_one₀ hx0.le hx1 (by omega)
    rw [le_div_iff₀ (by linarith)]
    nlinarith

/-! ## Bases -/

/-- `b` is a base for `M`: every exponent of `b` at `p` is a multiple of `v_p(M) + 1`. -/
def IsBase (M b : ℕ) : Prop := ∀ p, (M.factorization p + 1) ∣ b.factorization p

theorem decomp_exists (M n : ℕ) (hM : M ≠ 0) (hn : n ≠ 0) :
    ∃ a, a ∣ M ∧ a ∣ n ∧ IsBase M (n / a) := by
  set a : ℕ := ∏ p ∈ n.primeFactors, p ^ (n.factorization p % (M.factorization p + 1)) with ha
  have ha0 : a ≠ 0 := by
    rw [ha]; apply Finset.prod_ne_zero_iff.2
    intro p hp; exact pow_ne_zero _ (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hfa : ∀ p, a.factorization p = n.factorization p % (M.factorization p + 1) := by
    intro p
    rw [ha, Nat.factorization_prod (fun q hq => pow_ne_zero _
      (Nat.prime_of_mem_primeFactors hq).ne_zero)]
    rw [Finset.sum_apply']
    by_cases hp : p ∈ n.primeFactors
    · rw [Finset.sum_eq_single p]
      · rw [(Nat.prime_of_mem_primeFactors hp).factorization_pow]; simp
      · intro q hq hqp
        rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
        simp [hqp]
      · intro h; exact absurd hp h
    · rw [Finset.sum_eq_zero]
      · have : n.factorization p = 0 := by
          rw [← Nat.support_factorization] at hp
          exact Finsupp.notMem_support_iff.1 hp
        rw [this]; simp
      · intro q hq
        rw [(Nat.prime_of_mem_primeFactors hq).factorization_pow]
        have : q ≠ p := fun h => hp (h ▸ hq)
        simp [this]
  have haM : a ∣ M := by
    rw [← Nat.factorization_le_iff_dvd ha0 hM]
    intro p
    rw [hfa]
    have := Nat.mod_lt (n.factorization p) (by omega : 0 < M.factorization p + 1)
    omega
  have han : a ∣ n := by
    rw [← Nat.factorization_le_iff_dvd ha0 hn]
    intro p
    rw [hfa]
    exact Nat.mod_le _ _
  refine ⟨a, haM, han, ?_⟩
  intro p
  rw [Nat.factorization_div han]
  simp only [Finsupp.coe_tsub, Pi.sub_apply, hfa]
  exact Nat.dvd_sub_mod _

theorem decomp_unique {M a a' b b' : ℕ} (ha : a ∣ M) (ha' : a' ∣ M) (hM : M ≠ 0)
    (hb : IsBase M b) (hb' : IsBase M b') (hb0 : b ≠ 0) (hb0' : b' ≠ 0)
    (h : b * a = b' * a') : a = a' ∧ b = b' := by
  have ha0 : a ≠ 0 := fun h0 => hM (by rw [h0] at ha; exact Nat.eq_zero_of_zero_dvd ha)
  have ha0' : a' ≠ 0 := fun h0 => hM (by rw [h0] at ha'; exact Nat.eq_zero_of_zero_dvd ha')
  have hfa := (Nat.factorization_le_iff_dvd ha0 hM).2 ha
  have hfa' := (Nat.factorization_le_iff_dvd ha0' hM).2 ha'
  have heq : ∀ p, a.factorization p = a'.factorization p := by
    intro p
    have h1 := congrArg (fun n => n.factorization p) h
    simp only [Nat.factorization_mul hb0 ha0, Nat.factorization_mul hb0' ha0',
      Finsupp.coe_add, Pi.add_apply] at h1
    obtain ⟨k, hk⟩ := hb p
    obtain ⟨k', hk'⟩ := hb' p
    have h2 := hfa p
    have h3 := hfa' p
    set e := M.factorization p
    rw [hk, hk'] at h1
    -- a_p ≡ a'_p mod (e+1), both ≤ e
    have : a.factorization p % (e + 1) = a'.factorization p % (e + 1) := by
      have h4 : ((e + 1) * k + a.factorization p) % (e + 1) =
          ((e + 1) * k' + a'.factorization p) % (e + 1) := by rw [h1]
      simpa [Nat.mul_add_mod] using h4
    rwa [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at this
  have haa : a = a' := Nat.eq_of_factorization_eq ha0 ha0' heq
  refine ⟨haa, ?_⟩
  subst haa
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero ha0) h

/-- Compatibility of divisor factors: if every product of a member of `T` with a
divisor of `M` divides `M'`, and the members of `T` are nonzero bases for `M`, then
`D_{M'} ∑_{b ∈ T} 1/b ≤ D_M`. -/
theorem compat (M M' : ℕ) (hM : M ≠ 0) (hM' : M' ≠ 0) (T : Finset ℕ)
    (hT : ∀ b ∈ T, IsBase M b ∧ b ≠ 0) (hmul : ∀ b ∈ T, ∀ a ∈ M.divisors, b * a ∣ M') :
    Dfac M' * ∑ b ∈ T, 1 / (b : ℝ) ≤ Dfac M := by
  have key : (∑ b ∈ T, 1 / (b : ℝ)) * sigmaInv M ≤ sigmaInv M' := by
    rw [sigmaInv, Finset.sum_mul_sum, ← Finset.sum_product']
    have hinj : Set.InjOn (fun x : ℕ × ℕ => x.1 * x.2) ((T ×ˢ M.divisors : Finset _) : Set _) := by
      rintro ⟨b, a⟩ hx ⟨b', a'⟩ hy hxy
      simp only [Finset.coe_product, Set.mem_prod, Finset.mem_coe, Nat.mem_divisors] at hx hy
      simp only at hxy
      obtain ⟨h1, h2⟩ := decomp_unique hx.2.1 hy.2.1 hM (hT b hx.1).1 (hT b' hy.1).1
        (hT b hx.1).2 (hT b' hy.1).2 hxy
      rw [h1, h2]
    have e : ∑ x ∈ T ×ˢ M.divisors, 1 / (x.1 : ℝ) * (1 / (x.2 : ℝ)) =
        ∑ n ∈ (T ×ˢ M.divisors).image (fun x : ℕ × ℕ => x.1 * x.2), 1 / (n : ℝ) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
      apply Finset.sum_congr rfl
      intro x _
      push_cast
      rw [one_div_mul_one_div]
    rw [e, sigmaInv]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn
      obtain ⟨⟨b, a⟩, hx, rfl⟩ := Finset.mem_image.1 hn
      simp only [Finset.mem_product] at hx
      exact Nat.mem_divisors.2 ⟨hmul b hx.1 a hx.2, hM'⟩
    · intro n _ _; positivity
  have h1 := Dfac_mul_sigmaInv M hM
  have h2 := Dfac_mul_sigmaInv M' hM'
  have hD := Dfac_pos M
  have hD' := Dfac_pos M'
  have hs := sigmaInv_pos M hM
  calc Dfac M' * ∑ b ∈ T, 1 / (b : ℝ)
      = Dfac M' * (∑ b ∈ T, 1 / (b : ℝ)) * (Dfac M * sigmaInv M) := by rw [h1, mul_one]
    _ = Dfac M * (Dfac M' * ((∑ b ∈ T, 1 / (b : ℝ)) * sigmaInv M)) := by ring
    _ ≤ Dfac M * (Dfac M' * sigmaInv M') := by gcongr
    _ = Dfac M := by rw [h2, mul_one]

/-! ## Densities -/

open Classical in
/-- `#{b ∈ [1,x] : S b}`. -/
noncomputable def cnt (S : ℕ → Prop) (x : ℕ) : ℕ := ((Finset.Icc 1 x).filter S).card

theorem cnt_le (S : ℕ → Prop) (x : ℕ) : cnt S x ≤ x := by
  classical
  unfold cnt
  calc _ ≤ (Finset.Icc 1 x).card := Finset.card_filter_le _ _
    _ = x := by simp

theorem cnt_zero (S : ℕ → Prop) : cnt S 0 = 0 := by
  classical
  unfold cnt; simp

theorem cnt_congr {S S' : ℕ → Prop} (h : ∀ n, 1 ≤ n → (S n ↔ S' n)) (x : ℕ) :
    cnt S x = cnt S' x := by
  classical
  unfold cnt
  congr 1
  apply Finset.filter_congr
  intro n hn
  simp only [Finset.mem_Icc] at hn
  exact h n hn.1

/-- Natural density. -/
def HasDens (S : ℕ → Prop) (δ : ℝ) : Prop :=
  Tendsto (fun x : ℕ => (cnt S x : ℝ) / x) atTop (𝓝 δ)

theorem cnt_dvd (S : ℕ → Prop) {k : ℕ} (hk : 0 < k) (x : ℕ) :
    cnt (fun b => S b ∧ k ∣ b) x = cnt (fun c => S (k * c)) (x / k) := by
  classical
  unfold cnt
  rw [eq_comm, ← Finset.card_image_of_injective _ (fun a b h => Nat.eq_of_mul_eq_mul_left hk h :
    Function.Injective (fun c => k * c))]
  congr 1
  ext b
  simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
  symm
  constructor
  · rintro ⟨⟨h1, h2⟩, hS, c, rfl⟩
    refine ⟨c, ⟨⟨?_, ?_⟩, hS⟩, rfl⟩
    · rcases Nat.eq_zero_or_pos c with h | h
      · subst h; simp at h1
      · exact h
    · rw [Nat.le_div_iff_mul_le hk]; linarith [mul_comm k c]
  · rintro ⟨c, ⟨⟨h1, h2⟩, hS⟩, rfl⟩
    refine ⟨⟨?_, ?_⟩, hS, c, rfl⟩
    · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero hk.ne' (by omega))
    · rw [Nat.le_div_iff_mul_le hk] at h2; linarith [mul_comm k c]

theorem tendsto_natdiv_div (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x : ℕ => ((x / k : ℕ) : ℝ) / x) atTop (𝓝 (1 / k)) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  have hlow : Tendsto (fun x : ℕ => 1 / (k : ℝ) - 1 / x) atTop (𝓝 (1 / k)) := by
    have := (tendsto_one_div_atTop_nhds_zero_nat).const_sub (1 / (k : ℝ))
    simpa using this
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    have h1 : ((x / k : ℕ) : ℝ) * k + k > x := by
      have := Nat.lt_div_mul_add (a := x) hk
      exact_mod_cast (by linarith [Nat.div_add_mod x k, Nat.mod_lt x hk] : x < x / k * k + k)
    rw [le_div_iff₀ hx']
    have e : (1 / (k : ℝ) - 1 / x) * x = x / k - 1 := by field_simp
    rw [e, sub_le_iff_le_add, div_le_iff₀ hk']
    nlinarith
  · filter_upwards [eventually_gt_atTop 0] with x hx
    have hx' : (0 : ℝ) < x := by exact_mod_cast hx
    rw [div_le_div_iff₀ hx' hk']
    have : (x / k) * k ≤ x := Nat.div_mul_le_self x k
    have : ((x / k : ℕ) : ℝ) * k ≤ x := by exact_mod_cast this
    linarith

theorem tendsto_comp_div {A : ℕ → ℕ} {α : ℝ}
    (hA : Tendsto (fun x : ℕ => (A x : ℝ) / x) atTop (𝓝 α)) (k : ℕ) (hk : 0 < k) :
    Tendsto (fun x : ℕ => (A (x / k) : ℝ) / x) atTop (𝓝 (α / k)) := by
  have h1 : Tendsto (fun x : ℕ => (A (x / k) : ℝ) / ((x / k : ℕ) : ℝ)) atTop (𝓝 α) :=
    hA.comp (Nat.tendsto_div_const_atTop hk.ne')
  have h2 := h1.mul (tendsto_natdiv_div k hk)
  rw [show α / k = α * (1 / k) by ring]
  apply h2.congr'
  filter_upwards [eventually_ge_atTop k] with x hx
  have : 0 < x / k := Nat.div_pos hx hk
  have : (0 : ℝ) < ((x / k : ℕ) : ℝ) := by exact_mod_cast this
  field_simp

/-- Tannery step. -/
theorem tannery_geom {A : ℕ → ℕ} {α : ℝ} (hA0 : A 0 = 0) (hAle : ∀ x, A x ≤ x)
    (hA : Tendsto (fun x : ℕ => (A x : ℝ) / x) atTop (𝓝 α)) {r : ℕ} (hr : 2 ≤ r) :
    Tendsto (fun x : ℕ => (∑ j ∈ Finset.range (x + 1), (A (x / r ^ j) : ℝ)) / x) atTop
      (𝓝 (α / (1 - 1 / (r : ℝ)))) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hρ0 : (0 : ℝ) ≤ 1 / r := by positivity
  have hρ1 : 1 / (r : ℝ) < 1 := by rw [div_lt_one hr0]; linarith
  have hpow : ∀ j, 0 < r ^ j := fun j => pow_pos (by omega) j
  have key := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (x : ℕ) (j : ℕ) => (A (x / r ^ j) : ℝ) / x)
    (g := fun j => α * (1 / (r : ℝ)) ^ j) (bound := fun j => (1 / (r : ℝ)) ^ j)
    (summable_geometric_of_lt_one hρ0 hρ1)
    (by
      intro j
      have := tendsto_comp_div hA (r ^ j) (hpow j)
      convert this using 2
      push_cast
      rw [one_div_pow]; ring)
    (by
      filter_upwards [eventually_gt_atTop 0] with x hx j
      have hx' : (0 : ℝ) < x := by exact_mod_cast hx
      rw [Real.norm_eq_abs, abs_of_nonneg (by positivity), div_le_iff₀ hx']
      have h1 : (A (x / r ^ j) : ℝ) ≤ ((x / r ^ j : ℕ) : ℝ) := by exact_mod_cast hAle _
      have h2 : ((x / r ^ j : ℕ) : ℝ) * (r ^ j : ℕ) ≤ x := by
        exact_mod_cast Nat.div_mul_le_self x (r ^ j)
      have h3 : (1 / (r : ℝ)) ^ j * x = x / ((r ^ j : ℕ) : ℝ) := by
        push_cast; rw [one_div_pow]; field_simp
      rw [h3, le_div_iff₀ (by exact_mod_cast hpow j)]
      nlinarith [(by positivity : (0 : ℝ) ≤ ((r ^ j : ℕ) : ℝ))])
  rw [tsum_mul_left, tsum_geometric_of_lt_one hρ0 hρ1] at key
  rw [div_eq_mul_inv]
  apply key.congr'
  filter_upwards with x
  rw [Finset.sum_div]
  rw [tsum_eq_sum (s := Finset.range (x + 1))]
  intro j hj
  simp only [Finset.mem_range, not_lt] at hj
  have : x < r ^ j := by
    calc x < 2 ^ x := Nat.lt_two_pow_self
      _ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
      _ ≤ r ^ j := Nat.pow_le_pow_left hr j
  rw [Nat.div_eq_of_lt this, hA0]
  simp

theorem hasDens_univ : HasDens (fun _ => True) 1 := by
  unfold HasDens
  have : ∀ x : ℕ, cnt (fun _ => True) x = x := by
    intro x; classical
    unfold cnt; simp
  simp only [this]
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop 0] with x hx
  have : (0 : ℝ) < x := by exact_mod_cast hx
  field_simp

theorem pow_mul_stable {S : ℕ → Prop} {p : ℕ} (hS : ∀ c, S (p * c) ↔ S c) (k c : ℕ) :
    S (p ^ k * c) ↔ S c := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, mul_comm (p ^ k) p, mul_assoc, hS, ih]

theorem hasDens_insert {S : ℕ → Prop} {δ : ℝ} (hd : HasDens S δ) {p : ℕ} (hp : p.Prime)
    (hS : ∀ c, S (p * c) ↔ S c) {m : ℕ} (hm : 1 ≤ m) :
    HasDens (fun b => S b ∧ m ∣ b.factorization p)
      (δ * ((1 - 1 / (p : ℝ)) / (1 - (1 / (p : ℝ)) ^ m))) := by
  classical
  have hp0 : 0 < p := hp.pos
  set S₀ : ℕ → Prop := fun b => S b ∧ ¬ p ∣ b
  -- count of S₀
  have hcnt0 : ∀ x, cnt S₀ x + cnt S (x / p) = cnt S x := by
    intro x
    have h1 : cnt (fun b => S b ∧ p ∣ b) x = cnt S (x / p) := by
      rw [cnt_dvd S hp0]; exact cnt_congr (fun n _ => hS n) _
    rw [← h1]
    unfold cnt
    rw [add_comm]
    have := Finset.card_filter_add_card_filter_not (s := (Finset.Icc 1 x).filter S)
      (fun b => p ∣ b)
    rw [Finset.filter_filter, Finset.filter_filter] at this
    convert this using 3 <;> (ext b; simp only [Finset.mem_filter, S₀])
  have hd0 : HasDens S₀ (δ * (1 - 1 / (p : ℝ))) := by
    unfold HasDens
    have h2 := hd.sub (tendsto_comp_div hd p hp0)
    rw [show δ * (1 - 1 / (p : ℝ)) = δ - δ / p by ring]
    apply h2.congr'
    filter_upwards with x
    have := hcnt0 x
    have : (cnt S₀ x : ℝ) = cnt S x - cnt S (x / p) := by
      rw [← this]; push_cast; ring
    rw [this, sub_div]
  -- count identity for the new set
  set r := p ^ m
  have hr : 2 ≤ r := by
    calc 2 ≤ p := hp.two_le
      _ = p ^ 1 := (pow_one p).symm
      _ ≤ p ^ m := Nat.pow_le_pow_right hp0 hm
  have hrpos : ∀ j, 0 < r ^ j := fun j => pow_pos (by omega) j
  have hident : ∀ x, cnt (fun b => S b ∧ m ∣ b.factorization p) x =
      ∑ j ∈ Finset.range (x + 1), cnt S₀ (x / r ^ j) := by
    intro x
    have himg : ∀ j, cnt S₀ (x / r ^ j) =
        (((Finset.Icc 1 (x / r ^ j)).filter S₀).image (fun c => r ^ j * c)).card := by
      intro j
      unfold cnt
      rw [Finset.card_image_of_injective _
        (fun a b h => Nat.eq_of_mul_eq_mul_left (hrpos j) h)]
      convert rfl
    rw [Finset.sum_congr rfl (fun j _ => himg j)]
    unfold cnt
    rw [← Finset.card_biUnion]
    · congr 1
      ext b
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_biUnion, Finset.mem_range]
      constructor
      · rintro ⟨⟨h1, h2⟩, hSb, hmd⟩
        obtain ⟨j, hj⟩ := hmd
        have hb0 : b ≠ 0 := by omega
        set c := b / p ^ b.factorization p
        have hbc : p ^ b.factorization p * c = b := Nat.ordProj_mul_ordCompl_eq_self b p
        have hrj : r ^ j = p ^ b.factorization p := by rw [hj, ← pow_mul]
        have hc0 : 0 < c := by
          rcases Nat.eq_zero_or_pos c with h | h
          · rw [h, mul_zero] at hbc; omega
          · exact h
        have hpowle : p ^ b.factorization p ≤ x := by
          calc p ^ b.factorization p ≤ p ^ b.factorization p * c := Nat.le_mul_of_pos_right _ hc0
            _ = b := hbc
            _ ≤ x := h2
        refine ⟨j, ?_, ?_⟩
        · have : j < r ^ j := Nat.lt_pow_self (by omega)
          omega
        · rw [Finset.mem_image]
          refine ⟨c, ?_, ?_⟩
          · rw [Finset.mem_filter, Finset.mem_Icc]
            refine ⟨⟨hc0, ?_⟩, ?_, Nat.not_dvd_ordCompl hp hb0⟩
            · rw [hrj, Nat.le_div_iff_mul_le (pow_pos hp0 _), mul_comm, hbc]; exact h2
            · rw [← pow_mul_stable hS (b.factorization p) c, hbc]; exact hSb
          · rw [hrj, hbc]
      · rintro ⟨j, hj, hb⟩
        rw [Finset.mem_image] at hb
        obtain ⟨c, hc, rfl⟩ := hb
        rw [Finset.mem_filter, Finset.mem_Icc] at hc
        obtain ⟨⟨hc1, hc2⟩, hSc, hpc⟩ := hc
        have hc0 : c ≠ 0 := by omega
        refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
        · exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero (hrpos j).ne' hc0)
        · rw [Nat.le_div_iff_mul_le (hrpos j)] at hc2; linarith [mul_comm (r ^ j) c]
        · rw [show r ^ j = p ^ (m * j) by rw [← pow_mul]]
          rw [pow_mul_stable hS]; exact hSc
        · rw [show r ^ j = p ^ (m * j) by rw [← pow_mul]]
          rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc0]
          simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
            Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hpc, add_zero]
          exact Dvd.intro j rfl
    · intro i _ j _ hij
      simp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro b hbi hbj
      rw [Finset.mem_image] at hbi hbj
      obtain ⟨c, hc, rfl⟩ := hbi
      obtain ⟨c', hc', hcc⟩ := hbj
      rw [Finset.mem_filter, Finset.mem_Icc] at hc hc'
      have hc0 : c ≠ 0 := by omega
      have hc0' : c' ≠ 0 := by omega
      have h1 := congrArg (fun n => n.factorization p) hcc
      simp only [show ∀ k, r ^ k = p ^ (m * k) from fun k => by rw [← pow_mul]] at h1
      rw [Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc0',
        Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hc0] at h1
      simp only [Finsupp.coe_add, Pi.add_apply, hp.factorization_pow,
        Finsupp.single_eq_same, Nat.factorization_eq_zero_of_not_dvd hc.2.2,
        Nat.factorization_eq_zero_of_not_dvd hc'.2.2, add_zero] at h1
      apply hij
      have := Nat.eq_of_mul_eq_mul_left (by omega : 0 < m) h1
      exact this.symm
  unfold HasDens
  have ht := tannery_geom (A := cnt S₀) (cnt_zero _) (cnt_le _) hd0 hr
  have e : δ * (1 - 1 / (p : ℝ)) / (1 - 1 / (r : ℝ)) =
      δ * ((1 - 1 / (p : ℝ)) / (1 - (1 / (p : ℝ)) ^ m)) := by
    simp only [r]; push_cast; rw [one_div_pow]; ring
  rw [← e]
  apply ht.congr'
  filter_upwards with x
  rw [hident x]
  push_cast
  rfl

theorem factorization_mul_prime_ne {q c p : ℕ} (hq : q.Prime) (hpq : p ≠ q) :
    (q * c).factorization p = c.factorization p := by
  rcases Nat.eq_zero_or_pos c with h | h
  · subst h; simp
  · rw [Nat.factorization_mul hq.ne_zero h.ne', Finsupp.coe_add, Pi.add_apply,
      hq.factorization, Finsupp.single_apply, ite_eq_right (Ne.symm hpq), zero_add]

theorem hasDens_finset (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (m : ℕ → ℕ)
    (hm : ∀ p ∈ P, 1 ≤ m p) :
    HasDens (fun b => ∀ p ∈ P, m p ∣ b.factorization p)
      (∏ p ∈ P, (1 - 1 / (p : ℝ)) / (1 - (1 / (p : ℝ)) ^ m p)) := by
  classical
  induction P using Finset.induction_on with
  | empty =>
    simp only [Finset.notMem_empty, IsEmpty.forall_iff, implies_true, Finset.prod_empty]
    exact hasDens_univ
  | insert q P hq ih =>
    have hqp := hP q (Finset.mem_insert_self q P)
    have ih' := ih (fun p hp => hP p (Finset.mem_insert_of_mem hp))
      (fun p hp => hm p (Finset.mem_insert_of_mem hp))
    have hstab : ∀ c, (fun b => ∀ p ∈ P, m p ∣ b.factorization p) (q * c) ↔
        (fun b => ∀ p ∈ P, m p ∣ b.factorization p) c := by
      intro c
      simp only
      constructor
      · intro h p hp
        have := h p hp
        rwa [factorization_mul_prime_ne hqp (fun h' => hq (h' ▸ hp))] at this
      · intro h p hp
        rw [factorization_mul_prime_ne hqp (fun h' => hq (h' ▸ hp))]
        exact h p hp
    have h := hasDens_insert ih' hqp hstab (hm q (Finset.mem_insert_self q P))
    rw [Finset.prod_insert hq, mul_comm]
    unfold HasDens at h ⊢
    convert h using 3 with x
    congr 1
    apply cnt_congr
    intro n _
    simp only [Finset.mem_insert, forall_eq_or_imp]
    tauto

theorem hasDens_base (M : ℕ) : HasDens (IsBase M) (Dfac M) := by
  have h := hasDens_finset M.primeFactors (fun p hp => Nat.prime_of_mem_primeFactors hp)
    (fun p => M.factorization p + 1) (fun p _ => by omega)
  unfold HasDens at h ⊢
  rw [Dfac]
  convert h using 3 with x
  congr 1
  apply cnt_congr
  intro n _
  unfold IsBase
  constructor
  · intro h p _; exact h p
  · intro h p
    by_cases hp : p ∈ M.primeFactors
    · exact h p hp
    · have : M.factorization p = 0 := by
        rw [← Nat.support_factorization] at hp; exact Finsupp.notMem_support_iff.1 hp
      rw [this]; exact one_dvd _

end Erdos301Density
