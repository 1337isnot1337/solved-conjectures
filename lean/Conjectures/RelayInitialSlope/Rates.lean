import Conjectures.RelayInitialSlope.Achieve
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Time sharing between a block test and plain coding
-/

set_option linter.unusedSectionVars false

open Finset Filter Topology
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z 𝒥 : Type*} [Fintype X] [Fintype Y] [Fintype Z] [Fintype 𝒥]

/-- Positions of a word made of `N` blocks of length `n` and `k` further letters. -/
def posEquiv (N n k : ℕ) : (Fin N × Fin n) ⊕ Fin k ≃ Fin (N * n + k) :=
  (finProdFinEquiv.sumCongr (Equiv.refl _)).trans finSumFinEquiv

/-- Words made of blocks and further letters. -/
def glue (S : Type*) (N n k : ℕ) : (Fin N → Fin n → S) × (Fin k → S) ≃ (Fin (N * n + k) → S) where
  toFun v l := Sum.elim (fun t => v.1 t.1 t.2) v.2 ((posEquiv N n k).symm l)
  invFun s := (fun t i => s (posEquiv N n k (Sum.inl (t, i))), fun j => s (posEquiv N n k (Sum.inr j)))
  left_inv v := by simp
  right_inv s := by
    funext l
    obtain ⟨t, rfl⟩ := (posEquiv N n k).surjective l
    rcases t with t | t <;> simp

lemma prod_glue {S S' : Type*} (F : S → S' → ℝ) {N n k : ℕ} (x : (Fin N → Fin n → S) × (Fin k → S))
    (y : (Fin N → Fin n → S') × (Fin k → S')) :
    ∏ l, F (glue S N n k x l) (glue S' N n k y l) = blk (blk F) x.1 y.1 * blk F x.2 y.2 := by
  rw [← Equiv.prod_comp (posEquiv N n k), Fintype.prod_sum_type, Fintype.prod_prod_type]
  simp [glue, blk]

variable {W : X → Y → ℝ} {V : X → Z → ℝ}

/-- The code from a block test, as a relay code. -/
theorem relay_code (hW : IsChannel W) (hV : IsChannel V) {n : ℕ} {P : (Fin n → X) → ℝ}
    (hP : IsLaw P) (J : (Fin n → Z) → 𝒥) {P₀ : X → ℝ} (hP₀ : IsLaw P₀) :
    ∃ v : ℝ, 0 ≤ v ∧ ∀ (N k : ℕ) {M B : ℕ} (_ : 0 < M) (_ : 0 < B) {c β : ℝ} (_ : 0 < c)
      (_ : 0 ≤ β) (_ : (β = 0 ∧ N = 0) ∨ N * reportCost P (blk W) (blk V) J + c ≤ β),
    ∃ c' : RelayCode X Unit Y Z (N * n + k) M B, 1 - c'.success (prim W V) ≤
      (N + k : ℕ) * v / c ^ 2 + M / 2 ^ (N * reportInfo P (blk W) (blk V) J +
        k * mutInfo P₀ W - 2 * c) + (2 ^ β - 1) / B := by
  have bw := blk_isChannel (ι := Fin n) hW
  have bv := blk_isChannel (ι := Fin n) hV
  obtain ⟨G, h, hg, e1, e2⟩ := exists_weights bw bv hP J
  obtain ⟨G₀, h₀, hg₀, e3, -⟩ := exists_weights hW hV hP₀ fun _ : Z => ()
  have e4 : reportInfo P₀ W V (fun _ : Z => ()) = mutInfo P₀ W := by
    rw [reportInfo_eq hW hV hP₀]
    have hp := triLaw_isLaw hP₀ hW hV
    unfold reportCost reportNoise Hc
    have h1 : H (triLaw P₀ W V) ((fun _ => ()) ⋈ fun ω => ω.2.1) =
      H (triLaw P₀ W V) fun ω => ω.2.1 := by hc
    have h2 : H (triLaw P₀ W V) ((fun _ => ()) ⋈ Prod.fst) = H (triLaw P₀ W V) Prod.fst := by hc
    rw [h1, h2]; ring
  obtain ⟨x₀, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := P₀)
    (by rw [hP₀.sum_one]; exact one_ne_zero)
  have hY : Nonempty Y := by
    obtain ⟨y, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := W x₀)
      (by rw [(hW x₀).sum_one]; exact one_ne_zero)
    exact ⟨y⟩
  have hZ : Nonempty Z := by
    obtain ⟨z, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x₀)
      (by rw [(hV x₀).sum_one]; exact one_ne_zero)
    exact ⟨z⟩
  have lp := triLaw_isLaw hP bw bv
  have lp₀ := triLaw_isLaw hP₀ hW hV
  have v1 := vari_nonneg lp fun ω => Real.logb 2 (G ω.1 ω.2.1 (J ω.2.2))
  have v2 := vari_nonneg lp₀ fun ω => Real.logb 2 (G₀ ω.1 ω.2.1 ())
  have v3 := vari_nonneg lp fun ω => -Real.logb 2 (h ω.2.1 (J ω.2.2))
  refine ⟨_, add_nonneg (add_nonneg v1 v2) v3, fun N k M B hM hB c β hc hβ0 hβ => ?_⟩
  obtain ⟨enc, bin, dec, he⟩ := product_code bw bv hP hg hW hV hP₀ hg₀ N k hM hB hc hβ0
    (by rw [e2]; exact hβ)
  rw [e1, e3, e4] at he
  let c' : RelayCode X Unit Y Z (N * n + k) M B := ⟨fun m => glue X N n k (enc m), fun _ _ => (),
    fun z => bin fun t => J (((glue Z N n k).symm z).1 t), fun y β => dec ((glue Y N n k).symm y) β⟩
  refine ⟨c', ?_⟩
  have hs : 1 - c'.success (prim W V) = ∑ m, (M : ℝ)⁻¹ * ∑ y, ∑ z : (Fin N → Fin n → Z) × (Fin k → Z),
        (if dec y (bin fun t => J (z.1 t)) = m then 0 else
          (blk (blk W) (enc m).1 y.1 * blk W (enc m).2 y.2) *
            (blk (blk V) (enc m).1 z.1 * blk V (enc m).2 z.2)) := by
    rw [← (RelayCode.joint_isLaw (prim_isRelayChannel hW hV) c' hM).sum_one]
    unfold RelayCode.success
    rw [← sum_sub_distrib, Fintype.sum_prod_type]
    refine sum_congr rfl fun m _ => ?_
    rw [Fintype.sum_prod_type, ← Equiv.sum_comp (glue Y N n k), mul_sum]
    refine sum_congr rfl fun y _ => ?_
    rw [← Equiv.sum_comp (glue Z N n k), mul_sum]
    refine sum_congr rfl fun z _ => ?_
    have h1 : c'.Ok (m, glue Y N n k y, glue Z N n k z) ↔ dec y (bin fun t => J (z.1 t)) = m := by
      unfold RelayCode.Ok; simp [c']
    have h2 : c'.joint (prim W V) (m, glue Y N n k y, glue Z N n k z) = (M : ℝ)⁻¹ *
        ((blk (blk W) (enc m).1 y.1 * blk W (enc m).2 y.2) *
            (blk (blk V) (enc m).1 z.1 * blk V (enc m).2 z.2)) := by
      unfold RelayCode.joint prim
      simp only [prod_mul_distrib, c']
      rw [prod_glue W, prod_glue V]
    rw [h2]
    by_cases h3 : dec y (bin fun t => J (z.1 t)) = m
    · rw [ite_eq_left (h1.2 h3), ite_eq_left h3]; ring
    · rw [ite_eq_right fun h => h3 (h1.1 h), ite_eq_right h3]; ring
  rw [hs]
  refine he.trans (add_le_add (add_le_add ?_ le_rfl) le_rfl)
  rw [← add_div, ← add_div]
  refine div_le_div_of_nonneg_right ?_ (sq_nonneg c)
  push_cast
  have n0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have k0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
  nlinarith [mul_nonneg n0 v2, mul_nonneg k0 v1, mul_nonneg k0 v3]

lemma tail_tendsto (v : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun L : ℕ => L * v / (δ * L) ^ 2 + 4 * (2 : ℝ) ^ (-(δ * L))) atTop (𝓝 0) := by
  have h1 : Tendsto (fun L : ℕ => v / δ ^ 2 * (1 / (L : ℝ))) atTop (𝓝 (v / δ ^ 2 * 0)) :=
    tendsto_one_div_atTop_nhds_zero_nat.const_mul _
  have h2 : Tendsto (fun L : ℕ => 4 * ((2 : ℝ) ^ (-δ)) ^ L) atTop (𝓝 (4 * 0)) :=
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
      (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by linarith))).const_mul _
  have h3 := h1.add h2
  rw [mul_zero, mul_zero, add_zero] at h3
  refine h3.congr fun L => ?_
  rw [← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) L, ← Real.rpow_mul (by norm_num), neg_mul]
  congr 1
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp
  · have : (L : ℝ) ≠ 0 := by positivity
    field_simp

lemma ceil_div_le {r α δ' : ℝ} (h0 : 0 ≤ r) (h : r + δ' ≤ α) :
    (⌈(2 : ℝ) ^ r⌉₊ : ℝ) / 2 ^ α ≤ 2 * 2 ^ (-δ') := by
  have h1 : (1 : ℝ) ≤ 2 ^ r := Real.one_le_rpow (by norm_num) h0
  have h2 := (Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 2 ^ r by positivity)).le
  rw [div_le_iff₀ (by positivity), mul_assoc, ← Real.rpow_add (by norm_num)]
  have h3 : (2 : ℝ) ^ r ≤ 2 ^ (-δ' + α) := Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  linarith

/-- **Achievability from a block test with time sharing.** A fraction `θ` of the time is used for
blocks with the input law `P` and the report `J`, the rest for the input law `P₀` without reports. -/
theorem achievable_block (hW : IsChannel W) (hV : IsChannel V) {n : ℕ} (hn : 0 < n)
    {P : (Fin n → X) → ℝ} (hP : IsLaw P) (J : (Fin n → Z) → 𝒥) {P₀ : X → ℝ} (hP₀ : IsLaw P₀)
    {θ R r : ℝ} (θ0 : 0 ≤ θ) (θ1 : θ ≤ 1) (r0 : 0 ≤ r)
    (hR : θ * (reportCost P (blk W) (blk V) J / n) < R)
    (hr : r < θ * (reportInfo P (blk W) (blk V) J / n) + (1 - θ) * mutInfo P₀ W) :
    Achievable W V R r := by
  obtain ⟨v, v0, hcode⟩ := relay_code hW hV hP J hP₀
  set η := reportCost P (blk W) (blk V) J
  set I₁ := reportInfo P (blk W) (blk V) J
  set I₀ := mutInfo P₀ W
  have η0 : 0 ≤ η := Hc_nonneg (triLaw_isLaw hP (blk_isChannel hW) (blk_isChannel hV)) _ _
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  have R0 : 0 < R := lt_of_le_of_lt (by positivity) hR
  obtain ⟨δ, δ0, hδ1, hδ2⟩ : ∃ δ : ℝ, 0 < δ ∧ θ * (η / n) + 2 * δ ≤ R ∧
      r + 4 * δ ≤ θ * (I₁ / n) + (1 - θ) * I₀ := by
    refine ⟨min ((R - θ * (η / n)) / 2) ((θ * (I₁ / n) + (1 - θ) * I₀ - r) / 4),
      lt_min (by linarith) (by linarith), ?_, ?_⟩
    · have := min_le_left ((R - θ * (η / n)) / 2) ((θ * (I₁ / n) + (1 - θ) * I₀ - r) / 4); linarith
    · have := min_le_right ((R - θ * (η / n)) / 2) ((θ * (I₁ / n) + (1 - θ) * I₀ - r) / 4); linarith
  intro ε hε
  have ht := (tail_tendsto v δ0).eventually (eventually_le_nhds hε)
  have hK := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (|I₁ - n * I₀| / δ))
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1 ((ht.and hK).and (eventually_ge_atTop 1))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨⟨h1, h2⟩, h3⟩ := hL₀ L hL
  have L0 : (0 : ℝ) < L := by exact_mod_cast h3
  rw [div_le_iff₀ δ0] at h2
  obtain ⟨N, N1, N2⟩ : ∃ N : ℕ, (N : ℝ) ≤ θ * L / n ∧ θ * L / n < N + 1 :=
    ⟨_, Nat.floor_le (by positivity), Nat.lt_floor_add_one _⟩
  have N3 : N * n ≤ L := by
    have : (N : ℝ) * n ≤ L := by
      rw [le_div_iff₀ n0] at N1
      exact N1.trans (mul_le_of_le_one_left L0.le θ1)
    exact_mod_cast this
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le N3
  set L := N * n + k with hLd
  have hkL : (k : ℝ) = L - N * n := by rw [hLd]; push_cast; ring
  have hNk : N + k ≤ L := by
    have := Nat.le_mul_of_pos_right N hn
    omega
  have b1 : (1 : ℝ) ≤ 2 ^ (L * R) := Real.one_le_rpow (by norm_num) (by positivity)
  have hB : 0 < ⌊(2 : ℝ) ^ (L * R)⌋₊ := Nat.floor_pos.2 b1
  have hM : 0 < ⌈(2 : ℝ) ^ (L * r)⌉₊ := Nat.ceil_pos.2 (by positivity)
  have N0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  obtain ⟨c', hc'⟩ := hcode N k hM hB (c := δ * L) (β := N * η + δ * L) (by positivity)
    (by positivity) (Or.inr le_rfl)
  refine ⟨_, _, c', Nat.le_ceil _, Nat.floor_le (by positivity), ?_⟩
  have g1 : ((N + k : ℕ) : ℝ) * v / (δ * L) ^ 2 ≤ L * v / (δ * L) ^ 2 := by
    refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right ?_ v0) (sq_nonneg _)
    exact_mod_cast hNk
  have g2 := ceil_div_le (r := L * r) (α := N * I₁ + k * I₀ - 2 * (δ * L)) (δ' := δ * L)
    (by positivity) (by
      have h5 := mul_le_mul_of_nonneg_left hδ2 L0.le
      have h6 : (N : ℝ) * I₁ + k * I₀ = L * (θ * (I₁ / n) + (1 - θ) * I₀) -
          (θ * L / n - N) * (I₁ - n * I₀) := by
        rw [hkL]; field_simp; ring
      have h7 : (θ * L / n - N) * (I₁ - n * I₀) ≤ |I₁ - n * I₀| := by
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        refine mul_le_of_le_one_left (abs_nonneg _) ?_
        rw [abs_le]; constructor <;> linarith
      rw [h6]; linarith)
  have g3 : ((2 : ℝ) ^ (N * η + δ * L) - 1) / (⌊(2 : ℝ) ^ (L * R)⌋₊ : ℝ) ≤ 2 * 2 ^ (-(δ * L)) := by
    have f1 : (1 : ℝ) ≤ ⌊(2 : ℝ) ^ (L * R)⌋₊ := by exact_mod_cast hB
    have f2 := Nat.lt_floor_add_one ((2 : ℝ) ^ (L * R))
    rw [div_le_iff₀ (by linarith)]
    have f3 : (2 : ℝ) ^ (N * η + δ * L) ≤ 2 ^ (-(δ * L)) * 2 ^ (L * R) := by
      rw [← Real.rpow_add (by norm_num)]
      refine Real.rpow_le_rpow_of_exponent_le (by norm_num) ?_
      have h5 := mul_le_mul_of_nonneg_left hδ1 L0.le
      have h6 := mul_le_mul_of_nonneg_right N1 η0
      have h7 : θ * L / n * η = L * (θ * (η / n)) := by ring
      linarith
    have f4 : (0 : ℝ) < 2 ^ (-(δ * L)) := by positivity
    nlinarith
  linarith

/-- Without a pipe every rate below the information of an input law is achievable. -/
theorem achievable_base (hW : IsChannel W) (hV : IsChannel V) {P₀ : X → ℝ} (hP₀ : IsLaw P₀)
    {r : ℝ} (r0 : 0 ≤ r) (hr : r < mutInfo P₀ W) : Achievable W V 0 r := by
  obtain ⟨v, v0, hcode⟩ := relay_code hW hV
    (P := fun x : Fin 1 → X => piLaw (fun _ => P₀) x) (piLaw_isLaw fun _ => hP₀)
    (fun _ : Fin 1 → Z => ()) hP₀
  set I₀ := mutInfo P₀ W
  obtain ⟨δ, δ0, hδ⟩ : ∃ δ : ℝ, 0 < δ ∧ r + 3 * δ ≤ I₀ := ⟨(I₀ - r) / 3, by linarith, by linarith⟩
  intro ε hε
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.1
    (((tail_tendsto v δ0).eventually (eventually_le_nhds hε)).and (eventually_ge_atTop 1))
  refine ⟨L₀, fun L hL => ?_⟩
  obtain ⟨h1, h3⟩ := hL₀ L hL
  have L0 : (0 : ℝ) < L := by exact_mod_cast h3
  have hM : 0 < ⌈(2 : ℝ) ^ (L * r)⌉₊ := Nat.ceil_pos.2 (by positivity)
  obtain ⟨c', hc'⟩ := hcode 0 L hM one_pos (c := δ * L) (β := 0) (by positivity) le_rfl
    (Or.inl ⟨rfl, rfl⟩)
  have g2 := ceil_div_le (r := L * r) (α := L * I₀ - 2 * (δ * L)) (δ' := δ * L)
    (by positivity) (by have h5 := mul_le_mul_of_nonneg_left hδ L0.le; linarith)
  simp only [Nat.cast_zero, zero_mul, zero_add, Real.rpow_zero, sub_self, zero_div, add_zero] at hc'
  have e : 0 * 1 + L = L := by omega
  have f4 : (0 : ℝ) < 2 ^ (-(δ * L)) := by positivity
  rw [← e]
  refine ⟨_, _, c', ?_, by simp, ?_⟩
  · rw [e]; exact Nat.le_ceil _
  · linarith

/-- The capacity without a pipe is the capacity of the direct channel. -/
theorem capacity_zero [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {P₀ : X → ℝ}
    (hP₀ : CapacityAchieving W P₀) : capacity W V 0 = mutInfo P₀ W := by
  refine le_antisymm (by simpa using capacity_le_add hW hV hP₀ le_rfl) ?_
  refine le_of_forall_lt fun r hr => ?_
  by_cases h0 : mutInfo P₀ W ≤ 0
  · exact (hr.trans_le h0).trans_le ((achievable_zero hW hV le_rfl).le_capacity hW hV)
  · push Not at h0
    obtain ⟨r', h1, h2⟩ := exists_between (max_lt hr h0)
    exact (le_max_left _ _).trans_lt (h1.trans_le ((achievable_base hW hV hP₀.1
      ((le_max_right _ _).trans h1.le) h2).le_capacity hW hV))

end RelayInitialSlope
