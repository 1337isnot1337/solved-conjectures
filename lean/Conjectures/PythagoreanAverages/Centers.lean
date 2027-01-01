import Conjectures.PythagoreanAverages.Spectral

/-!
# Pythagorean averages: approximation at primes

Condition (C) on a vector: on every late interval `(X, X²]` its translates by primes are close to
boundedly many translates by positive rationals, outside primes of small reciprocal sum.  This
reduces the large-prime part of a ratio to boundedly many choices.
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

open scoped Classical in
/-- The primes of `(X, X²]` at which no translate by one of the centers `Q` is within `τ`. -/
def farPrimes (U : Rep H) (f : H) (τ X : ℝ) {K : ℕ} (Q : Fin K → PosRat) : Finset ℕ :=
  (Nat.primesLE ⌊X ^ 2⌋₊).filter fun p => X < p ∧ ∀ j, τ < ‖U.op (pr p) f - U.op (Q j) f‖

/-- **Condition (C)**.  For each `τ > 0` there is a finite `K` such that for all sufficiently large
real `X` there are positive rationals `q₁, …, q_K`, depending on `X`, for which the primes
`X < p ≤ X²` with `min_j ‖T_p f - T_{q_j} f‖ > τ` have reciprocal sum at most `τ`. -/
def CondC (U : Rep H) (f : H) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ (K : ℕ) (X₀ : ℝ), ∀ X : ℝ, X₀ ≤ X → ∃ Q : Fin K → PosRat,
    ∑ p ∈ farPrimes U f τ X Q, 1 / (p : ℝ) ≤ τ

/-- Condition (C) passes to a vector whose translates move less. -/
theorem CondC.of_le {U : Rep H} {f g : H} (hf : CondC U f)
    (h : ∀ a b, ‖U.op a g - U.op b g‖ ≤ ‖U.op a f - U.op b f‖) : CondC U g := by
  intro τ hτ
  obtain ⟨K, X₀, hK⟩ := hf τ hτ
  refine ⟨K, X₀, fun X hX => ?_⟩
  obtain ⟨Q, hQ⟩ := hK X hX
  refine ⟨Q, (sum_le_sum_of_subset_of_nonneg (fun p hp => ?_) fun p _ _ => by positivity).trans hQ⟩
  rw [farPrimes, mem_filter] at hp ⊢
  exact ⟨hp.1, hp.2.1, fun j => (hp.2.2 j).trans_le (h _ _)⟩

theorem sum_biUnion_le {ι α : Type*} [DecidableEq α] (s : Finset ι) (t : ι → Finset α) {a : α → ℝ}
    (ha : ∀ i, 0 ≤ a i) : ∑ i ∈ s.biUnion t, a i ≤ ∑ j ∈ s, ∑ i ∈ t j, a i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih =>
    rw [biUnion_insert, sum_insert hj]
    have h := sum_union_inter (s₁ := t j) (s₂ := s.biUnion t) (f := a)
    have h1 : 0 ≤ ∑ i ∈ t j ∩ s.biUnion t, a i := sum_nonneg fun i _ => ha i
    linarith

/-- Centers for a bounded number of successive intervals. -/
theorem CondC.centers {U : Rep H} {f : H} (hf : CondC U f) {τ : ℝ} (hτ : 0 < τ) (L : ℕ) :
    ∃ K : ℕ, ∀ᶠ Y : ℕ in atTop, ∃ (Q : Fin L × Fin K → PosRat) (E : Finset ℕ),
      (∀ p ∈ E, p.Prime) ∧ ∑ p ∈ E, 1 / (p : ℝ) ≤ L * τ ∧
      ∀ p ∈ primesIn Y (Y ^ 2 ^ L), p ∉ E → ∃ i, ‖U.op (pr p) f - U.op (Q i) f‖ ≤ τ := by
  classical
  obtain ⟨K, X₀, hK⟩ := hf τ hτ
  refine ⟨K, ?_⟩
  filter_upwards [eventually_ge_atTop ⌈X₀⌉₊, eventually_ge_atTop 1] with Y hY hY1
  have hX : ∀ l : ℕ, X₀ ≤ ((Y ^ 2 ^ l : ℕ) : ℝ) := fun l => by
    have h1 : Y ≤ Y ^ 2 ^ l := Nat.le_self_pow (by positivity) Y
    have h2 : (⌈X₀⌉₊ : ℝ) ≤ ((Y ^ 2 ^ l : ℕ) : ℝ) := by exact_mod_cast hY.trans h1
    exact (Nat.le_ceil X₀).trans h2
  choose Q hQ using fun l => hK _ (hX l)
  refine ⟨fun i => Q i.1 i.2, (range L).biUnion fun l => farPrimes U f τ ((Y ^ 2 ^ l : ℕ) : ℝ) (Q l),
    ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨l, _, hl⟩ := mem_biUnion.mp hp
    exact (Nat.mem_primesLE.mp (mem_filter.mp hl).1).2
  · refine (sum_biUnion_le _ _ fun p => by positivity).trans ?_
    refine (sum_le_sum fun l _ => hQ l).trans ?_
    rw [sum_const, card_range, nsmul_eq_mul]
  · intro p hp hpE
    have hp' := mem_primesIn.mp hp
    have key : ∀ L' ≤ L, p ≤ Y ^ 2 ^ L' → ∃ l < L', Y ^ 2 ^ l < p ∧ p ≤ Y ^ 2 ^ (l + 1) := by
      intro L' hL'
      induction L' with
      | zero => intro h; simp at h; omega
      | succ l ih =>
        intro h
        by_cases h1 : p ≤ Y ^ 2 ^ l
        · obtain ⟨l', h2, h3⟩ := ih (by omega) h1
          exact ⟨l', by omega, h3⟩
        · exact ⟨l, by omega, by omega, h⟩
    obtain ⟨l, hl, h1, h2⟩ := key L le_rfl hp'.2.2
    by_contra hcon
    push Not at hcon
    refine hpE (mem_biUnion.mpr ⟨l, mem_range.mpr hl, ?_⟩)
    rw [farPrimes, mem_filter, Nat.mem_primesLE]
    refine ⟨⟨Nat.le_floor ?_, hp'.1⟩, by exact_mod_cast h1, fun j => hcon (⟨l, hl⟩, j)⟩
    have h3 : p ≤ (Y ^ 2 ^ l) ^ 2 := by rw [← pow_mul, ← pow_succ]; exact h2
    exact_mod_cast h3

/-! ### Products of translates -/

section dist

variable (U : Rep H) (f : H)

theorem norm_op_sub_mul_left (a g h : PosRat) :
    ‖U.op (a * g) f - U.op (a * h) f‖ = ‖U.op g f - U.op h f‖ := by
  rw [op_mul, op_mul, ← map_sub, norm_op]

theorem norm_op_sub_mul (a b g h : PosRat) :
    ‖U.op (a * b) f - U.op (g * h) f‖ ≤ ‖U.op a f - U.op g f‖ + ‖U.op b f - U.op h f‖ := by
  have h1 := norm_sub_le_norm_sub_add_norm_sub (U.op (a * b) f) (U.op (a * h) f) (U.op (g * h) f)
  rw [norm_op_sub_mul_left, mul_comm a h, mul_comm g h, norm_op_sub_mul_left] at h1
  rw [mul_comm g h]; linarith

theorem norm_op_sub_zpow (a b : PosRat) (n : ℤ) :
    ‖U.op (a ^ n) f - U.op (b ^ n) f‖ ≤ |(n : ℝ)| * ‖U.op a f - U.op b f‖ := by
  have key : ∀ k : ℕ, ‖U.op (a ^ k) f - U.op (b ^ k) f‖ ≤ k * ‖U.op a f - U.op b f‖ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ]
      refine (norm_op_sub_mul U f _ _ _ _).trans ?_
      push_cast; linarith
  obtain ⟨k, rfl | rfl⟩ := n.eq_nat_or_neg
  · simpa using key k
  · have h1 := norm_op_sub_mul_left U f (a ^ k * b ^ k) (a ^ (-(k : ℤ))) (b ^ (-(k : ℤ)))
    rw [← h1, zpow_neg, zpow_neg, zpow_natCast, zpow_natCast]
    have e1 : a ^ k * b ^ k * (a ^ k)⁻¹ = b ^ k := by rw [mul_comm (a ^ k), mul_inv_cancel_right]
    rw [e1, mul_inv_cancel_right, norm_sub_rev]
    simpa using key k

theorem norm_op_sub_prod {ι : Type*} (T : Finset ι) (g h : ι → PosRat) :
    ‖U.op (∏ i ∈ T, g i) f - U.op (∏ i ∈ T, h i) f‖ ≤ ∑ i ∈ T, ‖U.op (g i) f - U.op (h i) f‖ := by
  classical
  induction T using Finset.induction_on with
  | empty => simp
  | insert i T hi ih =>
    rw [prod_insert hi, prod_insert hi, sum_insert hi]
    exact (norm_op_sub_mul U f _ _ _ _).trans (by linarith)

end dist

theorem prod_zpow_eq {G ι : Type*} [CommGroup G] (s : Finset ι) (a : G) (v : ι → ℤ) :
    ∏ i ∈ s, a ^ v i = a ^ ∑ i ∈ s, v i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => rw [prod_insert hi, sum_insert hi, zpow_add, ih]

/-- The exponent vectors bounded by `E`. -/
def expBox (κ : Type*) [Fintype κ] [DecidableEq κ] (E : ℕ) : Finset (κ → ℤ) :=
  Fintype.piFinset fun _ => Icc (-(E : ℤ)) E

/-- Replacing every prime of a product by a nearby center. -/
theorem exists_center_product (U : Rep H) (f : H) {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Q : κ → PosRat) (T : Finset ℕ) (v : ℕ → ℤ) {E : ℕ} (hE : ∑ p ∈ T, |v p| ≤ E) {τ : ℝ}
    (hτ : 0 ≤ τ) (h : ∀ p ∈ T, v p ≠ 0 → ∃ i, ‖U.op (pr p) f - U.op (Q i) f‖ ≤ τ) :
    ∃ e ∈ expBox κ E, ∀ a : PosRat,
      ‖U.op (a * ∏ p ∈ T, pr p ^ v p) f - U.op (a * ∏ i, Q i ^ e i) f‖ ≤ E * τ := by
  classical
  have hzero : (0 : κ → ℤ) ∈ expBox κ E := by simp [expBox]
  rcases isEmpty_or_nonempty κ with hκ | hκ
  · refine ⟨0, hzero, fun a => ?_⟩
    have h1 : ∏ p ∈ T, pr p ^ v p = 1 := prod_eq_one fun p hp => by
      by_cases hv : v p = 0
      · rw [hv, zpow_zero]
      · obtain ⟨i, _⟩ := h p hp hv; exact hκ.elim i
    rw [h1, univ_eq_empty, prod_empty, sub_self, norm_zero]; positivity
  have h' : ∀ p, ∃ i, p ∈ T → v p ≠ 0 → ‖U.op (pr p) f - U.op (Q i) f‖ ≤ τ := by
    intro p
    by_cases hp : p ∈ T ∧ v p ≠ 0
    · obtain ⟨i, hi⟩ := h p hp.1 hp.2; exact ⟨i, fun _ _ => hi⟩
    · exact ⟨Classical.arbitrary κ, fun h1 h2 => absurd ⟨h1, h2⟩ hp⟩
  choose j hj using h'
  refine ⟨fun i => ∑ p ∈ T.filter (fun p => j p = i), v p, ?_, fun a => ?_⟩
  · refine Fintype.mem_piFinset.mpr fun i => ?_
    rw [mem_Icc, ← abs_le]
    refine (abs_sum_le_sum_abs _ _).trans (le_trans ?_ hE)
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun p _ _ => abs_nonneg _
  have h2 : ∏ i, Q i ^ ∑ p ∈ T.filter (fun p => j p = i), v p = ∏ p ∈ T, Q (j p) ^ v p := by
    rw [← prod_fiberwise T j]
    refine prod_congr rfl fun i _ => ?_
    rw [← prod_zpow_eq]
    exact prod_congr rfl fun p hp => by rw [(mem_filter.mp hp).2]
  rw [h2, norm_op_sub_mul_left]
  refine (norm_op_sub_prod U f T _ _).trans ?_
  have h3 : ((∑ p ∈ T, |v p| : ℤ) : ℝ) ≤ E := by exact_mod_cast hE
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h3 hτ)
  push_cast
  rw [sum_mul]
  refine sum_le_sum fun p hp => (norm_op_sub_zpow U f _ _ _).trans ?_
  by_cases hv : v p = 0
  · simp [hv]
  · exact mul_le_mul_of_nonneg_left (hj p hp hv) (abs_nonneg _)

/-- Multiplication by translates of a bounded function `G`, abstractly: uniformly bounded operators
`op b`, for which a combination applied to a translate of `f` is controlled by the same
combination of the translates of `G`, up to a small error coming from truncation of `f`. -/
structure Multiplier (U : Rep H) (G : H) where
  /-- Multiplication by the translate of `G`. -/
  op : PosRat → H →L[ℂ] H
  /-- A bound for `G`. -/
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  norm_le : ∀ b, ‖op b‖ ≤ bound
  approx : ∀ f : H, ∀ ε : ℝ, 0 < ε → ∃ D : ℝ, 0 ≤ D ∧
    ∀ (s : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ) (b : ℕ × ℕ → PosRat) (g : PosRat),
      ∑ i ∈ s, ‖c i‖ ≤ 2 →
      ‖∑ i ∈ s, c i • op (b i) (U.op g f)‖ ≤ D * ‖∑ i ∈ s, c i • U.op (b i) G‖ + ε

theorem Multiplier.norm_apply_le {U : Rep H} {G : H} (M : Multiplier U G) (b : PosRat) (f : H) :
    ‖M.op b f‖ ≤ M.bound * ‖f‖ := (M.op b).le_of_opNorm_le (M.norm_le b) f

theorem Multiplier.approx_sub {U : Rep H} {G : H} (M : Multiplier U G) (f : H) {ε : ℝ}
    (hε : 0 < ε) : ∃ D : ℝ, 0 ≤ D ∧ ∀ a b g : PosRat,
      ‖M.op a (U.op g f) - M.op b (U.op g f)‖ ≤ D * ‖U.op a G - U.op b G‖ + ε := by
  obtain ⟨D, hD, h⟩ := M.approx f ε hε
  refine ⟨D, hD, fun a b g => ?_⟩
  have h1 := h {(0, 0), (1, 1)} (fun i => if i = (0, 0) then 1 else -1)
    (fun i => if i = (0, 0) then a else b) g (by norm_num)
  simpa [sub_eq_add_neg] using h1

end PythagoreanAverages

end
