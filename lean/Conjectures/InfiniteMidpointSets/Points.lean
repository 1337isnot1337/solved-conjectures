import Mathlib.Topology.Instances.ENat
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The points and functionals of the construction

The index sets `I` with at most two elements of the written proof are the pairs `(a, b)` in
`ℕ∞ × ℕ∞` with `a < b` or `a = b = ⊤`: the pair `(n, m)` stands for `{n, m}`, the pair `(n, ⊤)`
for `{n}` and `(⊤, ⊤)` for the empty set.  They form a compact space `Idx`.  Natural numbers
start at zero here, and the parameter `τ n = 2 ^ (-(n + 1))` is `-t_{n+1}` of the written proof.
Polynomials are written in the variable `s = -t`, so the second and fourth coordinates have the
opposite sign.
-/

namespace InfiniteMidpointSets

open Filter Topology
open scoped RealInnerProductSpace

/-- The parameters, `2 ^ (-(n + 1))` for finite `n` and zero for `⊤`. -/
noncomputable def τ : ℕ∞ → ℝ
  | ⊤ => 0
  | (n : ℕ) => (1 / 2) ^ (n + 1)

/-- The weights `ρ` at natural numbers, with `β = τ ^ 3 / 32`. -/
noncomputable def ρ₀ : ℕ → ℝ
  | 0 => (1 / 2) ^ 3 / 32
  | n + 1 => ρ₀ n * (((1 / 2) ^ (n + 1)) ^ 3 / 32) / 4

/-- The weights, extended by zero at `⊤`. -/
noncomputable def ρ : ℕ∞ → ℝ
  | ⊤ => 0
  | (n : ℕ) => ρ₀ n

/-- The products `ρ_j β_j`. -/
noncomputable def σ (j : ℕ∞) : ℝ := ρ j * (τ j ^ 3 / 32)

@[simp] lemma τ_top : τ ⊤ = 0 := rfl
@[simp] lemma ρ_top : ρ ⊤ = 0 := rfl
@[simp] lemma σ_top : σ ⊤ = 0 := by simp [σ]
lemma τ_coe (n : ℕ) : τ n = (1 / 2) ^ (n + 1) := rfl
lemma ρ_coe (n : ℕ) : ρ n = ρ₀ n := rfl

lemma τ_pos (n : ℕ) : 0 < τ n := by rw [τ_coe]; positivity

lemma τ_nonneg (j : ℕ∞) : 0 ≤ τ j := by
  induction j using ENat.recTopCoe with
  | top => simp
  | coe n => exact (τ_pos n).le

lemma τ_le (j : ℕ∞) : τ j ≤ 1 / 2 := by
  induction j using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [τ_coe, pow_succ]
    have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith

/-- Later parameters are at most half as large. -/
lemma τ_half {i j : ℕ∞} (h : i < j) : τ j ≤ τ i / 2 := by
  induction j using ENat.recTopCoe with
  | top => simpa using div_nonneg (τ_nonneg i) zero_le_two
  | coe m =>
    lift i to ℕ using (h.trans (ENat.natCast_lt_top m)).ne
    have h' : i + 1 ≤ m := by exact_mod_cast h
    rw [τ_coe, τ_coe]
    calc (1 / 2 : ℝ) ^ (m + 1) ≤ (1 / 2) ^ (i + 1 + 1) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      _ = _ := by rw [pow_succ]; ring

lemma ρ₀_pos (n : ℕ) : 0 < ρ₀ n := by
  induction n with
  | zero => rw [ρ₀]; positivity
  | succ n ih => rw [ρ₀]; positivity

lemma ρ_nonneg (j : ℕ∞) : 0 ≤ ρ j := by
  induction j using ENat.recTopCoe with
  | top => simp
  | coe n => exact (ρ₀_pos n).le

lemma ρ₀_succ (n : ℕ) : ρ₀ (n + 1) = σ n / 4 := by rw [σ, ρ_coe, τ_coe, ρ₀]

lemma ρ₀_succ_le (n : ℕ) : ρ₀ (n + 1) ≤ ρ₀ n / 2 := by
  have h1 := τ_le n
  have h2 := τ_nonneg n
  have h3 : τ n ^ 3 ≤ 1 := pow_le_one₀ h2 (by linarith)
  rw [ρ₀_succ, σ, ρ_coe]
  nlinarith [ρ₀_pos n]

lemma ρ₀_anti : Antitone ρ₀ :=
  antitone_nat_of_succ_le fun n => by linarith [ρ₀_succ_le n, ρ₀_pos n]

/-- The weights drop below a quarter of every earlier `σ`. -/
lemma ρ_le_σ {i j : ℕ∞} (h : i < j) : ρ j ≤ σ i / 4 := by
  induction j using ENat.recTopCoe with
  | top =>
    have := mul_nonneg (ρ_nonneg i) (div_nonneg (pow_nonneg (τ_nonneg i) 3) (by norm_num : (0:ℝ) ≤ 32))
    rw [ρ_top, σ]; linarith
  | coe m =>
    lift i to ℕ using (h.trans (ENat.natCast_lt_top m)).ne
    have h' : i + 1 ≤ m := by exact_mod_cast h
    rw [ρ_coe, ← ρ₀_succ]
    exact ρ₀_anti h'

lemma ρ_le_β (j : ℕ∞) : ρ j ≤ τ j ^ 3 / 32 := by
  induction j using ENat.recTopCoe with
  | top => simp
  | coe n =>
    rw [ρ_coe, τ_coe]
    induction n with
    | zero => rw [ρ₀]; simp
    | succ n ih =>
      rw [ρ₀, pow_succ (1 / 2 : ℝ) (n + 1)]
      set b := ((1 / 2 : ℝ) ^ (n + 1)) ^ 3 / 32 with hb
      have h0 : 0 ≤ b := by positivity
      have h1 : b ≤ 1 / 32 := by
        have : ((1 / 2 : ℝ) ^ (n + 1)) ^ 3 ≤ 1 :=
          pow_le_one₀ (by positivity) (pow_le_one₀ (by norm_num) (by norm_num))
        linarith
      have h2 : ((1 / 2 : ℝ) ^ (n + 1) * (1 / 2)) ^ 3 / 32 = b / 8 := by rw [hb]; ring
      rw [h2]
      nlinarith [ρ₀_pos n]

lemma ρ_small (j : ℕ∞) : ρ j ≤ 1 / 256 := by
  have h1 := pow_le_pow_left₀ (τ_nonneg j) (τ_le j) 3
  linarith [ρ_le_β j]

lemma σ_nonneg (j : ℕ∞) : 0 ≤ σ j :=
  mul_nonneg (ρ_nonneg j) (div_nonneg (pow_nonneg (τ_nonneg j) 3) (by norm_num))

lemma σ_pos (n : ℕ) : 0 < σ n :=
  mul_pos (ρ₀_pos n) (div_pos (pow_pos (τ_pos n) 3) (by norm_num))

lemma σ_le_ρ (j : ℕ∞) : σ j ≤ ρ j := by
  have h1 := pow_le_pow_left₀ (τ_nonneg j) (τ_le j) 3
  have := ρ_nonneg j
  unfold σ
  nlinarith

lemma ρ_sq_le (j : ℕ∞) : ρ j ^ 2 ≤ σ j := by
  rw [σ, sq]
  exact mul_le_mul_of_nonneg_left (ρ_le_β j) (ρ_nonneg j)

lemma σ_anti {i j : ℕ∞} (h : i ≤ j) : σ j ≤ σ i := by
  rcases h.eq_or_lt with rfl | h
  · rfl
  · linarith [σ_le_ρ j, ρ_le_σ h, σ_nonneg i]

lemma continuous_of_tendsto_zero {f : ℕ∞ → ℝ} (h0 : f ⊤ = 0)
    (h : Tendsto (fun n : ℕ => f n) atTop (𝓝 0)) : Continuous f := by
  rw [continuous_iff_continuousAt]
  intro j
  induction j using ENat.recTopCoe with
  | coe n => rw [ContinuousAt, ENat.nhds_natCast]; exact tendsto_pure_nhds _ _
  | top =>
    rw [Metric.continuousAt_iff']
    intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 h ε hε)
    filter_upwards [lt_mem_nhds (ENat.natCast_lt_top N)] with x hx
    induction x using ENat.recTopCoe with
    | top => simpa using hε
    | coe m =>
      rw [h0]
      exact hN m (by exact_mod_cast hx.le)

lemma continuous_τ : Continuous τ :=
  continuous_of_tendsto_zero rfl ((tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num)
    (by norm_num : (1 / 2 : ℝ) < 1)).comp (tendsto_add_atTop_nat 1))

lemma continuous_ρ : Continuous ρ := by
  have h := continuous_τ.tendsto ⊤
  refine continuous_of_tendsto_zero rfl (squeeze_zero (fun n => ρ_nonneg n)
    (g := fun n : ℕ => τ n ^ 3 / 32) (fun n => ρ_le_β n) ?_)
  have h1 := ((h.comp ENat.tendsto_natCast_nhds_top).pow 3).div_const 32
  simpa using h1

/-- The polynomial `f_I` of the written proof at `-s`, for `I = {a, b}`. -/
noncomputable def poly (a b : ℕ∞) (s : ℝ) : ℝ :=
  (s - 5 / 4 * τ b) * ((s - τ a) ^ 2 - τ a ^ 2 / 8)

/-- Condition on pairs that encode a set with at most two elements. -/
def Good (a b : ℕ∞) : Prop := a < b ∨ a = ⊤ ∧ b = ⊤

lemma Good.le {a b : ℕ∞} (h : Good a b) : a ≤ b := by
  rcases h with h | ⟨rfl, rfl⟩
  · exact h.le
  · exact le_rfl

/-- The space of all pairs that encode a set with at most two elements. -/
abbrev Idx : Type := {p : ℕ∞ × ℕ∞ // Good p.1 p.2}

lemma isClosed_good : IsClosed {p : ℕ∞ × ℕ∞ | Good p.1 p.2} := by
  have h : {p : ℕ∞ × ℕ∞ | Good p.1 p.2}
      = {p | p.1 ≤ p.2} ∩ ⋂ n : ℕ, {((n : ℕ∞), (n : ℕ∞))}ᶜ := by
    ext ⟨a, b⟩
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_iInter, Set.mem_compl_iff,
      Set.mem_singleton_iff, Prod.mk.injEq, not_and]
    constructor
    · intro h
      refine ⟨h.le, fun n hn hn' => ?_⟩
      subst hn hn'
      simp [Good] at h
    · rintro ⟨h1, h2⟩
      rcases h1.eq_or_lt with rfl | h1
      · induction a using ENat.recTopCoe with
        | top => exact .inr ⟨rfl, rfl⟩
        | coe n => exact absurd rfl (h2 n rfl)
      · exact .inl h1
  rw [h]
  refine (isClosed_le continuous_fst continuous_snd).inter (isClosed_iInter fun n => ?_)
  rw [isClosed_compl_iff, isOpen_singleton_iff_nhds_eq_pure, nhds_prod_eq, ENat.nhds_natCast,
    Filter.prod_pure_pure]

instance : CompactSpace Idx := isCompact_iff_compactSpace.1 isClosed_good.isCompact

instance : Nonempty Idx := ⟨⟨(⊤, ⊤), .inr ⟨rfl, rfl⟩⟩⟩

/-- Parameters with different indices are separated. -/
lemma τ_sep {i j : ℕ∞} (h : i ≠ j) : τ j ^ 2 / 8 + τ i ^ 2 / 8 ≤ (τ j - τ i) ^ 2 := by
  have hi := τ_nonneg i
  have hj := τ_nonneg j
  rcases lt_or_gt_of_ne h with h | h
  · have := τ_half h
    nlinarith [mul_nonneg hj (sub_nonneg.2 this), mul_nonneg hi (sub_nonneg.2 this)]
  · have := τ_half h
    nlinarith [mul_nonneg hj (sub_nonneg.2 this), mul_nonneg hi (sub_nonneg.2 this)]

/-- Lemma 4 (a) for the first element of `I`. -/
lemma poly_left {a b : ℕ∞} (h : Good a b) : ρ a * poly a b (τ a) ≤ -σ a := by
  have h1 : τ b ≤ τ a / 2 := by
    rcases h with h | ⟨rfl, rfl⟩
    · exact τ_half h
    · simp
  have h0 := τ_nonneg a
  have : poly a b (τ a) ≤ -(τ a ^ 3 / 32) := by
    have : poly a b (τ a) = -(τ a - 5 / 4 * τ b) * (τ a ^ 2 / 8) := by unfold poly; ring
    rw [this]
    nlinarith [mul_nonneg (sq_nonneg (τ a)) (sub_nonneg.2 h1), pow_nonneg h0 3]
  have := mul_le_mul_of_nonneg_left this (ρ_nonneg a)
  rw [σ]; linarith

/-- Lemma 4 (a) for the second element of `I`. -/
lemma poly_right {a b : ℕ∞} (h : Good a b) : ρ b * poly a b (τ b) ≤ -σ b := by
  rcases h with h | ⟨rfl, rfl⟩
  · have h2 := τ_sep h.ne
    have h0 := τ_nonneg b
    have : poly a b (τ b) ≤ -(τ b ^ 3 / 32) := by
      have : poly a b (τ b) = -(τ b / 4 * ((τ b - τ a) ^ 2 - τ a ^ 2 / 8)) := by
        unfold poly; ring
      rw [this]
      nlinarith [mul_le_mul_of_nonneg_left h2 h0]
    have := mul_le_mul_of_nonneg_left this (ρ_nonneg b)
    rw [σ]; linarith
  · simp

/-- Lemma 4 (b) and (c): the terms with an index outside `I`.  The correction `σ b / 2` is only
needed for an index above both elements of `I`. -/
lemma poly_out {a b j : ℕ∞} (ha : j ≠ a ∨ j = ⊤) (hb : j ≠ b ∨ j = ⊤) :
    σ j - (if b < j then σ b / 2 else 0) ≤ ρ j * poly a b (τ j) := by
  rcases eq_or_ne j ⊤ with rfl | hj
  · have := σ_nonneg b
    split_ifs <;> simp; linarith
  replace ha := ha.resolve_right hj
  replace hb := hb.resolve_right hj
  have h2 := τ_sep ha.symm
  have h0 := τ_nonneg j
  split_ifs with hbj
  · have hρ := ρ_nonneg j
    have h3 := ρ_le_σ hbj
    have h4 := σ_le_ρ j
    have h5 : -1 ≤ poly a b (τ j) := by
      have hb0 := τ_nonneg b
      have hb1 := τ_le b
      have hj1 := τ_le j
      have ha0 := τ_nonneg a
      have ha1 := τ_le a
      have h6 : 0 ≤ (τ j - τ a) ^ 2 - τ a ^ 2 / 8 := by nlinarith [sq_nonneg (τ j)]
      have h7 : (τ j - τ a) ^ 2 - τ a ^ 2 / 8 ≤ 1 := by nlinarith
      unfold poly
      nlinarith
    nlinarith
  · have hjb : τ b ≤ τ j / 2 := τ_half (lt_of_le_of_ne (not_lt.1 hbj) hb)
    have h5 : τ j ^ 3 / 32 ≤ poly a b (τ j) := by
      unfold poly
      have h6 : τ j * (3 / 8) ≤ τ j - 5 / 4 * τ b := by linarith
      have h7 : τ j ^ 2 / 8 ≤ (τ j - τ a) ^ 2 - τ a ^ 2 / 8 := by linarith
      have := mul_le_mul h6 h7 (by positivity) (by linarith)
      nlinarith [pow_nonneg h0 3]
    rw [σ, sub_zero]
    exact mul_le_mul_of_nonneg_left h5 (ρ_nonneg j)

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] (v : Fin 4 → V)

/-- The moment curve in the span of four vectors: `curve v s` is `w(-s)` of the written proof up
to the signs of the second and fourth coordinates. -/
noncomputable def curve (s : ℝ) : V := ∑ i : Fin 4, s ^ (i : ℕ) • v i

/-- The points `p_j`. -/
noncomputable def pt (j : ℕ∞) : V := ρ j • curve v (τ j)

/-- The vector that represents the functional `L_{f_I}`. -/
noncomputable def func (a b : ℕ∞) : V :=
  ∑ i : Fin 4, (![-(35 / 32) * τ a ^ 2 * τ b, 7 / 8 * τ a ^ 2 + 5 / 2 * τ a * τ b,
    -2 * τ a - 5 / 4 * τ b, 1] i) • v i

@[simp] lemma pt_top : pt v ⊤ = 0 := by simp [pt]

lemma continuous_pt : Continuous (pt v) := by
  have := continuous_τ
  have := continuous_ρ
  unfold pt curve
  fun_prop

lemma continuous_func : Continuous fun p : ℕ∞ × ℕ∞ => func v p.1 p.2 := by
  have := continuous_τ
  simp only [func, Fin.sum_univ_four, Matrix.cons_val]
  fun_prop

variable {v} (hv : Orthonormal ℝ v)
include hv

lemma inner_func_curve (a b : ℕ∞) (s : ℝ) : ⟪func v a b, curve v s⟫ = poly a b s := by
  rw [func, curve, hv.inner_sum]
  simp [Fin.sum_univ_four, poly]
  ring

lemma inner_func_pt (a b j : ℕ∞) : ⟪func v a b, pt v j⟫ = ρ j * poly a b (τ j) := by
  rw [pt, real_inner_smul_right, inner_func_curve hv]

lemma norm_curve_sq (s : ℝ) : ‖curve v s‖ ^ 2 = 1 + s ^ 2 + s ^ 4 + s ^ 6 := by
  rw [← real_inner_self_eq_norm_sq, curve, hv.inner_sum]
  simp [Fin.sum_univ_four]
  ring

lemma norm_pt_sq (j : ℕ∞) : ‖pt v j‖ ^ 2 ≤ 2 * σ j := by
  have h0 := τ_nonneg j
  have h1 := τ_le j
  have h2 : ‖curve v (τ j)‖ ^ 2 ≤ 2 := by
    rw [norm_curve_sq hv]
    have h3 := pow_le_pow_left₀ h0 h1 2
    have h4 := pow_le_pow_left₀ h0 h1 4
    have h5 := pow_le_pow_left₀ h0 h1 6
    norm_num at h3 h4 h5
    linarith
  rw [pt, norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
  nlinarith [ρ_sq_le j, sq_nonneg (ρ j)]

/-- The points `p_a + p_b` determine the pair `(a, b)`. -/
lemma pair_injective {a b a' b' : ℕ∞} (h : Good a b) (h' : Good a' b')
    (he : pt v a + pt v b = pt v a' + pt v b') : a = a' ∧ b = b' := by
  have h0 : ∀ j, ⟪v 0, pt v j⟫ = ρ j := fun j => by
    rw [pt, curve, real_inner_smul_right, hv.inner_right_sum _ (Finset.mem_univ _)]
    simp
  have hs : ρ a + ρ b = ρ a' + ρ b' := by
    have := congrArg (fun z => ⟪v 0, z⟫) he
    simpa only [inner_add_right, h0] using this
  -- the weights drop quickly
  have hd : ∀ {i j : ℕ∞}, i < j → ρ j ≤ ρ i / 4 ∧ 0 < ρ i := fun {i j} hij => by
    refine ⟨by linarith [ρ_le_σ hij, σ_le_ρ i], ?_⟩
    lift i to ℕ using hij.ne_top
    exact ρ₀_pos i
  have hle : ∀ {i j : ℕ∞}, i ≤ j → ρ j ≤ ρ i := fun {i j} hij => by
    rcases hij.eq_or_lt with rfl | hij
    · rfl
    · linarith [hd hij]
  have hne : ∀ {a b a' b' : ℕ∞}, Good a b → Good a' b' → ρ a + ρ b = ρ a' + ρ b' →
      ¬ a < a' := by
    intro a b a' b' _ h' hs hlt
    linarith [hd hlt, hle h'.le, ρ_nonneg b]
  obtain rfl : a = a' := le_antisymm (not_lt.1 (hne h' h hs.symm)) (not_lt.1 (hne h h' hs))
  refine ⟨rfl, ?_⟩
  by_contra hb
  rcases lt_or_gt_of_ne hb with hb | hb <;> linarith [hd hb]

omit hv [InnerProductSpace ℝ V] in
lemma norm_four_sq (p q r s : V) :
    ‖p + q - r - s‖ ^ 2 ≤ 4 * (‖p‖ ^ 2 + ‖q‖ ^ 2 + ‖r‖ ^ 2 + ‖s‖ ^ 2) := by
  have h1 : ‖p + q - r - s‖ ≤ ‖p‖ + ‖q‖ + ‖r‖ + ‖s‖ :=
    (norm_sub_le _ _).trans (by gcongr; exact (norm_sub_le _ _).trans (by
      gcongr; exact norm_add_le _ _))
  refine (pow_le_pow_left₀ (norm_nonneg _) h1 2).trans ?_
  nlinarith [sq_nonneg (‖p‖ - ‖q‖), sq_nonneg (‖p‖ - ‖r‖), sq_nonneg (‖p‖ - ‖s‖),
    sq_nonneg (‖q‖ - ‖r‖), sq_nonneg (‖q‖ - ‖s‖), sq_nonneg (‖r‖ - ‖s‖)]

/-- Lemma 5: the quadratic gap.  That different pairs give different points is
`pair_injective`. -/
lemma gap {a b a' b' : ℕ∞} (h : Good a b) (h' : Good a' b') :
    ‖(pt v a' + pt v b') - (pt v a + pt v b)‖ ^ 2
      ≤ 16 * ⟪func v a b, (pt v a' + pt v b') - (pt v a + pt v b)⟫ := by
  have hp := norm_pt_sq hv
  have hl := poly_left h
  have hr := poly_right h
  have ho : ∀ {j}, (j ≠ a ∨ j = ⊤) → (j ≠ b ∨ j = ⊤) → _ := fun ha hb => poly_out ha hb
  have hs := σ_nonneg
  have hab := σ_anti h.le
  rw [inner_sub_right, inner_add_right, inner_add_right]
  simp only [inner_func_pt hv]
  -- two of the four points agree
  have two : ∀ j k : ℕ∞, σ j + σ k ≤ 2 * (ρ j * poly a b (τ j) - ρ k * poly a b (τ k)) →
      ‖pt v j - pt v k‖ ^ 2 ≤ 16 * (ρ j * poly a b (τ j) - ρ k * poly a b (τ k)) := by
    intro j k hjk
    have h1 := norm_four_sq (pt v j) 0 (pt v k) 0
    simp only [add_zero, sub_zero, norm_zero] at h1
    nlinarith [hp j, hp k]
  by_cases hbb : b' = b
  · subst hbb
    by_cases haa : a' = a
    · subst haa; simp
    have hout := ho (j := a') (.inl haa) (by
      rcases h' with h' | h'
      · exact .inl h'.ne
      · exact .inr h'.1)
    rw [ite_eq_right (not_lt.2 h'.le)] at hout
    have := two a' a (by linarith [hs a', hs a])
    rw [add_sub_add_right_eq_sub]
    linarith
  by_cases haa : a' = a
  · subst haa
    have hout := ho (j := b') (by
      rcases h' with h' | h'
      · exact .inl h'.ne'
      · exact .inr h'.2) (.inl hbb)
    have := two b' b (by split_ifs at hout <;> linarith [hs b', hs b])
    rw [add_sub_add_left_eq_sub]
    linarith
  by_cases hba : b' = a
  · subst hba
    have hout := ho (j := a') (.inl haa) (by
      rcases h' with h' | h'
      · exact .inl (h'.trans_le h.le).ne
      · exact .inr h'.1)
    rw [ite_eq_right (not_lt.2 (h'.le.trans h.le))] at hout
    have := two a' b (by linarith [hs a', hs b])
    rw [show pt v a' + pt v b' - (pt v b' + pt v b) = pt v a' - pt v b by abel]
    linarith
  by_cases hab' : a' = b
  · subst hab'
    have hout := ho (j := b') (.inl hba) (.inl hbb)
    have := two b' a (by split_ifs at hout <;> linarith [hs b', hs a, hs a'])
    rw [show pt v a' + pt v b' - (pt v a + pt v a') = pt v b' - pt v a by abel]
    linarith
  have h1 := ho (j := a') (.inl haa) (.inl hab')
  have h2 := ho (j := b') (.inl hba) (.inl hbb)
  have h3 := norm_four_sq (pt v a') (pt v b') (pt v a) (pt v b)
  rw [show pt v a' + pt v b' - (pt v a + pt v b) = pt v a' + pt v b' - pt v a - pt v b by abel]
  have h4 : σ a' + σ b' + σ a + σ b ≤ 2 * (ρ a' * poly a b (τ a') + ρ b' * poly a b (τ b')
      - (ρ a * poly a b (τ a) + ρ b * poly a b (τ b))) := by
    split_ifs at h1 h2 <;> linarith [hs a', hs b', hs a, hs b]
  linarith [hp a', hp b', hp a, hp b]

end InfiniteMidpointSets
