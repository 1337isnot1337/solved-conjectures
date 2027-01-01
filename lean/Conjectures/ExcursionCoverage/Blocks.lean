import Conjectures.ExcursionCoverage.Converge
import Mathlib.Algebra.Order.Floor.Semifield

/-! # The block series of Question 2 -/

open MeasureTheory Set Filter
open scoped ENNReal

namespace ExcursionCoverage

/-- `b_j`, the least count at a time `n ≥ 1` with `⌊log n⌋ = j`. -/
noncomputable def blockMin (f : ℕ → ℕ) (j : ℕ) : ℕ :=
  sInf (f '' {n : ℕ | 1 ≤ n ∧ j ≤ Real.log n ∧ Real.log n < j + 1})

lemma block_iff {n j : ℕ} : ((j : ℝ) ≤ Real.log n ∧ Real.log n < j + 1) ↔ ⌊Real.log n⌋₊ = j :=
  (Nat.floor_eq_iff (Real.log_natCast_nonneg n)).symm

lemma block_nonempty (j : ℕ) : {n : ℕ | 1 ≤ n ∧ j ≤ Real.log n ∧ Real.log n < j + 1}.Nonempty := by
  have h1 : (1 : ℝ) ≤ Real.exp j := Real.one_le_exp (Nat.cast_nonneg j)
  have h2 : Real.exp j ≤ ⌈Real.exp j⌉₊ := Nat.le_ceil _
  have h3 : (⌈Real.exp j⌉₊ : ℝ) < Real.exp j + 1 := Nat.ceil_lt_add_one (Real.exp_pos _).le
  have hp : (0 : ℝ) < ⌈Real.exp j⌉₊ := by linarith
  refine ⟨⌈Real.exp j⌉₊, by exact_mod_cast hp, (Real.le_log_iff_exp_le hp).2 h2, ?_⟩
  rw [Real.log_lt_iff_lt_exp hp, Real.exp_add]
  have h4 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h5 : Real.exp j * 2 ≤ Real.exp j * Real.exp 1 := by gcongr
  linarith

lemma blockMin_spec (f : ℕ → ℕ) (j : ℕ) : ∃ n : ℕ, 1 ≤ n ∧ ⌊Real.log n⌋₊ = j ∧ f n = blockMin f j := by
  obtain ⟨n, ⟨h1, h2⟩, h3⟩ := Nat.sInf_mem ((block_nonempty j).image f)
  exact ⟨n, h1, block_iff.1 h2, h3⟩

lemma blockMin_le (f : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) : blockMin f ⌊Real.log n⌋₊ ≤ f n :=
  Nat.sInf_le ⟨n, ⟨hn, block_iff.2 rfl⟩, rfl⟩

lemma cell_block (k n : ℕ) (hk : 1 ≤ k) : ⌊(k : ℝ) * Real.log n⌋₊ / k = ⌊Real.log n⌋₊ := by
  have hkp : (k : ℝ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rw [← Nat.floor_div_natCast, mul_div_cancel_left₀ _ hkp]

open Classical in
/-- The series over cells is at most a constant times `∑_j exp (-(I(x)/2) b_j)`, since each block
meets at most `k` cells of rank `k`. -/
lemma ser_le_blocks {x : ℝ} (h0 : 0 < x) (h1 : x < 1) : ∃ C : ℝ, 0 < C ∧ ∀ f : ℕ → ℕ,
    ser f x ≤ ENNReal.ofReal C * ∑' j, ENNReal.ofReal (Real.exp (-(rate x / 2 * blockMin f j))) := by
  have hI := rate_pos h0 h1
  set I := rate x with hId
  have hs : Summable fun k : ℕ => (k : ℝ) * Real.exp (-(k * (I / 2))) := by
    refine (Real.summable_pow_mul_exp_neg_nat_mul 1 (by positivity : 0 < I / 2)).congr fun k => ?_
    rw [pow_one, show -(I / 2) * (k : ℝ) = -(k * (I / 2)) by ring]
  have hnn : ∀ k : ℕ, 0 ≤ (k : ℝ) * Real.exp (-(k * (I / 2))) := fun k => by positivity
  refine ⟨∑' k : ℕ, (k : ℝ) * Real.exp (-(k * (I / 2))) + 1,
    add_pos_of_nonneg_of_pos (tsum_nonneg hnn) one_pos, fun f => ?_⟩
  have e1 : ser f x ≤ ∑' k : ℕ, ∑' j : ℕ, ENNReal.ofReal
      (((k : ℝ) * Real.exp (-(k * (I / 2)))) * Real.exp (-(I / 2 * blockMin f j))) := by
    rw [ser_eq, ENNReal.tsum_prod']
    refine ENNReal.tsum_le_tsum fun k => ?_
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · simp
    have hk1 : 1 ≤ k := hk
    have : NeZero k := ⟨by omega⟩
    set g : ℕ → ℝ≥0∞ := fun j => ENNReal.ofReal
      (Real.exp (-(k * (I / 2))) * Real.exp (-(I / 2 * blockMin f j))) with hg
    have e2 : ∀ i, (if (k, i) ∈ Occ f then ENNReal.ofReal (w x k) else 0) ≤ g (i / k) := by
      intro i
      by_cases hp : (k, i) ∈ Occ f
      · rw [ite_eq_left hp]
        obtain ⟨-, n, hn, hfn, hi⟩ := hp
        dsimp only at hfn hi
        refine ENNReal.ofReal_le_ofReal ((w_le_exp hk1).trans ?_)
        rw [← Real.exp_add, ← hi, cell_block k n hk1]
        refine Real.exp_le_exp.2 ?_
        have h3 : (blockMin f ⌊Real.log n⌋₊ : ℝ) ≤ k := by
          rw [← hfn]; exact_mod_cast blockMin_le f hn
        have h4 : I / 2 * blockMin f ⌊Real.log n⌋₊ ≤ I / 2 * k := by gcongr
        linarith
      · rw [ite_eq_right hp]; exact bot_le
    refine (ENNReal.tsum_le_tsum e2).trans (le_of_eq ?_)
    rw [← (Nat.divModEquiv k).symm.tsum_eq fun i => g (i / k), ENNReal.tsum_prod']
    refine tsum_congr fun j => ?_
    have e3 : ∀ r : Fin k, ((Nat.divModEquiv k).symm (j, r)) / k = j := fun r => by
      have := congrArg Prod.fst ((Nat.divModEquiv k).apply_symm_apply (j, r))
      exact this
    simp only [e3]
    rw [tsum_fintype, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hg,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg k), mul_assoc]
  refine e1.trans ?_
  simp only [ENNReal.ofReal_mul (hnn _), ENNReal.tsum_mul_left]
  rw [ENNReal.tsum_mul_right]
  gcongr
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hs]
  exact ENNReal.ofReal_le_ofReal (by linarith)

/-- Each block of positive minimum contains a cell whose rank is that minimum. -/
lemma blocks_le_ser (f : ℕ → ℕ) (x : ℝ) : ∑' j, ENNReal.ofReal (w x (blockMin f j)) ≤ ser f x := by
  classical
  choose n hn1 hn2 hn3 using blockMin_spec f
  set b := blockMin f with hb
  have hinj : Function.Injective fun j : {j | 1 ≤ b j} => ((b j, ⌊(b j : ℝ) * Real.log (n j)⌋₊) : ℕ × ℕ) := by
    intro i j hij
    simp only [Prod.mk.injEq] at hij
    have h1 := cell_block (b i) (n i) i.2
    have h2 := cell_block (b j) (n j) j.2
    rw [hij.2, hij.1, h2, hn2, hn2] at h1
    exact Subtype.ext h1.symm
  have e1 : ∑' j, ENNReal.ofReal (w x (b j)) = ∑' j : {j | 1 ≤ b j}, ENNReal.ofReal (w x (b j)) := by
    rw [tsum_subtype {j | 1 ≤ b j} fun j => ENNReal.ofReal (w x (b j))]
    refine tsum_congr fun j => ?_
    by_cases h : 1 ≤ b j
    · rw [indicator_of_mem (show j ∈ {j | 1 ≤ b j} from h)]
    · rw [indicator_of_notMem (show j ∉ {j | 1 ≤ b j} from h), show b j = 0 by omega]; simp
  rw [e1, ser_eq]
  refine le_trans (ENNReal.tsum_le_tsum fun j => ?_) (ENNReal.tsum_comp_le_tsum_of_injective hinj _)
  have : ((b j, ⌊(b j : ℝ) * Real.log (n j)⌋₊) : ℕ × ℕ) ∈ Occ f := ⟨j.2, n j, hn1 j, hn3 j, rfl⟩
  dsimp only
  rw [ite_eq_left this]

lemma summable_iff_lt_top {g : ℕ → ℝ} (h : ∀ n, 0 ≤ g n) :
    Summable g ↔ ∑' n, ENNReal.ofReal (g n) < ⊤ := by
  refine ⟨fun hs => lt_top_iff_ne_top.2 hs.tsum_ofReal_ne_top, fun ht => ?_⟩
  have := ENNReal.summable_toReal ht.ne
  exact this.congr fun n => ENNReal.toReal_ofReal (h n)

/-- The series test holds at every tolerance when the block series converge. -/
lemma blocks_good {f : ℕ → ℕ} (h : ∀ c > 0, Summable fun j => Real.exp (-(c * blockMin f j))) :
    (∀ᶠ n in atTop, 1 ≤ f n) ∧ ∀ x, 0 < x → x < 1 → ser f x < ⊤ := by
  constructor
  · have h1 := (h 1 one_pos).tendsto_atTop_zero.eventually (gt_mem_nhds (one_pos))
    obtain ⟨J, hJ⟩ := eventually_atTop.1 h1
    have h2 : Tendsto (fun n : ℕ => ⌊Real.log n⌋₊) atTop atTop :=
      tendsto_nat_floor_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [h2.eventually_ge_atTop J, eventually_ge_atTop 1] with n hn hn1
    have h3 := hJ _ hn
    have h4 := blockMin_le f hn1
    by_contra hc
    have : blockMin f ⌊Real.log n⌋₊ = 0 := by omega
    rw [this] at h3; simp at h3
  · intro x h0 h1
    obtain ⟨C, hC, hle⟩ := ser_le_blocks h0 h1
    refine (hle f).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_)
    exact (summable_iff_lt_top fun j => (Real.exp_pos _).le).1 (h _ (half_pos (rate_pos h0 h1)))

/-- The test fails at some tolerance when a block series diverges. -/
lemma blocks_bad {f : ℕ → ℕ} {c : ℝ} (hc : 0 < c)
    (h : ¬ Summable fun j => Real.exp (-(c * blockMin f j))) (hf : ∀ᶠ n in atTop, 1 ≤ f n) :
    ∃ x, 0 < x ∧ x < 1 ∧ ser f x = ⊤ := by
  obtain ⟨x, h0, h1, hx⟩ := exists_rate_lt hc
  refine ⟨x, h0, h1, ?_⟩
  by_contra hne
  have h2 := (blocks_le_ser f x).trans_lt (lt_top_iff_ne_top.2 hne)
  have hnn : ∀ j, 0 ≤ w x (blockMin f j) := fun j => by unfold w; positivity
  have h3 := (summable_iff_lt_top hnn).2 h2
  obtain ⟨M, hM⟩ := eventually_atTop.1 hf
  have h4 : ∀ᶠ j in atTop, 1 ≤ blockMin f j := by
    filter_upwards [eventually_ge_atTop M] with j hj
    obtain ⟨n, hn, hnj, hfn⟩ := blockMin_spec f j
    rw [← hfn]; refine hM n (hj.trans ?_)
    have h5 := (block_iff.2 hnj).1
    have hnp : (0 : ℝ) < n := by exact_mod_cast hn
    have h6 := Real.log_le_sub_one_of_pos hnp
    have : (j : ℝ) ≤ n := by linarith
    exact_mod_cast this
  refine h (Summable.of_norm_bounded_eventually_nat (h3.mul_left (1 / (c - rate x))) ?_)
  filter_upwards [h4] with j hj
  set b := blockMin f j
  have hb1 : (1 : ℝ) ≤ b := by exact_mod_cast hj
  have hd : 0 < c - rate x := by linarith
  rw [Real.norm_of_nonneg (Real.exp_pos _).le]
  have h5 : Real.exp (-((c - rate x) * b)) ≤ 1 / (c - rate x) * (√(b : ℝ))⁻¹ := by
    have h6 : (c - rate x) * b ≤ Real.exp ((c - rate x) * b) := by
      linarith [Real.add_one_le_exp ((c - rate x) * b)]
    have h7 : √(b : ℝ) ≤ b := by
      rw [Real.sqrt_le_left (by linarith)]; nlinarith
    have h8 : 0 < √(b : ℝ) := Real.sqrt_pos.2 (by linarith)
    rw [Real.exp_neg, one_div, ← mul_inv]
    refine inv_anti₀ (by positivity) (le_trans ?_ h6)
    gcongr
  calc Real.exp (-(c * b)) = Real.exp (-((c - rate x) * b)) * Real.exp (-(b * rate x)) := by
        rw [← Real.exp_add]; congr 1; ring
    _ ≤ 1 / (c - rate x) * (√(b : ℝ))⁻¹ * Real.exp (-(b * rate x)) := by gcongr
    _ = _ := by rw [w]; ring

end ExcursionCoverage
