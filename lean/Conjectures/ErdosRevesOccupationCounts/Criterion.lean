import Conjectures.ErdosRevesOccupationCounts.Model
import Conjectures.ErdosRevesOccupationCounts.Frequency

/-! # The block test of CRITERION.md

Blocks are `I_j = [B_j, B_{j+1})` with `B_j = 2^{2^j}`. A *block test* is an event determined by the
list of histograms `((f_k(n))_{k ≥ 1})_{n ∈ I_j}`. For a set `T` of observation times and targets
`r(n)`, the two tests of CRITERION §1 are

* `X^≥_j(m)`: some `n ∈ T ∩ I_j` has `f_{r(n)}(n) ≥ m`;
* `X^≤_j(m)`: some `n ∈ T ∩ I_j` has `f_{r(n)}(n) ≤ m`.

Proved unconditionally here: blocks partition `{2, 3, …}`; a condition holds at infinitely many
times exactly when it holds in infinitely many blocks; every block test is an event of the first
`B_{j+1}` signs whose probability is the word fraction `p_j` of CRITERION §1; the convergent half of
the block frequency theorem (first Borel–Cantelli lemma), and its consequence for the thresholds.

The variance estimate (1) of CRITERION §§2–3 is **not** formalized. It is recorded as the
proposition `CriterionVarianceBound`; the divergent half of the block frequency theorem and the
exact threshold formulas for the unscaled `limsup` and `liminf` are proved from it. -/

open MeasureTheory ProbabilityTheory Filter Finset
open scoped Topology

namespace ErdosRevesOccupationCounts

/-- `B_j = 2^{2^j}`. -/
def blockStart (j : ℕ) : ℕ := 2 ^ 2 ^ j

/-- The block `I_j = [B_j, B_{j+1}) ∩ ℤ`. -/
def block (j : ℕ) : Finset ℕ := Ico (blockStart j) (blockStart (j + 1))

lemma blockStart_strictMono : StrictMono blockStart := fun a b h =>
  Nat.pow_lt_pow_right (by norm_num) (Nat.pow_lt_pow_right (by norm_num) h)

lemma le_blockStart (j : ℕ) : j ≤ blockStart j :=
  (Nat.lt_two_pow_self).le.trans (Nat.lt_two_pow_self).le

/-- The first blocks are `{2, 3}` and `{4, …, 15}`. -/
example : block 0 = {2, 3} ∧ block 1 = Ico 4 16 := by decide

/-- Every time `n ≥ 2` lies in a block. -/
lemma exists_mem_block {n : ℕ} (hn : 2 ≤ n) : ∃ j, n ∈ block j := by
  classical
  have hex : ∃ j, n < blockStart (j + 1) := ⟨n, (le_blockStart (n + 1)).trans_lt' (by omega)⟩
  refine ⟨Nat.find hex, mem_Ico.2 ⟨?_, Nat.find_spec hex⟩⟩
  rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
  · rw [h0]; simpa [blockStart] using hn
  · have := Nat.find_min hex (show Nat.find hex - 1 < Nat.find hex by omega)
    rw [Nat.sub_add_cancel hpos, not_lt] at this
    exact this

/-- The blocks are disjoint. -/
lemma block_unique {n j j' : ℕ} (h : n ∈ block j) (h' : n ∈ block j') : j = j' := by
  simp only [block, mem_Ico] at h h'
  by_contra hne
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · have := blockStart_strictMono.monotone (show j + 1 ≤ j' by omega); omega
  · have := blockStart_strictMono.monotone (show j' + 1 ≤ j by omega); omega

/-- A condition holds at infinitely many times exactly when infinitely many blocks contain a time at
which it holds (CRITERION §1, "a threshold occurs infinitely often exactly when …"). -/
theorem frequently_iff_blocks (Pr : ℕ → Prop) :
    (∃ᶠ n in atTop, Pr n) ↔ ∃ᶠ j in atTop, ∃ n ∈ block j, Pr n := by
  simp only [frequently_atTop]
  constructor
  · intro h J
    obtain ⟨n, hn, hP⟩ := h (max (blockStart J) 2)
    obtain ⟨j, hj⟩ := exists_mem_block (le_of_max_le_right hn)
    refine ⟨j, ?_, n, hj, hP⟩
    by_contra hlt
    rw [not_le] at hlt
    have h1 := blockStart_strictMono.monotone (show j + 1 ≤ J by omega)
    simp only [block, mem_Ico] at hj
    have := le_of_max_le_left hn
    omega
  · intro h N
    obtain ⟨j, hj, n, hn, hP⟩ := h N
    refine ⟨n, ?_, hP⟩
    simp only [block, mem_Ico] at hn
    exact hj.trans ((le_blockStart j).trans hn.1)

/-! ## Block tests -/

/-- Two paths have the same histograms `(f_k(n))_{k}` at all times `n ∈ I_j`. -/
def HistogramsAgree (j : ℕ) (ω ω' : Steps) : Prop := ∀ n ∈ block j, ∀ k, f ω k n = f ω' k n

/-- A deterministic yes-or-no test of the list of histograms in block `j`. -/
def IsBlockTest (j : ℕ) (X : Set Steps) : Prop :=
  ∀ ω ω', HistogramsAgree j ω ω' → (ω ∈ X ↔ ω' ∈ X)

/-- A block test uses only the first `B_{j+1}` signs. -/
lemma IsBlockTest.dependsOn {j : ℕ} {X : Set Steps} (hX : IsBlockTest j X) :
    DependsOn (blockStart (j + 1)) (· ∈ X) := by
  intro ω ω' h
  refine hX ω ω' fun n hn k => f_congr (fun i hi => h i ?_) k
  simp only [block, mem_Ico] at hn
  omega

lemma IsBlockTest.measurableSet {j : ℕ} {X : Set Steps} (hX : IsBlockTest j X) : MeasurableSet X :=
  measurableSet_of_dependsOn hX.dependsOn

/-- **CRITERION §1**: `p_j = 𝔼 X_j` is the fraction of the `2^{B_{j+1}}` words of signs whose walk
passes the test. -/
theorem blockP_eq_count {X : ℕ → Set Steps} (hX : ∀ j, IsBlockTest j (X j)) (j : ℕ)
    [DecidablePred (· ∈ X j)] :
    blockP W X j = ((univ.filter fun w : Fin (blockStart (j + 1)) → Bool => ext w ∈ X j).card : ℝ) /
      2 ^ blockStart (j + 1) :=
  W_real_eq_count (hX j).dependsOn

/-- **Block frequency theorem, convergent half** (no variance estimate is needed). -/
theorem block_test_summable {X : ℕ → Set Steps} (h : Summable (blockP W X)) :
    ∀ᵐ ω ∂W, ∀ᶠ j in atTop, ω ∉ X j :=
  block_frequency_summable h

/-- **The variance estimate (1) of CRITERION §§2–3**, in the weaker form `Var N_J ≤ C(1 + A_J)`
obtained in §3: one absolute constant works for every choice of block tests. This is the part of
CRITERION.md that is *not* formalized; it is used only as an explicit hypothesis. -/
def CriterionVarianceBound : Prop :=
  ∃ C : ℝ, ∀ X : ℕ → Set Steps, (∀ j, IsBlockTest j (X j)) →
    ∀ J, variance (blockN X J) W ≤ C * (1 + blockA W X J)

/-- **Block frequency theorem (CRITERION §1)**, from the variance estimate of §§2–3. -/
theorem block_frequency_theorem (hV : CriterionVarianceBound) {X : ℕ → Set Steps}
    (hX : ∀ j, IsBlockTest j (X j)) :
    (Summable (blockP W X) → ∀ᵐ ω ∂W, ∀ᶠ j in atTop, ω ∉ X j) ∧
    (¬ Summable (blockP W X) →
      ∀ᵐ ω ∂W, Tendsto (fun J => blockN X J ω / blockA W X J) atTop (𝓝 1)) := by
  obtain ⟨C, hC⟩ := hV
  exact block_frequency (fun j => (hX j).measurableSet) C (hC X hX)

/-- On divergence, infinitely many blocks succeed. -/
lemma frequently_of_not_summable (hV : CriterionVarianceBound) {X : ℕ → Set Steps}
    (hX : ∀ j, IsBlockTest j (X j)) (hdiv : ¬ Summable (blockP W X)) :
    ∀ᵐ ω ∂W, ∃ᶠ j in atTop, ω ∈ X j := by
  filter_upwards [(block_frequency_theorem hV hX).2 hdiv] with ω hω
  have hA : Tendsto (blockA W X) atTop atTop :=
    ((not_summable_iff_tendsto_nat_atTop_of_nonneg fun j => blockP_nonneg j).1 hdiv).comp
      (tendsto_add_atTop_nat 1)
  have hN : Tendsto (fun J => blockN X J ω) atTop atTop := by
    have := hω.pos_mul_atTop one_pos hA
    refine this.congr' ?_
    filter_upwards [hA.eventually_gt_atTop 0] with J hJ
    exact div_mul_cancel₀ _ hJ.ne'
  by_contra hfin
  rw [not_frequently] at hfin
  obtain ⟨J0, hJ0⟩ := eventually_atTop.1 hfin
  have hbound : ∀ J, blockN X J ω ≤ J0 := by
    intro J
    calc blockN X J ω ≤ ∑ j ∈ range (J + 1), (if j < J0 then (1 : ℝ) else 0) := by
          refine sum_le_sum fun j _ => ?_
          split_ifs with h
          · exact indicator_one_le _ ω
          · rw [Set.indicator_of_notMem (hJ0 j (by omega))]
      _ ≤ ∑ j ∈ range J0, (1 : ℝ) := by
          rw [← sum_filter]
          refine (sum_le_sum_of_subset_of_nonneg (fun j hj => ?_) fun _ _ _ => zero_le_one)
          simp only [mem_filter] at hj; exact mem_range.2 hj.2
      _ = J0 := by simp
  obtain ⟨J, hJ⟩ := (hN.eventually_gt_atTop (J0 : ℝ)).exists
  exact absurd (hbound J) (not_le.2 hJ)

/-! ## The unscaled upper and lower limits along observation times -/

/-- The test `X^≥_j(m)`: some observation `n ∈ T ∩ I_j` has `f_{r(n)}(n) ≥ m`. -/
def testGe (T : Set ℕ) (r : ℕ → ℕ) (m : ℕ) (j : ℕ) : Set Steps :=
  {ω | ∃ n ∈ block j, n ∈ T ∧ m ≤ f ω (r n) n}

/-- The test `X^≤_j(m)`: some observation `n ∈ T ∩ I_j` has `f_{r(n)}(n) ≤ m`. -/
def testLe (T : Set ℕ) (r : ℕ → ℕ) (m : ℕ) (j : ℕ) : Set Steps :=
  {ω | ∃ n ∈ block j, n ∈ T ∧ f ω (r n) n ≤ m}

lemma testGe_isBlockTest (T : Set ℕ) (r : ℕ → ℕ) (m j : ℕ) : IsBlockTest j (testGe T r m j) := by
  intro ω ω' h
  simp only [testGe, Set.mem_ofPred_eq]
  exact exists_congr fun n => and_congr_right fun hn => by rw [h n hn]

lemma testLe_isBlockTest (T : Set ℕ) (r : ℕ → ℕ) (m j : ℕ) : IsBlockTest j (testLe T r m j) := by
  intro ω ω' h
  simp only [testLe, Set.mem_ofPred_eq]
  exact exists_congr fun n => and_congr_right fun hn => by rw [h n hn]

/-- Infinitely many successful blocks is the same as infinitely many successful observations. -/
lemma frequently_testGe_iff (T : Set ℕ) (r : ℕ → ℕ) (m : ℕ) (ω : Steps) :
    (∃ᶠ j in atTop, ω ∈ testGe T r m j) ↔ ∃ᶠ n in atTop, n ∈ T ∧ m ≤ f ω (r n) n :=
  (frequently_iff_blocks _).symm

lemma frequently_testLe_iff (T : Set ℕ) (r : ℕ → ℕ) (m : ℕ) (ω : Steps) :
    (∃ᶠ j in atTop, ω ∈ testLe T r m j) ↔ ∃ᶠ n in atTop, n ∈ T ∧ f ω (r n) n ≤ m :=
  (frequently_iff_blocks _).symm

/-- A convergent series forces the count below the threshold at all late observations
(unconditional). -/
theorem eventually_lt_of_summable (T : Set ℕ) (r : ℕ → ℕ) (m : ℕ)
    (h : Summable (blockP W (testGe T r m))) :
    ∀ᵐ ω ∂W, ∀ᶠ n in atTop, n ∈ T → f ω (r n) n < m := by
  filter_upwards [block_test_summable h] with ω hω
  have : ¬ ∃ᶠ n in atTop, n ∈ T ∧ m ≤ f ω (r n) n := by
    rw [← frequently_testGe_iff, not_frequently]; exact hω
  rw [not_frequently] at this
  exact this.mono fun n hn hT => not_le.1 fun h => hn ⟨hT, h⟩

/-- **The limsup threshold formula (CRITERION §1)**, from the variance estimate: almost surely, for
every integer `m`, `f_{r(n)}(n) ≥ m` at infinitely many observation times exactly when
`∑_j p^≥_j(m) = ∞`. Since the counts are integers, this is the displayed formula
`limsup_{n ∈ T} F_n = sup({0} ∪ {m ≥ 1 : ∑_j p^≥_j(m) = ∞})`. -/
theorem limsup_criterion (hV : CriterionVarianceBound) (T : Set ℕ) (r : ℕ → ℕ) :
    ∀ᵐ ω ∂W, ∀ m : ℕ,
      (∃ᶠ n in atTop, n ∈ T ∧ m ≤ f ω (r n) n) ↔ ¬ Summable (blockP W (testGe T r m)) := by
  rw [ae_all_iff]
  intro m
  by_cases hs : Summable (blockP W (testGe T r m))
  · filter_upwards [block_test_summable hs] with ω hω
    rw [← frequently_testGe_iff]
    exact ⟨fun h => absurd hω (not_eventually.2 (h.mono fun _ hj hn => hn hj)),
      fun h => absurd hs h⟩
  · filter_upwards [frequently_of_not_summable hV (testGe_isBlockTest T r m) hs] with ω hω
    rw [← frequently_testGe_iff]
    exact ⟨fun _ => hs, fun _ => hω⟩

/-- **The liminf threshold formula (CRITERION §1)**, from the variance estimate: almost surely, for
every integer `m`, `f_{r(n)}(n) ≤ m` at infinitely many observation times exactly when
`∑_j p^≤_j(m) = ∞`; that is, `liminf_{n ∈ T} F_n = inf {m ≥ 0 : ∑_j p^≤_j(m) = ∞}`. -/
theorem liminf_criterion (hV : CriterionVarianceBound) (T : Set ℕ) (r : ℕ → ℕ) :
    ∀ᵐ ω ∂W, ∀ m : ℕ,
      (∃ᶠ n in atTop, n ∈ T ∧ f ω (r n) n ≤ m) ↔ ¬ Summable (blockP W (testLe T r m)) := by
  rw [ae_all_iff]
  intro m
  by_cases hs : Summable (blockP W (testLe T r m))
  · filter_upwards [block_test_summable hs] with ω hω
    rw [← frequently_testLe_iff]
    exact ⟨fun h => absurd hω (not_eventually.2 (h.mono fun _ hj hn => hn hj)),
      fun h => absurd hs h⟩
  · filter_upwards [frequently_of_not_summable hV (testLe_isBlockTest T r m) hs] with ω hω
    rw [← frequently_testLe_iff]
    exact ⟨fun _ => hs, fun _ => hω⟩

/-- The sequence `r(n) = L_n(0)`, chosen after seeing the path, has `f_{r(n)}(n) ≥ 1` at every
time, so no single event of probability one can give a zero liminf for all sequences at once
(CRITERION §1, BOUNDARY, REVIEW "The order of the quantifiers"). -/
theorem f_localTime_origin_pos (ω : Steps) (n : ℕ) : 1 ≤ f ω (L ω n 0) n := by
  have hL : 1 ≤ L ω n 0 := by
    rw [L]; exact card_pos.2 ⟨0, by simp⟩
  rw [f_eq_card ω hL, Nat.one_le_iff_ne_zero, Ne, card_eq_zero, ← Ne, ← nonempty_iff_ne_empty]
  exact ⟨0, mem_filter.2 ⟨by simp [sites], rfl⟩⟩

end ErdosRevesOccupationCounts
