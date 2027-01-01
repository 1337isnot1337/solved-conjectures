import Conjectures.PlanarShortWindows.Joint
import Conjectures.PlanarShortWindows.Occupation
import Conjectures.PlanarShortWindows.Limit
import Mathlib.Analysis.SpecificLimits.Normed

/-! # The range of a planar walk

The estimate of Dvoretzky and Erdős `R ~ π m / log m`, with uniform bounds for all moments, and the
expected sums over pairs of visited sites. -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- The site at time `i` is new. -/
def New (i : ℕ) (ω : Steps) : Prop := ∀ j < i, pos ω j ≠ pos ω i

lemma dep_new (i : ℕ) : Dep i (New i) := by
  intro ω ω' h
  have e : ∀ l ≤ i, pos ω l = pos ω' l := fun l hl => (dep_pos l).mono hl ω ω' h
  exact propext (forall₂_congr fun j hj => by rw [e j hj.le, e i le_rfl])

lemma Pr_new (i : ℕ) : Pr {ω | New i ω} = bb i := by
  have hd : Dep i fun ω => ∀ j, 1 ≤ j → j ≤ i → pos ω j ≠ 0 := by
    intro ω ω' h
    exact propext (forall₃_congr fun j _ hj => by
      rw [show pos ω j = pos ω' j from (dep_pos j).mono hj ω ω' h])
  rw [bb, ← Pr_rev i hd.measurableSet]
  congr 1; ext ω
  simp only [mem_ofPred_eq, mem_preimage]
  constructor
  · intro h j h1 h2
    rw [pos_rev h2, sub_ne_zero]; exact h (i - j) (by omega)
  · intro h j hj
    have := h (i - j) (by omega) (by omega)
    rw [pos_rev (by omega), sub_ne_zero, show i - (i - j) = j by omega] at this; exact this

open Classical in
lemma card_rng (m : ℕ) (ω : Steps) : ((rng m ω).card : ℝ) =
    ∑ i ∈ Finset.range (m + 1), {ω | New i ω}.indicator (fun _ => (1 : ℝ)) ω := by
  induction m with
  | zero => simp [rng, New]
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih]
    have e : rng (m + 1) ω = insert (pos ω (m + 1)) (rng m ω) := by
      rw [rng, Finset.range_add_one, Finset.image_insert]; rfl
    rw [e]
    by_cases h : New (m + 1) ω
    · rw [Finset.card_insert_of_notMem, indicator_of_mem (by exact h)]
      · push_cast; rfl
      · intro h1; obtain ⟨j, hj, h2⟩ := mem_rng.1 h1; exact h j (by omega) h2
    · rw [Finset.insert_eq_of_mem, indicator_of_notMem (by exact h), add_zero]
      unfold New at h; push Not at h
      obtain ⟨j, hj, h2⟩ := h
      exact mem_rng.2 ⟨j, by omega, h2⟩

/-- The expected range. -/
noncomputable def ER (m : ℕ) : ℝ := ∫ η, ((rng m η).card : ℝ) ∂W

lemma ER_eq (m : ℕ) : ER m = ∑ i ∈ Finset.range (m + 1), bb i := by
  simp only [ER, card_rng]
  rw [integral_finsetSum _ fun i _ => (integrable_const 1).indicator (dep_new i).measurableSet]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Pr_new, Pr_eq_integral (dep_new i).measurableSet]

lemma Pr_new_pair {i j : ℕ} (h : i ≤ j) : Pr {ω | New i ω ∧ New j ω} ≤ bb i * bb (j - i) := by
  rw [← Pr_new i, ← Pr_new (j - i), ← Pr_indep (D := {ω | New i ω}) (dep_new i) (dep_new (j - i)).measurableSet]
  refine Pr_mono fun ω hω => ⟨hω.1, fun k hk => ?_⟩
  have h1 := hω.2 (i + k) (by omega)
  have h2 : pos ω j = pos ω i + pos (shift i ω) (j - i) := by rw [← pos_shift]; congr 1; omega
  rw [pos_shift, h2] at h1
  exact fun h3 => h1 (by rw [h3])

lemma bb_split {q : ℕ} (i k : ℕ) :
    bb i * bb k ≤ bb q ^ 2 + (if i < q then 1 else 0) + if k < q then 1 else 0 := by
  have h1 := bb_nonneg i; have h2 := bb_nonneg k
  have h3 := bb_le_one i; have h4 := bb_le_one k
  have h5 := sq_nonneg (bb q)
  by_cases hi : i < q
  · rw [ite_eq_left hi]; split_ifs <;> nlinarith
  · by_cases hk : k < q
    · rw [ite_eq_left hk, ite_eq_right hi]; nlinarith
    · rw [ite_eq_right hi, ite_eq_right hk, add_zero, add_zero, sq]
      exact mul_le_mul (bb_anti (not_lt.1 hi)) (bb_anti (not_lt.1 hk)) h2 (bb_nonneg _)

/-- The second moment of the range. -/
lemma ER2_le (m q : ℕ) :
    ∫ η, ((rng m η).card : ℝ) ^ 2 ∂W ≤ bb q ^ 2 * ((m + 1) * (m + 2)) + 4 * q * (m + 1) := by
  classical
  have hm : ∀ i j, MeasurableSet {ω | New i ω ∧ New j ω} := fun i j =>
    (dep_new i).measurableSet.inter (dep_new j).measurableSet
  have e : ∀ η, ((rng m η).card : ℝ) ^ 2 = ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1),
      {ω | New i ω ∧ New j ω}.indicator (fun _ => (1 : ℝ)) η := by
    intro η
    rw [card_rng, sq, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    by_cases hi : New i η <;> by_cases hj : New j η <;> simp [hi, hj]
  simp only [e]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ => (integrable_const 1).indicator (hm i j)]
  have e2 : ∀ i ∈ Finset.range (m + 1), ∫ η, ∑ j ∈ Finset.range (m + 1),
      {ω | New i ω ∧ New j ω}.indicator (fun _ => (1 : ℝ)) η ∂W =
      ∑ j ∈ Finset.range (m + 1), Pr {ω | New i ω ∧ New j ω} := by
    intro i _
    rw [integral_finsetSum _ fun j _ => (integrable_const 1).indicator (hm i j)]
    exact Finset.sum_congr rfl fun j _ => (Pr_eq_integral (hm i j)).symm
  rw [Finset.sum_congr rfl e2]
  let f : ℕ → ℕ → ℝ := fun i j => if i ≤ j then bb q ^ 2 + (if i < q then 1 else 0) + (if j - i < q then 1 else 0) else 0
  have hf0 : ∀ i j, 0 ≤ f i j := by
    intro i j; simp only [f]; have := sq_nonneg (bb q); split_ifs <;> linarith
  have h1 : ∀ i j, Pr {ω | New i ω ∧ New j ω} ≤ f i j + f j i := by
    intro i j
    rcases le_total i j with h | h
    · have h2 := (Pr_new_pair h).trans (bb_split (q := q) i (j - i))
      have h3 : f i j = bb q ^ 2 + (if i < q then 1 else 0) + (if j - i < q then 1 else 0) := ite_eq_left h
      rw [← h3] at h2; linarith [hf0 j i]
    · have h2 := (Pr_new_pair h).trans (bb_split (q := q) j (i - j))
      have h3 : f j i = bb q ^ 2 + (if j < q then 1 else 0) + (if i - j < q then 1 else 0) := ite_eq_left h
      rw [← h3] at h2
      have h4 : {ω | New i ω ∧ New j ω} = {ω | New j ω ∧ New i ω} := by ext; simp [and_comm]
      rw [h4]; linarith [hf0 i j]
  have h2 : ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), f i j ≤
      bb q ^ 2 * ((m + 1) * (m + 2) / 2) + 2 * q * (m + 1) := by
    rw [Finset.sum_comm]
    have h3 : ∀ j ∈ Finset.range (m + 1), ∑ i ∈ Finset.range (m + 1), f i j ≤
        bb q ^ 2 * (j + 1) + 2 * q := by
      intro j hj
      have hj' := Finset.mem_range.1 hj
      have h4 : ∑ i ∈ Finset.range (m + 1), f i j = ∑ i ∈ Finset.range (j + 1),
          (bb q ^ 2 + (if i < q then 1 else 0) + (if j - i < q then 1 else 0)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext i; simp only [Finset.mem_filter, Finset.mem_range]; omega
      rw [h4, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
        nsmul_eq_mul, Finset.sum_boole, Finset.sum_boole]
      have h5 : ((Finset.range (j + 1)).filter (· < q)).card ≤ q := by
        calc _ ≤ (Finset.range q).card := Finset.card_le_card fun i hi => by
              simp only [Finset.mem_filter, Finset.mem_range] at hi ⊢; exact hi.2
          _ = q := Finset.card_range q
      have h6 : ((Finset.range (j + 1)).filter (fun i => j - i < q)).card ≤ q := by
        calc _ ≤ (Finset.range q).card := by
              refine Finset.card_le_card_of_injOn (fun i => j - i) ?_ ?_
              · intro i hi; simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq, Finset.coe_range, mem_Iio] at hi ⊢; exact hi.2
              · intro a ha b hb hab
                simp only [Finset.coe_filter, Finset.mem_range, mem_ofPred_eq] at ha hb hab; omega
          _ = q := Finset.card_range q
      have h5' : (((Finset.range (j + 1)).filter (· < q)).card : ℝ) ≤ q := by exact_mod_cast h5
      have h6' : (((Finset.range (j + 1)).filter (fun i => j - i < q)).card : ℝ) ≤ q := by exact_mod_cast h6
      push_cast; linarith
    refine (Finset.sum_le_sum h3).trans (le_of_eq ?_)
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have h7 : ∀ M : ℕ, ∑ j ∈ Finset.range (M + 1), ((j : ℝ) + 1) = (M + 1) * (M + 2) / 2 := by
      intro M
      induction M with
      | zero => simp
      | succ M ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
    rw [h7]; push_cast; ring
  calc ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), Pr {ω | New i ω ∧ New j ω}
      ≤ ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), (f i j + f j i) :=
        Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => h1 i j
    _ = 2 * ∑ i ∈ Finset.range (m + 1), ∑ j ∈ Finset.range (m + 1), f i j := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun i j => f j i)]; ring
    _ ≤ _ := by linarith

/-! ### Submultiplicative tails -/

lemma rng_split (m k : ℕ) (ω : Steps) :
    (rng m ω).card ≤ (rng k ω).card + (rng m (shift k ω)).card := by
  have : rng m ω ⊆ rng k ω ∪ (rng m (shift k ω)).image (pos ω k + ·) := by
    intro y hy
    obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy
    rcases le_total j k with h1 | h1
    · exact Finset.mem_union_left _ (mem_rng.2 ⟨j, h1, rfl⟩)
    · refine Finset.mem_union_right _ (Finset.mem_image.2 ⟨pos (shift k ω) (j - k), mem_rng.2 ⟨j - k, by omega, rfl⟩, ?_⟩)
      rw [← pos_shift]; congr 1; omega
  exact (Finset.card_le_card this).trans ((Finset.card_union_le _ _).trans
    (Nat.add_le_add_left Finset.card_image_le _))

lemma card_rng_succ (k : ℕ) (ω : Steps) : (rng (k + 1) ω).card ≤ (rng k ω).card + 1 := by
  have e : rng (k + 1) ω = insert (pos ω (k + 1)) (rng k ω) := by
    rw [rng, Finset.range_add_one, Finset.image_insert]; rfl
  rw [e]; exact Finset.card_insert_le _ _

lemma tail_mul (m a b : ℕ) (ha : 1 ≤ a) :
    Pr {η | a + b ≤ (rng m η).card} ≤ Pr {η | a ≤ (rng m η).card} * Pr {η | b ≤ (rng m η).card} := by
  let D : ℕ → Set Steps := fun k => {ω | k ≤ m ∧ (rng k ω).card = a ∧ ∀ l < k, (rng l ω).card < a}
  have hD : ∀ k, Dep k (· ∈ D k) := by
    intro k ω ω' h
    have e : ∀ l ≤ k, rng l ω = rng l ω' := fun l hl => (dep_rng l).mono hl ω ω' h
    exact propext (and_congr Iff.rfl (and_congr (by rw [e k le_rfl]) (forall₂_congr fun l hl => by rw [e l hl.le])))
  have h1 := restart_le (D := D) (Q := fun _ _ => {η | b ≤ (rng m η).card}) (ε := Pr {η | b ≤ (rng m η).card})
    hD (fun _ _ _ _ => rfl) (fun _ _ => meas_rng m (fun V => b ≤ V.card))
    (fun i j hij => Set.disjoint_left.2 fun ω hi hj => by
      rcases lt_or_gt_of_ne hij with h | h
      · have := hj.2.2 i h; have := hi.2.1; omega
      · have := hi.2.2 j h; have := hj.2.1; omega) (fun _ _ _ => le_rfl)
  have h2 : Pr (⋃ k, D k) ≤ Pr {η | a ≤ (rng m η).card} := by
    refine Pr_mono (iUnion_subset fun k ω hω => ?_)
    have : (rng k ω).card ≤ (rng m ω).card :=
      Finset.card_le_card (Finset.image_subset_image (Finset.range_mono (by have := hω.1; omega)))
    change a ≤ _; have := hω.2.1; omega
  rw [mul_comm]
  refine le_trans (Pr_mono ?_) (h1.trans (mul_le_mul_of_nonneg_left h2 (Pr_nonneg _)))
  intro ω hω
  have hω' : a + b ≤ (rng m ω).card := hω
  classical
  have hex : ∃ k, a ≤ (rng k ω).card := ⟨m, by omega⟩
  have hf := Nat.find_spec hex
  have hle : Nat.find hex ≤ m := Nat.find_min' hex (by omega)
  have hlt : ∀ l < Nat.find hex, (rng l ω).card < a := fun l hl => not_le.1 (Nat.find_min hex hl)
  have heq : (rng (Nat.find hex) ω).card = a := by
    refine le_antisymm ?_ hf
    rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | h0
    · rw [h0]; simpa [rng] using ha
    · have h3 := hlt (Nat.find hex - 1) (by omega)
      have h4 := card_rng_succ (Nat.find hex - 1) ω
      rw [Nat.sub_add_cancel h0] at h4; omega
  refine ⟨Nat.find hex, ⟨hle, heq, hlt⟩, ?_⟩
  have := rng_split m (Nat.find hex) ω
  change b ≤ _; omega

lemma tail_pow (m a : ℕ) (ha : 1 ≤ a) (j : ℕ) :
    Pr {η | j * a ≤ (rng m η).card} ≤ Pr {η | a ≤ (rng m η).card} ^ j := by
  generalize hp : Pr {η | a ≤ (rng m η).card} = p
  have hp0 : 0 ≤ p := hp ▸ Pr_nonneg _
  have key : ∀ b, Pr {η | a + b ≤ (rng m η).card} ≤ p * Pr {η | b ≤ (rng m η).card} := fun b => by
    rw [← hp]; exact tail_mul m a b ha
  clear hp
  induction j with
  | zero => rw [pow_zero]; exact Pr_le_one _
  | succ j ih =>
    have e : (j + 1) * a = a + j * a := by ring
    rw [e, pow_succ']
    exact (key (j * a)).trans (mul_le_mul_of_nonneg_left ih hp0)

/-- All moments of the range on the scale of its mean. -/
lemma moment_bound (q : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ m a : ℕ, 1 ≤ a → Pr {η | a ≤ (rng m η).card} ≤ 1 / 2 →
    ∫ η, ((rng m η).card : ℝ) ^ q ∂W ≤ C * (a : ℝ) ^ q := by
  have hs : Summable fun j : ℕ => ((j : ℝ) + 1) ^ q * (1 / 2) ^ j := by
    have h0 : Summable fun n : ℕ => (n : ℝ) ^ q * (1 / 2 : ℝ) ^ n :=
      summable_pow_mul_geometric_of_norm_lt_one q (by norm_num)
    have h1 : Summable fun n : ℕ => ((n + 1 : ℕ) : ℝ) ^ q * (1 / 2 : ℝ) ^ (n + 1) :=
      (summable_nat_add_iff (f := fun n : ℕ => (n : ℝ) ^ q * (1 / 2 : ℝ) ^ n) 1).2 h0
    refine (h1.mul_left 2).congr fun j => ?_
    have e1 : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; rfl
    have e2 : (1 / 2 : ℝ) ^ (j + 1) = (1 / 2) ^ j * (1 / 2) := pow_succ _ _
    rw [e1, e2]; ring
  refine ⟨∑' j : ℕ, ((j : ℝ) + 1) ^ q * (1 / 2) ^ j, tsum_nonneg fun j => by positivity, fun m a ha hP => ?_⟩
  have hm : ∀ j, MeasurableSet {η | j * a ≤ (rng m η).card} := fun j => meas_rng m fun V => j * a ≤ V.card
  have ha0 : (0 : ℝ) < a := by exact_mod_cast ha
  have h1 : ∀ η, ((rng m η).card : ℝ) ^ q ≤ ∑ j ∈ Finset.range (m + 2),
      (((j : ℝ) + 1) * a) ^ q * {η | j * a ≤ (rng m η).card}.indicator (fun _ => (1 : ℝ)) η := by
    intro η
    set N := (rng m η).card / a with hN
    have hN1 : N * a ≤ (rng m η).card := Nat.div_mul_le_self _ _
    have hN2 : N < m + 2 := by
      have h2 := card_rng_le m η
      have h3 : N ≤ (rng m η).card := Nat.div_le_self _ _
      omega
    have hN3 : (rng m η).card ≤ (N + 1) * a := by
      have := Nat.lt_div_mul_add (a := (rng m η).card) ha
      rw [add_mul, one_mul]; exact this.le
    have hN3' : ((rng m η).card : ℝ) ≤ ((N : ℝ) + 1) * a := by exact_mod_cast hN3
    refine le_trans ?_ (Finset.single_le_sum (f := fun j : ℕ => (((j : ℝ) + 1) * a) ^ q *
      {η | j * a ≤ (rng m η).card}.indicator (fun _ => (1 : ℝ)) η) (fun j _ => ?_) (Finset.mem_range.2 hN2))
    · rw [indicator_of_mem (by exact hN1), mul_one]
      exact pow_le_pow_left₀ (Nat.cast_nonneg _) hN3' q
    · exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
  have hint : ∀ j ∈ Finset.range (m + 2), Integrable (fun η => (((j : ℝ) + 1) * a) ^ q *
      {η | j * a ≤ (rng m η).card}.indicator (fun _ => (1 : ℝ)) η) W := fun j _ =>
    ((integrable_const 1).indicator (hm j)).const_mul _
  refine (integral_mono (int_rng m fun V => (V.card : ℝ) ^ q) (integrable_finsetSum _ hint) h1).trans ?_
  rw [integral_finsetSum _ hint]
  have h2 : ∀ j ∈ Finset.range (m + 2), ∫ η, (((j : ℝ) + 1) * a) ^ q *
      {η | j * a ≤ (rng m η).card}.indicator (fun _ => (1 : ℝ)) η ∂W ≤
      (((j : ℝ) + 1) ^ q * (1 / 2) ^ j) * (a : ℝ) ^ q := by
    intro j _
    rw [integral_const_mul, ← Pr_eq_integral (hm j), mul_pow]
    have := (tail_pow m a ha j).trans (pow_le_pow_left₀ (Pr_nonneg _) hP j)
    calc _ ≤ ((j : ℝ) + 1) ^ q * (a : ℝ) ^ q * (1 / 2) ^ j := by gcongr
      _ = _ := by ring
  refine (Finset.sum_le_sum h2).trans ?_
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (hs.sum_le_tsum _ fun j _ => by positivity) (by positivity)

end PlanarShortWindows
