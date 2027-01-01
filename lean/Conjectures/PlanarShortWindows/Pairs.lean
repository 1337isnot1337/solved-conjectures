import Conjectures.PlanarShortWindows.RangeLimit

/-! # Pairs of visited sites -/

open MeasureTheory Set Filter
open scoped Topology Real

namespace PlanarShortWindows

/-- A box containing every site that can be visited by time `m`. -/
def box (m : ℕ) : Finset Site := Finset.Icc (-(m : ℤ)) m ×ˢ Finset.Icc (-(m : ℤ)) m

lemma pos_box {j m : ℕ} (h : j ≤ m) (ω : Steps) : pos ω j ∈ box m := by
  have key : |(pos ω j).1| ≤ j ∧ |(pos ω j).2| ≤ j := by
    clear h
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pos_succ]
      have h1 : |(vec (ω j)).1| ≤ 1 ∧ |(vec (ω j)).2| ≤ 1 := by
        unfold vec; split_ifs <;> simp
      push_cast
      exact ⟨(abs_add_le _ _).trans (add_le_add ih.1 h1.1), (abs_add_le _ _).trans (add_le_add ih.2 h1.2)⟩
  have h1 := abs_le.1 key.1
  have h2 := abs_le.1 key.2
  have h3 : (j : ℤ) ≤ m := by exact_mod_cast h
  exact Finset.mem_product.2 ⟨Finset.mem_Icc.2 ⟨by linarith, by linarith⟩, Finset.mem_Icc.2 ⟨by linarith, by linarith⟩⟩

lemma rng_box (m : ℕ) (η : Steps) : rng m η ⊆ box m := by
  intro y hy; obtain ⟨j, hj, rfl⟩ := mem_rng.1 hy; exact pos_box hj η

lemma hh_rng (m : ℕ) (y : Site) : hh m y = Pr {η | y ∈ rng m η} := by
  rw [hh]; congr 1; ext η; exact mem_rng.symm

/-- The expected sum of a function over the range. -/
lemma sum_rng (m : ℕ) (f : Site → ℝ) :
    ∫ η, ∑ y ∈ rng m η, f y ∂W = ∑ y ∈ box m, hh m y * f y := by
  classical
  have e : ∀ η, ∑ y ∈ rng m η, f y =
      ∑ y ∈ box m, {η | y ∈ rng m η}.indicator (fun _ => (1 : ℝ)) η * f y := by
    intro η
    rw [← Finset.sum_subset (rng_box m η)]
    · exact Finset.sum_congr rfl fun y hy => by rw [indicator_of_mem (by exact hy), one_mul]
    · intro y _ hy; rw [indicator_of_notMem (by exact hy), zero_mul]
  simp only [e]
  have hm : ∀ y, MeasurableSet {η | y ∈ rng m η} := fun y => meas_rng m fun V => y ∈ V
  rw [integral_finsetSum _ fun y _ => ((integrable_const 1).indicator (hm y)).mul_const _]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [integral_mul_const, ← Pr_eq_integral (hm y), hh_rng]

lemma ER_box (m : ℕ) : ∑ y ∈ box m, hh m y = ER m := by
  have := sum_rng m fun _ => 1
  simp only [mul_one, Finset.sum_const, nsmul_eq_mul] at this
  exact this.symm

lemma pair_first (m : ℕ) (y z : Site) :
    Pr {η | ∃ k ≤ m, FirstHit y k η ∧ ∃ j ≤ m, pos (shift k η) j = z - y} ≤ hh m y * hh m (z - y) := by
  let D : ℕ → Set Steps := fun k => {ω | k ≤ m ∧ FirstHit y k ω}
  have h1 := restart_le (D := D) (Q := fun _ _ => {η | ∃ j ≤ m, pos η j = z - y}) (ε := hh m (z - y))
    (fun k ω ω' h => propext (and_congr Iff.rfl (by rw [dep_firstHit y k ω ω' h])))
    (fun _ _ _ _ => rfl)
    (fun _ _ => by
      have := meas_rng m fun V => z - y ∈ V
      simpa only [mem_rng] using this)
    (fun i j hij => (firstHit_disj y hij).mono (fun _ h => h.2) fun _ h => h.2) (fun _ _ _ => le_rfl)
  rw [mul_comm]
  refine le_trans (Pr_mono ?_) (h1.trans (mul_le_mul_of_nonneg_left (Pr_mono ?_) (hh_nonneg _ _)))
  · rintro ω ⟨k, hk, h2, h3⟩; exact ⟨k, ⟨hk, h2⟩, h3⟩
  · refine iUnion_subset fun k ω hω => ⟨k, hω.1, hω.2.1⟩

/-- **Visiting two sites.** -/
lemma pair_le (m : ℕ) (y z : Site) :
    Pr {η | y ∈ rng m η ∧ z ∈ rng m η} ≤ hh m y * hh m (z - y) + hh m z * hh m (y - z) := by
  refine le_trans (Pr_mono ?_) ((Pr_union _ _).trans (add_le_add (pair_first m y z) (pair_first m z y)))
  rintro η ⟨hy, hz⟩
  obtain ⟨i, hi, hi2⟩ := mem_rng.1 hy
  obtain ⟨j, hj, hj2⟩ := mem_rng.1 hz
  classical
  have key : ∀ {y z : Site} {i j : ℕ}, j ≤ m → pos η i = y → pos η j = z → i ≤ j →
      ∃ k ≤ m, FirstHit y k η ∧ ∃ j ≤ m, pos (shift k η) j = z - y := by
    intro y z i j hj hi2 hj2 hij
    have hex : ∃ k, pos η k = y := ⟨i, hi2⟩
    have hf := Nat.find_spec hex
    have hle : Nat.find hex ≤ i := Nat.find_min' hex hi2
    refine ⟨Nat.find hex, by omega, ⟨hf, fun l hl => Nat.find_min hex hl⟩, j - Nat.find hex, by omega, ?_⟩
    have := pos_shift η (Nat.find hex) (j - Nat.find hex)
    rw [Nat.add_sub_cancel' (by omega), hf, hj2] at this
    rw [this]; simp
  rcases le_total i j with h | h
  · exact Or.inl (key hj hi2 hj2 h)
  · exact Or.inr (key hi hj2 hi2 h)

/-- The sum of `√m/|z-y|` over ordered pairs of distinct sites. -/
noncomputable def pairSum (m : ℕ) (V : Finset Site) : ℝ :=
  ∑ y ∈ V, ∑ z ∈ V, if y = z then 0 else √m / nm (y - z)

lemma pairSum_nonneg (m : ℕ) (V : Finset Site) : 0 ≤ pairSum m V :=
  Finset.sum_nonneg fun y _ => Finset.sum_nonneg fun z _ => by
    have := nm_nonneg (y - z); split_ifs <;> positivity

lemma pairSum_mean {m : ℕ} (hm : 2 ≤ m) :
    ∫ η, pairSum m (rng m η) ∂W ≤ 2 * ER m * (5000 * m / Real.log m) := by
  classical
  have hmm : ∀ y z, MeasurableSet {η | y ∈ rng m η ∧ z ∈ rng m η} := fun y z =>
    meas_rng m fun V => y ∈ V ∧ z ∈ V
  let g : Site → Site → ℝ := fun y z => if y = z then 0 else √m / nm (y - z)
  have hg : ∀ y z, 0 ≤ g y z := fun y z => by
    simp only [g]; have := nm_nonneg (y - z); split_ifs <;> positivity
  have hgs : ∀ y z, g y z = g z y := fun y z => by simp only [g, nm_sub_comm y z, eq_comm]
  have e : ∀ η, pairSum m (rng m η) = ∑ y ∈ box m, ∑ z ∈ box m,
      {η | y ∈ rng m η ∧ z ∈ rng m η}.indicator (fun _ => (1 : ℝ)) η * g y z := by
    intro η
    rw [pairSum, ← Finset.sum_subset (rng_box m η)]
    · refine Finset.sum_congr rfl fun y hy => ?_
      rw [← Finset.sum_subset (rng_box m η)]
      · exact Finset.sum_congr rfl fun z hz => by rw [indicator_of_mem (by exact ⟨hy, hz⟩), one_mul]
      · intro z _ hz; rw [indicator_of_notMem (fun h => hz h.2), zero_mul]
    · intro y _ hy
      exact Finset.sum_eq_zero fun z _ => by rw [indicator_of_notMem (fun h => hy h.1), zero_mul]
  have hint : ∀ y z, Integrable (fun η =>
      {η | y ∈ rng m η ∧ z ∈ rng m η}.indicator (fun _ => (1 : ℝ)) η * g y z) W := fun y z =>
    ((integrable_const 1).indicator (hmm y z)).mul_const _
  simp only [e]
  rw [integral_finsetSum _ fun y _ => integrable_finsetSum _ fun z _ => hint y z]
  have e2 : ∀ y ∈ box m, ∫ η, ∑ z ∈ box m,
      {η | y ∈ rng m η ∧ z ∈ rng m η}.indicator (fun _ => (1 : ℝ)) η * g y z ∂W =
      ∑ z ∈ box m, Pr {η | y ∈ rng m η ∧ z ∈ rng m η} * g y z := by
    intro y _
    rw [integral_finsetSum _ fun z _ => hint y z]
    exact Finset.sum_congr rfl fun z _ => by rw [integral_mul_const, ← Pr_eq_integral (hmm y z)]
  rw [Finset.sum_congr rfl e2]
  have h1 : ∀ y, ∑ z ∈ box m, hh m (z - y) * g y z ≤ 5000 * m / Real.log m := by
    intro y
    refine le_trans ?_ (sum_hh_inv hm (((box m).erase y).image (· - y)) ?_)
    · rw [Finset.sum_image fun a _ b _ h => sub_left_injective h]
      rw [← Finset.sum_subset (Finset.erase_subset y (box m))]
      · refine Finset.sum_le_sum fun z hz => le_of_eq ?_
        have : y ≠ z := (Finset.ne_of_mem_erase hz).symm
        simp only [g, this, ite_false, nm_sub_comm y z]
      · intro z _ hz
        have : y = z := by by_contra h; exact hz (Finset.mem_erase.2 ⟨fun h2 => h h2.symm, by assumption⟩)
        simp [g, this]
    · intro h; obtain ⟨z, hz, h2⟩ := Finset.mem_image.1 h
      exact Finset.ne_of_mem_erase hz (sub_eq_zero.1 h2)
  have h2 : ∑ y ∈ box m, ∑ z ∈ box m, hh m y * hh m (z - y) * g y z ≤ ER m * (5000 * m / Real.log m) := by
    rw [← ER_box, Finset.sum_mul]
    refine Finset.sum_le_sum fun y _ => ?_
    simp only [mul_assoc]
    rw [← Finset.mul_sum]
    have := mul_le_mul_of_nonneg_left (h1 y) (hh_nonneg m y)
    simpa only [mul_assoc] using this
  calc ∑ y ∈ box m, ∑ z ∈ box m, Pr {η | y ∈ rng m η ∧ z ∈ rng m η} * g y z
      ≤ ∑ y ∈ box m, ∑ z ∈ box m, (hh m y * hh m (z - y) * g y z + hh m z * hh m (y - z) * g z y) := by
        refine Finset.sum_le_sum fun y _ => Finset.sum_le_sum fun z _ => ?_
        rw [hgs z y, ← add_mul]
        exact mul_le_mul_of_nonneg_right (pair_le m y z) (hg y z)
    _ = 2 * ∑ y ∈ box m, ∑ z ∈ box m, hh m y * hh m (z - y) * g y z := by
        simp only [Finset.sum_add_distrib]
        rw [Finset.sum_comm (f := fun y z => hh m z * hh m (y - z) * g z y)]; ring
    _ ≤ _ := by rw [mul_assoc]; linarith

/-- The number of sites of `V` at distance at most `s` from the origin. -/
noncomputable def near (s : ℝ) (V : Finset Site) : ℕ := by
  classical exact (V.filter fun y => nm y ≤ s).card

lemma near_mean {m : ℕ} (hm : 2 ≤ m) {t : ℝ} (ht : 0 ≤ t) :
    ∫ η, (near (√m * t) (rng m η) : ℝ) ∂W ≤ 1 + t * (5000 * m / Real.log m) := by
  classical
  have e : ∀ η, (near (√m * t) (rng m η) : ℝ) = ∑ y ∈ rng m η, if nm y ≤ √m * t then (1 : ℝ) else 0 := by
    intro η; rw [near, Finset.sum_boole]
  simp only [e]
  rw [sum_rng]
  have h0 : (0 : Site) ∈ box m := by have := pos_box (Nat.zero_le m) (fun _ => (0, true)); simpa using this
  rw [← Finset.add_sum_erase _ _ h0]
  refine add_le_add ?_ ?_
  · refine (mul_le_mul (hh_le_one m 0) ?_ ?_ zero_le_one).trans (le_of_eq (one_mul 1)) <;> split_ifs <;> norm_num
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left (sum_hh_inv hm ((box m).erase 0) (Finset.notMem_erase _ _)) ht)
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun y hy => ?_
    have h1 : 1 ≤ nm y := one_le_nm (Finset.ne_of_mem_erase hy)
    rw [mul_left_comm]
    refine mul_le_mul_of_nonneg_left ?_ (hh_nonneg _ _)
    split_ifs with h
    · rw [← mul_div_assoc, one_le_div (by linarith)]; linarith
    · positivity

end PlanarShortWindows
