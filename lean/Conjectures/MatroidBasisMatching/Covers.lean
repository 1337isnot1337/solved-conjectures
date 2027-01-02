import Conjectures.MatroidBasisMatching.Additive

/-!
# The Erdős matching bound for covers by several thresholds

`additive_bound` is the written inequality (1) for thresholds at least two; `cover_bound` restores
the threshold-one cores and proves the cover theorem with arbitrarily overlapping cores.
`matroid_union_bound` is the consequence for unions of basis families.
-/

namespace MatroidBasisMatching

open Finset

section ThresholdTwo

/-- The product of paired ratios at the smallest ground set, as a polynomial inequality. -/
lemma reflect_poly {x k e w : ℤ} (hx : 0 ≤ x) (hxk : x + 1 ≤ k) (he : 0 ≤ e) (hw : 0 ≤ w) :
    ((k - x) * (k * (e + 1) + w + e + x)) * ((k + x) * (k * (e + 1) + w + e - x)) ≤
      ((k - x + 1) * (k * (e + 1) + w + x)) * ((k + x + 1) * (k * (e + 1) + w - x)) ∧
    0 < (k - x) * (k * (e + 1) + w + e + x) ∧ 0 < (k - x + 1) * (k * (e + 1) + w + x) ∧
    0 < (k + x) * (k * (e + 1) + w + e - x) := by
  have hke : 0 ≤ k * e := mul_nonneg (by linarith) he
  refine ⟨?_, mul_pos (by linarith) (by nlinarith), mul_pos (by linarith) (by nlinarith),
    mul_pos (by linarith) (by nlinarith)⟩
  have hk : 0 ≤ k := by linarith
  obtain ⟨j, rfl⟩ : ∃ j, k = x + j := ⟨k - x, by ring⟩
  have hj : 0 ≤ j := by linarith
  rw [← sub_nonneg]
  have e1 : ((x + j - x + 1) * ((x + j) * (e + 1) + w + x)) *
      ((x + j + x + 1) * ((x + j) * (e + 1) + w - x)) -
      ((x + j - x) * ((x + j) * (e + 1) + w + e + x)) *
      ((x + j + x) * ((x + j) * (e + 1) + w + e - x)) =
      2 * (x + j) ^ 2 * (x + j) * e + 2 * e * (x + j) ^ 2 +
      (2 * (x + j) + 1) * (2 * x * j + j ^ 2) +
      x ^ 2 * (2 * ((x + j) * (e + 1) + w) * e + e ^ 2) +
      2 * (x + j) ^ 2 * e * w + 4 * (x + j) ^ 2 * w + 2 * (x + j) * (e + 1) * w +
      (2 * (x + j) + 1) * w ^ 2 := by ring
  rw [e1]; positivity

lemma ratio_trans {α β γ δ P1 P2 Q1 Q2 : ℤ} (h : β ≤ γ) (hγ : 0 ≤ γ) (p1 : 0 < P1) (p2 : 0 < P2)
    (q1 : 0 < Q1) (poly : P1 * Q1 ≤ P2 * Q2) (s1 : β * P1 = α * P2) (s2 : δ * Q1 = γ * Q2) :
    α ≤ δ := by
  refine le_of_mul_le_mul_right ?_ (mul_pos p2 q1)
  calc α * (P2 * Q1) = β * (P1 * Q1) := by linear_combination (-Q1) * s1
    _ ≤ γ * (P1 * Q1) := mul_le_mul_of_nonneg_right h (mul_pos p1 q1).le
    _ ≤ γ * (P2 * Q2) := mul_le_mul_of_nonneg_left poly hγ
    _ = δ * (P2 * Q1) := by linear_combination (-P2) * s2

/-- The written inequality (2): `f_i ≤ f_{2k+1-i}` for `1 ≤ i ≤ k`, where
`f_i = i * C(n - i - 1, r - 2)` is the number of `r`-sets with second element `i`. -/
theorem col_reflect {n r k i : ℕ} (hr : 2 ≤ r) (hn : (k + 1) * r ≤ n + 1) (hi : 1 ≤ i)
    (hik : i ≤ k) : col n 1 (r - 2) i ≤ col n 1 (r - 2) (2 * k + 1 - i) := by
  obtain ⟨e, rfl⟩ : ∃ e, r = e + 2 := ⟨r - 2, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hke : (k + 1) * (e + 2) = k * e + 2 * k + e + 2 := by ring
  suffices h : ∀ x, x + 1 ≤ k → col n 1 e (k - x) ≤ col n 1 e (k + 1 + x) by
    have := h (k - i) (by omega)
    rwa [show k - (k - i) = i by omega, show k + 1 + (k - i) = 2 * k + 1 - i by omega] at this
  intro x
  induction x with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.add_zero]
    refine col_up (by omega) ?_
    have : e * (k + 1) = k * e + e := by ring
    omega
  | succ x ih =>
    intro hx
    have h0 := ih (by omega)
    have hsum : (k + 1) * (e + 2) = k * e + 2 * k + e + 2 := by ring
    have s1 := col_step (n := n) (a := 1) (b := e) (i := k - (x + 1)) (by omega) (by omega)
    have s2 := col_step (n := n) (a := 1) (b := e) (i := k + 1 + x) (by omega) (by omega)
    rw [show k - (x + 1) + 1 = k - x by omega] at s1
    rw [show k + 1 + (x + 1) = k + 1 + x + 1 by omega]
    obtain ⟨w, hw⟩ : ∃ w : ℕ, n + 1 = (k + 1) * (e + 2) + w :=
      ⟨n + 1 - (k + 1) * (e + 2), by omega⟩
    have hw' : (n : ℤ) = (k + 1) * (e + 2) + w - 1 := by
      have : (n : ℤ) + 1 = (k + 1) * (e + 2) + w := by exact_mod_cast hw
      linarith
    have hkx : ((k - (x + 1) : ℕ) : ℤ) = k - (x + 1) := by omega
    have hkx' : (x : ℤ) + 1 + 1 ≤ k := by exact_mod_cast hx
    have hB : (n : ℤ) - 1 - k - e = k * (e + 1) + w := by rw [hw']; ring
    obtain ⟨poly, p1, p2, q1⟩ := reflect_poly (x := (x : ℤ) + 1) (k := k) (e := e) (w := w)
      (by positivity) (by linarith) (by positivity) (by positivity)
    rw [← hB] at poly p1 p2 q1
    rw [hkx] at s1
    push_cast at s1 s2
    have h5 := ratio_trans (α := (col n 1 e (k - (x + 1)) : ℤ)) (β := (col n 1 e (k - x) : ℤ))
      (γ := (col n 1 e (k + 1 + x) : ℤ)) (δ := (col n 1 e (k + 1 + x + 1) : ℤ))
      (by exact_mod_cast h0) (by positivity) p1 p2 q1 poly (by linear_combination s1)
      (by linear_combination s2)
    exact_mod_cast h5

/-- `H_2(k)` as a sum of the `2 k` columns `1, …, 2 k`. -/
lemma H_two_eq {n r k : ℕ} (hr : 2 ≤ r) (hn : (k + 1) * r ≤ n + 1) :
    F (k + 1) r 2 n = ∑ i ∈ range (2 * k), col n 1 (r - 2) (i + 1) := by
  have h2 := Nat.mul_le_mul_left (k + 1) hr
  rw [F, thrCount_eq_sum_col (by omega) hr _ (by omega), show (k + 1) * 2 - 1 = 2 * k + 1 by omega,
    sum_range_succ']
  simp [col]

/-- **Superadditivity at threshold two.** -/
theorem H_two_superadditive {n r c d : ℕ} (hr : 2 ≤ r) (hn : (c + d + 1) * r ≤ n + 1) :
    F (c + 1) r 2 n + F (d + 1) r 2 n ≤ F (c + d + 1) r 2 n := by
  wlog hdc : d ≤ c generalizing c d
  · rw [add_comm (F (c + 1) r 2 n), add_comm c d]
    exact this (by rwa [add_comm d c]) (by omega)
  rw [H_two_eq hr (le_trans (Nat.mul_le_mul_right _ (by omega)) hn),
    H_two_eq hr (le_trans (Nat.mul_le_mul_right _ (by omega)) hn), H_two_eq hr hn,
    show 2 * (c + d) = 2 * c + 2 * d by ring, sum_range_add]
  gcongr 1
  rw [← sum_range_reflect (fun x => col n 1 (r - 2) (2 * c + x + 1))]
  refine sum_le_sum fun i hi => ?_
  rw [mem_range] at hi
  have := col_reflect (k := c + d) (i := i + 1) hr hn (by omega) (by omega)
  rwa [show 2 * (c + d) + 1 - (i + 1) = 2 * c + (2 * d - 1 - i) + 1 by omega] at this

/-- Averages `H_2(j) / j` are nondecreasing while `2 j ≤ q + 1`. -/
lemma H_two_average {n r d e q : ℕ} (hr : 2 ≤ r) (hde : d ≤ e) (heq : 2 * e ≤ q + 1)
    (hn : (q + 1) * r ≤ n + 1) : e * F (d + 1) r 2 n ≤ d * F (e + 1) r 2 n := by
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · rw [show F (0 + 1) r 2 n = 0 by simp [H_two_eq (k := 0) hr (by nlinarith)]]; simp
  have heq' : e ≤ q := by omega
  have hr2 := Nat.mul_le_mul_left (q + 1) hr
  have hup : (r - 2) * (q + 1) ≤ 1 * (n - 1 - q) := by
    obtain ⟨x, rfl⟩ := Nat.exists_eq_add_of_le hr
    have e1 : (q + 1) * (2 + x) = 2 * q + 2 + x * (q + 1) := by ring
    rw [Nat.add_sub_cancel_left]; omega
  have hmono : ∀ {i j}, i ≤ j → j ≤ q + 1 → col n 1 (r - 2) i ≤ col n 1 (r - 2) j :=
    fun h1 h2 => col_mono_of_up (by omega) hup h1 h2
  obtain ⟨g, rfl⟩ := Nat.exists_eq_add_of_le hde
  rw [H_two_eq hr (le_trans (Nat.mul_le_mul_right _ (by omega)) hn),
    H_two_eq hr (le_trans (Nat.mul_le_mul_right _ (by omega)) hn),
    show 2 * (d + g) = 2 * d + 2 * g by ring, sum_range_add]
  have h1 := sum_le_card_nsmul (range (2 * d)) (fun i => col n 1 (r - 2) (i + 1))
    (col n 1 (r - 2) (2 * d)) fun i hi => by
      rw [mem_range] at hi; exact hmono (by omega) (by omega)
  have h2 := card_nsmul_le_sum (range (2 * g)) (fun i => col n 1 (r - 2) (2 * d + i + 1))
    (col n 1 (r - 2) (2 * d)) fun i hi => by
      rw [mem_range] at hi; exact hmono (by omega) (by omega)
  rw [card_range, smul_eq_mul] at h1 h2
  have h3 := Nat.mul_le_mul_left g h1
  have h4 := Nat.mul_le_mul_left d h2
  nlinarith

/-- **Threshold two**: `H_2(d) / d ≤ H_2(q) / q` for `d ≤ q / 2`. -/
theorem H_two_ratio {n r d q : ℕ} (hr : 2 ≤ r) (hdq : 2 * d ≤ q) (hn : (q + 1) * r ≤ n + 1) :
    q * F (d + 1) r 2 n ≤ d * F (q + 1) r 2 n := by
  obtain ⟨e, f, rfl, hef, hfe⟩ : ∃ e f, q = e + f ∧ e ≤ f ∧ f ≤ e + 1 :=
    ⟨q / 2, q - q / 2, by omega, by omega, by omega⟩
  have h1 := H_two_average hr (show d ≤ e by omega) (by omega) hn
  have h2 := H_two_average hr (show d ≤ f by omega) (by omega) hn
  have h3 := H_two_superadditive hr hn
  calc (e + f) * F (d + 1) r 2 n = e * F (d + 1) r 2 n + f * F (d + 1) r 2 n := by ring
    _ ≤ d * F (e + 1) r 2 n + d * F (f + 1) r 2 n := Nat.add_le_add h1 h2
    _ = d * (F (e + 1) r 2 n + F (f + 1) r 2 n) := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ h3

end ThresholdTwo

section Combine

/-- A test of cost zero accepts no set. -/
lemma H_zero {n r t : ℕ} (ht : 1 ≤ t) : F (0 + 1) r t n = 0 := by
  rw [F, thrCount]
  refine sum_eq_zero fun j hj => ?_
  rw [mem_Icc] at hj
  rw [Nat.choose_eq_zero_of_lt (by omega : (0 + 1) * t - 1 < j), zero_mul]

lemma H_mono_cost {n r t c q : ℕ} (htr : t ≤ r) (hcq : c ≤ q) (hn : (q + 1) * r ≤ n + 1) :
    F (c + 1) r t n ≤ F (q + 1) r t n :=
  thrCount_mono_core (Nat.sub_le_sub_right (Nat.mul_le_mul_right _ (by omega)) _)
    (F_core_le htr hn)

lemma H_two_sum {ι : Type*} {n r q : ℕ} (hr : 2 ≤ r) (hn : (q + 1) * r ≤ n + 1) (s : Finset ι)
    (c : ι → ℕ) : ∑ i ∈ s, c i ≤ q →
      ∑ i ∈ s, F (c i + 1) r 2 n ≤ F (∑ i ∈ s, c i + 1) r 2 n := by
  classical
  induction s using Finset.induction_on with
  | empty => intro _; simp
  | insert i s hi ih =>
    intro hq
    rw [sum_insert hi] at hq
    rw [sum_insert hi, sum_insert hi]
    refine (Nat.add_le_add_left (ih (by omega)) _).trans ?_
    exact H_two_superadditive hr (le_trans (Nat.mul_le_mul_right _ (by omega)) hn)

/-- **The additive inequality away from stars** (written inequality (1)). -/
theorem additive_bound {ι : Type*} {n r q : ℕ} (hr : 2 ≤ r) (hq : 1 ≤ q)
    (hn : (q + 1) * r ≤ n + 1) (s : Finset ι) (t c : ι → ℕ) (ht2 : ∀ i ∈ s, 2 ≤ t i)
    (htr : ∀ i ∈ s, t i ≤ r) (hc : ∑ i ∈ s, c i ≤ q) :
    ∃ u, 2 ≤ u ∧ u ≤ r ∧ ∑ i ∈ s, F (c i + 1) r (t i) n ≤ F (q + 1) r u n := by
  classical
  obtain ⟨u, hu, hmax⟩ := exists_max_image (Icc 2 r) (fun t => F (q + 1) r t n)
    ⟨2, by rw [mem_Icc]; omega⟩
  rw [mem_Icc] at hu
  have hmax' : ∀ t, 2 ≤ t → t ≤ r → F (q + 1) r t n ≤ F (q + 1) r u n := fun t h1 h2 =>
    hmax t (by rw [mem_Icc]; omega)
  have hci : ∀ i ∈ s, c i ≤ q := fun i hi => (single_le_sum (fun _ _ => Nat.zero_le _) hi).trans hc
  refine ⟨u, hu.1, hu.2, ?_⟩
  by_cases hA : ∀ i ∈ s, t i = 2 → 2 * c i ≤ q
  · refine Nat.le_of_mul_le_mul_left (c := q) ?_ (by omega)
    rw [mul_sum]
    calc ∑ i ∈ s, q * F (c i + 1) r (t i) n ≤ ∑ i ∈ s, c i * F (q + 1) r u n := by
          refine sum_le_sum fun i hi => ?_
          refine le_trans ?_ (Nat.mul_le_mul_left _ (hmax' (t i) (ht2 i hi) (htr i hi)))
          rcases Nat.eq_zero_or_pos (c i) with h0 | h0
          · rw [h0, H_zero (by have := ht2 i hi; omega)]; simp
          rcases Nat.eq_or_lt_of_le (ht2 i hi) with h | h
          · rw [← h]; exact H_two_ratio hr (hA i hi h.symm) hn
          · exact H_ratio_mono h (htr i hi) h0 (hci i hi) hn
      _ = (∑ i ∈ s, c i) * F (q + 1) r u n := by rw [sum_mul]
      _ ≤ q * F (q + 1) r u n := Nat.mul_le_mul_right _ hc
  · push Not at hA
    obtain ⟨j, hj, hj2, hjq⟩ := hA
    have hle : ∀ i ∈ s, F (c i + 1) r (t i) n ≤ F (c i + 1) r 2 n := by
      intro i hi
      by_cases hij : i = j
      · subst hij; rw [hj2]
      rcases Nat.eq_zero_or_pos (c i) with h0 | h0
      · rw [h0, H_zero (by have := ht2 i hi; omega)]; exact Nat.zero_le _
      have h2 : c i + c j ≤ q := by
        have := sum_le_sum_of_subset (f := c) (show ({i, j} : Finset ι) ⊆ s by
          intro x hx; rw [mem_insert, mem_singleton] at hx; rcases hx with rfl | rfl <;> assumption)
        rw [sum_pair hij] at this; omega
      refine F_antitone (by omega) ?_ (by omega) (ht2 i hi) (htr i hi)
      have h3 : (c i + 1 + c i) * r ≤ (q + 1) * r := Nat.mul_le_mul_right _ (by omega)
      have h4 : c i * 2 ≤ c i * r := Nat.mul_le_mul_left _ hr
      have h5 : (c i + 1 + c i) * r = (c i + 1) * r + c i * r := by ring
      omega
    calc _ ≤ ∑ i ∈ s, F (c i + 1) r 2 n := sum_le_sum hle
      _ ≤ F (∑ i ∈ s, c i + 1) r 2 n := H_two_sum hr hn s c hc
      _ ≤ F (q + 1) r 2 n := H_mono_cost hr hc hn
      _ ≤ _ := hmax' 2 le_rfl hr

end Combine

section Stars

/-- The written `J(a)`: all sets meeting `a` star centers, plus the residual clique. -/
def J (n r q a : ℕ) : ℤ := (n.choose r : ℤ) - (n - a).choose r + ((q + 1 - a) * r - 1).choose r

lemma hockey_block (Y k r : ℕ) :
    (Y + r).choose (k + 1) = Y.choose (k + 1) + ∑ j ∈ range r, (Y + j).choose k := by
  induction r with
  | zero => simp
  | succ r ih => rw [← add_assoc, Nat.choose_succ_succ, sum_range_succ, ih]; ring

lemma J_step {n k q a : ℕ} (ha : a < q) (hn : (q + 1) * (k + 1) ≤ n + 1) :
    J n (k + 1) q (a + 1) - J n (k + 1) q a = ((n - a - 1).choose k : ℤ) -
      ∑ j ∈ range (k + 1), ((q - a) * (k + 1) - 1 + j).choose k := by
  have hqa : 1 * (k + 1) ≤ (q - a) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  have h1 : (q - a) * (k + 1) ≤ q * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  have h2 : q * 1 ≤ q * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  have h3 : (q + 1) * (k + 1) = q * (k + 1) + (k + 1) := by ring
  have h4 : (q + 1 - a) * (k + 1) = (q - a) * (k + 1) + (k + 1) := by
    rw [show q + 1 - a = (q - a) + 1 by omega]; ring
  have e1 := hockey_block ((q - a) * (k + 1) - 1) k (k + 1)
  have e2 : (n - a).choose (k + 1) = (n - a - 1).choose (k + 1) + (n - a - 1).choose k := by
    conv_lhs => rw [show n - a = (n - a - 1) + 1 by omega]
    rw [Nat.choose_succ_succ, add_comm]
  rw [J, J, h4, show (q - a) * (k + 1) + (k + 1) - 1 = (q - a) * (k + 1) - 1 + (k + 1) by omega,
    e1, e2, show q + 1 - (a + 1) = q - a by omega, show n - (a + 1) = n - a - 1 by omega]
  push_cast; ring

/-- The differences of `J` change sign only from negative to nonnegative. -/
lemma J_sign {n k q a : ℕ} (ha : a + 1 < q) (hn : (q + 1) * (k + 1) ≤ n + 1)
    (h : J n (k + 1) q a ≤ J n (k + 1) q (a + 1)) :
    J n (k + 1) q (a + 1) ≤ J n (k + 1) q (a + 2) := by
  have s1 := J_step (show a < q by omega) hn
  have s2 := J_step ha hn
  have h1 : (∑ j ∈ range (k + 1), ((q - a) * (k + 1) - 1 + j).choose k : ℕ) ≤
      (n - a - 1).choose k := by
    have : ((∑ j ∈ range (k + 1), ((q - a) * (k + 1) - 1 + j).choose k : ℕ) : ℤ) ≤
        (n - a - 1).choose k := by push_cast at s1 ⊢; linarith
    exact_mod_cast this
  suffices h2 : ∑ j ∈ range (k + 1), ((q - (a + 1)) * (k + 1) - 1 + j).choose k ≤
      (n - (a + 1) - 1).choose k by
    have h3 : ((∑ j ∈ range (k + 1), ((q - (a + 1)) * (k + 1) - 1 + j).choose k : ℕ) : ℤ) ≤
      (n - (a + 1) - 1).choose k := by exact_mod_cast h2
    push_cast at h3 s2
    rw [show a + 2 = a + 1 + 1 from rfl]; linarith
  have b1 : 1 * (k + 1) ≤ (q - (a + 1)) * (k + 1) := Nat.mul_le_mul_right _ (by omega)
  have b2 : (q - a) * (k + 1) = (q - (a + 1)) * (k + 1) + (k + 1) := by
    rw [show q - a = (q - (a + 1)) + 1 by omega]; ring
  have b3 : (q + 1) * (k + 1) = (q - a) * (k + 1) + a * (k + 1) + (k + 1) := by
    rw [← Nat.add_mul, show q - a + a = q by omega]; ring
  have b4 : a * 1 ≤ a * (k + 1) := Nat.mul_le_mul_left _ (by omega)
  have hpos : 0 < (n - a - 1).choose k := Nat.choose_pos (by omega)
  refine Nat.le_of_mul_le_mul_right (c := (n - a - 1).choose k) ?_ hpos
  calc _ = ∑ j ∈ range (k + 1), ((q - (a + 1)) * (k + 1) - 1 + j).choose k *
        (n - a - 1).choose k := by rw [sum_mul]
    _ ≤ ∑ j ∈ range (k + 1), ((q - a) * (k + 1) - 1 + j).choose k *
        (n - (a + 1) - 1).choose k := by
        refine sum_le_sum fun j hj => ?_
        rw [mem_range] at hj
        have hc := choose_cross (x := (q - a) * (k + 1) - 1 + j - 1) (y := n - (a + 1) - 1)
          (u := k) (v := k) (by omega) le_rfl 1
        rw [show (q - a) * (k + 1) - 1 + j - 1 + 1 = (q - a) * (k + 1) - 1 + j by omega,
          show n - (a + 1) - 1 + 1 = n - a - 1 by omega] at hc
        exact (Nat.mul_le_mul_right _ (Nat.choose_le_choose _ (by omega))).trans hc
    _ = (∑ j ∈ range (k + 1), ((q - a) * (k + 1) - 1 + j).choose k) *
        (n - (a + 1) - 1).choose k := by rw [sum_mul]
    _ ≤ (n - a - 1).choose k * (n - (a + 1) - 1).choose k := Nat.mul_le_mul_right _ h1
    _ = _ := mul_comm _ _

/-- **Restoring the stars**: `J` is largest at `0` or `q`. -/
theorem J_le {n r q a : ℕ} (hr : 1 ≤ r) (ha : a ≤ q) (hn : (q + 1) * r ≤ n + 1) :
    J n r q a ≤ max (J n r q 0) (J n r q q) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
  by_cases h : ∃ j, j < a ∧ J n (k + 1) q j ≤ J n (k + 1) q (j + 1)
  · obtain ⟨j, hja, hj⟩ := h
    have up : ∀ i, j ≤ i → i < q → J n (k + 1) q i ≤ J n (k + 1) q (i + 1) := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => hj
      | succ i _ ih => exact fun hq => J_sign hq hn (ih (by omega))
    have : ∀ i, a ≤ i → i ≤ q → J n (k + 1) q a ≤ J n (k + 1) q i := by
      intro i hi
      induction i, hi using Nat.le_induction with
      | base => exact fun _ => le_rfl
      | succ i _ ih => exact fun hq => (ih (by omega)).trans (up i (by omega) hq)
    exact le_max_of_le_right (this q ha le_rfl)
  · push Not at h
    have : ∀ i, i ≤ a → J n (k + 1) q i ≤ J n (k + 1) q 0 := by
      intro i
      induction i with
      | zero => exact fun _ => le_rfl
      | succ i ih => exact fun hi => (h i hi).le.trans (ih (by omega))
    exact le_max_of_le_left (this a le_rfl)

lemma J_zero (n r q : ℕ) : J n r q 0 = ((q + 1) * r - 1).choose r := by simp [J]

lemma J_self {n r q : ℕ} (hr : 1 ≤ r) : J n r q q = (n.choose r : ℤ) - (n - q).choose r := by
  rw [J, show q + 1 - q = 1 by omega, Nat.choose_eq_zero_of_lt (by omega : 1 * r - 1 < r)]; simp

end Stars

section Covers

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The cover bound `M(n, r, q)`. -/
def coverBound (n r q : ℕ) : ℕ := max (((q + 1) * r - 1).choose r) (n.choose r - (n - q).choose r)

lemma coverBound_eq (n r q : ℕ) : coverBound n r q = emcBound n r (q + 1) := by
  rw [coverBound, emcBound, show n + 1 - (q + 1) = n - q by omega]

lemma mul_cost_lt {m t : ℕ} (ht : 1 ≤ t) : m ≤ (m / t + 1) * t - 1 := by
  have h := Nat.lt_mul_div_succ m ht
  rw [mul_comm] at h
  omega

/-- **The cover theorem.**  Let `r ≥ 2` and `n ≥ (q + 1) r - 1`.  If a family of `r`-sets
is covered by threshold families with cores `U i` and thresholds `1 ≤ t i ≤ r` whose costs
`⌊#(U i) / t i⌋` sum to at most `q`, then it has at most `M(n, r, q)` members.  The cores may
overlap arbitrarily. -/
theorem cover_bound {ι : Type*} [Fintype ι] {r q : ℕ} (hr : 2 ≤ r)
    (hn : (q + 1) * r - 1 ≤ Fintype.card V) (U : ι → Finset V) (t : ι → ℕ)
    (ht : ∀ i, 1 ≤ t i) (htr : ∀ i, t i ≤ r) (hcost : ∑ i, #(U i) / t i ≤ q)
    (G : Finset (Finset V)) (hG : ∀ B ∈ G, ∃ i, B ∈ Thr r (t i) (U i)) :
    #G ≤ coverBound (Fintype.card V) r q := by
  classical
  set n := Fintype.card V with hnV
  have hn' : (q + 1) * r ≤ n + 1 := by omega
  let I1 : Finset ι := {i | t i = 1}
  let I2 : Finset ι := {i | ¬ t i = 1}
  have hsplit : ∑ i ∈ I1, #(U i) / t i + ∑ i ∈ I2, #(U i) / t i = ∑ i, #(U i) / t i :=
    sum_filter_add_sum_filter_not univ (fun i => t i = 1) _
  let A : Finset V := I1.biUnion U
  have hA : #A ≤ ∑ i ∈ I1, #(U i) / t i := by
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    rw [(mem_filter.1 hi).2, Nat.div_one]
  set a := #A with ha
  have haq : a ≤ q := by omega
  have hqr : q * 2 ≤ q * r := Nat.mul_le_mul_left _ hr
  have hqr1 : (q + 1) * r = q * r + r := by ring
  have hAn : a ≤ n := card_le_univ A
  have hcov : G ⊆ {B ∈ powersetCard r (univ : Finset V) | 1 ≤ #(B ∩ A)} ∪
      I2.biUnion fun i => {B ∈ powersetCard r Aᶜ | t i ≤ #(B ∩ (U i \ A))} := by
    intro B hB
    obtain ⟨i, hi⟩ := hG B hB
    rw [mem_Thr] at hi
    rw [mem_union]
    by_cases hBA : 1 ≤ #(B ∩ A)
    · left; rw [mem_filter, mem_powersetCard]; exact ⟨⟨subset_univ _, hi.1⟩, hBA⟩
    · right
      have hdis : Disjoint B A := by
        rw [disjoint_iff_inter_eq_empty, ← card_eq_zero]; omega
      have hi2 : i ∈ I2 := by
        rw [mem_filter]
        refine ⟨mem_univ _, fun h1 => hBA ?_⟩
        rw [h1] at hi
        exact hi.2.trans (card_le_card (inter_subset_inter_left
          (subset_biUnion_of_mem U (mem_filter.2 ⟨mem_univ i, h1⟩))))
      rw [mem_biUnion]
      refine ⟨i, hi2, ?_⟩
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨subset_compl_iff_disjoint_right.2 hdis, hi.1⟩, hi.2.trans (card_le_card ?_)⟩
      intro x hx
      rw [mem_inter] at hx
      rw [mem_inter, mem_sdiff]
      exact ⟨hx.1, hx.2, fun h => disjoint_left.1 hdis hx.1 h⟩
  have h1 : #{B ∈ powersetCard r (univ : Finset V) | 1 ≤ #(B ∩ A)} + (n - a).choose r =
      n.choose r := by
    rw [card_thr _ _ (subset_univ _), card_univ]; exact thrCount_one hAn
  have hcompl : #Aᶜ = n - a := card_compl A
  have hqa : (q - a + 1) * r + a * r = (q + 1) * r := by
    rw [← Nat.add_mul, show q - a + 1 + a = q + 1 by omega]
  have har : a * 1 ≤ a * r := Nat.mul_le_mul_left _ (by omega)
  have hna : (q - a + 1) * r ≤ n - a + 1 := by omega
  have hc2 : ∑ i ∈ I2, #(U i) / t i ≤ q - a := by omega
  have h2 : #(I2.biUnion fun i => {B ∈ powersetCard r Aᶜ | t i ≤ #(B ∩ (U i \ A))}) ≤
      ∑ i ∈ I2, F (#(U i) / t i + 1) r (t i) (n - a) := by
    refine card_biUnion_le.trans (sum_le_sum fun i hi => ?_)
    have hsub : U i \ A ⊆ Aᶜ := fun x hx => by rw [mem_compl]; exact (mem_sdiff.1 hx).2
    rw [card_thr _ _ hsub, hcompl, F]
    refine thrCount_mono_core ((card_le_card sdiff_subset).trans (mul_cost_lt (ht i))) ?_
    refine F_core_le (htr i) (le_trans (Nat.mul_le_mul_right _ ?_) hna)
    have := single_le_sum (f := fun i => #(U i) / t i) (fun _ _ => Nat.zero_le _) hi
    beta_reduce at this
    omega
  have h3 := (card_le_card hcov).trans (card_union_le _ _)
  have hmono : (n - q).choose r ≤ (n - a).choose r := Nat.choose_le_choose _ (by omega)
  have hmono' : (n - a).choose r ≤ n.choose r := Nat.choose_le_choose _ (by omega)
  rcases Nat.eq_or_lt_of_le haq with haq' | haq'
  · have hz : ∑ i ∈ I2, F (#(U i) / t i + 1) r (t i) (n - a) = 0 := by
      refine sum_eq_zero fun i hi => ?_
      have : #(U i) / t i = 0 := by
        have := single_le_sum (f := fun i => #(U i) / t i) (fun _ _ => Nat.zero_le _) hi
        exact Nat.le_zero.1 (this.trans (by omega))
      rw [this]; exact H_zero (ht i)
    refine le_max_of_le_right ?_
    rw [haq'] at h1 h2 hz; omega
  · obtain ⟨u, hu2, hur, hu⟩ := additive_bound hr (show 1 ≤ q - a by omega) hna I2 t
      (fun i => #(U i) / t i)
      (fun i hi => by have := ht i; have := (mem_filter.1 hi).2; omega) (fun i _ => htr i) hc2
    have h4 := F_le_emcBound (p := q - a + 1) (by omega) (by omega) hur hna
    have h5 : #G + (n - a).choose r ≤ n.choose r + emcBound (n - a) r (q - a + 1) := by omega
    rw [emcBound, show n - a + 1 - (q - a + 1) = n - q by omega] at h5
    rcases le_total ((n - a).choose r - (n - q).choose r) (((q - a + 1) * r - 1).choose r)
      with h | h
    · rw [max_eq_left h] at h5
      have hJ := J_le (n := n) (r := r) (q := q) (a := a) (by omega) haq hn'
      have hJa : (#G : ℤ) ≤ J n r q a := by
        rw [J, show q + 1 - a = q - a + 1 by omega]
        have : (#G : ℤ) + (n - a).choose r ≤ n.choose r + ((q - a + 1) * r - 1).choose r := by
          exact_mod_cast h5
        linarith
      rw [J_zero, J_self (by omega)] at hJ
      have h6 := hJa.trans hJ
      have h7 : (((n.choose r - (n - q).choose r : ℕ)) : ℤ) = (n.choose r : ℤ) - (n - q).choose r :=
        Nat.cast_sub (hmono.trans hmono')
      rw [← h7] at h6
      rw [coverBound]; exact_mod_cast h6
    · rw [max_eq_right h] at h5
      refine le_max_of_le_right ?_
      omega

/-- Families covered at total cost at most `q` have no matching of size `q + 1`. -/
theorem cover_no_matching {ι : Type*} [Fintype ι] {r q : ℕ} (U : ι → Finset V) (t : ι → ℕ)
    (ht : ∀ i, 1 ≤ t i) (hcost : ∑ i, #(U i) / t i ≤ q) (G : Finset (Finset V))
    (hG : ∀ B ∈ G, ∃ i, B ∈ Thr r (t i) (U i)) : ¬ HasMatching G (q + 1) := by
  classical
  rintro ⟨f, hf, hd⟩
  choose g hg using fun j => hG (f j) (hf j)
  have h1 : ∀ i, #{j | g j = i} ≤ #(U i) / t i := by
    intro i
    rw [Nat.le_div_iff_mul_le (ht i)]
    calc #{j | g j = i} * t i = ∑ j ∈ {j | g j = i}, t i := by simp
      _ ≤ ∑ j ∈ {j | g j = i}, #(f j ∩ U i) := by
          refine sum_le_sum fun j hj => ?_
          have := (mem_Thr.1 (hg j)).2
          rwa [(mem_filter.1 hj).2] at this
      _ = #(({j | g j = i} : Finset _).biUnion fun j => f j ∩ U i) := by
          rw [card_biUnion]
          intro x _ y _ hxy
          exact (hd hxy).mono inter_subset_left inter_subset_left
      _ ≤ #(U i) := card_le_card (biUnion_subset.2 fun _ _ => inter_subset_right)
  have h2 : ∑ i, #{j | g j = i} = q + 1 := by
    have := card_eq_sum_card_fiberwise (s := (univ : Finset (Fin (q + 1)))) (f := g) (t := univ)
      (fun _ _ => by simp)
    rw [← this]; simp
  have := sum_le_sum fun i (_ : i ∈ (univ : Finset ι)) => h1 i
  omega

/-- **Sharpness of the cover theorem**: one test of cost `q` attains the bound. -/
theorem cover_bound_attained {r q : ℕ} (hr : 1 ≤ r) (hn : (q + 1) * r - 1 ≤ Fintype.card V) :
    ∃ (U : Finset V) (t : ℕ), 1 ≤ t ∧ t ≤ r ∧ #U / t = q ∧
      #(Thr r t U) = coverBound (Fintype.card V) r q := by
  have hqr : q * 1 ≤ q * r := Nat.mul_le_mul_left _ hr
  have hqr1 : (q + 1) * r = q * r + r := by ring
  have hcost : ∀ t, 1 ≤ t → ((q + 1) * t - 1) / t = q := by
    intro t ht
    have : (q + 1) * t - 1 = t - 1 + t * q := by
      have : (q + 1) * t = t * q + t := by ring
      omega
    rw [this, Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt (by omega), zero_add]
  have key : ∀ t, 1 ≤ t → t ≤ r → ∃ U : Finset V, #U / t = q ∧
      #(Thr r t U) = F (q + 1) r t (Fintype.card V) := by
    intro t ht htr
    obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := (q + 1) * t - 1)
      (by rw [card_univ]; exact F_core_le htr (by omega))
    exact ⟨U, by rw [hU, hcost t ht], by rw [card_Thr, hU, F]⟩
  rw [coverBound_eq, emcBound_eq (by omega) hr hn]
  rcases le_total (F (q + 1) r r (Fintype.card V)) (F (q + 1) r 1 (Fintype.card V)) with h | h
  · obtain ⟨U, h1, h2⟩ := key 1 le_rfl hr
    exact ⟨U, 1, le_rfl, hr, h1, by rw [h2, max_eq_right h]⟩
  · obtain ⟨U, h1, h2⟩ := key r hr le_rfl
    exact ⟨U, r, hr, le_rfl, h1, by rw [h2, max_eq_left h]⟩

/-- The matching number of a finite family. -/
noncomputable def matchingNumber (G : Finset (Finset V)) : ℕ := sSup {k | HasMatching G k}

omit [DecidableEq V] in
lemma not_hasMatching_succ {G : Finset (Finset V)} {r : ℕ} (hr : 1 ≤ r) (hG : ∀ B ∈ G, #B = r) :
    ¬ HasMatching G (matchingNumber G + 1) := by
  classical
  intro h
  have hb : BddAbove {k | HasMatching G k} := by
    refine ⟨Fintype.card V, ?_⟩
    rintro k ⟨f, hf, hd⟩
    have h1 : HasMatching (Thr r r (univ : Finset V)) k :=
      ⟨f, fun i => mem_Thr.2 ⟨hG _ (hf i), by rw [inter_univ, hG _ (hf i)]⟩, hd⟩
    have h2 := h1.mul_le
    rw [card_univ] at h2
    exact (Nat.le_mul_of_pos_right k hr).trans h2
  have := le_csSup hb h
  rw [matchingNumber] at this
  omega

/-- **Unions of matroid basis families.**  If the matching numbers of the basis families of
rank-`r` matroids `M i` sum to at most `q`, the union of these families satisfies the bound. -/
theorem matroid_union_bound {ι : Type*} [Fintype ι] {r q : ℕ} (hr : 2 ≤ r)
    (hn : (q + 1) * r - 1 ≤ Fintype.card V) (M : ι → Matroid V) (hM : ∀ i, (M i).eRank = r)
    (hν : ∑ i, matchingNumber (basisFamily (M i)) ≤ q) :
    #(univ.biUnion fun i => basisFamily (M i)) ≤ coverBound (Fintype.card V) r q := by
  have hνi : ∀ i, matchingNumber (basisFamily (M i)) ≤ q := fun i =>
    (single_le_sum (f := fun i => matchingNumber (basisFamily (M i)))
      (fun _ _ => Nat.zero_le _) (mem_univ i)).trans hν
  have hcert := fun i => ordinary_certificate (M i) (hM i)
    (le_trans (Nat.mul_le_mul_right _ (Nat.add_le_add_right (hνi i) 1)) (by omega))
    (not_hasMatching_succ (by omega) fun B hB => basis_card (hM i) hB)
  choose U t h1 h2 h3 _ h5 using hcert
  refine cover_bound hr hn U t h1 h2 (le_trans (sum_le_sum fun i _ => ?_) hν) _ fun B hB => ?_
  · rw [h3]
    have e := Nat.lt_mul_div_succ (#(U i)) (h1 i)
    have : ((matchingNumber (basisFamily (M i)) + 1) * t i - 1) / t i <
        matchingNumber (basisFamily (M i)) + 1 := by
      have hpos : 1 * 1 ≤ (matchingNumber (basisFamily (M i)) + 1) * t i :=
        Nat.mul_le_mul (by omega) (h1 i)
      rw [Nat.div_lt_iff_lt_mul (h1 i)]; omega
    omega
  · rw [mem_biUnion] at hB
    obtain ⟨i, _, hi⟩ := hB
    exact ⟨i, h5 i hi⟩

end Covers

end MatroidBasisMatching
