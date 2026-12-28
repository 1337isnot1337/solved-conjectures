import Conjectures.YangKappaDepth.Basic

/-!
# The altered sequence: admissibility, depth, and its iterates

All statements in this file are about integers.  `A` is the sequence of equation (5) of the
written proof, and `raise W` is its first iterate.
-/

namespace YangKappaDepth

/-- The decrement `min {79, j - 714, 883 - j}` on `714 < j < 883`, and zero elsewhere. -/
def e (j : ℕ) : ℤ := max 0 (min 79 (min ((j : ℤ) - 714) (883 - j)))

/-- The greedy sequence with entry 82 raised by one and the entries in `(714, 883)` lowered. -/
def b (n : ℕ) : ℤ := W n + (if n = 82 then 1 else 0) - e n

/-- The line demanded at `n` by the lowered entry `j`. -/
def repair (j n : ℕ) : ℤ := ell j n + ((j : ℤ) - 3) * e j

/-- Raise a sequence just enough to meet all the lines `repair j`, `714 < j < 883`. -/
def raise (B : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n ≤ 3 then init n else (Finset.Ioo 714 883).fold max (B n) (fun j => repair j n)

/-- The counterexample, equation (5) of the written proof. -/
def A : ℕ → ℤ := raise b

theorem e_nonneg (j : ℕ) : 0 ≤ e j := le_max_left _ _
theorem e_le (j : ℕ) : e j ≤ 79 := max_le (by norm_num) (min_le_left _ _)
theorem e_out {j : ℕ} (h : j ≤ 714 ∨ 883 ≤ j) : e j = 0 := by unfold e; omega
theorem e_in {j : ℕ} (h1 : 714 < j) (h2 : j < 883) :
    e j = min 79 (min ((j : ℤ) - 714) (883 - j)) := by unfold e; omega

theorem raise_small (B : ℕ → ℤ) {n : ℕ} (hn : n ≤ 3) : raise B n = init n := ite_eq_left hn

theorem raise_eq_fold (B : ℕ → ℤ) {n : ℕ} (hn : 4 ≤ n) :
    raise B n = (Finset.Ioo 714 883).fold max (B n) (fun j => repair j n) :=
  ite_eq_right (by omega)

theorem le_raise (B : ℕ → ℤ) {n : ℕ} (hn : 4 ≤ n) : B n ≤ raise B n := by
  rw [raise_eq_fold B hn]; exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

theorem repair_le_raise (B : ℕ → ℤ) {j n : ℕ} (hn : 4 ≤ n) (h1 : 714 < j) (h2 : j < 883) :
    repair j n ≤ raise B n := by
  rw [raise_eq_fold B hn]
  exact (Finset.le_fold_max _).2 (Or.inr ⟨j, Finset.mem_Ioo.2 ⟨h1, h2⟩, le_rfl⟩)

theorem raise_attained (B : ℕ → ℤ) {n : ℕ} (hn : 4 ≤ n) :
    raise B n = B n ∨ ∃ j, 714 < j ∧ j < 883 ∧ raise B n = repair j n := by
  have h := (raise_eq_fold B hn).le
  rcases (Finset.le_fold_max _).1 h with h | ⟨j, hj, h⟩
  · exact Or.inl (le_antisymm h (le_raise B hn))
  · rw [Finset.mem_Ioo] at hj
    exact Or.inr ⟨j, hj.1, hj.2, le_antisymm h (repair_le_raise B hn hj.1 hj.2)⟩

theorem raise_gap (B : ℕ → ℤ) {n : ℕ} (hn : 4 ≤ n) (hB : B n + 8 ≤ B (n + 1)) :
    raise B n + 8 ≤ raise B (n + 1) := by
  rcases raise_attained B hn with h | ⟨j, h1, h2, h⟩
  · have := le_raise B (n := n + 1) (by omega)
    linarith
  · have := repair_le_raise B (n := n + 1) (by omega) h1 h2
    rw [repair, ell_shift] at this
    rw [h, repair]
    push_cast at this
    omega

/-- Every line except number 82 stays below the lowered sequence. -/
theorem ell_other {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n) (h82 : k ≠ 82) :
    ell k n ≤ W n - e n := by
  by_cases hJ : n ≤ 714 ∨ 883 ≤ n
  · rw [e_out hJ]; linarith [ell_le_W hk hn]
  · have h1 : 714 < n := by omega
    have h2 : n < 883 := by omega
    rw [W_mid h1.le h2.le, e_in h1 h2]
    rcases Nat.lt_or_gt_of_ne h82 with h | h
    · have := ell_le_81 hk (by omega) h1.le
      rw [ell_81] at this
      omega
    · have := ell_le_83 (by omega : 83 ≤ k) h2.le
      rw [ell_83] at this
      omega

theorem le_b (n : ℕ) : W n - e n ≤ b n := by
  unfold b; split_ifs <;> linarith

/-- Through 83000 no repair is needed. -/
theorem repair_early {j n : ℕ} (hn : n ≤ 83000) (h1 : 714 < j) (h2 : j < 883) :
    repair j n ≤ ell 714 n := by
  have hn' : (n : ℤ) ≤ 83000 := by exact_mod_cast hn
  have hj1 : (714 : ℤ) < j := by exact_mod_cast h1
  have hj2 : (j : ℤ) < 883 := by exact_mod_cast h2
  have h := ell_down (i := 714) (j := j) n 1702 h1.le fun m hm _ => by
    have := E_mono (i := 714) (j := m) (by norm_num) hm
    rw [E_714] at this; linarith
  have he : e j ≤ j - 714 := by rw [e_in h1 h2]; omega
  have := mul_le_mul (by linarith : (j : ℤ) - 3 ≤ 879) he (e_nonneg j) (by norm_num)
  push_cast at h
  rw [repair]; linarith

/-- From 113000 on no repair is needed. -/
theorem repair_late {j n : ℕ} (hn : 113000 ≤ n) (h1 : 714 < j) (h2 : j < 883) :
    repair j n ≤ ell 883 n := by
  have hn' : (113000 : ℤ) ≤ n := by exact_mod_cast hn
  have hj1 : (714 : ℤ) < j := by exact_mod_cast h1
  have hj2 : (j : ℤ) < 883 := by exact_mod_cast h2
  have h := ell_up (i := j) (j := 883) n 1586 h2.le fun m hm hm' => by
    have := E_mono (i := m) (j := 882) (by omega) (by omega)
    rw [E_882] at this; linarith
  have he : e j ≤ 883 - j := by rw [e_in h1 h2]; omega
  have := mul_le_mul (by linarith : (j : ℤ) - 3 ≤ 879) he (e_nonneg j) (by norm_num)
  push_cast at h
  rw [repair]; linarith

/-- The repairs are confined to `83000 < n < 113000`. -/
theorem raise_outside {B : ℕ → ℤ} {n : ℕ} (hn : 4 ≤ n) (hB : W n - e n ≤ B n)
    (h : n ≤ 83000 ∨ 113000 ≤ n) : raise B n = B n := by
  rcases raise_attained B hn with h' | ⟨j, h1, h2, h'⟩
  · exact h'
  · apply le_antisymm _ (le_raise B hn)
    rw [h']
    rcases h with h | h
    · exact (repair_early h h1 h2).trans ((ell_other (by norm_num) hn (by norm_num)).trans hB)
    · exact (repair_late h h1 h2).trans ((ell_other (by norm_num) hn (by norm_num)).trans hB)

theorem repair_le {j n : ℕ} (hn : 4 ≤ n) (h1 : 714 < j) (h2 : j < 883) :
    repair j n ≤ W n + 69441 := by
  have hj1 : (714 : ℤ) < j := by exact_mod_cast h1
  have hj2 : (j : ℤ) < 883 := by exact_mod_cast h2
  have := mul_le_mul (by linarith : (j : ℤ) - 3 ≤ 879) (e_le j) (e_nonneg j) (by norm_num)
  have := ell_le_W (k := j) (n := n) (by omega) hn
  rw [repair]; linarith

/-- Location of the repairs, first part. -/
theorem A_eq_b {n : ℕ} (hn : 4 ≤ n) (h : n < 83000 ∨ 113000 ≤ n) : A n = b n :=
  raise_outside hn (le_b n) (h.imp le_of_lt id)

/-- Location of the repairs, second part. -/
theorem A_sub_b {n : ℕ} (hn : 4 ≤ n) : 0 ≤ A n - b n ∧ A n - b n < 70000 := by
  refine ⟨sub_nonneg.2 (le_raise b hn), ?_⟩
  rcases raise_attained b hn with h | ⟨j, h1, h2, h⟩
  · rw [A, h]; norm_num
  · have := repair_le hn h1 h2
    have := le_b n
    have := e_le n
    rw [A, h]; linarith

theorem A_small {n : ℕ} (hn : n ≤ 3) : A n = init n := raise_small b hn

theorem A_before {n : ℕ} (hn : n < 82) : A n = W n := by
  by_cases h3 : n ≤ 3
  · rw [A_small h3, W_small h3]
  · rw [A_eq_b (by omega) (by omega), b, e_out (by omega), ite_eq_right (by omega)]; ring

theorem A_82 : A 82 = 633 := by
  rw [A_eq_b (by omega) (by omega), b, e_out (by omega), W_82]; rfl

/-- The 168 lowered entries. -/
theorem A_mid {n : ℕ} (h1 : 714 < n) (h2 : n < 883) :
    A n = W n - min 79 (min ((n : ℤ) - 714) (883 - n)) := by
  rw [A_eq_b (by omega) (by omega), b, ite_eq_right (by omega), e_in h1 h2]; ring

theorem A_mid_lt {n : ℕ} (h1 : 714 < n) (h2 : n < 883) : A n < W n := by
  rw [A_mid h1 h2]; omega

theorem A_ge {n : ℕ} (h : n ≤ 714 ∨ 883 ≤ n) : W n ≤ A n := by
  by_cases h3 : n ≤ 3
  · rw [A_small h3, W_small h3]
  · have := le_b n
    have := le_raise b (n := n) (by omega)
    rw [e_out h] at *
    rw [A]; linarith

theorem A_eq_W {n : ℕ} (h : n < 82 ∨ (82 < n ∧ n ≤ 714) ∨ (883 ≤ n ∧ n < 83000) ∨ 113000 ≤ n) :
    A n = W n := by
  by_cases h82 : n < 82
  · exact A_before h82
  · rw [A_eq_b (by omega) (by omega), b, e_out (by omega), ite_eq_right (by omega)]; ring

theorem b_gap {n : ℕ} (hn : 4 ≤ n) : b n + 8 ≤ b (n + 1) := by
  by_cases h1 : n = 81
  · subst h1; simp only [b, Nat.reduceAdd, W_81, W_82]; decide
  by_cases h2 : n = 82
  · subst h2; simp only [b, Nat.reduceAdd, W_83, W_82]; decide
  have hs : b n = W n - e n := by rw [b, ite_eq_right h2]; ring
  have hs' : b (n + 1) = W (n + 1) - e (n + 1) := by rw [b, ite_eq_right (by omega)]; ring
  rw [hs, hs']
  by_cases hJ : 714 ≤ n ∧ n < 883
  · rw [W_mid hJ.1 hJ.2.le, W_mid (by omega) (by omega)]
    unfold e; push_cast; omega
  · have := W_gap hn
    rw [e_out (j := n) (by omega), e_out (j := n + 1) (by omega)]; linarith

/-- A convenient sufficient criterion for membership in the third class. -/
theorem isKappa22_of {a : ℕ → ℤ} (h0 : ∀ n, n ≤ 3 → a n = init n) (h4 : 8 ≤ a 4)
    (hgap : ∀ n, 4 ≤ n → a n + 8 ≤ a (n + 1))
    (hc : ∀ n, 5 ≤ n → ∀ k, 4 ≤ k → line kappa22 a k n ≤ a n) : IsKappa kappa22 a := by
  have h1 : a 1 = 1 := h0 1 (by norm_num)
  have h2 : a 2 = 2 := h0 2 (by norm_num)
  have h3 : a 3 = 4 := h0 3 (by norm_num)
  have hs : ∀ n, 1 ≤ n → a n < a (n + 1) := by
    intro n hn
    by_cases h : 4 ≤ n
    · linarith [hgap n h]
    · interval_cases n <;> norm_num [h1, h2, h3]; linarith
  refine ⟨?_, hs, fun n _ hn => h0 n hn, ?_, ?_, hc⟩
  · intro n hn
    induction n, hn using Nat.le_induction with
    | base => rw [h1]; norm_num
    | succ n hn ih => linarith [hs n hn]
  · exact h4
  · intro n hn
    change 5 ≤ n at hn
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    exact hgap m (by omega)

theorem line_anti {a c : ℕ → ℤ} {k : ℕ} (n : ℕ) (hk : 4 ≤ k) (h : a k ≤ c k) :
    line kappa22 c k n ≤ line kappa22 a k n := by
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have := mul_le_mul_of_nonneg_left h (by linarith : (0 : ℤ) ≤ k - 3)
  rw [line22, line22]; linarith

/-- A sequence with the right start and gaps that lies above the greedy one is admissible. -/
theorem isKappa22_of_ge {a : ℕ → ℤ} (h0 : ∀ n, n ≤ 3 → a n = init n)
    (hgap : ∀ n, 4 ≤ n → a n + 8 ≤ a (n + 1)) (hge : ∀ n, 4 ≤ n → W n ≤ a n) :
    IsKappa kappa22 a := by
  refine isKappa22_of h0 ?_ hgap ?_
  · have := hge 4 le_rfl
    have := W_ge_base (n := 4) le_rfl
    push_cast at this; linarith
  · intro n hn k hk
    exact (line_anti n hk (hge k hk)).trans ((ell_le_W hk (by omega)).trans (hge n (by omega)))

theorem W_isKappa : IsKappa kappa22 W :=
  isKappa22_of_ge (fun _ => W_small) (fun _ => W_gap) fun _ _ => le_rfl

/-- The counterexample belongs to the class `κ₂₂`. -/
theorem A_isKappa : IsKappa kappa22 A := by
  refine isKappa22_of (fun _ => A_small) ?_ (fun n hn => raise_gap b hn (b_gap hn)) ?_
  · rw [A_before (by norm_num), W_base] <;> norm_num
  · intro n hn k hk
    have hn4 : 4 ≤ n := by omega
    have hb := (le_b n).trans (le_raise b hn4)
    change _ ≤ raise b n
    by_cases h82 : k = 82
    · subst h82
      have h1 : line kappa22 A 82 n = ell 82 n - 79 := by
        rw [ell, line22, line22, A_82, W_82]; push_cast; ring
      have := ell_le_W (k := 82) (by norm_num) hn4
      have := e_le n
      linarith
    · by_cases hJ : 714 < k ∧ k < 883
      · have h1 : line kappa22 A k n = repair k n := by
          rw [repair, ell, line22, line22, A_mid hJ.1 hJ.2, e_in hJ.1 hJ.2]; ring
        rw [h1]
        exact repair_le_raise b hn4 hJ.1 hJ.2
      · exact (line_anti n hk (A_ge (by omega))).trans ((ell_other hk hn4 h82).trans hb)

theorem A_depth : depth W A = 82 := by
  have := depth_eq (r := W) (a := A) (h := 82) (by norm_num) (by rw [A_82, W_82]; norm_num)
    fun n _ hn => A_before hn
  exact_mod_cast this

/-! ## The iterates -/

/-- The first iterate restores entry 82 and the lowered entries, and keeps the repairs. -/
theorem T_A : T kappa22 W A = raise W := by
  rw [T_eq kappa22 (h := 82) (by norm_num) (by rw [A_82, W_82]; norm_num)
    fun n _ hn => A_before hn]
  funext n
  by_cases h3 : n ≤ 3
  · rw [ite_eq_left (by omega), raise_small _ h3, W_small h3]
  have hn : 4 ≤ n := by omega
  have hWe : W n - e n ≤ W n := by linarith [e_nonneg n]
  have h82 := ell_le_W (k := 82) (by norm_num) hn
  split_ifs with h
  · exact (raise_outside hn hWe (by omega)).symm
  · change max (A n) (ell 82 n) = _
    by_cases hJ : 714 < n ∧ n < 883
    · rw [raise_outside hn hWe (by omega), max_eq_right, ell_82, W_mid hJ.1.le hJ.2.le]
      rw [ell_82, ← W_mid hJ.1.le hJ.2.le]
      exact (A_mid_lt hJ.1 hJ.2).le
    · rw [max_eq_left (h82.trans (A_ge (by omega))), A, raise_eq_fold _ hn, raise_eq_fold _ hn, b,
        e_out (by omega), ite_eq_right (by omega), add_zero, sub_zero]

/-- A property shared by all positive iterates of `A`: they have the right start and gaps, lie
above `W`, and agree with `W` from index 113000 on. -/
structure Above (a : ℕ → ℤ) : Prop where
  small : ∀ n, n ≤ 3 → a n = init n
  gap : ∀ n, 4 ≤ n → a n + 8 ≤ a (n + 1)
  ge : ∀ n, W n ≤ a n
  late : ∀ n, 113000 ≤ n → a n = W n

theorem Above.isKappa {a : ℕ → ℤ} (h : Above a) : IsKappa kappa22 a :=
  isKappa22_of_ge h.small h.gap fun n _ => h.ge n

theorem raise_W_above : Above (raise W) := by
  refine ⟨fun _ => raise_small W, fun n hn => raise_gap W hn (W_gap hn), fun n => ?_,
    fun n hn => ?_⟩
  · by_cases h : n ≤ 3
    · rw [raise_small W h, W_small h]
    · exact le_raise W (by omega)
  · exact raise_outside (by omega) (by linarith [e_nonneg n]) (Or.inr hn)

/-- Above the greedy sequence the operation simply resets the first excess entry. -/
theorem T_above {a : ℕ → ℤ} (ha : Above a) {h : ℕ} (h1 : 1 ≤ h) (hne : a h ≠ W h)
    (hlt : ∀ n, 1 ≤ n → n < h → a n = W n) :
    T kappa22 W a = Function.update a h (W h) := by
  have h4 : 4 ≤ h := by
    by_contra h4
    exact hne (by rw [ha.small h (by omega), W_small (by omega)])
  rw [T_eq kappa22 h1 hne hlt]
  funext n
  rw [Function.update_apply]
  rcases lt_trichotomy n h with h' | rfl | h'
  · rw [ite_eq_left h'.le, ite_eq_right h'.ne]
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · rw [ha.small 0 (by norm_num), W_small (by norm_num)]
    · exact (hlt n hn h').symm
  · simp
  · rw [ite_eq_right (by omega), ite_eq_right h'.ne']
    exact max_eq_left ((ell_le_W h4 (by omega)).trans (ha.ge n))

theorem Above.T {a : ℕ → ℤ} (ha : Above a) : Above (T kappa22 W a) := by
  rcases first_or W a with h | ⟨h, h1, hne, hlt⟩
  · rwa [T_id kappa22 h]
  · rw [T_above ha h1 hne hlt]
    have h4 : 4 ≤ h := by
      by_contra h4
      exact hne (by rw [ha.small h (by omega), W_small (by omega)])
    refine ⟨fun n hn => ?_, fun n hn => ?_, fun n => ?_, fun n hn => ?_⟩
    · rw [Function.update_apply, ite_eq_right (by omega), ha.small n hn]
    · have := ha.gap n hn
      have := W_gap hn
      have := ha.ge (n + 1)
      simp only [Function.update_apply]
      split_ifs with h2 h3 h3
      · omega
      · subst h2; linarith
      · subst h3; rw [hlt n (by omega) (by omega)]; linarith
      · linarith
    · rw [Function.update_apply]; split_ifs with h2
      · rw [h2]
      · exact ha.ge n
    · rw [Function.update_apply]; split_ifs with h2
      · rw [h2]
      · exact ha.late n hn

theorem iterate_above (m : ℕ) : Above ((T kappa22 W)^[m] (raise W)) ∧
    ∀ n, n ≤ m → (T kappa22 W)^[m] (raise W) n = W n := by
  induction m with
  | zero =>
    rw [Function.iterate_zero_apply]
    refine ⟨raise_W_above, fun n hn => ?_⟩
    rw [raise_small W (by omega), W_small (by omega)]
  | succ m ih =>
    obtain ⟨ha, hm⟩ := ih
    rw [Function.iterate_succ_apply']
    refine ⟨ha.T, fun n hn => ?_⟩
    set a := (T kappa22 W)^[m] (raise W) with hadef
    rcases first_or W a with h | ⟨h, h1, hne, hlt⟩
    · rw [T_id kappa22 h]
      rcases Nat.eq_zero_or_pos n with rfl | hn0
      · exact hm 0 (by omega)
      · exact h n hn0
    · rw [T_above ha h1 hne hlt, Function.update_apply]
      split_ifs with h2
      · rw [h2]
      · have : m < h := by
          by_contra hh; exact hne (hm h (by omega))
        rcases Nat.eq_zero_or_pos n with rfl | hn0
        · exact hm 0 (by omega)
        · exact hlt n hn0 (by omega)

theorem iterate_A (m : ℕ) :
    (T kappa22 W)^[m + 1] A = (T kappa22 W)^[m] (raise W) := by
  rw [Function.iterate_succ_apply, T_A]

/-- Every positive iterate of the counterexample is admissible and lies above `W`. -/
theorem iterate_A_above {m : ℕ} (hm : 1 ≤ m) : Above ((T kappa22 W)^[m] A) := by
  obtain ⟨i, rfl⟩ : ∃ i, m = i + 1 := ⟨m - 1, by omega⟩
  rw [iterate_A]; exact (iterate_above i).1

/-- After finitely many steps the iteration reaches the greedy sequence and stays there. -/
theorem iterate_A_final {i : ℕ} (hi : 113000 ≤ i) : (T kappa22 W)^[i + 1] A = W := by
  rw [iterate_A]
  funext n
  rcases le_total n i with h | h
  · exact (iterate_above i).2 n h
  · exact (iterate_above i).1.late n (hi.trans h)

end YangKappaDepth
