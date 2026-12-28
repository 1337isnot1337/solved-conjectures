import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-!
# Macaulay growth

`growth l a` replaces each `u.choose v` in the greedy `l`-binomial expansion of `a` by
`(u + 1).choose (v + 1)`. The function `shad l` is its lower adjoint for `l ≥ 1`. It counts the
divisors of degree `l` of the first monomials of degree `l + 1` in colexicographic order.
-/

namespace GorensteinHilbertMinima

/-- **Macaulay growth.** The greedy expansion of `a` in degree `l + 1` starts with
`u.choose (l + 1)` for the largest `u` with `u.choose (l + 1) ≤ a`, and it continues with the
remainder in degree `l`. Each binomial coefficient `u.choose v` contributes
`(u + 1).choose (v + 1)`. -/
def growth : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, a =>
    let u := Nat.findGreatest (fun u ↦ u.choose (l + 1) ≤ a) (a + l)
    (u + 1).choose (l + 2) + growth l (a - u.choose (l + 1))

/-- `growthFrom l r` is Macaulay growth iterated from degree `l` to degree `r`. -/
def growthFrom (l r a : ℕ) : ℕ := Nat.rec a (fun n x ↦ growth (l + n) x) (r - l)

/-- The number of monomials of degree `l` in `v` variables. -/
local notation "mc" => Nat.multichoose

lemma mc_succ (v l : ℕ) : mc (v + 1) (l + 1) = mc v (l + 1) + mc (v + 1) l :=
  Nat.multichoose_succ_succ v l

lemma mc_succ₂ (v l : ℕ) : mc (v + 1) (l + 2) = mc v (l + 2) + mc (v + 1) (l + 1) :=
  mc_succ v (l + 1)

lemma mc_two (v : ℕ) : mc (v + 1) 2 = mc v 2 + (v + 1) := by
  rw [mc_succ₂, Nat.multichoose_one_right]

lemma mc_eq_choose (v l : ℕ) : mc v (l + 1) = (v + l).choose (l + 1) := by
  rw [Nat.multichoose_eq]
  rfl

lemma mc_mono {v w : ℕ} (h : v ≤ w) (l : ℕ) : mc v l ≤ mc w l := by
  induction h with
  | refl => rfl
  | step _ ih =>
    cases l with
    | zero => simp
    | succ l => rw [mc_succ]; omega

lemma mc_pos (v l : ℕ) : 1 ≤ mc (v + 1) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [mc_succ]; omega

lemma le_mc (v l : ℕ) : v ≤ mc v (l + 1) := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [mc_succ]
    have := mc_pos v l
    omega

/-- The first step of the greedy expansion. -/
lemma exists_step (l a : ℕ) : ∃ v a', a = mc v (l + 1) + a' ∧ a' < mc (v + 1) l := by
  let v := Nat.findGreatest (fun v ↦ mc v (l + 1) ≤ a) a
  have h1 : mc v (l + 1) ≤ a := by
    have := Nat.findGreatest_spec (P := fun v ↦ mc v (l + 1) ≤ a) (Nat.zero_le a) (by simp)
    exact this
  have h2 : a < mc (v + 1) (l + 1) := by
    by_contra! h
    have h3 : v + 1 ≤ a := (le_mc _ _).trans h
    have := Nat.le_findGreatest (P := fun v ↦ mc v (l + 1) ≤ a) h3 h
    change v + 1 ≤ v at this
    omega
  refine ⟨v, a - mc v (l + 1), by omega, ?_⟩
  rw [mc_succ] at h2
  omega

lemma growth_step {l v a : ℕ} (ha : a < mc (v + 1) l) :
    growth (l + 1) (mc v (l + 1) + a) = mc v (l + 2) + growth l a := by
  have h : Nat.findGreatest (fun u ↦ u.choose (l + 1) ≤ mc v (l + 1) + a) (mc v (l + 1) + a + l)
      = v + l := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨?_, fun _ ↦ ?_, fun n hn _ ↦ ?_⟩
    · have := le_mc v l
      omega
    · rw [← mc_eq_choose]
      omega
    · have h1 := Nat.choose_le_choose (l + 1) (show v + 1 + l ≤ n by omega)
      rw [← mc_eq_choose, mc_succ] at h1
      omega
  simp only [growth]
  rw [h, ← mc_eq_choose, Nat.add_sub_cancel_left, mc_eq_choose v (l + 1), add_assoc]

lemma growth_zero (l : ℕ) : growth l 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have := growth_step (l := l) (v := 0) (a := 0) (mc_pos 0 l)
    simpa [ih] using this

lemma growth_mc (l v : ℕ) : growth (l + 1) (mc v (l + 1)) = mc v (l + 2) := by
  have := growth_step (l := l) (v := v) (a := 0) (mc_pos v l)
  simpa [growth_zero] using this

lemma growth_step_le {l v a : ℕ} (ha : a ≤ mc (v + 1) (l + 1)) :
    growth (l + 2) (mc v (l + 2) + a) = mc v (l + 3) + growth (l + 1) a := by
  rcases ha.lt_or_eq with h | rfl
  · exact growth_step h
  · rw [← mc_succ, growth_mc, growth_mc, mc_succ v (l + 2)]

/-- The number of divisors of degree `l` of the first `s` monomials of degree `l + 1`. -/
def shad : ℕ → ℕ → ℕ
  | 0, s => min s 1
  | l + 1, s =>
    let v := Nat.findGreatest (fun v ↦ (v + (l + 1)).choose (l + 2) ≤ s) s
    (v + l).choose (l + 1) + shad l (s - (v + (l + 1)).choose (l + 2))

lemma shad_step {l v s : ℕ} (hs : s < mc (v + 1) (l + 1)) :
    shad (l + 1) (mc v (l + 2) + s) = mc v (l + 1) + shad l s := by
  have h : Nat.findGreatest (fun v' ↦ mc v' (l + 2) ≤ mc v (l + 2) + s) (mc v (l + 2) + s) = v := by
    rw [Nat.findGreatest_eq_iff]
    refine ⟨?_, fun _ ↦ by omega, fun n hn _ ↦ ?_⟩
    · have : v ≤ mc v (l + 2) := le_mc v (l + 1)
      omega
    · have h1 := mc_mono (show v + 1 ≤ n from hn) (l + 2)
      rw [mc_succ₂] at h1
      omega
  simp only [shad, ← mc_eq_choose]
  rw [h, Nat.add_sub_cancel_left]

lemma shad_zero (l : ℕ) : shad l 0 = 0 := by
  induction l with
  | zero => rfl
  | succ l ih =>
    have := shad_step (l := l) (v := 0) (s := 0) (mc_pos 0 _)
    simpa [ih] using this

lemma shad_mc (l v : ℕ) : shad (l + 1) (mc v (l + 2)) = mc v (l + 1) := by
  have := shad_step (l := l) (v := v) (s := 0) (mc_pos v _)
  simpa [shad_zero] using this

lemma shad_step_le {l v s : ℕ} (hs : s ≤ mc (v + 1) (l + 1)) :
    shad (l + 1) (mc v (l + 2) + s) = mc v (l + 1) + shad l s := by
  rcases hs.lt_or_eq with h | rfl
  · exact shad_step h
  · have h : shad l (mc (v + 1) (l + 1)) = mc (v + 1) l := by
      cases l with
      | zero => simp [shad]
      | succ l => rw [shad_mc]
    rw [h, ← mc_succ₂, shad_mc, mc_succ]

/-- **Adjunction** between growth and the shadow function. -/
theorem le_growth_iff (l : ℕ) : ∀ s a, s ≤ growth (l + 1) a ↔ shad (l + 1) s ≤ a := by
  induction l with
  | zero =>
    intro s a
    have h1 : growth 1 a = mc a 2 := by simpa using growth_mc 0 a
    obtain ⟨v, s', rfl, hs'⟩ := exists_step 1 s
    change _ ≤ growth 1 a ↔ shad 1 (mc v 2 + s') ≤ a
    have h2 : shad 1 (mc v 2 + s') = v + min s' 1 := by
      have := shad_step hs'
      rwa [zero_add, Nat.multichoose_one_right] at this
    rw [h1, h2]
    rw [Nat.multichoose_one_right] at hs'
    change mc v 2 + s' ≤ _ ↔ _
    rcases Nat.eq_zero_or_pos s' with rfl | hpos
    · rw [Nat.zero_min, add_zero, add_zero]
      constructor
      · intro h
        by_contra! hlt
        have h2 := mc_mono (show a + 1 ≤ v from hlt) 2
        rw [mc_two] at h2
        omega
      · exact fun h ↦ mc_mono h 2
    · rw [Nat.min_eq_right hpos]
      constructor
      · intro h
        by_contra! hlt
        have h2 := mc_mono (show a ≤ v by omega) 2
        omega
      · intro h
        have h2 := mc_mono h 2
        rw [mc_two] at h2
        omega
  | succ l ih =>
    intro s a
    obtain ⟨v, s', rfl, hs'⟩ := exists_step (l + 2) s
    obtain ⟨w, a', rfl, ha'⟩ := exists_step (l + 1) a
    rw [shad_step hs', growth_step ha']
    change mc v (l + 3) + s' ≤ mc w (l + 3) + growth (l + 1) a' ↔
      mc v (l + 2) + shad (l + 1) s' ≤ mc w (l + 2) + a'
    change s' < mc (v + 1) (l + 2) at hs'
    have hm : ∀ {x y : ℕ}, x < y → mc x (l + 3) + mc (x + 1) (l + 2) ≤ mc y (l + 3) ∧
        mc x (l + 2) + mc (x + 1) (l + 1) ≤ mc y (l + 2) := fun {x y} h ↦
      ⟨(mc_succ x (l + 2)).symm.le.trans (mc_mono h _),
        (mc_succ x (l + 1)).symm.le.trans (mc_mono h _)⟩
    rcases lt_trichotomy v w with h | rfl | h
    · obtain ⟨h1, h2⟩ := hm h
      have h3 : shad (l + 1) s' ≤ mc (v + 1) (l + 1) := by
        rw [← ih, growth_mc]
        exact hs'.le
      exact iff_of_true (by omega) (by omega)
    · rw [Nat.add_le_add_iff_left, Nat.add_le_add_iff_left, ih]
    · obtain ⟨h1, h2⟩ := hm h
      have h3 : growth (l + 1) a' < mc (w + 1) (l + 2) := by
        by_contra! h4
        rw [ih, shad_mc] at h4
        omega
      exact iff_of_false (by omega) (by omega)

lemma shad_mono (l : ℕ) {a b : ℕ} (h : a ≤ b) : shad l a ≤ shad l b := by
  cases l with
  | zero => exact min_le_min_right 1 h
  | succ l => rw [← le_growth_iff]; exact h.trans ((le_growth_iff l _ _).2 le_rfl)

/-- The number of divisors of degree `l` of the first `s` monomials of degree `l + n`. -/
def divs (l : ℕ) : ℕ → ℕ → ℕ
  | 0, s => s
  | n + 1, s => divs l n (shad (l + n) s)

lemma divs_mono (l n : ℕ) {a b : ℕ} (h : a ≤ b) : divs l n a ≤ divs l n b := by
  induction n generalizing a b with
  | zero => exact h
  | succ n ih => exact ih (shad_mono _ h)

lemma divs_zero_right (l n : ℕ) : divs l n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [divs, shad_zero, ih]

lemma growthFrom_self (l a : ℕ) : growthFrom l l a = a := by simp [growthFrom]

lemma growthFrom_succ (l n a : ℕ) :
    growthFrom l (l + n + 1) a = growth (l + n) (growthFrom l (l + n) a) := by
  simp [growthFrom, show l + n + 1 - l = n + 1 by omega]

theorem le_growthFrom_iff {l : ℕ} (hl : 1 ≤ l) (n s a : ℕ) :
    s ≤ growthFrom l (l + n) a ↔ divs l n s ≤ a := by
  induction n generalizing s with
  | zero => rw [add_zero, growthFrom_self, divs]
  | succ n ih =>
    obtain ⟨l, rfl⟩ : ∃ l', l = l' + 1 := ⟨l - 1, by omega⟩
    rw [← add_assoc, growthFrom_succ, divs, ← ih, show l + 1 + n = l + n + 1 by ring,
      le_growth_iff]

lemma divs_step {l n v s : ℕ} (hs : s ≤ mc (v + 1) (l + n)) :
    divs (l + 1) n (mc v (l + 1 + n) + s) = mc v (l + 1) + divs l n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    have h1 : shad (l + n) s ≤ mc (v + 1) (l + n) := by
      rcases Nat.eq_zero_or_pos (l + n) with h | h
      · rw [h]; simp [shad]
      · obtain ⟨m, hm⟩ : ∃ m, l + n = m + 1 := ⟨l + n - 1, by omega⟩
        rw [hm, ← le_growth_iff, growth_mc]
        rwa [← add_assoc, hm] at hs
    rw [divs, divs, show l + 1 + (n + 1) = l + n + 2 by ring, show l + 1 + n = l + n + 1 by ring,
      shad_step_le (l := l + n) hs, ← ih h1, show l + 1 + n = l + n + 1 by ring]

lemma divs_zero_left {s : ℕ} (hs : 1 ≤ s) (n : ℕ) : divs 0 (n + 1) s = 1 := by
  induction n generalizing s with
  | zero => simp [divs, shad, hs]
  | succ n ih =>
    rw [divs]
    apply ih
    by_contra! h
    have h1 : shad (0 + n + 1) s ≤ 0 := by
      rw [show 0 + n + 1 = 0 + (n + 1) by ring]; omega
    rw [← le_growth_iff, growth_zero] at h1
    omega

/-- The number of all divisors of the first `s` monomials of degree `l`. -/
def allDivs (l s : ℕ) : ℕ := ∑ j ∈ Finset.range (l + 1), divs j (l - j) s

lemma allDivs_mono (l : ℕ) {a b : ℕ} (h : a ≤ b) : allDivs l a ≤ allDivs l b :=
  Finset.sum_le_sum fun _ _ ↦ divs_mono _ _ h

lemma allDivs_zero (l : ℕ) : allDivs l 0 = 0 :=
  Finset.sum_eq_zero fun _ _ ↦ divs_zero_right _ _

lemma sum_mc (v l : ℕ) : ∑ j ∈ Finset.range (l + 1), mc v j = mc (v + 1) l := by
  induction l with
  | zero => simp
  | succ l ih => rw [Finset.sum_range_succ, ih, mc_succ, add_comm]

lemma allDivs_step {l v s : ℕ} (hs : s ≤ mc (v + 1) l) (hpos : 1 ≤ mc v (l + 1) + s) :
    allDivs (l + 1) (mc v (l + 1) + s) = mc (v + 1) (l + 1) + allDivs l s := by
  rw [allDivs, Finset.sum_range_succ', Nat.sub_zero, divs_zero_left hpos,
    ← sum_mc, Finset.sum_range_succ' (fun j ↦ mc v j), Nat.multichoose_zero_right]
  have : ∀ j ∈ Finset.range (l + 1), divs (j + 1) (l + 1 - (j + 1)) (mc v (l + 1) + s)
      = mc v (j + 1) + divs j (l - j) s := by
    intro j hj
    have hj' : j ≤ l := by rw [Finset.mem_range] at hj; omega
    have h1 := divs_step (l := j) (n := l - j) (v := v) (s := s)
      (by rwa [Nat.add_sub_cancel' hj'])
    rw [show j + 1 + (l - j) = l + 1 by omega] at h1
    rw [show l + 1 - (j + 1) = l - j by omega, h1]
  rw [Finset.sum_congr rfl this, Finset.sum_add_distrib, allDivs]
  ring

lemma allDivs_mc (v l : ℕ) : allDivs (l + 1) (mc (v + 1) (l + 1)) = mc (v + 2) (l + 1) := by
  have := allDivs_step (l := l) (v := v + 1) (s := 0) (Nat.zero_le _) (mc_pos v _)
  simpa [allDivs_zero] using this

/-- The numerical part of the induction for Macaulay's theorem. -/
theorem allDivs_add_growth_le (l s : ℕ) :
    allDivs (l + 1) s + growth (l + 1) s ≤ growth (l + 1) (allDivs (l + 1) s) := by
  induction l generalizing s with
  | zero =>
    have h1 : ∀ a, growth 1 a = mc a 2 := fun a ↦ by simpa using growth_mc 0 a
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [allDivs_zero, growth_zero]
    have : allDivs 1 s = s + 1 := by
      simp only [allDivs, Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Nat.sub_zero,
        Nat.sub_self, divs_zero_left hs, divs]
      ring
    rw [zero_add, h1, h1, this, mc_two]
    omega
  | succ l ih =>
    rcases Nat.eq_zero_or_pos s with rfl | hs
    · simp [allDivs_zero, growth_zero]
    obtain ⟨v, s', rfl, hs'⟩ := exists_step (l + 1) s
    have h1 : allDivs (l + 1) s' ≤ mc (v + 2) (l + 1) := by
      rw [← allDivs_mc]
      exact allDivs_mono _ hs'.le
    rw [allDivs_step hs'.le hs, growth_step hs', growth_step_le h1]
    have h2 : mc (v + 1) (l + 3) = mc v (l + 3) + mc (v + 1) (l + 2) := mc_succ v (l + 2)
    have := ih s'
    change mc (v + 1) (l + 2) + allDivs (l + 1) s' + (mc v (l + 3) + growth (l + 1) s') ≤
      mc (v + 1) (l + 3) + _
    omega

lemma shad_succ_le (l s : ℕ) : shad l (s + 1) ≤ shad l s + 1 := by
  induction l generalizing s with
  | zero => simp only [shad]; omega
  | succ l ih =>
    obtain ⟨v, s', rfl, hs'⟩ := exists_step (l + 1) s
    rw [add_assoc, shad_step_le (show s' + 1 ≤ _ from hs'), shad_step_le (Nat.le_of_lt hs')]
    have := ih s'
    omega

lemma growth_add_le (l a d : ℕ) : growth (l + 1) a + d ≤ growth (l + 1) (a + d) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    refine (Nat.succ_le_succ ih).trans ?_
    rw [Nat.succ_eq_add_one, ← add_assoc, le_growth_iff]
    exact (shad_succ_le _ _).trans (Nat.succ_le_succ ((le_growth_iff _ _ _).1 le_rfl))

/-- If `a` is at least the number of divisors, the growth of `a` exceeds that of `s` by `a`. -/
theorem add_growth_le {l s a : ℕ} (h : allDivs (l + 1) s ≤ a) :
    a + growth (l + 1) s ≤ growth (l + 1) a := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le h
  have h1 := allDivs_add_growth_le l s
  have h2 := growth_add_le l (allDivs (l + 1) s) d
  omega

end GorensteinHilbertMinima
