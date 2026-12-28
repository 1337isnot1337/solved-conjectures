import Conjectures.GorensteinHilbertMinima.Formula

/-!
# The bound of Migliore, Nagel and Zanello

The lower bound for the entry `h_2`, given `h_1 = r` and the socle degree `e`, is a sum over the
greedy `(e - 1)`-binomial expansion of `r`. The least entry is compared with this bound.
-/

namespace GorensteinHilbertMinima

open Finset

local notation "mc" => Nat.multichoose

/-- The sum of `f u v` over the terms `u.choose v` of the greedy `l`-binomial expansion of `a`. The
expansion takes the largest `u` with `u.choose l ≤ a`, continues with the remainder in degree
`l - 1`, and ends when the remainder is zero. -/
def expansionSum (f : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | l + 1, a =>
    if a = 0 then 0 else
      let u := Nat.findGreatest (fun u ↦ u.choose (l + 1) ≤ a) (a + l)
      f u (l + 1) + expansionSum f l (a - u.choose (l + 1))

/-- The lower bound `L` of Migliore, Nagel and Zanello for `h_2`, given `h_1 = r`: the sum of
`(u - 1).choose (v - 1) + (u - e + 2).choose (v - e + 3)` over the terms `u.choose v` of the greedy
`(e - 1)`-binomial expansion of `r`. The second summand is zero if its lower index is negative or
larger than its upper index. -/
def mnzBound (e r : ℕ) : ℕ :=
  expansionSum (fun u v ↦ (u - 1).choose (v - 1) +
    if e ≤ v + 3 ∧ v + 1 ≤ u then (u + 2 - e).choose (v + 3 - e) else 0) (e - 1) r

variable (f : ℕ → ℕ → ℕ)

lemma expansionSum_zero (l : ℕ) : expansionSum f l 0 = 0 := by
  cases l <;> simp [expansionSum]

lemma findGreatest_eq {l v a : ℕ} (ha : a < mc (v + 1) l) :
    Nat.findGreatest (fun u ↦ u.choose (l + 1) ≤ mc v (l + 1) + a) (mc v (l + 1) + a + l) = v + l := by
  rw [Nat.findGreatest_eq_iff]
  refine ⟨?_, fun _ ↦ ?_, fun n hn _ ↦ ?_⟩
  · have := le_mc v l
    omega
  · rw [← mc_eq_choose]
    omega
  · have h1 := Nat.choose_le_choose (l + 1) (show v + 1 + l ≤ n by omega)
    rw [← mc_eq_choose, mc_succ] at h1
    omega

lemma expansionSum_step {l v a : ℕ} (ha : a < mc (v + 2) l) :
    expansionSum f (l + 1) (mc (v + 1) (l + 1) + a) = f (v + 1 + l) (l + 1) + expansionSum f l a := by
  have := mc_pos v (l + 1)
  rw [expansionSum, ite_eq_right (by omega)]
  simp only
  rw [findGreatest_eq ha, ← mc_eq_choose, Nat.add_sub_cancel_left]

/-- Induction along the greedy expansion. -/
lemma expansion_induction {P : ℕ → ℕ → Prop} (h0 : ∀ l, P l 0)
    (hs : ∀ l v a, a < mc (v + 2) l → P l a → P (l + 1) (mc (v + 1) (l + 1) + a)) (l : ℕ) :
    ∀ r, 1 ≤ l ∨ r = 0 → P l r := by
  induction l with
  | zero =>
    intro r hr
    obtain rfl : r = 0 := by omega
    exact h0 0
  | succ l ih =>
    intro r _
    obtain ⟨v, a, rfl, ha⟩ := exists_step l r
    cases v with
    | zero =>
      rw [Nat.multichoose_one] at ha
      obtain rfl : a = 0 := by omega
      rw [Nat.multichoose_zero_succ]
      exact h0 _
    | succ v =>
      refine hs l v a ha (ih a ?_)
      cases l with
      | zero =>
        rw [Nat.multichoose_zero_right] at ha
        omega
      | succ l => exact Or.inl (Nat.succ_pos l)

/-- The terms of the greedy expansion add up to the number. -/
lemma expansionSum_choose {l r : ℕ} (h : 1 ≤ l ∨ r = 0) :
    expansionSum (fun u v ↦ u.choose v) l r = r := by
  refine expansion_induction (P := fun l r ↦ expansionSum (fun u v ↦ u.choose v) l r = r)
    (fun l ↦ expansionSum_zero _ l) (fun l v a ha ih ↦ ?_) l r h
  rw [expansionSum_step _ ha, ih, mc_eq_choose]

/-- Macaulay growth in terms of the greedy expansion. -/
lemma growth_eq_expansionSum {l r : ℕ} (h : 1 ≤ l ∨ r = 0) :
    growth l r = expansionSum (fun u v ↦ (u + 1).choose (v + 1)) l r := by
  refine expansion_induction (P := fun l r ↦ growth l r =
    expansionSum (fun u v ↦ (u + 1).choose (v + 1)) l r)
    (fun l ↦ by rw [growth_zero, expansionSum_zero]) (fun l v a ha ih ↦ ?_) l r h
  rw [expansionSum_step _ ha, growth_step ha, ih, mc_eq_choose,
    show v + 1 + (l + 1) = v + 1 + l + 1 by omega]

/-- The sum of `(u - 1).choose v` over the expansion. -/
def reduced : ℕ → ℕ → ℕ := expansionSum fun u v ↦ (u - 1).choose v

lemma reduced_step {l v a : ℕ} (ha : a < mc (v + 2) l) :
    reduced (l + 1) (mc (v + 1) (l + 1) + a) = mc v (l + 1) + reduced l a := by
  rw [reduced, expansionSum_step _ ha, mc_eq_choose, show v + 1 + l - 1 = v + l by omega]

lemma one_le_allDivs (l : ℕ) {s : ℕ} (hs : 1 ≤ s) : 1 ≤ allDivs l s :=
  (one_le_divs 0 (l - 0) hs).trans
    (Finset.single_le_sum (f := fun j ↦ divs j (l - j) s) (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.2 (Nat.succ_pos l)))

lemma allDivs_multichoose (l v : ℕ) : allDivs l (mc (v + 1) l) = mc (v + 2) l := by
  cases l with
  | zero => simp [allDivs, divs]
  | succ l => exact allDivs_mc v l

lemma allDivs_reduced {l r : ℕ} (h : 1 ≤ l ∨ r = 0) :
    allDivs l (reduced l r) ≤ r ∧ r < allDivs l (reduced l r + 1) := by
  refine expansion_induction (P := fun l r ↦ allDivs l (reduced l r) ≤ r ∧
    r < allDivs l (reduced l r + 1)) (fun l ↦ ?_) (fun l v a ha ih ↦ ?_) l r h
  · rw [reduced, expansionSum_zero, allDivs_zero]
    exact ⟨le_rfl, one_le_allDivs l le_rfl⟩
  · have h1 : reduced l a < mc (v + 1) l := by
      by_contra! h1
      have := allDivs_mono l h1
      rw [allDivs_multichoose] at this
      omega
    rw [reduced_step ha]
    constructor
    · rcases Nat.eq_zero_or_pos (mc v (l + 1) + reduced l a) with h2 | h2
      · rw [h2, allDivs_zero]
        exact Nat.zero_le _
      · rw [allDivs_step h1.le h2]
        exact Nat.add_le_add_left ih.1 _
    · rw [add_assoc, allDivs_step h1 (by omega)]
      exact Nat.add_lt_add_left ih.2 _

lemma reduced_lt {l v a : ℕ} (hl : 1 ≤ l ∨ a = 0) (ha : a < mc (v + 2) l) :
    reduced l a < mc (v + 1) l := by
  by_contra! h1
  have := allDivs_mono l h1
  rw [allDivs_multichoose] at this
  have := (allDivs_reduced hl).1
  omega

lemma expansionSum_add_reduced {l r : ℕ} (h : 1 ≤ l ∨ r = 0) :
    expansionSum (fun u v ↦ (u - 1).choose (v - 1)) l r + reduced l r = r := by
  refine expansion_induction (P := fun l r ↦
    expansionSum (fun u v ↦ (u - 1).choose (v - 1)) l r + reduced l r = r)
    (fun l ↦ by rw [reduced, expansionSum_zero, expansionSum_zero]) (fun l v a ha ih ↦ ?_) l r h
  rw [expansionSum_step _ ha, reduced_step ha, mc_succ, show v + 1 + l - 1 = v + l by omega,
    Nat.add_sub_cancel, show mc (v + 1) l = (v + l).choose l by
      rw [Nat.multichoose_eq, show v + 1 + l - 1 = v + l by omega]]
  omega

lemma expansionSum_add (f g : ℕ → ℕ → ℕ) (l r : ℕ) :
    expansionSum (fun u v ↦ f u v + g u v) l r = expansionSum f l r + expansionSum g l r := by
  induction l generalizing r with
  | zero => rfl
  | succ l ih =>
    rw [expansionSum, expansionSum, expansionSum]
    split_ifs
    · rfl
    · simp only [ih]
      omega

/-- The second summand of the bound for `e = n + 4`. -/
def second (n u v : ℕ) : ℕ :=
  if n + 4 ≤ v + 3 ∧ v + 1 ≤ u then (u + 2 - (n + 4)).choose (v + 3 - (n + 4)) else 0

lemma second_low (n l : ℕ) (hl : l ≤ n) (r : ℕ) : expansionSum (second n) l r = 0 := by
  induction l generalizing r with
  | zero => rfl
  | succ l ih =>
    rw [expansionSum]
    split_ifs
    · rfl
    · simp only [ih (by omega), second]
      rw [ite_eq_right (by omega)]

lemma second_one (n r : ℕ) :
    expansionSum (second n) (n + 1) r = divs 0 (n + 1) (reduced (n + 1) r) := by
  obtain ⟨v, a, rfl, ha⟩ := exists_step n r
  cases v with
  | zero =>
    rw [Nat.multichoose_one] at ha
    obtain rfl : a = 0 := by omega
    rw [Nat.multichoose_zero_succ, reduced, expansionSum_zero, expansionSum_zero, divs_zero_right]
  | succ v =>
    rw [expansionSum_step _ ha, reduced_step ha, second_low n n le_rfl, second]
    cases v with
    | zero =>
      have h1 : 1 ≤ n ∨ a = 0 := by
        cases n with
        | zero => rw [Nat.multichoose_zero_right] at ha; omega
        | succ n => exact Or.inl (Nat.succ_pos n)
      have h2 := reduced_lt h1 ha
      rw [Nat.multichoose_one] at h2
      rw [Nat.multichoose_zero_succ, show reduced n a = 0 by omega, divs_zero_right,
        ite_eq_right (by omega)]
    | succ v =>
      rw [divs_zero_left (by have := mc_pos v (n + 1); omega), ite_eq_left (by omega),
        show n + 1 + 3 - (n + 4) = 0 by omega, Nat.choose_zero_right]

lemma second_two (n r : ℕ) :
    expansionSum (second n) (n + 2) r = divs 1 (n + 1) (reduced (n + 2) r) := by
  obtain ⟨v, a, rfl, ha⟩ := exists_step (n + 1) r
  cases v with
  | zero =>
    rw [Nat.multichoose_one] at ha
    obtain rfl : a = 0 := by omega
    rw [Nat.multichoose_zero_succ, reduced, expansionSum_zero, expansionSum_zero, divs_zero_right]
  | succ v =>
    have h1 := (reduced_lt (Or.inl (Nat.succ_pos n)) ha).le
    have h2 := divs_step (l := 0) (n := n + 1) (v := v) (s := reduced (n + 1) a)
      (by rwa [Nat.zero_add])
    rw [expansionSum_step _ ha, reduced_step ha, second_one, show n + 1 + 1 = 0 + 1 + (n + 1) by omega,
      h2, second]
    congr 1
    rw [Nat.zero_add, Nat.multichoose_one_right]
    split_ifs
    · rw [show 1 + (n + 1) + 3 - (n + 4) = 1 by omega, Nat.choose_one_right]
      omega
    · omega

lemma second_three (n r : ℕ) :
    expansionSum (second n) (n + 3) r = divs 2 (n + 1) (reduced (n + 3) r) := by
  obtain ⟨v, a, rfl, ha⟩ := exists_step (n + 2) r
  cases v with
  | zero =>
    rw [Nat.multichoose_one] at ha
    obtain rfl : a = 0 := by omega
    rw [Nat.multichoose_zero_succ, reduced, expansionSum_zero, expansionSum_zero, divs_zero_right]
  | succ v =>
    have h1 := (reduced_lt (Or.inl (Nat.succ_pos (n + 1))) ha).le
    have h2 := divs_step (l := 1) (n := n + 1) (v := v) (s := reduced (n + 2) a)
      (by rwa [show 1 + (n + 1) = n + 2 by omega])
    rw [expansionSum_step _ ha, reduced_step ha, second_two, show n + 2 + 1 = 1 + 1 + (n + 1) by omega,
      h2, second]
    congr 1
    rw [mc_eq_choose]
    split_ifs
    · rw [show 1 + 1 + (n + 1) + 3 - (n + 4) = 1 + 1 by omega]
      congr 1
      omega
    · obtain rfl : v = 0 := by omega
      rfl

/-- The bound in terms of the number `reduced`, the largest number of monomials of degree `e - 1`
with at most `r` divisors. -/
lemma mnzBound_add (n r : ℕ) :
    mnzBound (n + 4) r + reduced (n + 3) r = r + divs 2 (n + 1) (reduced (n + 3) r) := by
  have h1 := expansionSum_add_reduced (l := n + 3) (r := r) (Or.inl (by omega))
  have h2 := expansionSum_add (fun u v ↦ (u - 1).choose (v - 1)) (second n) (n + 3) r
  rw [second_three] at h2
  have h3 : mnzBound (n + 4) r = _ := h2
  omega

/-- The left side of the test: `s + ∑ b_l(s) + 1 + b_1(s)`, with the sum over `0 ≤ l < e - 1`. -/
noncomputable def testCost (e s : ℕ) : ℕ :=
  s + ∑ l ∈ range (e - 1), lowCount (e - 1) l s + 1 + lowCount (e - 1) 1 s

lemma le_gainT_iff {e r s : ℕ} (he : 4 ≤ e) (hs : 1 ≤ s) :
    s ≤ gainT e 1 2 r s ↔ testCost e s ≤ r := by
  have h1 : costP e 1 2 s = testCost e s - s := by
    rw [costP, testCost, show e - 2 + 1 = e - 1 by omega, Finset.sum_range_succ, Finset.sum_range_one,
      lowCount, ite_eq_left rfl]
    omega
  rw [gainT, h1, show e - 2 + 1 = e - 1 by omega, Finset.Icc_self, Finset.sum_singleton,
    growthFrom_self, le_min_iff]
  have : s ≤ testCost e s := by rw [testCost]; omega
  omega

lemma gainT_eq {e r s : ℕ} (he : 4 ≤ e) (h : s ≤ gainT e 1 2 r s) : gainT e 1 2 r s = s := by
  refine le_antisymm ((min_le_right _ _).trans ?_) h
  rw [show e - 2 + 1 = e - 1 by omega, Finset.Icc_self, Finset.sum_singleton, growthFrom_self]

lemma costQ_eq {e : ℕ} (he : 4 ≤ e) (s : ℕ) : costQ e 1 2 s = lowCount (e - 1) 2 s := by
  rw [costQ, show e - 2 + 1 = e - 1 by omega, show Ioc 1 2 = {2} by rfl, Finset.sum_singleton]

lemma le_maxDrop_of {e r s : ℕ} (he : 4 ≤ e) (hs : 1 ≤ s) (h : testCost e s ≤ r) :
    s - lowCount (e - 1) 2 s ≤ maxDrop e 1 2 r := by
  have h1 := (le_gainT_iff he hs).2 h
  have h2 : s ≤ r := by rw [testCost] at h; omega
  have h3 := Finset.le_sup (f := fun s ↦ gainT e 1 2 r s - costQ e 1 2 s)
    (Finset.mem_filter (p := fun s ↦ s ≤ gainT e 1 2 r s).2 ⟨Finset.mem_Icc.2 ⟨hs, h2⟩, h1⟩)
  simp only [gainT_eq he h1, costQ_eq he] at h3
  exact h3

lemma exists_of_maxDrop_pos {e r : ℕ} (he : 4 ≤ e) (h : 0 < maxDrop e 1 2 r) :
    ∃ s, 1 ≤ s ∧ s ≤ r ∧ testCost e s ≤ r ∧ maxDrop e 1 2 r = s - lowCount (e - 1) 2 s := by
  obtain ⟨s, hs, hmax⟩ := Finset.exists_mem_eq_sup
    ((Finset.Icc 1 r).filter fun s ↦ s ≤ gainT e 1 2 r s) (by
      rw [Finset.nonempty_iff_ne_empty]
      intro h0
      rw [maxDrop, h0, Finset.sup_empty] at h
      exact absurd h (lt_irrefl _)) fun s ↦ gainT e 1 2 r s - costQ e 1 2 s
  rw [Finset.mem_filter, Finset.mem_Icc] at hs
  refine ⟨s, hs.1.1, hs.1.2, (le_gainT_iff he hs.1.1).1 hs.2, ?_⟩
  rw [maxDrop, hmax, gainT_eq he hs.2, costQ_eq he]

lemma divs_add_le (l n s d : ℕ) : divs l n (s + d) ≤ divs l n s + d := by
  induction n generalizing s d with
  | zero => exact le_rfl
  | succ n ih =>
    have h1 : ∀ d, shad (l + n) (s + d) ≤ shad (l + n) s + d := fun d ↦ by
      induction d with
      | zero => exact le_rfl
      | succ d ihd =>
        have := shad_succ_le (l + n) (s + d)
        rw [← add_assoc]
        omega
    exact (divs_mono _ _ (h1 d)).trans (ih _ _)

lemma allDivs_le_testCost {e s : ℕ} (he : 4 ≤ e) (hs : 1 ≤ s) : allDivs (e - 1) s ≤ testCost e s := by
  rw [allDivs, Finset.sum_range_succ, Nat.sub_self, testCost]
  have : ∀ l ∈ range (e - 1), divs l (e - 1 - l) s = lowCount (e - 1) l s := fun l hl ↦
    (lowCount_eq (by omega) (Finset.mem_range.1 hl).le hs).symm
  rw [Finset.sum_congr rfl this, divs]
  omega

lemma testCost_mono {e s s' : ℕ} (he : 4 ≤ e) (hs : 1 ≤ s) (h : s ≤ s') :
    testCost e s ≤ testCost e s' := by
  have h1 : ∀ l ≤ e - 1, lowCount (e - 1) l s ≤ lowCount (e - 1) l s' := fun l hl ↦ by
    rw [lowCount_eq (by omega) hl hs, lowCount_eq (by omega) hl (hs.trans h)]
    exact divs_mono _ _ h
  have h2 : ∑ l ∈ range (e - 1), lowCount (e - 1) l s ≤ ∑ l ∈ range (e - 1), lowCount (e - 1) l s' :=
    Finset.sum_le_sum fun l hl ↦ h1 l (Finset.mem_range.1 hl).le
  have h3 := h1 1 (by omega)
  rw [testCost, testCost]
  omega

/-- A prefix that meets the test has a drop of at most `r - L`. -/
lemma add_mnzBound_le {e r s : ℕ} (he : 4 ≤ e) (hs : 1 ≤ s) (h : testCost e s ≤ r) :
    s + mnzBound e r ≤ r + lowCount (e - 1) 2 s := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  have h1 := mnzBound_add n r
  have h2 := (allDivs_reduced (l := n + 3) (r := r) (Or.inl (by omega))).2
  have h3 := (allDivs_le_testCost he hs).trans h
  have h4 : s ≤ reduced (n + 3) r := by
    by_contra! h4
    have := allDivs_mono (n + 3) (show reduced (n + 3) r + 1 ≤ s from h4)
    rw [show n + 4 - 1 = n + 3 by omega] at h3
    omega
  obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le h4
  have h5 := divs_add_le 2 (n + 1) s d
  rw [← hd] at h5
  rw [lowCount_eq (by omega) (by omega) hs, show n + 4 - 1 - 2 = n + 1 by omega]
  omega

lemma mnzBound_le {e : ℕ} (he : 4 ≤ e) (r : ℕ) : mnzBound e r ≤ r := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' he
  have h1 := mnzBound_add n r
  have h2 : ∀ m s, divs 2 m s ≤ s := fun m s ↦ by
    have := divs_add_le 2 m 0 s
    rwa [Nat.zero_add, divs_zero_right, Nat.zero_add] at this
  have := h2 (n + 1) (reduced (n + 3) r)
  omega

/-- The bound of Migliore, Nagel and Zanello follows from the formula for the least entry. -/
theorem mnzBound_le_minEntry {e : ℕ} (he : 4 ≤ e) (r : ℕ) : mnzBound e r ≤ minEntry e 1 2 r := by
  rw [minEntry]
  rcases Nat.eq_zero_or_pos (maxDrop e 1 2 r) with h | h
  · rw [h, Nat.sub_zero]
    exact mnzBound_le he r
  · obtain ⟨s, h1, h2, h3, h4⟩ := exists_of_maxDrop_pos he h
    have := add_mnzBound_le he h1 h3
    omega

/-- **The sharpness test.** The bound `L` is the least entry exactly when `L = r`, or the least
`1 ≤ s ≤ r` with `s - b_2(s) ≥ r - L` exists and passes the cost test. -/
theorem minEntry_eq_mnzBound_iff {e r : ℕ} (he : 4 ≤ e) :
    minEntry e 1 2 r = mnzBound e r ↔ mnzBound e r = r ∨
      ∃ s, IsLeast {s | 1 ≤ s ∧ s ≤ r ∧ r + lowCount (e - 1) 2 s ≤ s + mnzBound e r} s ∧
        testCost e s ≤ r := by
  have hL := mnzBound_le he r
  have hmin := mnzBound_le_minEntry he r
  have hdrop := maxDrop_le e 1 2 r
  constructor
  · intro h
    rcases hL.eq_or_lt with h0 | h0
    · exact Or.inl h0
    right
    rw [minEntry] at h
    obtain ⟨s, h1, h2, h3, h4⟩ := exists_of_maxDrop_pos he (r := r) (by omega)
    have hex : ∃ s, 1 ≤ s ∧ s ≤ r ∧ r + lowCount (e - 1) 2 s ≤ s + mnzBound e r :=
      ⟨s, h1, h2, by omega⟩
    classical
    refine ⟨Nat.find hex, ⟨Nat.find_spec hex, fun t ht ↦ Nat.find_min' hex ht⟩, ?_⟩
    exact (testCost_mono he (Nat.find_spec hex).1 (Nat.find_min' hex ⟨h1, h2, by omega⟩)).trans h3
  · rintro (h | ⟨s, ⟨⟨h1, h2, h3⟩, -⟩, h4⟩)
    · refine le_antisymm ?_ hmin
      rw [h]
      exact Nat.sub_le _ _
    · refine le_antisymm ?_ hmin
      have := le_maxDrop_of he h1 h4
      rw [minEntry]
      omega

/-- The least entry with computable divisor counts. -/
lemma minEntry_eq_sup {e : ℕ} (he : 4 ≤ e) (r : ℕ) : minEntry e 1 2 r =
    r - ((Icc 1 r).filter fun s ↦ allDivs (e - 1) s + 1 + divs 1 (e - 2) s ≤ r).sup
      fun s ↦ s - divs 2 (e - 3) s := by
  have h1 : ∀ s, 1 ≤ s → testCost e s = allDivs (e - 1) s + 1 + divs 1 (e - 2) s := fun s hs ↦ by
    have : ∀ l ∈ range (e - 1), divs l (e - 1 - l) s = lowCount (e - 1) l s := fun l hl ↦
      (lowCount_eq (by omega) (Finset.mem_range.1 hl).le hs).symm
    rw [allDivs, Finset.sum_range_succ, Nat.sub_self, testCost, Finset.sum_congr rfl this, divs,
      lowCount_eq (m := e - 1) (l := 1) (by omega) (by omega) hs, show e - 1 - 1 = e - 2 by omega]
    omega
  rw [minEntry, maxDrop]
  congr 1
  refine Finset.sup_congr (Finset.filter_congr fun s hs ↦ ?_) fun s hs ↦ ?_
  · have hs := (Finset.mem_Icc.1 hs).1
    rw [le_gainT_iff he hs, h1 s hs]
  · rw [Finset.mem_filter, Finset.mem_Icc] at hs
    have h2 := (le_gainT_iff (r := r) he hs.1.1).2 (by rw [h1 s hs.1.1]; exact hs.2)
    rw [gainT_eq he h2, costQ_eq he, lowCount_eq (by omega) (by omega) hs.1.1,
      show e - 1 - 2 = e - 3 by omega]

lemma shad_small (l : ℕ) : ∀ s ≤ l + 1, shad l s = s := by
  induction l with
  | zero => intro s hs; simp only [shad]; omega
  | succ l ih =>
    intro s hs
    cases s with
    | zero => exact shad_zero _
    | succ s =>
      have := shad_step_le (l := l) (v := 1) (s := s) (by
        rw [Nat.multichoose_two]
        omega)
      rwa [Nat.multichoose_one, Nat.multichoose_one, ih s (by omega), add_comm 1 s] at this

lemma divs_small {l s : ℕ} (hs : s ≤ l + 1) (n : ℕ) : divs l n s = s := by
  induction n with
  | zero => rfl
  | succ n ih => rw [divs, shad_small _ _ (by omega), ih]

/-- The first four monomials have `min (l + 1) 4` divisors of degree `l`. -/
lemma lowCount_four {m l : ℕ} (hm : 3 ≤ m) (hl : l ≤ m) : lowCount m l 4 = min (l + 1) 4 := by
  have h2 : ∀ n, divs 2 (n + 1) 4 = 3 := fun n ↦ by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [divs, shad_small _ _ (by omega), ih]
  have h1 : ∀ n, divs 1 (n + 2) 4 = 2 := fun n ↦ by
    induction n with
    | zero => decide +kernel
    | succ n ih => rw [divs, shad_small _ _ (by omega), ih]
  rw [lowCount_eq (by omega) hl (by norm_num)]
  rcases Nat.lt_or_ge l 3 with h | h
  · obtain rfl | rfl | rfl : l = 0 ∨ l = 1 ∨ l = 2 := by omega
    · rw [show m - 0 = m - 1 + 1 by omega, divs_zero_left (by norm_num)]
      rfl
    · rw [show m - 1 = m - 3 + 2 by omega, h1]
      rfl
    · rw [show m - 2 = m - 3 + 1 by omega, h2]
      rfl
  · rw [divs_small (by omega), min_eq_right (by omega)]

/-- For a drop of one, the test uses `s = 4`. -/
theorem isLeast_drop_one {e : ℕ} (he : 4 ≤ e) :
    IsLeast {s | 1 ≤ s ∧ lowCount (e - 1) 2 s + 1 ≤ s} 4 := by
  refine ⟨⟨by norm_num, by rw [lowCount_four (by omega) (by omega)]; rfl⟩, fun s ⟨h1, h2⟩ ↦ ?_⟩
  by_contra! h
  rw [lowCount_eq (by omega) (by omega) h1, divs_small (by omega)] at h2
  omega

/-- The cost for a drop of one. -/
theorem testCost_four {e : ℕ} (he : 4 ≤ e) : testCost e 4 = 4 * e - 3 := by
  have h1 : ∀ n, ∑ l ∈ range (n + 3), min (l + 1) 4 = 4 * n + 6 := fun n ↦ by
    induction n with
    | zero => rfl
    | succ n ih => rw [Finset.sum_range_succ, ih]; omega
  rw [testCost, lowCount_four (by omega) (by omega), Finset.sum_congr rfl fun l hl ↦
    lowCount_four (by omega) (Finset.mem_range.1 hl).le, show e - 1 = e - 4 + 3 by omega, h1]
  omega

/-- For `e = 4`, the first ten cubics have `1, 3, 6, 10` divisors, are the first with a drop of
four, and cost `24`. The first nine have six quadratic divisors and cost `23`. -/
theorem prefix_ten :
    IsLeast {s | 1 ≤ s ∧ lowCount 3 2 s + 4 ≤ s} 10 ∧
      (∀ l ≤ 3, lowCount 3 l 10 = (l + 2).choose 2) ∧ testCost 4 10 = 24 ∧
      lowCount 3 2 9 = 6 ∧ testCost 4 9 = 23 := by
  have h1 : ∀ s, 1 ≤ s → testCost 4 s = s + (divs 0 3 s + divs 1 2 s + divs 2 1 s) + 1 + divs 1 2 s := by
    intro s hs
    rw [testCost]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
    rw [lowCount_eq (by norm_num) (by norm_num) hs, lowCount_eq (by norm_num) (by norm_num) hs,
      lowCount_eq (by norm_num) (by norm_num) hs]
  refine ⟨⟨⟨by norm_num, ?_⟩, fun s ⟨hs, h⟩ ↦ ?_⟩, fun l hl ↦ ?_, ?_, ?_, ?_⟩
  · rw [lowCount_eq (by norm_num) (by norm_num) (by norm_num)]
    decide +kernel
  · by_contra! h2
    rw [lowCount_eq (by norm_num) (by norm_num) hs] at h
    have h3 : ∀ s < 10, 1 ≤ s → s < divs 2 (3 - 2) s + 4 := by decide +kernel
    exact absurd h (not_le.2 (h3 s h2 hs))
  · have h3 : ∀ l ≤ 3, divs l (3 - l) 10 = (l + 2).choose 2 := by decide +kernel
    rw [lowCount_eq (by norm_num) hl (by norm_num), h3 l hl]
  · rw [h1 _ (by norm_num)]
    decide +kernel
  · rw [lowCount_eq (by norm_num) (by norm_num) (by norm_num)]
    decide +kernel
  · rw [h1 _ (by norm_num)]
    decide +kernel

end GorensteinHilbertMinima
