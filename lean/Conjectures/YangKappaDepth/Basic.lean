import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Data.Finset.Fold
import Mathlib.Data.ENat.Lattice
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Yang's depth conjecture: definitions and the integer part of the counterexample

Definitions follow S. C. Yang, *An upper bound for Erdős reciprocal sum of the sum-free
sequence*, Sci. Sin. Math. 45 (2015), 213-232, Definitions 2.1-2.6, equations (2.5)-(2.7) and
Conjecture 5.1.  Sequences are functions `ℕ → ℤ` whose terms are read at the indices
`1, 2, 3, ...`; the value at `0` is never used.
-/

namespace YangKappaDepth

/-- The data that distinguish Yang's three families.  The first `s` terms are prescribed,
the gap is `gap`, the base line is `gap * n - off`, and `Q k` is the constant term of the
`k`th constraint. -/
structure Family where
  /-- Number of prescribed initial terms. -/
  s : ℕ
  /-- Least gap between consecutive later terms. -/
  gap : ℤ
  /-- Negated constant term of the base line. -/
  off : ℤ
  /-- Constant term of the `k`th constraint. -/
  Q : ℤ → ℤ

/-- The family `κ₁` (Definition 2.1, equation (2.5)). -/
def kappa1 : Family := ⟨1, 2, 1, fun k => (k ^ 2 - 7 * k + 6) / 2⟩

/-- The family `κ₂₁` (Definition 2.2, equation (2.6)). -/
def kappa21 : Family := ⟨2, 4, 7, fun k => (3 * k ^ 2 - 21 * k + 28) / 2⟩

/-- The family `κ₂₂` (Definition 2.3, equation (2.7)). -/
def kappa22 : Family := ⟨3, 8, 24, fun k => (7 * k ^ 2 - 57 * k + 96) / 2⟩

/-- The prescribed initial terms `1, 2, 4`. -/
def init (n : ℕ) : ℤ := if n = 0 then 0 else 2 ^ (n - 1)

/-- The right side of the `k`th constraint at `n`, with the entry `r k`. -/
def line (F : Family) (r : ℕ → ℤ) (k n : ℕ) : ℤ :=
  ((k : ℤ) + 1) * n - ((k : ℤ) - F.s) * r k + F.Q k

/-- The base line. -/
def base (F : Family) (n : ℕ) : ℤ := F.gap * n - F.off

/-- Membership in one of Yang's three classes.  The constraints are required for every
`k ≥ s + 1`, including `k ≥ n`. -/
structure IsKappa (F : Family) (a : ℕ → ℤ) : Prop where
  pos : ∀ n, 1 ≤ n → 0 < a n
  strict : ∀ n, 1 ≤ n → a n < a (n + 1)
  start : ∀ n, 1 ≤ n → n ≤ F.s → a n = init n
  next : base F (F.s + 1) ≤ a (F.s + 1)
  gap : ∀ n, F.s + 2 ≤ n → a (n - 1) + F.gap ≤ a n
  constraint : ∀ n, F.s + 2 ≤ n → ∀ k, F.s + 1 ≤ k → line F a k n ≤ a n

/-- The greedy sequence of a family: after the prescribed terms, the maximum of the base line
and of the lines `s < k < n` computed from the sequence itself. -/
def greedy (F : Family) (n : ℕ) : ℤ :=
  if n ≤ F.s then init n
  else (Finset.Ioo F.s n).attach.fold max (base F n)
    (fun k => ((k.1 : ℤ) + 1) * n - ((k.1 : ℤ) - F.s) * greedy F k.1 + F.Q k.1)
termination_by n
decreasing_by exact (Finset.mem_Ioo.1 k.2).2

/-- The sequence obtained from the lines of a given reference sequence `r`. -/
def fromLines (F : Family) (r : ℕ → ℤ) (n : ℕ) : ℤ :=
  if n ≤ F.s then init n
  else (Finset.Ioo F.s n).fold max (base F n) (fun k => line F r k n)

/-- The greedy sequence satisfies its defining self-recursion. -/
theorem greedy_eq (F : Family) (n : ℕ) : greedy F n = fromLines F (greedy F) n := by
  rw [greedy, fromLines]
  split_ifs
  · rfl
  · exact le_antisymm
      ((Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun x _ =>
        (Finset.le_fold_max _).2 (Or.inr ⟨x.1, x.2, le_rfl⟩)⟩)
      ((Finset.fold_max_le _).2 ⟨(Finset.le_fold_max _).2 (Or.inl le_rfl), fun x hx =>
        (Finset.le_fold_max _).2 (Or.inr ⟨⟨x, hx⟩, Finset.mem_attach _ _, le_rfl⟩)⟩)

open Classical in
/-- The depth of `a` relative to `r`: the first index `h ≥ 1` with `a h ≠ r h`, or infinity. -/
noncomputable def depth (r a : ℕ → ℤ) : ℕ∞ :=
  if h : ∃ n, 1 ≤ n ∧ a n ≠ r n then (Nat.find h : ℕ∞) else ⊤

open Classical in
/-- Yang's operation (Definition 2.5) relative to the reference sequence `r`.  At finite depth
`h` it replaces the terms up to `h` by those of `r` and every later term by its maximum with
the `h`th line of `r`.  At infinite depth, where Yang leaves it undefined, it is the identity. -/
noncomputable def T (F : Family) (r a : ℕ → ℤ) : ℕ → ℤ :=
  if h : ∃ n, 1 ≤ n ∧ a n ≠ r n then
    fun n => if n ≤ Nat.find h then r n else max (a n) (line F r (Nat.find h) n)
  else a

/-- The reciprocal sum `∑_{n ≥ 1} 1 / a n`, as an extended nonnegative real. -/
noncomputable def rho (a : ℕ → ℤ) : ENNReal := ∑' n : ℕ, ENNReal.ofReal ((a (n + 1) : ℝ)⁻¹)

/-- The reciprocal sum as a real number (meaningful for summable reciprocals). -/
noncomputable def rhoReal (a : ℕ → ℤ) : ℝ := ∑' n : ℕ, ((a (n + 1) : ℝ)⁻¹)

/-- Definition 2.6: no positive iterate has a strictly larger reciprocal sum. -/
def NonEnlargeable (F : Family) (a : ℕ → ℤ) : Prop :=
  ¬ ∃ i, 1 ≤ i ∧ rho a < rho ((T F (greedy F))^[i] a)

/-- The assertion of Conjecture 5.1 for one family. -/
def DepthConjecture (F : Family) : Prop :=
  ∀ a, IsKappa F a → NonEnlargeable F a → depth (greedy F) a = ⊤

/-- Yang's Conjecture 5.1, for the three families together. -/
def YangConjecture : Prop :=
  DepthConjecture kappa1 ∧ DepthConjecture kappa21 ∧ DepthConjecture kappa22

/-! ## The operation at a known first disagreement -/

theorem depth_eq {r a : ℕ → ℤ} {h : ℕ} (h1 : 1 ≤ h) (hne : a h ≠ r h)
    (hlt : ∀ n, 1 ≤ n → n < h → a n = r n) : depth r a = h := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ a n ≠ r n := ⟨h, h1, hne⟩
  rw [depth, dite_eq_left hex]
  congr 1
  exact (Nat.find_eq_iff hex).2 ⟨⟨h1, hne⟩, fun n hn hh => hh.2 (hlt n hh.1 hn)⟩

theorem T_eq (F : Family) {r a : ℕ → ℤ} {h : ℕ} (h1 : 1 ≤ h) (hne : a h ≠ r h)
    (hlt : ∀ n, 1 ≤ n → n < h → a n = r n) :
    T F r a = fun n => if n ≤ h then r n else max (a n) (line F r h n) := by
  classical
  have hex : ∃ n, 1 ≤ n ∧ a n ≠ r n := ⟨h, h1, hne⟩
  have hf : Nat.find hex = h :=
    (Nat.find_eq_iff hex).2 ⟨⟨h1, hne⟩, fun n hn hh => hh.2 (hlt n hh.1 hn)⟩
  rw [T, dite_eq_left hex, hf]

theorem T_id (F : Family) {r a : ℕ → ℤ} (h : ∀ n, 1 ≤ n → a n = r n) : T F r a = a := by
  classical
  rw [T, dite_eq_right]
  rintro ⟨n, hn, hne⟩
  exact hne (h n hn)

/-- Either there is no disagreement or there is a first one. -/
theorem first_or (r a : ℕ → ℤ) : (∀ n, 1 ≤ n → a n = r n) ∨
    ∃ h, 1 ≤ h ∧ a h ≠ r h ∧ ∀ n, 1 ≤ n → n < h → a n = r n := by
  classical
  by_cases hex : ∃ n, 1 ≤ n ∧ a n ≠ r n
  · right
    refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, fun n hn hlt => ?_⟩
    by_contra hne
    exact Nat.find_min hex hlt ⟨hn, hne⟩
  · left
    intro n hn
    by_contra hne
    exact hex ⟨n, hn, hne⟩

/-! ## The greedy sequence of the third family -/

/-- The greedy `κ₂₂` sequence. -/
abbrev W : ℕ → ℤ := greedy kappa22

/-- The `k`th line of the greedy `κ₂₂` sequence. -/
abbrev ell (k n : ℕ) : ℤ := line kappa22 W k n

/-- The constant `P_k` of the third family. -/
def P (k : ℤ) : ℤ := (7 * k ^ 2 - 57 * k + 96) / 2

theorem two_P (k : ℤ) : 2 * P k = 7 * k ^ 2 - 57 * k + 96 := by
  apply Int.mul_ediv_cancel'
  rcases Int.even_or_odd' k with ⟨m, rfl | rfl⟩
  · exact ⟨14 * m ^ 2 - 57 * m + 48, by ring⟩
  · exact ⟨14 * m ^ 2 - 43 * m + 23, by ring⟩

theorem line22 (r : ℕ → ℤ) (k n : ℕ) :
    line kappa22 r k n = ((k : ℤ) + 1) * n - ((k : ℤ) - 3) * r k + P k := rfl

theorem base22 (n : ℕ) : base kappa22 n = 8 * n - 24 := rfl

theorem fromLines22 (r : ℕ → ℤ) {n : ℕ} (hn : 4 ≤ n) : fromLines kappa22 r n =
    (Finset.Ioo 3 n).fold max (8 * (n : ℤ) - 24) (fun k => line kappa22 r k n) := by
  rw [fromLines, ite_eq_right (by change ¬ n ≤ 3; omega)]
  rfl

theorem fromLines22_small (r : ℕ → ℤ) {n : ℕ} (hn : n ≤ 3) :
    fromLines kappa22 r n = init n := ite_eq_left hn

theorem W_eq (n : ℕ) : W n = fromLines kappa22 W n := greedy_eq _ _

theorem W_small {n : ℕ} (hn : n ≤ 3) : W n = init n := by
  rw [W_eq, fromLines22_small _ hn]

theorem W_ge_base {n : ℕ} (hn : 4 ≤ n) : 8 * (n : ℤ) - 24 ≤ W n := by
  rw [W_eq, fromLines22 _ hn]
  exact (Finset.le_fold_max _).2 (Or.inl le_rfl)

/-- Equation (3) of the written proof. -/
theorem ell_bound {k : ℕ} (hk : 4 ≤ k) (n : ℕ) :
    2 * (ell k n - (8 * n - 24)) ≤ 2 * ((k : ℤ) - 7) * n - 9 * k ^ 2 + 39 * k := by
  have hP := two_P k
  have hw := W_ge_base hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have := mul_le_mul_of_nonneg_left hw (by linarith : (0 : ℤ) ≤ k - 3)
  rw [ell, line22]
  linarith

/-- A line of index at most seven, or of index at least `n`, never exceeds the base line. -/
theorem ell_le_base {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n) (h : k ≤ 7 ∨ n ≤ k) :
    ell k n ≤ 8 * n - 24 := by
  have hb := ell_bound hk n
  have hn' : (4 : ℤ) ≤ n := by exact_mod_cast hn
  by_cases h7 : k ≤ 7
  · interval_cases k <;> push_cast at hb <;> linarith
  · have hnk : (n : ℤ) ≤ k := by exact_mod_cast (h.resolve_left h7)
    have h8 : (8 : ℤ) ≤ k := by exact_mod_cast (by omega : 8 ≤ k)
    have := mul_le_mul_of_nonneg_left hnk (by linarith : (0 : ℤ) ≤ k - 7)
    nlinarith

/-- All lines `k ≥ 4` may be used in the greedy recursion. -/
theorem ell_le_W {k n : ℕ} (hk : 4 ≤ k) (hn : 4 ≤ n) : ell k n ≤ W n := by
  by_cases hkn : k < n
  · rw [W_eq n, fromLines22 _ hn]
    exact (Finset.le_fold_max _).2 (Or.inr ⟨k, Finset.mem_Ioo.2 ⟨hk, hkn⟩, le_rfl⟩)
  · exact (ell_le_base hk hn (Or.inr (by omega))).trans (W_ge_base hn)

/-- Every greedy value is attained by the base line or by a line of index at least eight. -/
theorem W_attained {n : ℕ} (hn : 4 ≤ n) :
    W n = 8 * n - 24 ∨ ∃ k, 8 ≤ k ∧ k < n ∧ W n = ell k n := by
  have h : W n ≤ fromLines kappa22 W n := (W_eq n).le
  rw [fromLines22 _ hn] at h
  rcases (Finset.le_fold_max _).1 h with h | ⟨k, hk, h⟩
  · exact Or.inl (le_antisymm h (W_ge_base hn))
  · rw [Finset.mem_Ioo] at hk
    by_cases h7 : k ≤ 7
    · exact Or.inl (le_antisymm (h.trans (ell_le_base hk.1 hn (Or.inl h7))) (W_ge_base hn))
    · exact Or.inr ⟨k, by omega, hk.2, le_antisymm h (ell_le_W hk.1 hn)⟩

/-- Each line has slope `k + 1`. -/
theorem ell_shift (k n m : ℕ) : ell k (n + m) = ell k n + ((k : ℤ) + 1) * m := by
  simp only [ell, line22]; push_cast; ring

theorem W_gap {n : ℕ} (hn : 4 ≤ n) : W n + 8 ≤ W (n + 1) := by
  rcases W_attained hn with h | ⟨k, hk, -, h⟩
  · have := W_ge_base (n := n + 1) (by omega)
    push_cast at this; omega
  · have h1 := ell_le_W (k := k) (n := n + 1) (by omega) (by omega)
    rw [ell_shift] at h1
    push_cast at h1; omega

/-- The greedy sequence is convex from index four on. -/
theorem W_convex {n : ℕ} (hn : 4 ≤ n) : W (n + 1) - W n ≤ W (n + 2) - W (n + 1) := by
  rcases W_attained (n := n + 1) (by omega) with h | ⟨k, hk, -, h⟩
  · have h1 := W_ge_base hn
    have h2 := W_ge_base (n := n + 2) (by omega)
    push_cast at h h2; omega
  · have h1 := ell_le_W (k := k) (n := n) (by omega) hn
    have h2 := ell_le_W (k := k) (n := n + 2) (by omega) (by omega)
    rw [ell_shift] at h h2
    push_cast at h h2; linarith

/-- The crossing `D_{k+1}` of the lines of index `k` and `k + 1`. -/
def E (k : ℕ) : ℤ := W k + ((k : ℤ) - 2) * (W (k + 1) - W k) - 7 * k + 25

theorem ell_succ (k n : ℕ) : ell (k + 1) n = ell k n + (n - E k) := by
  have h1 := two_P k
  have h2 := two_P ((k + 1 : ℕ) : ℤ)
  simp only [ell, line22, E]
  push_cast at h2 ⊢
  linarith

theorem E_step {k : ℕ} (hk : 4 ≤ k) : E k + 9 ≤ E (k + 1) := by
  have h1 := W_gap hk
  have h2 := W_convex hk
  have hk' : (4 : ℤ) ≤ k := by exact_mod_cast hk
  have := mul_nonneg (by linarith : (0 : ℤ) ≤ k - 1) (sub_nonneg.2 h2)
  simp only [E]
  push_cast
  linarith

theorem E_mono {i j : ℕ} (hi : 4 ≤ i) (hij : i ≤ j) : E i ≤ E j := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hj ih => linarith [E_step (hi.trans hj)]

theorem ell_up {i j : ℕ} (n : ℕ) (c : ℤ) (hij : i ≤ j)
    (h : ∀ m, i ≤ m → m < j → E m + c ≤ n) : ell i n + c * ((j : ℤ) - i) ≤ ell j n := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h1 := ih fun m h1 h2 => h m h1 (by omega)
    have h2 := h j hj (by omega)
    rw [ell_succ]; push_cast; linarith

theorem ell_down {i j : ℕ} (n : ℕ) (c : ℤ) (hij : i ≤ j)
    (h : ∀ m, i ≤ m → m < j → (n : ℤ) + c ≤ E m) : ell j n + c * ((j : ℤ) - i) ≤ ell i n := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    have h1 := ih fun m h1 h2 => h m h1 (by omega)
    have h2 := h j hj (by omega)
    rw [ell_succ]; push_cast; linarith

/-! ## Values near the first change of slope -/

theorem W_base {n : ℕ} (hn : 4 ≤ n) (h82 : n ≤ 82) : W n = 8 * n - 24 := by
  rcases W_attained hn with h | ⟨k, hk, hkn, h⟩
  · exact h
  · exfalso
    have hb := ell_bound (k := k) (by omega) n
    have hw := W_ge_base hn
    have h8 : (8 : ℤ) ≤ k := by exact_mod_cast hk
    have hn' : (n : ℤ) ≤ 82 := by exact_mod_cast h82
    have := mul_le_mul_of_nonneg_left hn' (by linarith : (0 : ℤ) ≤ k - 7)
    nlinarith [sq_nonneg (18 * (k : ℤ) - 203)]

theorem W_81 : W 81 = 624 := by rw [W_base] <;> norm_num
theorem W_82 : W 82 = 632 := by rw [W_base] <;> norm_num

theorem W_83 : W 83 = 642 := by
  apply le_antisymm
  · rcases W_attained (n := 83) (by norm_num) with h | ⟨k, hk, hkn, h⟩
    · rw [h]; norm_num
    · have hb := ell_bound (k := k) (by omega) 83
      rw [h]
      push_cast at hb
      have : -9 * (k : ℤ) ^ 2 + 205 * k - 1162 ≤ 4 := by
        clear hb h
        interval_cases k <;> norm_num
      linarith
  · have h := ell_le_W (k := 11) (n := 83) (by norm_num) (by norm_num)
    have h2 := two_P 11
    rw [ell, line22, W_base (n := 11) (by norm_num) (by norm_num)] at h
    push_cast at h h2
    linarith

theorem E_81 : E 81 = 714 := by simp only [E, Nat.reduceAdd, W_81, W_82]; norm_num
theorem E_82 : E 82 = 883 := by simp only [E, Nat.reduceAdd, W_82, W_83]; norm_num

theorem ell_82 (n : ℕ) : ell 82 n = 83 * n - 28683 := by
  have h := two_P 82
  rw [ell, line22, W_82]; push_cast; linarith

theorem ell_81 (n : ℕ) : ell 81 n = 83 * n - 28683 - (n - 714) := by
  have h := ell_succ 81 n
  rw [E_81, ell_82] at h; linarith

theorem ell_83 (n : ℕ) : ell 83 n = 83 * n - 28683 - (883 - n) := by
  rw [ell_succ 82, E_82, ell_82]; ring

theorem ell_le_81 {k n : ℕ} (hk : 4 ≤ k) (h81 : k ≤ 81) (hn : 714 ≤ n) : ell k n ≤ ell 81 n := by
  have := ell_up (i := k) (j := 81) n 0 h81 fun m h1 h2 => by
    have := E_mono (i := m) (j := 81) (by omega) (by omega)
    rw [E_81] at this
    have : (714 : ℤ) ≤ n := by exact_mod_cast hn
    linarith
  linarith

theorem ell_le_83 {k n : ℕ} (h83 : 83 ≤ k) (hn : n ≤ 883) : ell k n ≤ ell 83 n := by
  have := ell_down (i := 83) (j := k) n 0 h83 fun m h1 h2 => by
    have := E_mono (i := 82) (j := m) (by omega) (by omega)
    rw [E_82] at this
    have : (n : ℤ) ≤ 883 := by exact_mod_cast hn
    linarith
  linarith

/-- On `[714, 883]` the line of slope 83 gives the greedy value. -/
theorem W_mid {n : ℕ} (h1 : 714 ≤ n) (h2 : n ≤ 883) : W n = 83 * n - 28683 := by
  apply le_antisymm
  · have h1' : (714 : ℤ) ≤ n := by exact_mod_cast h1
    have h2' : (n : ℤ) ≤ 883 := by exact_mod_cast h2
    rcases W_attained (n := n) (by omega) with h | ⟨k, hk, -, h⟩
    · rw [h]; linarith
    · rw [h]
      rcases lt_trichotomy k 82 with hk' | rfl | hk'
      · have := ell_le_81 (k := k) (by omega) (by omega) h1
        rw [ell_81] at this; linarith
      · rw [ell_82]
      · have := ell_le_83 (k := k) (by omega) h2
        rw [ell_83] at this; linarith
  · rw [← ell_82]; exact ell_le_W (by norm_num) (by omega)

theorem W_714 : W 714 = 30579 := by rw [W_mid] <;> norm_num

theorem E_714 : E 714 = 84702 := by
  simp only [E, Nat.reduceAdd, W_mid (n := 714) (by norm_num) (by norm_num),
    W_mid (n := 715) (by norm_num) (by norm_num)]
  norm_num

theorem E_882 : E 882 = 111414 := by
  simp only [E, Nat.reduceAdd, W_mid (n := 882) (by norm_num) (by norm_num),
    W_mid (n := 883) (by norm_num) (by norm_num)]
  norm_num

end YangKappaDepth
