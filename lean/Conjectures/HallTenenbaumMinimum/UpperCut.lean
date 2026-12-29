import Conjectures.HallTenenbaumMinimum.UpperDiscard
import Conjectures.HallTenenbaumMinimum.UpperCount

/-!
# Hall–Tenenbaum minimum: the choice of the cutoff

The cutoffs are `Y_j = x ^ (1 / (2 ^ j U))`. For each integer `n`, `jIdx` is the first index
with `S_j = ∏_{P < p ≤ Y_j} p ^ (e_p) ≤ x ^ (2 η)` as in (5) of `SIEVE.md`, and `winExp` chooses
the sub-exponents on `(Y_j, Y_j ^ 2]` by the greedy procedure of Section 3 of `SIEVE.md`.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical

variable {ι : Type*} [Fintype ι]

/-- The cutoff `x ^ (1 / (2 ^ j U))`. -/
noncomputable def cut (x U : ℝ) (j : ℕ) : ℝ := Real.exp (Real.log x / (2 ^ j * U))

/-- The primes of `(Y, Y ^ 2]`. -/
noncomputable def window (Y : ℝ) : Finset ℕ := (Nat.primesLE ⌊Y ^ 2⌋₊).filter (fun p : ℕ => Y < p)

theorem cut_succ_sq (x U : ℝ) (j : ℕ) : cut x U (j + 1) ^ 2 = cut x U j := by
  unfold cut
  rw [← Real.exp_nat_mul]
  congr 1
  rw [pow_succ]
  push_cast
  by_cases hU : U = 0
  · simp [hU]
  · field_simp

theorem one_le_smoothPart (h : ι → ℕ) (S : Finset ℕ) (hS : ∀ p ∈ S, 1 ≤ p) (n : ℕ) :
    1 ≤ smoothPart h S n :=
  one_le_prod₀ fun p hp => one_le_pow₀ (by exact_mod_cast hS p hp)

theorem smoothPart_mono (h : ι → ℕ) {S T : Finset ℕ} (hST : S ⊆ T) (hT : ∀ p ∈ T, 1 ≤ p)
    (n : ℕ) : smoothPart h S n ≤ smoothPart h T n :=
  prod_le_prod_of_subset_of_one_le₀ hST (fun _ _ => by positivity)
    (fun p hp _ => one_le_pow₀ (by exact_mod_cast hT p hp))

theorem pool_one_le {P : ℕ} {Y : ℝ} (hY : 0 ≤ Y) : ∀ p ∈ pool P Y, 1 ≤ p :=
  fun _ hp => ((mem_pool hY).1 hp).1.one_lt.le

/-- The pool up to `Y ^ 2` splits at `Y`. -/
theorem smoothPart_split (h : ι → ℕ) {P : ℕ} {Y : ℝ} (hPY : (P : ℝ) ≤ Y) (hY : 0 ≤ Y) (n : ℕ) :
    smoothPart h (pool P (Y ^ 2)) n =
      smoothPart h (pool P Y) n * ∏ p ∈ window Y, (p : ℝ) ^ emax h n p := by
  have e : pool P (Y ^ 2) = pool P Y ∪ window Y := by
    ext p
    simp only [mem_union, mem_pool (by positivity : 0 ≤ Y ^ 2), mem_pool hY, window, mem_filter,
      Nat.mem_primesLE, Nat.le_floor_iff (by positivity : 0 ≤ Y ^ 2)]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases h4 : (p : ℝ) ≤ Y
      · exact Or.inl ⟨h1, h2, h4⟩
      · exact Or.inr ⟨⟨h3, h1⟩, by linarith⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨⟨h1, h2⟩, h3⟩)
      · have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast h1.one_lt.le
        exact ⟨h1, h2, by nlinarith⟩
      · exact ⟨h2, Nat.cast_lt.1 (lt_of_le_of_lt hPY h3), h1⟩
  have hd : Disjoint (pool P Y) (window Y) := by
    rw [disjoint_left]
    intro p hp hp'
    have h1 := ((mem_pool hY).1 hp).2.2
    have h2 := (mem_filter.1 hp').2
    linarith
  unfold smoothPart
  rw [e, prod_union hd]

/-- The first cutoff index of `n`. -/
noncomputable def jIdx (h : ι → ℕ) (P : ℕ) (x U η : ℝ) (n : ℕ) : ℕ :=
  if hx : ∃ j, smoothPart h (pool P (cut x U j)) n ≤ x ^ (2 * η) then Nat.find hx else 0

/-- At the cutoff `⌈log x⌉` the pool is empty. -/
theorem cut_small_at {P : ℕ} (hP : 2 ≤ P) {x U η : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U)
    (hη : 0 ≤ η) (h : ι → ℕ) (n : ℕ) :
    smoothPart h (pool P (cut x U ⌈Real.log x⌉₊)) n ≤ x ^ (2 * η) := by
  set j := ⌈Real.log x⌉₊
  have hlx : 0 ≤ Real.log x := Real.log_nonneg hx
  have h1 : Real.log x ≤ 2 ^ j := by
    have h2 := Nat.le_ceil (Real.log x)
    have h3 : ((j : ℕ) : ℝ) ≤ ((2 ^ j : ℕ) : ℝ) := by exact_mod_cast (Nat.lt_two_pow_self).le
    push_cast at h3
    linarith
  have h4 : cut x U j < P + 1 := by
    unfold cut
    have h5 : Real.log x / (2 ^ j * U) ≤ 1 := by
      rw [div_le_one (by positivity)]
      nlinarith [show (1 : ℝ) ≤ 2 ^ j from one_le_pow₀ (by norm_num)]
    have h6 : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have h7 : (3 : ℝ) ≤ P + 1 := by
      have : (2 : ℝ) ≤ P := by exact_mod_cast hP
      linarith
    calc _ ≤ Real.exp 1 := Real.exp_le_exp.2 h5
      _ < _ := by linarith
  have h8 : pool P (cut x U j) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro p hp
    obtain ⟨-, h9, h10⟩ := (mem_pool (Real.exp_pos _).le).1 hp
    have h11 : (p : ℝ) < P + 1 := lt_of_le_of_lt h10 h4
    have h12 : p < P + 1 := by exact_mod_cast h11
    omega
  rw [smoothPart, h8, prod_empty]
  exact Real.one_le_rpow hx (by positivity)

theorem exists_cut_small {P : ℕ} (hP : 2 ≤ P) {x U η : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U)
    (hη : 0 ≤ η) (h : ι → ℕ) (n : ℕ) :
    ∃ j, smoothPart h (pool P (cut x U j)) n ≤ x ^ (2 * η) :=
  ⟨_, cut_small_at hP hx hU hη h n⟩

theorem jIdx_le {P : ℕ} (hP : 2 ≤ P) {x U η : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U) (hη : 0 ≤ η)
    (h : ι → ℕ) (n : ℕ) : jIdx h P x U η n ≤ ⌈Real.log x⌉₊ := by
  have hex := exists_cut_small hP hx hU hη h n
  unfold jIdx
  rw [dite_eq_left hex]
  exact Nat.find_min' hex (cut_small_at hP hx hU hη h n)

theorem jIdx_spec {P : ℕ} (hP : 2 ≤ P) {x U η : ℝ} (hx : 1 ≤ x) (hU : 1 ≤ U) (hη : 0 ≤ η)
    (h : ι → ℕ) (n : ℕ) :
    smoothPart h (pool P (cut x U (jIdx h P x U η n))) n ≤ x ^ (2 * η) ∧
    ∀ j < jIdx h P x U η n, x ^ (2 * η) < smoothPart h (pool P (cut x U j)) n := by
  have hex := exists_cut_small hP hx hU hη h n
  unfold jIdx
  rw [dite_eq_left hex]
  refine ⟨Nat.find_spec hex, fun j hj => ?_⟩
  have := Nat.find_min hex hj
  push Not at this
  exact this

/-- The sub-exponents on the window. -/
noncomputable def winExp (h : ι → ℕ) (P : ℕ) (x η Y : ℝ) (j n : ℕ) : ℕ → ℕ :=
  if hj : j ≠ 0 ∧ smoothPart h (pool P Y) n ≤ x ^ η ∧ ∃ a : ℕ → ℕ, (∀ p, a p ≤ emax h n p) ∧
      (∀ p ∉ window Y, a p = 0) ∧ x ^ η < ∏ p ∈ window Y, (p : ℝ) ^ a p ∧
      ∏ p ∈ window Y, (p : ℝ) ^ a p ≤ x ^ η * Y ^ 2
  then Classical.choose hj.2.2 else fun _ => 0

theorem winExp_le (h : ι → ℕ) (P : ℕ) (x η Y : ℝ) (j n : ℕ) :
    (∀ p, winExp h P x η Y j n p ≤ emax h n p) ∧ (∀ p ∉ window Y, winExp h P x η Y j n p = 0) := by
  unfold winExp
  split_ifs with hj
  · exact ⟨(Classical.choose_spec hj.2.2).1, (Classical.choose_spec hj.2.2).2.1⟩
  · exact ⟨fun p => Nat.zero_le _, fun p _ => rfl⟩

theorem winExp_prod_le (h : ι → ℕ) (P : ℕ) {x η Y : ℝ} (hx : 1 ≤ x) (hη : 0 ≤ η) (hY : 1 ≤ Y)
    (j n : ℕ) :
    ∏ p ∈ window Y, (p : ℝ) ^ winExp h P x η Y j n p ≤ x ^ η * Y ^ 2 := by
  unfold winExp
  split_ifs with hj
  · exact (Classical.choose_spec hj.2.2).2.2.2
  · simp only [pow_zero, prod_const_one]
    exact one_le_mul_of_one_le_of_one_le (Real.one_le_rpow hx hη) (one_le_pow₀ hY)

/-- The greedy sub-exponents exceed `x ^ η` when the preceding cutoff failed. -/
theorem winExp_spec (h : ι → ℕ) {P : ℕ} {x η Y : ℝ} (hx : 1 ≤ x) (hη : 0 ≤ η) (hPY : (P : ℝ) ≤ Y)
    (hY : 1 ≤ Y) {j n : ℕ} (hj : j ≠ 0) (hS : smoothPart h (pool P Y) n ≤ x ^ η)
    (hS2 : x ^ (2 * η) < smoothPart h (pool P (Y ^ 2)) n) :
    x ^ η < ∏ p ∈ window Y, (p : ℝ) ^ winExp h P x η Y j n p := by
  have hY0 : 0 ≤ Y := by linarith
  have hX1 : 1 ≤ x ^ η := Real.one_le_rpow hx hη
  have hx2 : x ^ (2 * η) = x ^ η * x ^ η := by
    rw [two_mul, Real.rpow_add (by linarith)]
  rw [smoothPart_split h hPY hY0, hx2] at hS2
  have hS1 := one_le_smoothPart h (pool P Y) (pool_one_le hY0) n
  have hW : x ^ η < ∏ p ∈ window Y, (p : ℝ) ^ emax h n p := by
    by_contra hc
    push Not at hc
    have : smoothPart h (pool P Y) n * ∏ p ∈ window Y, (p : ℝ) ^ emax h n p ≤ x ^ η * x ^ η :=
      mul_le_mul hS hc (by positivity) (by positivity)
    linarith
  have hex := exists_sub_exponents hX1 (window Y) (fun p hp => by
    have h1 := mem_filter.1 hp
    exact ⟨(Nat.mem_primesLE.1 h1.1).2.one_lt.le,
      (Nat.le_floor_iff (by positivity)).1 (Nat.mem_primesLE.1 h1.1).1⟩) (emax h n) hW
  have hcond : j ≠ 0 ∧ smoothPart h (pool P Y) n ≤ x ^ η ∧ ∃ a : ℕ → ℕ,
      (∀ p, a p ≤ emax h n p) ∧ (∀ p ∉ window Y, a p = 0) ∧
      x ^ η < ∏ p ∈ window Y, (p : ℝ) ^ a p ∧ ∏ p ∈ window Y, (p : ℝ) ^ a p ≤ x ^ η * Y ^ 2 :=
    ⟨hj, hS, hex⟩
  unfold winExp
  rw [dite_eq_left hcond]
  exact (Classical.choose_spec hcond.2.2).2.2.1

end HallTenenbaumMinimum
