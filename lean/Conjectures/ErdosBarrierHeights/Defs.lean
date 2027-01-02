module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# Erdős's barrier height, its location, and limits in natural density

`barrierHeight f n` is the maximum of `f (n - h) - h` over `1 ≤ h < n`, and `barrierLoc f n` is
the smallest `h` at which it is attained. A property holds in natural density when the proportion
of its failures in `1, …, X` tends to zero.
-/

@[expose] public section

namespace ErdosBarrierHeights

open Filter Finset
open scoped Topology

open Classical in
/-- Erdős's height `H_f(n) = max_{1 ≤ h < n} (f (n - h) - h)`; the value `0` at `n ≤ 1`, where
there is no admissible `h`, is a convention. -/
noncomputable def barrierHeight (f : ℕ → ℝ) (n : ℕ) : ℝ :=
  if hn : (Ico 1 n).Nonempty then (Ico 1 n).sup' hn (fun h => f (n - h) - h) else 0

/-- The location `J_f(n)`: the smallest `h` with `1 ≤ h < n` and `f (n - h) - h = H_f(n)`. -/
noncomputable def barrierLoc (f : ℕ → ℝ) (n : ℕ) : ℕ :=
  sInf {h : ℕ | 1 ≤ h ∧ h < n ∧ f (n - h) - h = barrierHeight f n}

/-- For `n ≥ 2` the height is the greatest element of the set of penalized values. -/
theorem barrierHeight_isGreatest (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {x : ℝ | ∃ h : ℕ, 1 ≤ h ∧ h < n ∧ x = f (n - h) - h} (barrierHeight f n) := by
  have hne : (Ico 1 n).Nonempty := ⟨1, by simp; omega⟩
  unfold barrierHeight
  rw [dite_eq_left hne]
  constructor
  · obtain ⟨h, hh, he⟩ := exists_mem_eq_sup' hne (fun h : ℕ => f (n - h) - h)
    rw [mem_Ico] at hh
    exact ⟨h, hh.1, hh.2, he⟩
  · rintro x ⟨h, h1, h2, rfl⟩
    exact le_sup' (fun h : ℕ => f (n - h) - h) (mem_Ico.2 ⟨h1, h2⟩)

/-- The same height written with `m = n - h`, as in the source. -/
theorem barrierHeight_isGreatest_source (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    IsGreatest {x : ℝ | ∃ m : ℕ, 1 ≤ m ∧ m < n ∧ x = (m : ℝ) + f m - n} (barrierHeight f n) := by
  convert barrierHeight_isGreatest f hn using 1
  ext x
  constructor
  · rintro ⟨m, h1, h2, rfl⟩
    refine ⟨n - m, by omega, by omega, ?_⟩
    rw [Nat.sub_sub_self h2.le, Nat.cast_sub h2.le]; ring
  · rintro ⟨h, h1, h2, rfl⟩
    refine ⟨n - h, by omega, by omega, ?_⟩
    rw [Nat.cast_sub h2.le]; ring

theorem barrierLoc_spec (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    1 ≤ barrierLoc f n ∧ barrierLoc f n < n ∧
      f (n - barrierLoc f n) - barrierLoc f n = barrierHeight f n := by
  obtain ⟨h, h1, h2, h3⟩ := (barrierHeight_isGreatest f hn).1
  exact Nat.sInf_mem (s := {h : ℕ | 1 ≤ h ∧ h < n ∧ f (n - h) - h = barrierHeight f n})
    ⟨h, h1, h2, h3.symm⟩

/-- The maximum defining `H_f(n)` is attained at `h` and nowhere else. -/
def IsUniqueMaximizer (f : ℕ → ℝ) (n h : ℕ) : Prop :=
  1 ≤ h ∧ h < n ∧ ∀ j : ℕ, 1 ≤ j → j < n → j ≠ h → f (n - j) - j < f (n - h) - h

theorem IsUniqueMaximizer.eq {f : ℕ → ℝ} {n h : ℕ} (H : IsUniqueMaximizer f n h) :
    barrierHeight f n = f (n - h) - h ∧ barrierLoc f n = h := by
  obtain ⟨h1, h2, h3⟩ := H
  have hn : 2 ≤ n := by omega
  obtain ⟨⟨j, j1, j2, j3⟩, hub⟩ := barrierHeight_isGreatest f hn
  have hle := hub ⟨h, h1, h2, rfl⟩
  have hjh : j = h := by
    by_contra hne
    have := h3 j j1 j2 hne
    linarith
  subst hjh
  refine ⟨j3, ?_⟩
  obtain ⟨l1, l2, l3⟩ := barrierLoc_spec f hn
  by_contra hne
  have := h3 _ l1 l2 hne
  linarith

open Classical in
/-- Shifting a window by `h` costs nothing when the shifted integers stay positive. -/
theorem shift_card_le (s X h : ℕ) (Q : ℕ → Prop) :
    ((Icc s X).filter fun n => h < n ∧ Q (n - h)).card ≤
      ((Icc 1 X).filter Q).card := by
  refine card_le_card_of_injOn (fun n => n - h) ?_ ?_
  · intro n hn
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn ⊢
    exact ⟨⟨by omega, by omega⟩, hn.2.2⟩
  · intro n hn m hm hnm
    simp only [coe_filter, mem_Icc, Set.mem_ofPred_eq] at hn hm hnm
    omega

open Classical in
/-- The property `P` holds on a set of natural density one. -/
def DensityOne (P : ℕ → Prop) : Prop :=
  Tendsto (fun X : ℕ => (((Icc 1 X).filter fun n => ¬ P n).card : ℝ) / X) atTop (𝓝 0)

theorem DensityOne.mono {P Q : ℕ → Prop} (hP : DensityOne P) (h : ∀ᶠ n in atTop, P n → Q n) :
    DensityOne Q := by
  classical
  obtain ⟨N, hN⟩ := eventually_atTop.1 h
  have h1 := hP.add (tendsto_const_div_atTop_nhds_zero_nat (N : ℝ))
  rw [add_zero] at h1
  refine squeeze_zero (fun X => by positivity) (fun X => ?_) h1
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
  have h2 : (Icc 1 X).filter (fun n => ¬ Q n) ⊆ (Icc 1 X).filter (fun n => ¬ P n) ∪ range N := by
    intro n hn
    simp only [mem_filter, mem_union, mem_range] at hn ⊢
    by_cases hnN : n < N
    · exact Or.inr hnN
    · exact Or.inl ⟨hn.1, fun hp => hn.2 (hN n (not_lt.1 hnN) hp)⟩
  have h3 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_range] at h3
  convert (by exact_mod_cast h3 :
    (((Icc 1 X).filter (fun n => ¬ Q n)).card : ℝ) ≤ ((Icc 1 X).filter (fun n => ¬ P n)).card + N)

/-- A decreasing sequence of density-one properties is eventually satisfied along one single set of
density one. -/
theorem exists_density_one_set {P : ℕ → ℕ → Prop} (hP : ∀ j, DensityOne (P j))
    (hanti : ∀ i j, i ≤ j → ∀ n, P j n → P i n) :
    ∃ S : Set ℕ, DensityOne (· ∈ S) ∧ ∀ j, ∀ᶠ n in atTop ⊓ 𝓟 S, P j n := by
  classical
  have h1 : ∀ j : ℕ, ∃ N : ℕ, ∀ X ≥ N,
      (((Icc 1 X).filter fun n => ¬ P j n).card : ℝ) / X ≤ 1 / ((j : ℝ) + 1) := by
    intro j
    exact eventually_atTop.1 ((hP j).eventually_le_const (by positivity))
  choose N hN using h1
  -- the largest admissible index at `n`, or none
  set J : ℕ → ℕ := fun n => Nat.findGreatest (fun j => N j ≤ n) n with hJ
  have hJmono : Monotone J := by
    intro m n hmn
    exact Nat.findGreatest_mono (fun j (h : N j ≤ m) => h.trans hmn) hmn
  have hJtop : ∀ j : ℕ, ∀ᶠ n in atTop, j ≤ J n ∧ N (J n) ≤ n := by
    intro j
    filter_upwards [eventually_ge_atTop (max j (N j))] with n hn
    have h2 : N j ≤ n := (le_max_right _ _).trans hn
    exact ⟨Nat.le_findGreatest ((le_max_left _ _).trans hn) h2,
      Nat.findGreatest_spec (P := fun j => N j ≤ n) ((le_max_left _ _).trans hn) h2⟩
  refine ⟨{n | P (J n) n}, ?_, fun j => ?_⟩
  · have hlim : Tendsto (fun X : ℕ => 1 / ((J X : ℝ) + 1)) atTop (𝓝 0) := by
      have h3 : Tendsto J atTop atTop := tendsto_atTop.2 fun j => (hJtop j).mono fun _ h => h.1
      exact tendsto_one_div_add_atTop_nhds_zero_nat.comp h3
    refine squeeze_zero' (.of_forall fun X => by positivity) ?_ hlim
    filter_upwards [hJtop 0] with X hX
    refine le_trans ?_ (hN (J X) X hX.2)
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg X)
    have h4 : (Icc 1 X).filter (fun n => ¬ n ∈ {n | P (J n) n}) ⊆
        (Icc 1 X).filter (fun n => ¬ P (J X) n) := by
      intro n hn
      simp only [mem_filter, mem_Icc] at hn ⊢
      exact ⟨hn.1, fun hp => hn.2 (hanti _ _ (hJmono hn.1.2) n hp)⟩
    exact_mod_cast card_le_card h4
  · rw [eventually_inf_principal]
    filter_upwards [hJtop j] with n hn hnS
    exact hanti _ _ hn.1 n hnS

/-- `f → c` in natural density. -/
def TendstoInDensity (f : ℕ → ℝ) (c : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → DensityOne fun n => |f n - c| ≤ ε

/-- `f → ∞` in natural density. -/
def TendstoAtTopInDensity (f : ℕ → ℝ) : Prop := ∀ K : ℝ, DensityOne fun n => K ≤ f n

/-- Convergence in density is ordinary convergence along one set of density one. -/
theorem TendstoInDensity.exists_set {f : ℕ → ℝ} {c : ℝ} (h : TendstoInDensity f c) :
    ∃ S : Set ℕ, DensityOne (· ∈ S) ∧ Tendsto f (atTop ⊓ 𝓟 S) (𝓝 c) := by
  obtain ⟨S, hS, h1⟩ := exists_density_one_set
    (P := fun j n => |f n - c| ≤ 1 / ((j : ℝ) + 1)) (fun j => h _ (by positivity)) (by
      intro i j hij n hn
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      exact hn.trans (by gcongr))
  refine ⟨S, hS, Metric.tendsto_nhds.2 fun ε hε => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt hε
  filter_upwards [h1 j] with n hn
  rw [Real.dist_eq]
  exact hn.trans_lt hj

/-- Divergence in density is ordinary divergence along one set of density one. -/
theorem TendstoAtTopInDensity.exists_set {f : ℕ → ℝ} (h : TendstoAtTopInDensity f) :
    ∃ S : Set ℕ, DensityOne (· ∈ S) ∧ Tendsto f (atTop ⊓ 𝓟 S) atTop := by
  obtain ⟨S, hS, h1⟩ := exists_density_one_set (P := fun j n => (j : ℝ) ≤ f n) (fun j => h j) (by
    intro i j hij n hn
    have : (i : ℝ) ≤ j := by exact_mod_cast hij
    exact this.trans hn)
  refine ⟨S, hS, tendsto_atTop.2 fun K => ?_⟩
  obtain ⟨j, hj⟩ := exists_nat_ge K
  filter_upwards [h1 j] with n hn
  exact hj.trans hn

end ErdosBarrierHeights
