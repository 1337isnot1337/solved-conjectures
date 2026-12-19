import Conjectures.FerreiraSimonGrid
import Mathlib.Topology.ContinuousMap.Weierstrass

/-! The grid approximations have a common finite probability space. At every
sample, the second product is either below the cutoff or bounded by the first. -/

open MeasureTheory Set Filter Topology
noncomputable section
namespace Conjectures.FerreiraSimonStochastic

open Polynomial

private def samples (n : ℕ) : Finset (Fin n → ℕ) :=
  Fintype.piFinset (fun _ => Finset.range (n ^ 2))

private def path (a u : ℝ) {n : ℕ} (s : Fin n → ℕ) : ℝ :=
  ∏ i, atom a u n (s i)

def average (a u : ℝ) (n : ℕ) (f : ℝ → ℝ) : ℝ :=
  (∑ s ∈ samples n, f (path a u s)) / ((n : ℝ)^2)^n

private theorem atom_mem (a : ℝ) {u : ℝ} (hu : 0 < u) (n i : ℕ) :
    atom a u n i ∈ Icc (0 : ℝ) 1 := by
  exact ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by unfold jump; positivity))⟩

private theorem path_mem (a : ℝ) {u : ℝ} (hu : 0 < u) {n : ℕ} (s : Fin n → ℕ) :
    path a u s ∈ Icc (0 : ℝ) 1 :=
  ⟨Finset.prod_nonneg (fun i _ => (atom_mem a hu n (s i)).1),
    Finset.prod_le_one₀ (fun i _ => (atom_mem a hu n (s i)).1)
      (fun i _ => (atom_mem a hu n (s i)).2)⟩

private theorem path_order {a b u : ℝ} (ha : 0 < a) (hab : a < b) (hu : 0 < u)
    {n : ℕ} (hn : n ≠ 0) (s : Fin n → ℕ) :
    path b u s ≤ Real.exp (-1) ∨ path b u s ≤ path a u s := by
  have hb := ha.trans hab
  by_cases h : ∀ i, u * n / ((s i : ℝ) + 1) ≤ 1
  · right
    apply Finset.prod_le_prod₀ (fun i _ => (atom_mem b hu n (s i)).1)
    intro i _
    apply Real.exp_le_exp.mpr
    apply neg_le_neg
    exact Real.rpow_le_rpow_of_exponent_ge (by positivity) (h i)
      (by simpa only [one_div] using ((one_div_lt_one_div hb ha).mpr hab).le)
  · push Not at h
    obtain ⟨i, hi⟩ := h
    left
    have hp : path b u s ≤ atom b u n (s i) := by
      simpa [path] using Finset.prod_le_prod_of_subset_of_le_one₀ (f := fun k => atom b u n (s k))
        (Finset.singleton_subset_iff.mpr (Finset.mem_univ i))
        (fun k _ => (atom_mem b hu n (s k)).1) (fun k _ _ => (atom_mem b hu n (s k)).2)
    exact hp.trans (Real.exp_le_exp.mpr (neg_le_neg (Real.one_le_rpow hi.le (by positivity))))

private theorem avg_pow (a u : ℝ) (n j : ℕ) :
    average a u n (fun x => x ^ j) = gridMoment a u n j ^ n := by
  unfold average gridMoment samples path
  rw [div_pow]
  congr 1
  simp_rw [← Finset.prod_pow]
  rw [← Finset.prod_univ_sum (κ := fun _ : Fin n => ℕ) (fun _ => Finset.range (n ^ 2))
    (fun _ i => atom a u n i ^ j)]
  simp

theorem avg_add (a u : ℝ) (n : ℕ) (f g : ℝ → ℝ) :
    average a u n (fun x => f x + g x) = average a u n f + average a u n g := by
  simp only [average, Finset.sum_add_distrib, add_div]

theorem avg_scale_pow (a u c : ℝ) (n j : ℕ) :
    average a u n (fun x => c * x ^ j) = c * gridMoment a u n j ^ n := by
  rw [← avg_pow]
  simp only [average, ← Finset.mul_sum, mul_div_assoc]

private theorem avg_const (a u c : ℝ) {n : ℕ} (hn : n ≠ 0) :
    average a u n (fun _ => c) = c := by
  simpa [gridMoment, hn] using avg_scale_pow a u c n 0

/-- The inequality survives uniform approximation on the unit interval. -/
theorem compare_grid {a b u : ℝ} (ha : 0 < a) (hab : a < b) (hu : 0 < u)
    {f : ℝ → ℝ} (hmono : Monotone f) (hzero : ∀ x ≤ Real.exp (-1), f x = 0)
    {p : ℝ[X]} {ε : ℝ} (hp : ∀ x ∈ Icc (0 : ℝ) 1, |p.eval x - f x| < ε)
    {n : ℕ} (hn : n ≠ 0) :
    average b u n p.eval ≤ average a u n p.eval + 2 * ε := by
  calc
    _ ≤ average a u n (fun x => p.eval x + 2 * ε) := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply Finset.sum_le_sum
      intro s _
      have hf : f (path b u s) ≤ f (path a u s) := by
        rcases path_order ha hab hu hn s with h | h
        · rw [hzero _ h, ← hzero 0 (Real.exp_pos _).le]
          exact hmono (path_mem a hu s).1
        · exact hmono h
      linarith [(abs_lt.mp (hp _ (path_mem a hu s))).1, (abs_lt.mp (hp _ (path_mem b hu s))).2]
    _ = _ := by rw [avg_add, avg_const _ _ _ hn]

end Conjectures.FerreiraSimonStochastic
