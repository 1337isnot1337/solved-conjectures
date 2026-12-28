import Conjectures.GorensteinHilbertMinima.Growth
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Interval.Finset.Nat

/-!
# The formula for the least entry

For `1 ≤ i < j ≤ e / 2` put `D = e - i` and `m = e - j + 1`. The functions below are those of the
written formula. The number `lowCount m l s` is `b_l(s)`, and `costP`, `costQ` and `gainT` are
`P(s)`, `Q(s)` and `T(s)`.
-/

namespace GorensteinHilbertMinima

open Finset

/-- `b_l(s)`, the least `a ≥ 1` with `F_{l,m}(a) ≥ s`, and `1` for `l = 0`. -/
noncomputable def lowCount (m l s : ℕ) : ℕ :=
  if l = 0 then 1 else sInf {a | 1 ≤ a ∧ s ≤ growthFrom l m a}

/-- `P(s)`, the sum of `b_l(s)` for `0 ≤ l < m` and for `0 ≤ l ≤ i`. -/
noncomputable def costP (e i j s : ℕ) : ℕ :=
  ∑ l ∈ range (e - j + 1), lowCount (e - j + 1) l s + ∑ l ∈ range (i + 1), lowCount (e - j + 1) l s

/-- `Q(s)`, the sum of `b_l(s)` for `i < l ≤ j`. -/
noncomputable def costQ (e i j s : ℕ) : ℕ := ∑ l ∈ Ioc i j, lowCount (e - j + 1) l s

/-- `T(s)`, the minimum of `n - P(s)` and of the sum of `F_{m,l}(s)` for `m ≤ l ≤ D`.
The subtraction is truncated, which does not change the condition `s ≤ T(s)` for `s ≥ 1`. -/
noncomputable def gainT (e i j n s : ℕ) : ℕ :=
  min (n - costP e i j s) (∑ l ∈ Icc (e - j + 1) (e - i), growthFrom (e - j + 1) l s)

/-- The largest drop: the maximum of `0` and of `T(s) - Q(s)` for `1 ≤ s ≤ n` with `s ≤ T(s)`. -/
noncomputable def maxDrop (e i j n : ℕ) : ℕ :=
  ((Icc 1 n).filter fun s ↦ s ≤ gainT e i j n s).sup fun s ↦ gainT e i j n s - costQ e i j s

/-- The least entry in degree `j`, given the entry `n` in degree `i`. -/
noncomputable def minEntry (e i j n : ℕ) : ℕ := n - maxDrop e i j n

lemma one_le_divs (l n : ℕ) {s : ℕ} (hs : 1 ≤ s) : 1 ≤ divs l n s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · cases n with
    | zero => exact hs
    | succ n => rw [divs_zero_left hs]
  · by_contra! h
    have h1 : divs l n s ≤ 0 := by omega
    rw [← le_growthFrom_iff hl] at h1
    have h2 : growthFrom l (l + n) 0 = 0 := by
      have : ∀ n, growthFrom l (l + n) 0 = 0 := by
        intro n
        induction n with
        | zero => rw [add_zero, growthFrom_self]
        | succ n ih => rw [← add_assoc, growthFrom_succ, ih, growth_zero]
      exact this n
    omega

lemma lowCount_eq {m l s : ℕ} (hm : 1 ≤ m) (hl : l ≤ m) (hs : 1 ≤ s) :
    lowCount m l s = divs l (m - l) s := by
  rcases Nat.eq_zero_or_pos l with rfl | hl0
  · obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
    rw [lowCount, ite_eq_left rfl, Nat.sub_zero, divs_zero_left hs]
  · rw [lowCount, ite_eq_right (by omega)]
    have h : ∀ a, s ≤ growthFrom l m a ↔ divs l (m - l) s ≤ a := by
      intro a
      have := le_growthFrom_iff hl0 (m - l) s a
      rwa [Nat.add_sub_cancel' hl] at this
    simp only [h]
    have h1 := one_le_divs l (m - l) hs
    apply le_antisymm
    · exact Nat.sInf_le ⟨h1, le_rfl⟩
    · exact (Nat.sInf_mem (s := {a | 1 ≤ a ∧ divs l (m - l) s ≤ a}) ⟨_, h1, le_rfl⟩).2

lemma divs_le_of_shad {x : ℕ → ℕ} (hx : ∀ l, shad l (x (l + 1)) ≤ x l) (l n : ℕ) :
    divs l n (x (l + n)) ≤ x l := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (divs_mono _ _ (hx _)).trans ih

lemma maxDrop_le (e i j n : ℕ) : maxDrop e i j n ≤ n := by
  refine Finset.sup_le fun s _ ↦ ?_
  exact (Nat.sub_le _ _).trans ((min_le_left _ _).trans (Nat.sub_le _ _))

/-- The numerical conditions bound the drop. -/
theorem le_maxDrop {e i j n h : ℕ} (hij : i < j) (hje : 2 * j ≤ e) {x : ℕ → ℕ} {Δ : ℕ}
    (hx : ∀ l, shad l (x (l + 1)) ≤ x l)
    (h1 : ∑ l ∈ range (e - j + 1), x l + Δ ≤ ∑ l ∈ range (e - i + 1), x l)
    (h2 : ∑ l ∈ range (e - j + 1), x l + Δ + ∑ l ∈ range (i + 1), x l ≤ n)
    (h3 : n + ∑ l ∈ range (j + 1), x l ≤ h + Δ + ∑ l ∈ range (i + 1), x l) (hlt : h < n) :
    n ≤ h + maxDrop e i j n := by
  set m := e - j + 1
  have hm : 1 ≤ m := Nat.succ_pos _
  have hsum : ∑ l ∈ range (j + 1), x l = ∑ l ∈ range (i + 1), x l + ∑ l ∈ Ioc i j, x l := by
    rw [← Finset.sum_range_add_sum_Ico _ (show i + 1 ≤ j + 1 by omega)]
    congr 2
    ext l
    simp only [Finset.mem_Ico, Finset.mem_Ioc]
    omega
  have hsum' : ∑ l ∈ range (e - i + 1), x l = ∑ l ∈ range m, x l + ∑ l ∈ Icc m (e - i), x l := by
    rw [← Finset.sum_range_add_sum_Ico _ (show m ≤ e - i + 1 by omega)]
    congr 2
  have hΔ : 1 ≤ Δ := by omega
  have hgrow : ∀ l, m ≤ l → x l ≤ growthFrom m l (x m) := by
    intro l hl
    obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le hl
    exact (le_growthFrom_iff hm p _ _).2 (divs_le_of_shad hx m p)
  have hzero : ∀ p, growthFrom m (m + p) 0 = 0 := by
    intro p
    induction p with
    | zero => rw [add_zero, growthFrom_self]
    | succ p ih => rw [← add_assoc, growthFrom_succ, ih, growth_zero]
  have hxm : 1 ≤ x m := by
    by_contra! h0
    have h4 : ∑ l ∈ Icc m (e - i), x l = 0 := by
      refine Finset.sum_eq_zero fun l hl ↦ ?_
      obtain ⟨p, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_Icc.1 hl).1
      have := hgrow (m + p) (Nat.le_add_right _ _)
      rw [show x m = 0 by omega, hzero] at this
      omega
    omega
  set s := min (x m) Δ
  have hs : 1 ≤ s := le_min hxm hΔ
  have hlow : ∀ l ≤ m, lowCount m l s ≤ x l := by
    intro l hl
    rw [lowCount_eq hm hl hs]
    refine (divs_mono _ _ (min_le_left _ _)).trans ?_
    have := divs_le_of_shad hx l (m - l)
    rwa [Nat.add_sub_cancel' hl] at this
  have hP : costP e i j s ≤ ∑ l ∈ range m, x l + ∑ l ∈ range (i + 1), x l := by
    refine Nat.add_le_add (Finset.sum_le_sum fun l hl ↦ hlow l ?_)
      (Finset.sum_le_sum fun l hl ↦ hlow l ?_) <;> rw [Finset.mem_range] at hl <;> omega
  have hQ : costQ e i j s ≤ ∑ l ∈ Ioc i j, x l :=
    Finset.sum_le_sum fun l hl ↦ hlow l (by rw [Finset.mem_Ioc] at hl; omega)
  have hF : Δ ≤ ∑ l ∈ Icc m (e - i), growthFrom m l s := by
    rcases le_total (x m) Δ with h4 | h4
    · have : ∑ l ∈ Icc m (e - i), x l ≤ ∑ l ∈ Icc m (e - i), growthFrom m l s := by
        refine Finset.sum_le_sum fun l hl ↦ ?_
        rw [show s = x m from min_eq_left h4]
        exact hgrow l (Finset.mem_Icc.1 hl).1
      omega
    · refine le_trans ?_ (Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
        (Finset.mem_Icc.2 ⟨le_rfl, by omega⟩ : m ∈ Icc m (e - i)))
      rw [growthFrom_self, show s = Δ from min_eq_right h4]
  have hT : Δ ≤ gainT e i j n s := le_min (by omega) hF
  have hsT : s ≤ gainT e i j n s := (min_le_right _ _).trans hT
  have h5 := Finset.le_sup (s := (Icc 1 n).filter fun s ↦ s ≤ gainT e i j n s)
    (f := fun s ↦ gainT e i j n s - costQ e i j s)
    (Finset.mem_filter.2 ⟨Finset.mem_Icc.2 ⟨hs, by have := min_le_right (x m) Δ; omega⟩, hsT⟩)
  change gainT e i j n s - costQ e i j s ≤ maxDrop e i j n at h5
  omega

end GorensteinHilbertMinima
