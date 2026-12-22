import Mathlib.Tactic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

/-!
# Allocating the variance of a function on a finite product space

For functions on a finite power `X → G` we average over the coordinates outside a set `S`.
The resulting second moments form a supermodular set function, so telescoping along one
enumeration of `X` gives nonnegative weights on `X` which dominate all of them.
-/

set_option linter.unusedSectionVars false

namespace HolroydTalbotDoublePartitions

open Finset

section Efron

variable {X G : Type*} [Fintype X] [DecidableEq X] [Fintype G] [Nonempty G]

/-- The uniform average over the finite power `X → G`. -/
noncomputable def avg (f : (X → G) → ℝ) : ℝ :=
  (∑ w, f w) / (Fintype.card (X → G) : ℝ)

/-- Average over all coordinates outside `S`. -/
noncomputable def cond (S : Finset X) (f : (X → G) → ℝ) (w : X → G) : ℝ :=
  avg fun w' => f (S.piecewise w w')

omit [Fintype G] [Nonempty G] [Fintype X] in
theorem piecewise_swap (S : Finset X) (a b : X → G) :
    S.piecewise (S.piecewise a b) (S.piecewise b a) = a := by
  funext x; by_cases h : x ∈ S <;> simp [h]

/-- The involution exchanging two samples on the coordinates outside `S`. -/
def swapEquiv (S : Finset X) : ((X → G) × (X → G)) ≃ ((X → G) × (X → G)) where
  toFun p := (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
  invFun p := (S.piecewise p.1 p.2, S.piecewise p.2 p.1)
  left_inv _ := Prod.ext (piecewise_swap S _ _) (piecewise_swap S _ _)
  right_inv _ := Prod.ext (piecewise_swap S _ _) (piecewise_swap S _ _)

theorem card_pos' : (0 : ℝ) < Fintype.card (X → G) := by exact_mod_cast Fintype.card_pos

theorem avg_avg (F : (X → G) → (X → G) → ℝ) :
    avg (fun a => avg (F a)) =
      (∑ p : (X → G) × (X → G), F p.1 p.2) / (Fintype.card (X → G) : ℝ) ^ 2 := by
  unfold avg
  rw [Fintype.sum_prod_type, ← Finset.sum_div, div_div, sq]

theorem avg_swap (S : Finset X) (F : (X → G) → (X → G) → ℝ) :
    avg (fun a => avg (F a)) =
      avg (fun a => avg fun b => F (S.piecewise a b) (S.piecewise b a)) := by
  rw [avg_avg, avg_avg]
  congr 1
  exact (Equiv.sum_comp (swapEquiv S) (fun p => F p.1 p.2)).symm

theorem avg_const (c : ℝ) : avg (fun _ : X → G => c) = c := by
  unfold avg
  have := card_pos' (X := X) (G := G)
  simp only [sum_const, nsmul_eq_mul, Finset.card_univ]
  field_simp

theorem avg_mul_left (c : ℝ) (f : (X → G) → ℝ) : avg (fun w => c * f w) = c * avg f := by
  unfold avg; rw [← mul_sum, mul_div_assoc]

theorem avg_mul_right (c : ℝ) (f : (X → G) → ℝ) : avg (fun w => f w * c) = avg f * c := by
  unfold avg; rw [← sum_mul]; ring

theorem avg_add (f g : (X → G) → ℝ) : avg (fun w => f w + g w) = avg f + avg g := by
  unfold avg; rw [sum_add_distrib, add_div]

theorem avg_sub (f g : (X → G) → ℝ) : avg (fun w => f w - g w) = avg f - avg g := by
  unfold avg; rw [sum_sub_distrib, sub_div]

theorem avg_mono {f g : (X → G) → ℝ} (h : ∀ w, f w ≤ g w) : avg f ≤ avg g := by
  unfold avg
  exact div_le_div_of_nonneg_right (sum_le_sum fun w _ => h w) (card_pos').le

theorem avg_nonneg {f : (X → G) → ℝ} (h : ∀ w, 0 ≤ f w) : 0 ≤ avg f :=
  div_nonneg (sum_nonneg fun w _ => h w) (card_pos').le

theorem avg_sum {ι : Type*} (s : Finset ι) (f : ι → (X → G) → ℝ) :
    avg (fun w => ∑ i ∈ s, f i w) = ∑ i ∈ s, avg (f i) := by
  unfold avg; rw [sum_comm, sum_div]

theorem avg_equiv (e : (X → G) ≃ (X → G)) (f : (X → G) → ℝ) :
    avg (fun w => f (e w)) = avg f := by
  unfold avg; rw [Equiv.sum_comp e f]

theorem cond_univ (f : (X → G) → ℝ) : cond univ f = f := by
  funext w; simp [cond, avg_const]

theorem cond_empty (f : (X → G) → ℝ) (w : X → G) : cond ∅ f w = avg f := by
  simp [cond]

/-- Conditional averaging is self-adjoint. -/
theorem avg_cond_mul (S : Finset X) (f g : (X → G) → ℝ) :
    avg (fun w => cond S f w * g w) = avg (fun w => f w * cond S g w) := by
  unfold cond
  simp only [← avg_mul_left, ← avg_mul_right]
  rw [avg_swap S]
  simp only [piecewise_swap]

/-- Conditional averages compose along intersections. -/
theorem cond_cond (S T : Finset X) (f : (X → G) → ℝ) :
    cond S (cond T f) = cond (S ∩ T) f := by
  funext w
  unfold cond
  rw [avg_swap T]
  have h : ∀ a b : X → G,
      T.piecewise (S.piecewise w (T.piecewise a b)) (T.piecewise b a) =
        (S ∩ T).piecewise w a := by
    intro a b
    funext x
    by_cases h1 : x ∈ T <;> by_cases h2 : x ∈ S <;> simp [h1, h2]
  simp only [h, avg_const]

/-- The second moment left after conditioning on `S`. -/
noncomputable def energy (f : (X → G) → ℝ) (S : Finset X) : ℝ :=
  avg fun w => cond S f w * cond S f w

theorem avg_cond_cond (f : (X → G) → ℝ) (S T : Finset X) :
    avg (fun w => cond S f w * cond T f w) = energy f (S ∩ T) := by
  have h1 : ∀ A B : Finset X, avg (fun w => cond A f w * cond B f w) =
      avg (fun w => f w * cond (A ∩ B) f w) := by
    intro A B
    rw [avg_cond_mul, cond_cond]
  rw [energy, h1, h1, inter_self]

theorem energy_supermodular (f : (X → G) → ℝ) (S T : Finset X) :
    energy f S + energy f T ≤ energy f (S ∪ T) + energy f (S ∩ T) := by
  have h : 0 ≤ avg fun w => (cond (S ∪ T) f w - cond S f w - cond T f w + cond (S ∩ T) f w) *
      (cond (S ∪ T) f w - cond S f w - cond T f w + cond (S ∩ T) f w) :=
    avg_nonneg fun w => mul_self_nonneg _
  have e : ∀ a b c d : ℝ, (a - b - c + d) * (a - b - c + d) =
      a * a + b * b + c * c + d * d - 2 * (a * b) - 2 * (a * c) + 2 * (a * d) + 2 * (b * c)
        - 2 * (b * d) - 2 * (c * d) := by intros; ring
  simp only [e, avg_add, avg_sub, avg_mul_left, avg_cond_cond] at h
  have i1 : (S ∪ T) ∩ S = S := by simp
  have i2 : (S ∪ T) ∩ T = T := by simp
  have i3 : (S ∪ T) ∩ (S ∩ T) = S ∩ T := by ext; simp; tauto
  have i4 : S ∩ (S ∩ T) = S ∩ T := by simp
  have i5 : T ∩ (S ∩ T) = S ∩ T := by simp
  simp only [i1, i2, i3, i4, i5, inter_self] at h
  linarith

theorem energy_univ (f : (X → G) → ℝ) : energy f univ = avg fun w => f w * f w := by
  simp [energy, cond_univ]

theorem energy_empty (f : (X → G) → ℝ) : energy f ∅ = avg f * avg f := by
  simp [energy, cond_empty, avg_const]

theorem energy_mono (f : (X → G) → ℝ) {S T : Finset X} (h : S ⊆ T) :
    energy f S ≤ energy f T := by
  have h0 : 0 ≤ avg fun w => (cond T f w - cond S f w) * (cond T f w - cond S f w) :=
    avg_nonneg fun w => mul_self_nonneg _
  have e : ∀ a b : ℝ, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by intros; ring
  simp only [e, avg_add, avg_sub, avg_mul_left, avg_cond_cond] at h0
  rw [inter_eq_right.2 h, inter_self, inter_self] at h0
  linarith

/-- Weights on the coordinates dominating every conditional second moment. -/
theorem exists_allocation {ι : Type*} (s : Finset ι) (f : ι → (X → G) → ℝ)
    (h0 : ∀ i ∈ s, avg (f i) = 0) :
    ∃ p : X → ℝ, (∀ x, 0 ≤ p x) ∧
      (∑ x, p x = ∑ i ∈ s, avg fun w => f i w * f i w) ∧
      ∀ S : Finset X, ∑ i ∈ s, energy (f i) S ≤ ∑ x ∈ S, p x := by
  classical
  set v : Finset X → ℝ := fun S => ∑ i ∈ s, energy (f i) S with hv
  have vmono : ∀ {S T : Finset X}, S ⊆ T → v S ≤ v T := fun h =>
    sum_le_sum fun i _ => energy_mono (f i) h
  have vsup : ∀ S T : Finset X, v S + v T ≤ v (S ∪ T) + v (S ∩ T) := by
    intro S T
    simp only [hv, ← sum_add_distrib]
    exact sum_le_sum fun i _ => energy_supermodular (f i) S T
  have v0 : v ∅ = 0 := sum_eq_zero fun i hi => by rw [energy_empty, h0 i hi, zero_mul]
  let e := Fintype.equivFin X
  let pre : ℕ → Finset X := fun k => univ.filter fun x => (e x : ℕ) < k
  let p : X → ℝ := fun x => v (pre (e x + 1)) - v (pre (e x))
  have pre_succ : ∀ x, pre (e x + 1) = insert x (pre (e x)) := by
    intro x
    ext y
    simp only [pre, mem_filter, mem_univ, true_and, mem_insert]
    rw [Nat.lt_succ_iff_lt_or_eq, or_comm]
    refine or_congr ⟨fun h => ?_, fun h => by rw [h]⟩ Iff.rfl
    exact e.injective (Fin.ext h)
  refine ⟨p, fun x => ?_, ?_, ?_⟩
  · exact sub_nonneg.2 (vmono (by rw [pre_succ]; exact subset_insert _ _))
  · have h1 : ∑ x, p x = ∑ k : Fin (Fintype.card X), (v (pre (k + 1)) - v (pre k)) :=
      Equiv.sum_comp e (fun k : Fin (Fintype.card X) => v (pre (k + 1)) - v (pre k))
    rw [h1, Fin.sum_univ_eq_sum_range (fun k => v (pre (k + 1)) - v (pre k)),
      sum_range_sub (fun k => v (pre k))]
    have a1 : pre (Fintype.card X) = univ := by ext y; simp [pre]
    have a2 : pre 0 = ∅ := by ext y; simp [pre]
    rw [a1, a2, v0, sub_zero]
    exact sum_congr rfl fun i _ => energy_univ (f i)
  · have key : ∀ k : ℕ, ∀ S : Finset X, S ⊆ pre k → v S ≤ ∑ x ∈ S, p x := by
      intro k
      induction k with
      | zero =>
        intro S hS
        have a2 : pre 0 = ∅ := by ext y; simp [pre]
        rw [a2, subset_empty] at hS
        simp [hS, v0]
      | succ k ih =>
        intro S hS
        by_cases hx : ∃ x ∈ S, (e x : ℕ) = k
        · obtain ⟨x, hxS, hxk⟩ := hx
          have hE : S.erase x ⊆ pre k := by
            intro y hy
            have h1 := hS (mem_of_mem_erase hy)
            simp only [pre, mem_filter, mem_univ, true_and] at h1 ⊢
            refine lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) fun h => ne_of_mem_erase hy ?_
            exact e.injective (Fin.ext (h.trans hxk.symm))
          have h1 := ih _ hE
          have h2 := vsup S (pre k)
          have hxp : x ∉ pre k := by simp [pre, hxk]
          have i1 : S ∩ pre k = S.erase x := by
            ext y
            constructor
            · intro h
              rw [mem_inter] at h
              exact mem_erase.2 ⟨fun h' => hxp (h' ▸ h.2), h.1⟩
            · intro h
              exact mem_inter.2 ⟨mem_of_mem_erase h, hE h⟩
          have i2 : S ∪ pre k = insert x (pre k) := by
            rw [← insert_erase hxS, insert_union, union_eq_right.2 hE]
          rw [i1, i2] at h2
          have h3 : p x = v (insert x (pre k)) - v (pre k) := by
            simp only [p, pre_succ, hxk]
          rw [← add_sum_erase _ _ hxS, h3]
          linarith
        · refine ih S fun y hy => ?_
          have h1 := hS hy
          simp only [pre, mem_filter, mem_univ, true_and] at h1 ⊢
          exact lt_of_le_of_ne (Nat.lt_succ_iff.1 h1) fun h => hx ⟨y, hy, h⟩
    intro S
    exact key (Fintype.card X) S fun y _ => by simp [pre]

/-- Cauchy–Schwarz test for the energy of a family: a witness that only depends on the
coordinates in `S` bounds the energy at `S` from below. -/
theorem le_energy_of_witness {ι : Type*} (s : Finset ι) (f g : ι → (X → G) → ℝ)
    (S : Finset X) (c : (X → G) → ℝ) (hg : ∀ i ∈ s, cond S (g i) = g i)
    (h1 : ∀ w, ∑ i ∈ s, f i w * g i w = c w) (h2 : ∀ w, ∑ i ∈ s, g i w * g i w = c w) :
    avg c ≤ ∑ i ∈ s, energy (f i) S := by
  have h : 0 ≤ ∑ i ∈ s, avg fun w => (cond S (f i) w - g i w) * (cond S (f i) w - g i w) :=
    sum_nonneg fun i _ => avg_nonneg fun w => mul_self_nonneg _
  have e : ∀ a b : ℝ, (a - b) * (a - b) = a * a - 2 * (a * b) + b * b := by intros; ring
  simp only [e, avg_add, avg_sub, avg_mul_left, sum_add_distrib, sum_sub_distrib,
    ← mul_sum] at h
  have a1 : ∑ i ∈ s, avg (fun w => cond S (f i) w * g i w) = avg c := by
    rw [← funext h1, avg_sum]
    refine sum_congr rfl fun i hi => ?_
    rw [avg_cond_mul, hg i hi]
  have a2 : ∑ i ∈ s, avg (fun w => g i w * g i w) = avg c := by
    rw [← avg_sum]; simp only [h2]
  rw [a1, a2] at h
  unfold energy
  linarith

/-- A function depending only on the coordinates in `S` is fixed by conditioning on `S`. -/
theorem cond_eq_self (S : Finset X) (g : (X → G) → ℝ)
    (h : ∀ w w', (∀ x ∈ S, w x = w' x) → g w = g w') : cond S g = g := by
  funext w
  unfold cond
  have : ∀ w', g (S.piecewise w w') = g w := fun w' => h _ _ fun x hx => by simp [hx]
  simp only [this, avg_const]

end Efron

end HolroydTalbotDoublePartitions
