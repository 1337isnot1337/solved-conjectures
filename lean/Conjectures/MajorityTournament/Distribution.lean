module

public import Conjectures.MajorityTournament.Profile
public import Conjectures.MajorityTournament.Moments

/-!
# Distribution of same-colour wins under independent cyclic shifts

The two polynomials count all outcomes and the outcomes in which a
specified alternative colour is absent. All computations are over ℕ.
-/

@[expose] public section

noncomputable section
namespace MajorityTournament.Rotation
open Finset
open scoped Classical

def law (a b f z : ℕ) := (2+z)^a * (1+2*z)^b * z^f
def rare (a b f z : ℕ) := (1+z)^a * z^b * 0^f

def shape (a b f : ℕ) (j h : Color) (z : ℕ) : ℕ :=
  if j = h then law a b f z else rare a b f z

theorem poly_law (a b f : ℕ) : Moment.Poly (law a b f) := by
  have h := (((Moment.Poly.linear 2 1).pow a).mul
    ((Moment.Poly.linear 1 2).pow b)).mul (Moment.Poly.term 1 f)
  simp only [Nat.one_mul] at h
  exact h

theorem poly_rare (a b f : ℕ) : Moment.Poly (rare a b f) := by
  have h := (((Moment.Poly.linear 1 1).pow a).mul (Moment.Poly.term 1 b)).mul
    (Moment.Poly.term (0^f) 0)
  simp only [Nat.one_mul, Nat.pow_zero, Nat.mul_one] at h
  exact h

variable {m x : ℕ} {G : ℕ → ℕ → Prop}

def test (G : ℕ → ℕ → Prop) (s : Shifts m) (x : ℕ) (j h : Color) : Prop :=
  coloring s x = j ∧ (j = h ∨ hits (range (3*m)) G (coloring s) x h = 0)

def localTest (G : ℕ → ℕ → Prop) (x : ℕ) (j h : Color) (i : Fin m) (u : Color) : Prop :=
  accept (slots G x i.val) (offset x) u j h (decide (i.val = x/3))

theorem test_iff (G : ℕ → ℕ → Prop) (s : Shifts m) (hx : x < 3*m) (j h : Color) :
    test G s x j h ↔ ∀ i : Fin m, i ∈ univ → localTest G x j h i (s i) := by
  let q : Fin m := ⟨x/3,by omega⟩
  have ec : coloring s x = paint (offset x) (s q) := by
    unfold coloring
    rw [dite_eq_left hx]
  unfold test
  rw [ec, hits_blocks, sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  simp only [localTest, accept, decide_eq_true_eq]
  refine ⟨?_,?_⟩
  · rintro ⟨hj,hh⟩ i hi
    refine ⟨fun eq => ?_,hh.imp_right fun z => z i hi⟩
    exact (show i = q from Fin.ext eq).symm ▸ hj
  · intro h'
    refine ⟨(h' q (mem_univ q)).1 rfl, ?_⟩
    by_cases he : j = h
    · exact .inl he
    · exact .inr fun i hi => ((h' i hi).2.resolve_left he)

theorem test_factor (G : ℕ → ℕ → Prop) (hx : x < 3*m) (j h : Color) (z : ℕ) :
    (∑ s : Shifts m, if test G s x j h then
        z ^ hits (range (3*m)) G (coloring s) x j else 0) =
    ∏ i : Fin m, factor (slots G x i.val) (offset x) j h (decide (i.val = x/3)) z := by
  unfold factor
  rw [Fintype.prod_sum]
  apply sum_congr rfl
  intro s _
  rw [prod_ite_zero, prod_pow_eq_pow_sum, hits_blocks]
  split
  · next a => exact (ite_eq_left ((test_iff G s hx j h).mp a)).symm
  · next a => exact (ite_eq_right (mt (test_iff G s hx j h).mpr a)).symm

private theorem factor_expand (G : ℕ → ℕ → Prop) (x i : ℕ) (j h : Color) (z : ℕ)
    (hr : offset x ∉ slots G x (x/3)) :
    factor (slots G x i) (offset x) j h (decide (i = x/3)) z =
    (if i = x/3 then count (slots G x i) (offset x) j h true 0 else 1) *
    3^(other G x i 0) *
    (if j = h then 2+z else 1+z)^(other G x i 1) *
    (if j = h then 1+2*z else z)^(other G x i 2) *
    (if j = h then 3*z else 0)^(other G x i 3) := by
  by_cases eq : i = x/3
  · subst i
    simp [own_factor hr, other]
  · have hb := card_slots G x i
    have he : (slots G x i).card = 0 ∨ (slots G x i).card = 1 ∨
        (slots G x i).card = 2 ∨ (slots G x i).card = 3 := by omega
    rcases he with h0|h0|h0|h0 <;> by_cases d : j = h <;>
      simp [other,eq,free_factor,h0,d]

theorem test_law (ht : Tournament (range (3*m)) G) (hx : x < 3*m) (j h : Color) (z : ℕ) :
    (∑ s : Shifts m, if test G s x j h then
        z ^ hits (range (3*m)) G (coloring s) x j else 0) =
    count (slots G x (x/3)) (offset x) j h true 0 *
      3^(freq m G x 0 + freq m G x 3) *
      shape (freq m G x 1) (freq m G x 2) (freq m G x 3) j h z := by
  let q : Fin m := ⟨x/3, by omega⟩
  have ho : (∏ i : Fin m, if i.val = x/3 then
        count (slots G x i) (offset x) j h true 0 else 1) =
      count (slots G x (x/3)) (offset x) j h true 0 := by
    rw [prod_eq_single q]
    · simp [q]
    · intro i _ ne
      exact ite_eq_right (fun he => ne (Fin.ext he))
    · simp
  rw [test_factor G hx]
  simp_rw [fun i => factor_expand G x i j h z (off_not_mem ht hx)]
  simp only [prod_mul_distrib, ho, prod_pow_eq_pow_sum, freq]
  by_cases d : j = h
  · simp only [shape, d, ite_true, law, mul_pow, pow_add]
    ring
  · simp only [shape, d, ite_false, rare, pow_add]
    cases (∑ i : Fin m, other G x i.val 3) with
    | zero => simp; ring
    | succ n => simp

def X (G : ℕ → ℕ → Prop) (x : ℕ) (s : Shifts m) :=
  hits (range (3*m)) G (coloring s) x (coloring s x)

def absent (G : ℕ → ℕ → Prop) (x : ℕ) (s : Shifts m) : ℕ :=
  ∑ h : Color, if coloring s x ≠ h ∧ hits (range (3*m)) G (coloring s) x h = 0 then 1 else 0

def scale (m : ℕ) (G : ℕ → ℕ → Prop) (x : ℕ) :=
  3^(1 + freq m G x 0 + freq m G x 3)

theorem total_mass (G : ℕ → ℕ → Prop) (hx : x < 3*m) :
    scale m G x * 3^(freq m G x 1 + freq m G x 2) = 3^m := by
  unfold scale
  rw [← pow_add]
  have := freq_sum G hx
  congr 1
  omega

theorem gen_normal (ht : Tournament (range (3*m)) G) (hx : x < 3*m) (z : ℕ) :
    (∑ s : Shifts m, z ^ X G x s) =
      scale m G x * law (freq m G x 1) (freq m G x 2) (freq m G x 3) z := by
  let A (s : Shifts m) (j : Color) := if test G s x j j then
    z ^ hits (range (3*m)) G (coloring s) x j else 0
  have one (s : Shifts m) : z ^ X G x s = ∑ j : Color, A s j := by
    simp [A, test, X]
  simp_rw [one]
  rw [sum_comm]
  unfold A
  simp_rw [fun j => test_law ht hx j j z,
    fun j => (own_counts _ _ j (off_not_mem ht hx)).1]
  simp only [shape, ite_true, one_mul, sum_const, card_univ, Fintype.card_fin,
    Color, smul_eq_mul, scale, Nat.add_assoc, pow_add, pow_one]
  ring

theorem gen_rare (ht : Tournament (range (3*m)) G) (hx : x < 3*m) (z : ℕ) :
    (∑ s : Shifts m, absent G x s * z ^ X G x s) =
      scale m G x * (2 - (slots G x (x/3)).card) *
        rare (freq m G x 1) (freq m G x 2) (freq m G x 3) z := by
  let A (s : Shifts m) (j h : Color) := if j = h then 0 else
    if test G s x j h then z ^ hits (range (3*m)) G (coloring s) x j else 0
  have one (s : Shifts m) : absent G x s * z ^ X G x s =
      ∑ j : Color, ∑ h : Color, A s j h := by
    rw [sum_eq_single (coloring s x)]
    · unfold absent
      rw [sum_mul]
      refine sum_congr rfl fun h _ => ?_
      by_cases he : coloring s x = h <;> simp [A, test, X, he]
    · intro j _ e
      simp [A, test, Ne.symm e]
    · simp
  have each (j h : Color) : (∑ s : Shifts m, A s j h) =
      (if j = h then 0 else count (slots G x (x/3)) (offset x) j h true 0) *
       3^(freq m G x 0 + freq m G x 3) *
       rare (freq m G x 1) (freq m G x 2) (freq m G x 3) z := by
    by_cases hne : j = h
    · simp [hne, A]
    · simp only [A, hne, ite_false, test_law ht hx, shape]
  simp_rw [one]
  rw [sum_comm]
  have grouped (j : Color) :
      (∑ s : Shifts m, ∑ h : Color, A s j h) =
      (2 - (slots G x (x/3)).card) * 3^(freq m G x 0 + freq m G x 3) *
        rare (freq m G x 1) (freq m G x 2) (freq m G x 3) z := by
    rw [sum_comm]
    simp_rw [each, ← sum_mul, (own_counts _ _ j (off_not_mem ht hx)).2.2]
  simp_rw [grouped]
  simp only [sum_const, card_univ, Fintype.card_fin, Color, smul_eq_mul, scale, Nat.add_assoc,
    pow_add, pow_one]
  ring

end MajorityTournament.Rotation
