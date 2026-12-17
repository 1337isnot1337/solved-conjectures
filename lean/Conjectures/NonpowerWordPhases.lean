import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Algebra.Ring.Fin
import Mathlib.Algebra.Ring.Periodic
import Mathlib.Data.Nat.Find
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.End
import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi

/-! The equality case of the phase argument for Féray's positive non-power words.
A row prescribes one color at every phase. A cylinder fixes only selected phases.
The two block laws and their one-step translates suffice to force a product
over individual phases, including when the two letter counts are not coprime. -/

namespace FerayNonpower

open Finset
open scoped Classical

noncomputable section

variable {I C : Type*} [Fintype I] [Fintype C]

/-- Total mass on the finite set of phase rows. -/
def totalMass (p : (I → C) → ℝ) : ℝ := ∑ y, p y

/-- Probability of a prescribed partial color pattern for a given row mass function. -/
def cylinder (p : (I → C) → ℝ) (x : I → C) (s : Finset I) : ℝ := by
  classical
  exact ∑ y : I → C, if ∀ i ∈ s, y i = x i then p y else 0

/-- Independence across the two sets of phases with a common letter. -/
def Factors (p : (I → C) → ℝ) (w : I → Bool) : Prop :=
  ∀ x s, cylinder p x s =
    cylinder p x (s.filter (fun i => w i = true)) *
    cylinder p x (s.filter (fun i => w i = false))

/-- The pattern on each letter block has the same law one step later.
Coordinates of the prescribed colors move with their indices. -/
def Matches (p : (I → C) → ℝ) (w : I → Bool) (step : Equiv.Perm I) : Prop :=
  ∀ x (s : Finset I) b, cylinder p x (s.filter (fun i => w i = b)) =
    cylinder p (x ∘ step.symm) ((s.filter (fun i => w i = b)).map step.toEmbedding)

/-- Cyclic translates of the word distinguish any two different phases. -/
def Separates (w : I → Bool) (step : Equiv.Perm I) : Prop :=
  ∀ i j, i ≠ j → ∃ k : ℕ, w ((step ^ k) i) ≠ w ((step ^ k) j)

variable {p : (I → C) → ℝ} {w : I → Bool} {step : Equiv.Perm I}

theorem cylinder_empty (hp : totalMass p = 1) (x : I → C) : cylinder p x ∅ = 1 := by
  unfold totalMass at hp
  simp [cylinder, hp]

theorem cylinder_univ (p : (I → C) → ℝ) (x : I → C) : cylinder p x univ = p x := by
  classical
  have h (y : I → C) : (∀ i ∈ (univ : Finset I), y i = x i) ↔ y = x := by
    simp [funext_iff]
  simp only [cylinder, h]
  rw [Finset.sum_eq_single_of_mem x (mem_univ x) (fun z _ hzx => ite_eq_right hzx),
    ite_eq_left rfl]

/-- Equality of both block marginals upgrades to equality of all cylinder laws. -/
theorem joint_shift (outgoing : Factors p w) (incoming : Factors p (w ∘ step.symm))
    (matchLaw : Matches p w step) (x : I → C) (s : Finset I) :
    cylinder p x s = cylinder p (x ∘ step.symm) (s.map step.toEmbedding) := by
  rw [outgoing x s, incoming (x ∘ step.symm), matchLaw x s true, matchLaw x s false]
  simp only [Finset.map_filter, Function.comp_def]

theorem translated_factors (outgoing : Factors p w) (incoming : Factors p (w ∘ step.symm))
    (matchLaw : Matches p w step) (k : ℕ) :
    Factors p (fun i => w ((step ^ k) i)) := by
  have shift := joint_shift outgoing incoming matchLaw
  induction k with
  | zero => simpa using outgoing
  | succ k ih =>
    intro x s
    rw [shift x s, ih (x ∘ step.symm)]
    simp only [Finset.filter_map, Function.comp_def, Equiv.toEmbedding_apply, pow_succ,
      Equiv.Perm.mul_apply]
    exact congrArg₂ (· * ·) (shift x _).symm (shift x _).symm

/-- A common refinement proof by strict induction on the number of prescribed phases. -/
theorem refine_cylinders (hp : totalMass p = 1) (sep : Separates w step)
    (h : ∀ k : ℕ, Factors p (fun i => w ((step ^ k) i))) (x : I → C) (s : Finset I) :
    cylinder p x s = ∏ i ∈ s, cylinder p x {i} := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases hs : 1 < s.card
    · obtain ⟨i, hi, j, hj, hij⟩ := Finset.one_lt_card.mp hs
      obtain ⟨k, hdiff⟩ := sep i j hij
      let f := fun a => w ((step ^ k) a)
      have proper (b : Bool) : s.filter (fun a => f a = b) ⊂ s := by
        apply Finset.filter_ssubset.mpr
        by_cases hbi : f i = b
        · exact ⟨j, hj, fun hbj => hdiff (hbi.trans hbj.symm)⟩
        · exact ⟨i, hi, hbi⟩
      rw [h k x s, ih _ (proper true), ih _ (proper false)]
      simpa [f] using Finset.prod_filter_mul_prod_filter_not s
        (fun i => f i = true) (fun i => cylinder p x {i})
    · by_cases he : s = ∅
      · rw [he, cylinder_empty hp, prod_empty]
      · have h1 : s.card = 1 := le_antisymm (le_of_not_gt hs)
          (Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr he))
        obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp h1
        rw [prod_singleton]

theorem common_marginal (outgoing : Factors p w) (incoming : Factors p (w ∘ step.symm))
    (matchLaw : Matches p w step) (root : I) (orbit : ∀ i, ∃ k : ℕ, (step ^ k) i = root)
    (x : I → C) (i : I) :
    cylinder p x {i} = cylinder p (fun _ => x i) {root} := by
  let y := fun _ : I => x i
  have hi : cylinder p x {i} = cylinder p y {i} := by
    unfold cylinder
    refine Finset.sum_congr rfl fun z _ => if_congr ?_ rfl rfl
    simp [y]
  have h (k : ℕ) : cylinder p y {(step ^ k) i} = cylinder p y {i} := by
    induction k with
    | zero => simp
    | succ k ih =>
      have hstep := joint_shift outgoing incoming matchLaw y {(step ^ k) i}
      rw [Finset.map_singleton] at hstep
      rw [pow_succ', Equiv.Perm.mul_apply]
      exact hstep.symm.trans ih
  obtain ⟨k,hk⟩ := orbit i
  exact hi.trans ((h k).symm.trans (by rw [hk]))

/-- For a single cyclic orbit of phases the joint mass is the product of
one and the same color marginal. There is no lower bound on any atom mass. -/
theorem phase_product (hp : totalMass p = 1) (sep : Separates w step)
    (outgoing : Factors p w) (incoming : Factors p (w ∘ step.symm))
    (matchLaw : Matches p w step) (root : I) (orbit : ∀ i, ∃ k : ℕ, (step ^ k) i = root)
    (x : I → C) :
    p x = ∏ i : I, cylinder p (fun _ => x i) {root} := by
  have h := translated_factors outgoing incoming matchLaw
  rw [← cylinder_univ p x, refine_cylinders hp sep h]
  exact Finset.prod_congr rfl fun i _ => common_marginal outgoing incoming matchLaw root orbit x i

section Word

open scoped Fin.NatCast

variable {n : ℕ} [NeZero n]

/-- There is no proper divisor-length prefix whose repetitions fill the word.
The phase numbered i has letter w i, with indices starting at zero. -/
def NonPower (word : Fin n → Bool) : Prop :=
  ¬ ∃ d : ℕ, 0 < d ∧ d < n ∧ d ∣ n ∧
    ∀ i : Fin n, word i = word ((i.val % d : ℕ) : Fin n)

theorem rotate_steps (i : Fin n) (k : ℕ) : (finRotate n ^ k) i = i + (k : Fin n) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, ih, Nat.cast_succ, add_assoc]

theorem reach_phase (i j : Fin n) : ∃ k : ℕ, (finRotate n ^ k) i = j := by
  exact ⟨(j - i).val, by rw [rotate_steps, Fin.cast_val_eq_self, add_sub_cancel]⟩

private theorem mod_add_multiple (a d : ℕ) :
    ((a % d : ℕ) : Fin n) + (a / d) • (d : Fin n) = (a : Fin n) := by
  have hm (k : ℕ) : k • (d : Fin n) = ((d * k : ℕ) : Fin n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [succ_nsmul, ih, Nat.mul_succ, Nat.cast_add]
  rw [hm, ← Nat.cast_add, Nat.mod_add_div]

/-- Any nonzero period gives a proper repeated prefix, even when the original
shift is not a divisor of the word length. -/
theorem repeated_prefix_of_period {word : Fin n → Bool} {t : Fin n}
    (ht : t ≠ 0) (h : Function.Periodic word t) : ¬ NonPower word := by
  classical
  have htpos : 0 < t.val := Nat.pos_of_ne_zero (mt Fin.val_eq_zero_iff.mp ht)
  have witness : ∃ d : ℕ, 0 < d ∧ Function.Periodic word (d : Fin n) :=
    ⟨t.val, htpos, by rwa [Fin.cast_val_eq_self]⟩
  let d := Nat.find witness
  have hd : 0 < d ∧ Function.Periodic word (d : Fin n) := Nat.find_spec witness
  have hdlt : d < n := lt_of_le_of_lt
    (Nat.find_min' witness (m := t.val) ⟨htpos, by rwa [Fin.cast_val_eq_self]⟩) t.isLt
  have hn : Function.Periodic word (n : Fin n) := by
    intro i
    rw [Fin.natCast_self, add_zero]
  have hm : Function.Periodic word ((n % d : ℕ) : Fin n) := by
    have e := mod_add_multiple (n := n) n d
    rw [eq_sub_iff_add_eq.mpr e]
    exact hn.sub_period (hd.2.nsmul (n / d))
  have hdvd : d ∣ n := by
    apply Nat.dvd_of_mod_eq_zero
    by_contra hne
    exact Nat.find_min witness (Nat.mod_lt n hd.1) ⟨Nat.pos_of_ne_zero hne, hm⟩
  intro nonpower
  apply nonpower
  refine ⟨d, hd.1, hdlt, hdvd, fun i => ?_⟩
  have he := hd.2.nsmul (i.val / d) ((i.val % d : ℕ) : Fin n)
  rwa [mod_add_multiple, Fin.cast_val_eq_self] at he

theorem separates_of_nonpower {word : Fin n → Bool} (h : NonPower word) :
    Separates word (finRotate n) := by
  intro i j hij
  by_contra hn
  have same (k : ℕ) : word ((finRotate n ^ k) i) = word ((finRotate n ^ k) j) :=
    of_not_not fun hk => hn ⟨k, hk⟩
  apply repeated_prefix_of_period (t := j - i) (sub_ne_zero.mpr hij.symm) _ h
  intro x
  obtain ⟨k,hk⟩ := reach_phase i x
  rw [← hk, same]
  rw [rotate_steps, rotate_steps, add_right_comm, add_sub_cancel]

/-- The equality case with the non-power condition directly in prefix form. -/
theorem nonpower_product {word : Fin n → Bool} (hw : NonPower word)
    {mass : (Fin n → C) → ℝ} (hprob : totalMass mass = 1)
    (outgoing : Factors mass word) (incoming : Factors mass (word ∘ (finRotate n).symm))
    (matchLaw : Matches mass word (finRotate n)) (x : Fin n → C) :
    mass x = ∏ i : Fin n, cylinder mass (fun _ => x i) {0} :=
  phase_product (I := Fin n) (C := C) (p := mass) (w := word) (step := finRotate n)
    hprob (separates_of_nonpower hw) outgoing incoming matchLaw 0 (fun i => reach_phase i 0) x

end Word

end

end FerayNonpower
