import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Tactic.Group

/-!
# Polynomial sequences in a filtered group

A filtration of a group is a decreasing sequence of subgroups `F i` with
`⁅F i, F j⁆ ≤ F (i + j)`. Sequences `ℕ → H` whose iterated differences respect a filtration form a
group. This is the argument of Lazard and Leibman. It gives the following consequence of Hall's
collection formula (`mul_pow_prime_eq_one`): if `F 1` is the whole group, `F p` is trivial and all
elements of `F 2` have `p`-th power `1`, then the elements with `p`-th power `1` are closed under
multiplication.
-/

namespace AbelianMinimumCovers

open Subgroup
open scoped commutatorElement

/-- A filtration: decreasing subgroups `F i` with `⁅F i, F j⁆ ≤ F (i + j)`. -/
structure Filtration (Γ : Type*) [Group Γ] where
  /-- The terms. -/
  F : ℕ → Subgroup Γ
  anti : ∀ i, F (i + 1) ≤ F i
  comm : ∀ i j a b, a ∈ F i → b ∈ F j → ⁅a, b⁆ ∈ F (i + j)

namespace Filtration

variable {Γ : Type*} [Group Γ]

lemma antitone (A : Filtration Γ) : Antitone A.F := antitone_nat_of_succ_le A.anti

lemma conj_mem (A : Filtration Γ) {j : ℕ} {a k : Γ} (ha : a ∈ A.F 0) (hk : k ∈ A.F j) :
    a * k * a⁻¹ ∈ A.F j := by
  have h := A.comm 0 j a k ha hk
  rw [zero_add] at h
  have := mul_mem h hk
  rwa [commutatorElement_def, inv_mul_cancel_right] at this

lemma conj_mem' (A : Filtration Γ) {j : ℕ} {a k : Γ} (ha : a ∈ A.F 0) (hk : k ∈ A.F j) :
    a⁻¹ * k * a ∈ A.F j := by
  simpa using A.conj_mem (inv_mem ha) hk

/-- The filtration of the elements whose difference under `τ` lies one step deeper. -/
def derived (A : Filtration Γ) (τ : Γ →* Γ) : Filtration Γ where
  F j :=
    { carrier := {h | h ∈ A.F j ∧ h⁻¹ * τ h ∈ A.F (j + 1)}
      one_mem' := by simp
      mul_mem' := by
        rintro a b ⟨ha, ha'⟩ ⟨hb, hb'⟩
        refine ⟨mul_mem ha hb, ?_⟩
        have hb0 : b ∈ A.F 0 := A.antitone (Nat.zero_le j) hb
        have := mul_mem (A.conj_mem' hb0 ha') hb'
        convert this using 1
        rw [map_mul]; group
      inv_mem' := by
        rintro a ⟨ha, ha'⟩
        refine ⟨inv_mem ha, ?_⟩
        have ha0 : a ∈ A.F 0 := A.antitone (Nat.zero_le j) ha
        have := A.conj_mem ha0 (inv_mem ha')
        convert this using 1
        rw [map_inv]; group }
  anti j := fun h hh => ⟨A.anti _ hh.1, A.anti _ hh.2⟩
  comm := by
    rintro i j g h ⟨hg, hu⟩ ⟨hh, hv⟩
    refine ⟨A.comm i j g h hg hh, ?_⟩
    obtain ⟨u, hu'⟩ : ∃ u, u = g⁻¹ * τ g := ⟨_, rfl⟩
    obtain ⟨v, hv'⟩ : ∃ v, v = h⁻¹ * τ h := ⟨_, rfl⟩
    rw [← hu'] at hu
    rw [← hv'] at hv
    have eg : τ g = g * u := by rw [hu']; group
    have eh : τ h = h * v := by rw [hv']; group
    have g0 : g ∈ A.F 0 := A.antitone (Nat.zero_le _) hg
    have h0 : h ∈ A.F 0 := A.antitone (Nat.zero_le _) hh
    have h1 : ⁅u, h⁆ ∈ A.F (i + j + 1) := by
      have := A.comm _ _ u h hu hh
      rwa [show i + 1 + j = i + j + 1 by ring] at this
    have h2 : ⁅u, v⁆ ∈ A.F (i + j + 1) :=
      A.antitone (by omega) (A.comm _ _ u v hu hv)
    have h3 : ⁅v, g⁻¹⁆ ∈ A.F (i + j + 1) := by
      have := A.comm _ _ v g⁻¹ hv (inv_mem hg)
      rwa [show j + 1 + i = i + j + 1 by ring] at this
    have := A.conj_mem h0 (A.conj_mem g0 (mul_mem (A.conj_mem' h0 h1) (mul_mem h2 h3)))
    convert this using 1
    rw [map_commutatorElement, eg, eh]
    simp only [commutatorElement_def]
    group

end Filtration

variable {H : Type*} [Group H]

/-- The shift of a sequence. -/
def shift : (ℕ → H) →* (ℕ → H) where
  toFun h n := h (n + 1)
  map_one' := rfl
  map_mul' _ _ := rfl

/-- The filtration of the sequences that is taken termwise. -/
def Filtration.termwise (A : Filtration H) : Filtration (ℕ → H) where
  F j :=
    { carrier := {h | ∀ n, h n ∈ A.F j}
      one_mem' := fun _ => one_mem _
      mul_mem' := fun ha hb n => mul_mem (ha n) (hb n)
      inv_mem' := fun ha n => inv_mem (ha n) }
  anti _ := fun _ hh n => A.anti _ (hh n)
  comm i j _ _ ha hb := fun n => A.comm i j _ _ (ha n) (hb n)

/-- Sequences for which the first `k` iterated differences respect the filtration. -/
def Filtration.poly (A : Filtration H) : ℕ → Filtration (ℕ → H)
  | 0 => A.termwise
  | k + 1 => (A.poly k).derived shift

lemma Filtration.poly_apply_mem (A : Filtration H) (k : ℕ) :
    ∀ (j : ℕ) (h : ℕ → H), h ∈ (A.poly k).F j → (∀ i < k, h i = 1) → h k ∈ A.F (j + k) := by
  induction k with
  | zero => intro j h hh _; exact hh 0
  | succ k ih =>
    intro j h hh h1
    have := ih (j + 1) _ hh.2 (fun i hi => by
      show (h i)⁻¹ * h (i + 1) = 1
      rw [h1 i (by omega), h1 (i + 1) (by omega)]; simp)
    have e : (h⁻¹ * shift h) k = h (k + 1) := by
      show (h k)⁻¹ * h (k + 1) = _
      rw [h1 k (by omega)]; simp
    rw [e] at this
    rwa [show j + (k + 1) = j + 1 + k by ring]

lemma Filtration.binomial_mem (A : Filtration H) (k : ℕ) :
    ∀ (j i : ℕ) (g : H), g ∈ A.F (j + i) → (fun n => g ^ n.choose i) ∈ (A.poly k).F j := by
  induction k with
  | zero => intro j i g hg n; exact pow_mem (A.antitone (Nat.le_add_right j i) hg) _
  | succ k ih =>
    intro j i g hg
    refine ⟨ih j i g hg, ?_⟩
    cases i with
    | zero =>
      have e : (fun n : ℕ => g ^ n.choose 0)⁻¹ * shift (fun n => g ^ n.choose 0) = 1 := by
        funext n
        show (g ^ n.choose 0)⁻¹ * g ^ (n + 1).choose 0 = 1
        simp
      rw [e]
      exact one_mem _
    | succ i =>
      convert ih (j + 1) i g (by rwa [show j + 1 + i = j + (i + 1) by ring]) using 1
      funext n
      show (g ^ n.choose (i + 1))⁻¹ * g ^ (n + 1).choose (i + 1) = _
      rw [Nat.choose_succ_succ', Nat.add_comm (n.choose i), pow_add, inv_mul_cancel_left]

/-- A consequence of Hall's collection formula. -/
theorem mul_pow_prime_eq_one {p : ℕ} (hp : p.Prime) (A : Filtration H) (h1 : A.F 1 = ⊤)
    (hbot : A.F p = ⊥) (h2 : ∀ g ∈ A.F 2, g ^ p = 1) {x y : H} (hx : x ^ p = 1) (hy : y ^ p = 1) :
    (x * y) ^ p = 1 := by
  have key : ∀ i, 2 ≤ i → i ≤ p → ∃ h : ℕ → H, (∀ k, h ∈ (A.poly k).F 0) ∧
      (∀ j < i, h j = 1) ∧ h p = (x * y) ^ p := by
    intro i hi
    induction i, hi using Nat.le_induction with
    | base =>
      intro _
      have pw : ∀ (g : H) k, (fun n => g ^ n) ∈ (A.poly k).F 0 := fun g k => by
        simpa using A.binomial_mem k 0 1 g (by rw [zero_add, h1]; trivial)
      refine ⟨fun n => (y ^ n)⁻¹ * (x ^ n)⁻¹ * (x * y) ^ n, fun k =>
        mul_mem (mul_mem (inv_mem (pw y k)) (inv_mem (pw x k))) (pw (x * y) k), ?_, ?_⟩
      · intro j hj
        interval_cases j
        · simp
        · simp
      · simp [hx, hy]
    | succ i hi ih =>
      intro hip
      obtain ⟨h, hh, h0, hv⟩ := ih (by omega)
      have hm : h i ∈ A.F i := by simpa using A.poly_apply_mem i 0 h (hh i) h0
      refine ⟨fun n => h n * (h i ^ n.choose i)⁻¹, fun k =>
        mul_mem (hh k) (inv_mem (A.binomial_mem k 0 i (h i) (by simpa using hm))), ?_, ?_⟩
      · intro j hj
        rcases Nat.lt_succ_iff_lt_or_eq.1 hj with hj | rfl
        · simp [h0 j hj, Nat.choose_eq_zero_of_lt hj]
        · simp
      · obtain ⟨c, hc⟩ := hp.dvd_choose_self (by omega : i ≠ 0) (by omega : i < p)
        have : h i ^ p = 1 := h2 _ (A.antitone hi hm)
        simp [hc, pow_mul, this, hv]
  obtain ⟨h, hh, h0, hv⟩ := key p hp.two_le le_rfl
  have := A.poly_apply_mem p 0 h (hh p) h0
  rw [zero_add, hbot, mem_bot, hv] at this
  exact this

end AbelianMinimumCovers
