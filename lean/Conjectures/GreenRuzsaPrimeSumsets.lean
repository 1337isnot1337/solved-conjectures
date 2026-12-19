import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Group.Pointwise.Finset.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Green–Ruzsa's prediction for distinct sumsets modulo a prime

Formalization of `results/green-ruzsa-prime-sumsets/PROOF.md`.
`SS p` is the finset of all sumsets `A + A` with `A ⊆ ZMod p`.

* `green_ruzsa_sumset_lower_bound`: there are `c > 0` and `N0` such that every prime `p ≥ N0`
  has `c p^(2+α) 2^(p/3) / (log p)^2 ≤ |SS p|`, with `α = (7/12) log₂(3/2)`.
* `green_ruzsa_prediction_false`: no bound `|SS p| ≤ C p^2 2^(p/3)` holds for all large primes.
* `SS_bound_finite`: the explicit finite inequality from which both follow.

The proof follows the written argument: the counting construction (a word recorded by an interval
of the sumset, union bounds done as exact counts over `Fin m → Bool`) and the count of affine
images. No hypotheses on the distribution of primes are used.
-/

set_option linter.unusedSectionVars false

namespace GreenRuzsaPrimeSumsets
open Finset Pointwise Fin.NatCast

section Indep
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- `P` depends only on the coordinates in `s`. -/
def DepOn (s : Finset X) (P : (X → Bool) → Prop) : Prop :=
  ∀ f g : X → Bool, (∀ x ∈ s, f x = g x) → (P f ↔ P g)

/-- Coordinates from `f` on `s` and from `g` off `s`. -/
def mix (s : Finset X) (f g : X → Bool) : X → Bool := fun x => if x ∈ s then f x else g x

lemma DepOn.mono {s t : Finset X} {P : (X → Bool) → Prop} (h : DepOn s P) (hst : s ⊆ t) :
    DepOn t P := fun f g hfg => h f g (fun x hx => hfg x (hst hx))

lemma DepOn.not {s : Finset X} {P : (X → Bool) → Prop} (h : DepOn s P) :
    DepOn s (fun f => ¬ P f) := fun f g hfg => not_congr (h f g hfg)

lemma card_bool_fun : #(univ : Finset (X → Bool)) = 2 ^ Fintype.card X := by
  simp [Finset.card_univ, Fintype.card_bool]

theorem two_events (s : Finset X) (P Q : (X → Bool) → Prop) [DecidablePred P]
    [DecidablePred Q] (hP : DepOn s P) (hQ : DepOn sᶜ Q) :
    #(univ.filter (fun f => P f ∧ Q f)) * 2 ^ Fintype.card X =
      #(univ.filter P) * #(univ.filter Q) := by
  rw [← card_bool_fun, ← card_product, ← card_product]
  symm
  refine card_nbij' (fun fg => (mix s fg.1 fg.2, mix s fg.2 fg.1))
    (fun fg => (mix s fg.1 fg.2, mix s fg.2 fg.1)) ?_ ?_ ?_ ?_
  · rintro ⟨f, g⟩ hfg
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true] at hfg ⊢
    refine ⟨(hP _ _ ?_).2 hfg.1, (hQ _ _ ?_).2 hfg.2⟩
    · intro x hx; simp [mix, hx]
    · intro x hx; simp only [mem_compl] at hx; simp [mix, hx]
  · rintro ⟨u, v⟩ huv
    simp only [coe_product, coe_filter, mem_univ, true_and, Set.mem_prod,
      Set.mem_ofPred_eq, coe_univ, Set.mem_univ, and_true] at huv ⊢
    refine ⟨(hP _ _ ?_).2 huv.1, (hQ _ _ ?_).2 huv.2⟩
    · intro x hx; simp [mix, hx]
    · intro x hx; simp only [mem_compl] at hx; simp [mix, hx]
  · rintro ⟨f, g⟩ _
    ext x <;> by_cases hx : x ∈ s <;> simp [mix, hx]
  · rintro ⟨f, g⟩ _
    ext x <;> by_cases hx : x ∈ s <;> simp [mix, hx]

theorem multi_events {ι : Type*} [DecidableEq ι] (T : Finset ι) (s0 : Finset X)
    (Q : (X → Bool) → Prop) [DecidablePred Q] (S : ι → Finset X)
    (E : ι → (X → Bool) → Prop) [∀ i, DecidablePred (E i)]
    (hQ : DepOn s0 Q) (hE : ∀ i ∈ T, DepOn (S i) (E i))
    (hdisj0 : ∀ i ∈ T, Disjoint (S i) s0)
    (hdisj : ∀ i ∈ T, ∀ j ∈ T, i ≠ j → Disjoint (S i) (S j)) :
    #(univ.filter (fun f => Q f ∧ ∀ i ∈ T, E i f)) * (2 ^ Fintype.card X) ^ #T =
      #(univ.filter Q) * ∏ i ∈ T, #(univ.filter (E i)) := by
  induction T using Finset.induction_on with
  | empty => simp
  | @insert j T hj ih =>
    have ih' := ih (fun i hi => hE i (mem_insert_of_mem hi))
      (fun i hi => hdisj0 i (mem_insert_of_mem hi))
      (fun i hi k hk hik => hdisj i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hik)
    have hR : DepOn (S j)ᶜ (fun f => Q f ∧ ∀ i ∈ T, E i f) := by
      intro f g hfg
      have h1 : Q f ↔ Q g := hQ f g (fun x hx => hfg x (by
        rw [mem_compl]; exact Finset.disjoint_right.1 (hdisj0 j (mem_insert_self j T)) hx))
      have h2 : ∀ i ∈ T, (E i f ↔ E i g) := by
        intro i hi
        refine hE i (mem_insert_of_mem hi) f g (fun x hx => hfg x ?_)
        rw [mem_compl]
        have hij : i ≠ j := fun h => hj (h ▸ hi)
        exact Finset.disjoint_left.1
          (hdisj i (mem_insert_of_mem hi) j (mem_insert_self j T) hij) hx
      constructor
      · rintro ⟨hq, he⟩; exact ⟨h1.1 hq, fun i hi => (h2 i hi).1 (he i hi)⟩
      · rintro ⟨hq, he⟩; exact ⟨h1.2 hq, fun i hi => (h2 i hi).2 (he i hi)⟩
    have key := two_events (S j) (E j) (fun f => Q f ∧ ∀ i ∈ T, E i f)
      (hE j (mem_insert_self j T)) hR
    have hfil : univ.filter (fun f => Q f ∧ ∀ i ∈ insert j T, E i f) =
        univ.filter (fun f => E j f ∧ (Q f ∧ ∀ i ∈ T, E i f)) := by
      ext f; simp only [mem_filter, mem_univ, true_and, mem_insert, forall_eq_or_imp]
      tauto
    rw [hfil, card_insert_of_notMem hj, prod_insert hj, pow_succ]
    calc #(univ.filter (fun f => E j f ∧ (Q f ∧ ∀ i ∈ T, E i f))) *
          ((2 ^ Fintype.card X) ^ #T * 2 ^ Fintype.card X)
        = (#(univ.filter (fun f => E j f ∧ (Q f ∧ ∀ i ∈ T, E i f))) * 2 ^ Fintype.card X) *
          (2 ^ Fintype.card X) ^ #T := by ring
      _ = #(univ.filter (E j)) * (#(univ.filter (fun f => Q f ∧ ∀ i ∈ T, E i f)) *
          (2 ^ Fintype.card X) ^ #T) := by rw [key]; ring
      _ = _ := by rw [ih']; ring

/-- Fixing one coordinate halves the count. -/
lemma card_coord (x : X) (b : Bool) :
    #(univ.filter (fun f : X → Bool => f x = b)) * 2 = 2 ^ Fintype.card X := by
  have h := Fintype.card_filter_piFinset_eq_of_mem (fun _ : X => (univ : Finset Bool)) x
    (mem_univ b)
  simp only [Fintype.piFinset_univ, prod_const, card_univ, Fintype.card_bool] at h
  rw [h, card_erase_of_mem (mem_univ x), card_univ, ← pow_succ]
  congr 1
  have : 0 < Fintype.card X := Fintype.card_pos_iff.2 ⟨x⟩
  omega

/-- Prescribing the coordinates on `S` divides the count by `2 ^ #S`. -/
theorem card_agree_aux (S : Finset X) (v : X → Bool) :
    #(univ.filter (fun f : X → Bool => ∀ x ∈ S, f x = v x)) * 2 ^ #S =
      2 ^ Fintype.card X := by
  have h := multi_events S ∅ (fun _ => True) (fun x => {x}) (fun x f => f x = v x)
    (fun f g _ => Iff.rfl)
    (fun i _ f g hfg => by simp only [hfg i (mem_singleton_self i)])
    (fun i _ => disjoint_empty_right _)
    (fun i _ j _ hij => disjoint_singleton.2 hij)
  simp only [true_and] at h
  have hT : #(univ.filter (fun _ : X → Bool => True)) = 2 ^ Fintype.card X := by
    rw [filter_true_of_mem (fun _ _ => trivial), card_bool_fun]
  rw [hT] at h
  have hc : ∀ x ∈ S, #(univ.filter (fun f : X → Bool => f x = v x)) * 2 =
      2 ^ Fintype.card X := fun x _ => card_coord x (v x)
  have hpos : 0 < (2 ^ Fintype.card X) ^ #S := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  calc #(univ.filter (fun f : X → Bool => ∀ x ∈ S, f x = v x)) * 2 ^ #S *
        (2 ^ Fintype.card X) ^ #S
      = (#(univ.filter (fun f : X → Bool => ∀ x ∈ S, f x = v x)) *
        (2 ^ Fintype.card X) ^ #S) * 2 ^ #S := by ring
    _ = 2 ^ Fintype.card X * ∏ i ∈ S, (#(univ.filter (fun f : X → Bool => f i = v i)) * 2) := by
        rw [h, prod_mul_distrib, prod_const 2]; ring
    _ = _ := by rw [prod_congr rfl hc, prod_const]

/-- Prescribing the coordinates on `S` divides the count by `2 ^ #S`
(with an arbitrary decidability instance). -/
theorem card_agree (S : Finset X) (v : X → Bool)
    [DecidablePred (fun f : X → Bool => ∀ x ∈ S, f x = v x)] :
    #(univ.filter (fun f : X → Bool => ∀ x ∈ S, f x = v x)) * 2 ^ #S =
      2 ^ Fintype.card X := by
  have h := card_agree_aux S v
  convert h using 3
  ext f; simp

end Indep

section Sumset
variable {m : ℕ} [NeZero m]

/-- The cut word `B_t`: positions `j < m` with `C_{(j+t) mod m} = 1`. -/
def Bset (C : Fin m → Bool) (t : ℕ) : Finset ℕ :=
  (range m).filter (fun j => C ((j + t : ℕ) : Fin m) = true)

/-- `A_t = B_t ∪ {m+t, 2m+t}` as natural numbers. -/
def Aset (C : Fin m → Bool) (t : ℕ) : Finset ℕ := insert (m + t) (insert (2 * m + t) (Bset C t))

/-- `D_t = A_t + A_t` in `ZMod p`. -/
def Dset (p : ℕ) (C : Fin m → Bool) (t : ℕ) : Finset (ZMod p) :=
  (Aset C t).image (fun a : ℕ => (a : ZMod p)) + (Aset C t).image (fun a : ℕ => (a : ZMod p))

/-- `u ∈ B_t + B_t` computed in the integers. -/
def BB (C : Fin m → Bool) (t u : ℕ) : Prop := ∃ a ∈ Bset C t, ∃ b ∈ Bset C t, a + b = u

lemma mem_Bset {C : Fin m → Bool} {t j : ℕ} :
    j ∈ Bset C t ↔ j < m ∧ C ((j + t : ℕ) : Fin m) = true := by
  simp [Bset]

lemma mem_Dset (p : ℕ) {C : Fin m → Bool} {t n : ℕ} (hn : n < p) :
    (n : ZMod p) ∈ Dset p C t ↔ ∃ a ∈ Aset C t, ∃ b ∈ Aset C t, (a + b) % p = n := by
  simp only [Dset, mem_add, mem_image]
  constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, hab⟩
    refine ⟨a, ha, b, hb, ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff' _ _ p, Nat.mod_eq_of_lt hn] at hab
    exact hab
  · rintro ⟨a, ha, b, hb, hab⟩
    refine ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, ?_⟩
    rw [← Nat.cast_add, ZMod.natCast_eq_natCast_iff' _ _ p, Nat.mod_eq_of_lt hn]
    exact hab

omit [NeZero m] in
lemma fin_cast_eq [NeZero m] {a b : ℕ} (h : a = b ∨ a = m + b) : (a : Fin m) = (b : Fin m) := by
  rcases h with rfl | rfl
  · rfl
  · ext; simp [Fin.val_natCast]

lemma C_of {C : Fin m → Bool} {a i : ℕ} (h : C (a : Fin m) = true) (he : a = i ∨ a = m + i) :
    C (i : Fin m) = true := by
  rwa [fin_cast_eq he] at h

lemma mod_cases' {x p n : ℕ} (h : x % p = n) (hx : x < 2 * p) :
    (x < p ∧ x = n) ∨ (p ≤ x ∧ x - p = n) := by
  rcases lt_or_ge x p with h1 | h1
  · left; exact ⟨h1, by rwa [Nat.mod_eq_of_lt h1] at h⟩
  · right; refine ⟨h1, ?_⟩
    rw [Nat.mod_eq_sub_mod h1, Nat.mod_eq_of_lt (by omega)] at h
    exact h

/-- Identity on the interval `J = [2m, 3m-1]`: it records the word. -/
theorem mem_D_J {p s : ℕ} (hp : p = 3 * m + s) {C : Fin m → Bool} {t : ℕ} (ht1 : 1 ≤ t)
    (hst : s ≤ 2 * t) (ht2 : 2 * t < m) (hC : C ((2 * t : ℕ) : Fin m) = true) {i : ℕ}
    (hi : i < m) : (((2 * m + i : ℕ)) : ZMod p) ∈ Dset p C t ↔ C (i : Fin m) = true := by
  rw [mem_Dset p (by omega)]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Aset, mem_insert, mem_Bset] at ha hb
    rcases ha with rfl | rfl | ⟨ha1, ha2⟩ <;> rcases hb with rfl | rfl | ⟨hb1, hb2⟩ <;>
      rcases mod_cases' hab (by omega) with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
      first | omega | (refine C_of ha2 ?_; omega) | (refine C_of hb2 ?_; omega) |
        (refine C_of hC ?_; omega)
  · intro hCi
    rcases lt_or_ge i t with hit | hit
    · refine ⟨m + t, by simp [Aset], m - t + i, ?_, ?_⟩
      · simp only [Aset, mem_insert, mem_Bset]
        right; right
        refine ⟨by omega, ?_⟩
        rw [fin_cast_eq (a := m - t + i + t) (b := i) (by omega)]; exact hCi
      · rw [show m + t + (m - t + i) = 2 * m + i by omega]; exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨2 * m + t, by simp [Aset], i - t, ?_, ?_⟩
      · simp only [Aset, mem_insert, mem_Bset]
        right; right
        refine ⟨by omega, ?_⟩
        rw [fin_cast_eq (a := i - t + t) (b := i) (by omega)]; exact hCi
      · rw [show 2 * m + t + (i - t) = 2 * m + i by omega]; exact Nat.mod_eq_of_lt (by omega)

/-- Identity (1) near zero. -/
theorem mem_D_H {p s : ℕ} (hp : p = 3 * m + s) {C : Fin m → Bool} {t z : ℕ}
    (hzt : z + s < t) (ht2 : 2 * t < m) :
    (z : ZMod p) ∈ Dset p C t ↔ C ((s + z : ℕ) : Fin m) = true ∨ BB C t z := by
  rw [mem_Dset p (by omega)]
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    simp only [Aset, mem_insert] at ha hb
    rcases ha with rfl | rfl | ha <;> rcases hb with rfl | rfl | hb <;>
      rcases mod_cases' hab (by
        first | omega | (have := (mem_Bset.1 ha).1; omega) | (have := (mem_Bset.1 hb).1; omega) |
          (have := (mem_Bset.1 ha).1; have := (mem_Bset.1 hb).1; omega))
        with ⟨h1, h2⟩ | ⟨h1, h2⟩
    all_goals first
      | omega
      | (have := (mem_Bset.1 ha).1; omega)
      | (have := (mem_Bset.1 hb).1; omega)
      | (have := (mem_Bset.1 ha).1; have := (mem_Bset.1 hb).1; omega)
      | exact Or.inr ⟨_, ha, _, hb, h2⟩
      | (refine Or.inl (C_of (mem_Bset.1 hb).2 ?_); have := (mem_Bset.1 hb).1; omega)
      | (refine Or.inl (C_of (mem_Bset.1 ha).2 ?_); have := (mem_Bset.1 ha).1; omega)
  · rintro (hC | ⟨a, ha, b, hb, hab⟩)
    · refine ⟨2 * m + t, by simp [Aset], m + s + z - t, ?_, ?_⟩
      · simp only [Aset, mem_insert, mem_Bset]
        right; right
        refine ⟨by omega, ?_⟩
        rw [fin_cast_eq (a := m + s + z - t + t) (b := s + z) (by omega)]; exact hC
      · rw [show 2 * m + t + (m + s + z - t) = p + z by omega, Nat.add_mod_left]
        exact Nat.mod_eq_of_lt (by omega)
    · refine ⟨a, by simp [Aset, ha], b, by simp [Aset, hb], ?_⟩
      rw [hab]; exact Nat.mod_eq_of_lt (by omega)

lemma mem_D_of_BB {p : ℕ} {C : Fin m → Bool} {t u : ℕ} (h : BB C t u) (hu : u < p) :
    (u : ZMod p) ∈ Dset p C t := by
  rw [mem_Dset p hu]
  obtain ⟨a, ha, b, hb, hab⟩ := h
  exact ⟨a, by simp [Aset, ha], b, by simp [Aset, hb], by rw [hab]; exact Nat.mod_eq_of_lt hu⟩

/-- Decoding the word from the interval `J`. -/
def decode (p m : ℕ) (D : Finset (ZMod p)) : Fin m → Bool :=
  fun i => decide ((((2 * m + (i : ℕ)) : ℕ) : ZMod p) ∈ D)

theorem decode_Dset {p s : ℕ} (hp : p = 3 * m + s) {C : Fin m → Bool} {t : ℕ} (ht1 : 1 ≤ t)
    (hst : s ≤ 2 * t) (ht2 : 2 * t < m) (hC : C ((2 * t : ℕ) : Fin m) = true) :
    decode p m (Dset p C t) = C := by
  funext i
  have := mem_D_J hp ht1 hst ht2 hC i.isLt
  rw [Fin.cast_val_eq_self] at this
  unfold decode
  by_cases h : C i = true
  · rw [h]; exact decide_eq_true (this.2 h)
  · rw [Bool.not_eq_true] at h
    rw [h]; exact decide_eq_false (fun h' => by rw [this.1 h'] at h; exact absurd h (by simp))

/-- One successful trial for the requested subset `W`. -/
def trial (L : ℕ) (π : Finset ℕ) (C : Fin m → Bool) (t : ℕ) (W : Finset ℕ) : Prop :=
  C ((2 * t : ℕ) : Fin m) = true ∧ C ((t : ℕ) : Fin m) = true ∧
    (∀ j ∈ Ico 1 L, C ((t + j : ℕ) : Fin m) = false) ∧
    ∀ z ∈ π, C ((t + z : ℕ) : Fin m) = decide (z ∈ W)

theorem BB_of_trial {L : ℕ} {π W : Finset ℕ} {C : Fin m → Bool} {t z : ℕ}
    (htr : trial L π C t W) (hπ : π ⊆ Ico L (2 * L)) (_hW : W ⊆ π) (hLm : 2 * L ≤ m)
    (hz : z ∈ π) : BB C t z ↔ z ∈ W := by
  obtain ⟨_, h0, hj, hzW⟩ := htr
  have hzL := mem_Ico.1 (hπ hz)
  constructor
  · rintro ⟨a, ha, b, hb, hab⟩
    rw [mem_Bset] at ha hb
    rcases Nat.eq_zero_or_pos a with rfl | hapos
    · have := hzW z hz
      rw [zero_add] at hab; subst hab
      rw [add_comm] at this; rw [hb.2] at this
      exact of_decide_eq_true this.symm
    rcases Nat.eq_zero_or_pos b with rfl | hbpos
    · have := hzW z hz
      rw [add_zero] at hab; subst hab
      rw [add_comm] at this; rw [ha.2] at this
      exact of_decide_eq_true this.symm
    exfalso
    have haL : L ≤ a := by
      by_contra hlt
      have := hj a (mem_Ico.2 ⟨hapos, by omega⟩)
      rw [add_comm] at this; rw [ha.2] at this; exact absurd this (by simp)
    have hbL : L ≤ b := by
      by_contra hlt
      have := hj b (mem_Ico.2 ⟨hbpos, by omega⟩)
      rw [add_comm] at this; rw [hb.2] at this; exact absurd this (by simp)
    omega
  · intro hzw
    refine ⟨0, ?_, z, ?_, by omega⟩
    · rw [mem_Bset]; exact ⟨Nat.pos_of_ne_zero (NeZero.ne m), by rw [zero_add]; exact h0⟩
    · rw [mem_Bset]; refine ⟨by omega, ?_⟩
      rw [add_comm, hzW z hz]; simp [hzw]

theorem mem_D_of_trial {p s L : ℕ} (hp : p = 3 * m + s) {π W : Finset ℕ} {C : Fin m → Bool}
    {t z : ℕ} (htr : trial L π C t W) (hπ : π ⊆ Ico L (2 * L)) (hW : W ⊆ π)
    (hπC : ∀ z ∈ π, C ((s + z : ℕ) : Fin m) = false) (hLt : 2 * L + s ≤ t) (ht2 : 2 * t < m)
    (hz : z ∈ π) : (z : ZMod p) ∈ Dset p C t ↔ z ∈ W := by
  have hzL := mem_Ico.1 (hπ hz)
  rw [mem_D_H hp (by omega) ht2, hπC z hz, BB_of_trial htr hπ hW (by omega) hz]
  simp

end Sumset

/-- The family `SS(ℤ_p)` of distinct sumsets `A + A`, `A ⊆ ℤ/pℤ`. -/
def SS (p : ℕ) [NeZero p] : Finset (Finset (ZMod p)) :=
  (univ : Finset (Finset (ZMod p))).image (fun A => A + A)

section Affine
variable {p : ℕ} [hp : Fact p.Prime]

/-- Image of `D` under `x ↦ a + d x`. -/
def aff (a d : ZMod p) (D : Finset (ZMod p)) : Finset (ZMod p) := D.image (fun x => a + d * x)

lemma mem_aff {a d : ZMod p} (hd : d ≠ 0) {D : Finset (ZMod p)} {y : ZMod p} :
    y ∈ aff a d D ↔ (y - a) * d⁻¹ ∈ D := by
  simp only [aff, mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have : (a + d * x - a) * d⁻¹ = x := by field_simp; ring
    rwa [this]
  · intro h
    exact ⟨_, h, by field_simp; ring⟩

lemma aff_inj {a d : ZMod p} (hd : d ≠ 0) {D D' : Finset (ZMod p)} (h : aff a d D = aff a d D') :
    D = D' := by
  ext x
  have := congrArg (fun E => a + d * x ∈ E) h
  simp only [eq_iff_iff, mem_aff hd] at this
  have hx : (a + d * x - a) * d⁻¹ = x := by field_simp; ring
  rwa [hx] at this

lemma aff_sumset {a d : ZMod p} (h2 : (2 : ZMod p) ≠ 0) (A : Finset (ZMod p)) :
    aff a d (A + A) = aff (a / 2) d A + aff (a / 2) d A := by
  ext y
  simp only [aff, mem_image, mem_add]
  constructor
  · rintro ⟨_, ⟨x, hx, x', hx', rfl⟩, rfl⟩
    exact ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, by field_simp; ring⟩
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨x', hx', rfl⟩, rfl⟩
    exact ⟨x + x', ⟨x, hx, x', hx', rfl⟩, by field_simp; ring⟩

/-- The cyclic interval `{c, c+1, …, c+r-1}`. -/
def Pint (c r : ℕ) : Finset (ZMod p) := (range r).image (fun y : ℕ => (c : ZMod p) + y)

/-- The progression `{e, e+δ, …, e+(r-1)δ}`. -/
def Prog (e δ : ZMod p) (r : ℕ) : Finset (ZMod p) := (range r).image (fun y : ℕ => e + δ * y)

lemma natCast_inj_lt {x y : ℕ} (hx : x < p) (hy : y < p) (h : (x : ZMod p) = y) : x = y := by
  rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at h
  exact h

lemma card_le_sdiff_shift (c r n : ℕ) (hnr : n + r ≤ p) (hrp : r < p) (v : ZMod p)
    (hv : v = n ∨ v = -(n : ZMod p)) :
    min n r ≤ #(Pint c r \ (Pint c r).image (· + v)) := by
  rcases hv with rfl | rfl
  · have hsub : (range (min n r)).image (fun y : ℕ => (c : ZMod p) + y) ⊆
        Pint c r \ (Pint c r).image (· + (n : ZMod p)) := by
      intro x hx
      simp only [mem_image, mem_range] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Pint, mem_sdiff, mem_image, mem_range, not_exists, not_and]
      refine ⟨⟨y, by omega, rfl⟩, ?_⟩
      rintro _ ⟨y', hy', rfl⟩ hxy
      have h1 : ((y' + n : ℕ) : ZMod p) = (y : ZMod p) := by
        push_cast; linear_combination hxy
      have := natCast_inj_lt (by omega) (by omega) h1
      omega
    refine le_trans ?_ (card_le_card hsub)
    rw [card_image_of_injOn, card_range]
    intro y hy y' hy' h
    simp only [coe_range, Set.mem_Iio] at hy hy'
    exact natCast_inj_lt (by omega) (by omega) (add_left_cancel h)
  · have hsub : (range (min n r)).image (fun y : ℕ => (c : ZMod p) + ((r - 1 - y : ℕ) : ZMod p)) ⊆
        Pint c r \ (Pint c r).image (· + -(n : ZMod p)) := by
      intro x hx
      simp only [mem_image, mem_range] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      simp only [Pint, mem_sdiff, mem_image, mem_range, not_exists, not_and]
      refine ⟨⟨r - 1 - y, by omega, rfl⟩, ?_⟩
      rintro _ ⟨y', hy', rfl⟩ hxy
      have h1 : ((r - 1 - y + n : ℕ) : ZMod p) = (y' : ZMod p) := by
        have : ((r - 1 - y : ℕ) : ZMod p) = (y' : ZMod p) - n := by linear_combination -hxy
        push_cast [Nat.cast_add]
        rw [this]; ring
      have := natCast_inj_lt (by omega) (by omega) h1
      omega
    refine le_trans ?_ (card_le_card hsub)
    rw [card_image_of_injOn, card_range]
    intro y hy y' hy' h
    simp only [coe_range, Set.mem_Iio] at hy hy'
    have := natCast_inj_lt (by omega) (by omega) (add_left_cancel h)
    omega

lemma card_Pint_le (c r : ℕ) : #(Pint (p := p) c r) ≤ r := by
  unfold Pint; exact (card_image_le).trans (by simp)

lemma card_Prog_le (e δ : ZMod p) (r : ℕ) : #(Prog e δ r) ≤ r := by
  unfold Prog; exact (card_image_le).trans (by simp)

lemma sdiff_shift_le (c r : ℕ) (e δ : ZMod p) (j : ℕ) :
    #(Pint c r \ (Pint c r).image (· + (j : ZMod p) * δ)) ≤
      2 * (r - #(Pint c r ∩ Prog e δ r)) + j := by
  have hP1le := card_Pint_le (p := p) c r
  have hP2le := card_Prog_le e δ r
  set P1 := Pint (p := p) c r
  set P2 := Prog e δ r
  set v := (j : ZMod p) * δ
  have hsub : P1 \ P1.image (· + v) ⊆
      ((P1 \ P2) ∪ (P2 \ P2.image (· + v))) ∪ (P2 \ P1).image (· + v) := by
    intro x hx
    rw [mem_sdiff] at hx
    by_cases h2 : x ∈ P2
    · by_cases h3 : x ∈ P2.image (· + v)
      · obtain ⟨y, hy, rfl⟩ := mem_image.1 h3
        refine mem_union_right _ (mem_image_of_mem _ (mem_sdiff.2 ⟨hy, fun hy1 => ?_⟩))
        exact hx.2 (mem_image_of_mem _ hy1)
      · exact mem_union_left _ (mem_union_right _ (mem_sdiff.2 ⟨h2, h3⟩))
    · exact mem_union_left _ (mem_union_left _ (mem_sdiff.2 ⟨hx.1, h2⟩))
  have hA : #(P1 \ P2) ≤ r - #(P1 ∩ P2) := by
    have := card_sdiff_add_card_inter P1 P2
    omega
  have hB : #(P2 \ P1) ≤ r - #(P1 ∩ P2) := by
    have := card_sdiff_add_card_inter P2 P1
    rw [inter_comm P2 P1] at this
    omega
  have hC : #(P2 \ P2.image (· + v)) ≤ j := by
    have hs : P2 \ P2.image (· + v) ⊆ (range j).image (fun y : ℕ => e + δ * y) := by
      intro x hx
      rw [mem_sdiff] at hx
      obtain ⟨y, hy, rfl⟩ := mem_image.1 hx.1
      rw [mem_range] at hy
      refine mem_image.2 ⟨y, mem_range.2 ?_, rfl⟩
      by_contra hjy
      push Not at hjy
      apply hx.2
      refine mem_image.2 ⟨e + δ * ((y - j : ℕ) : ZMod p), mem_image.2 ⟨y - j, mem_range.2 (by omega), rfl⟩, ?_⟩
      simp only [v]
      rw [Nat.cast_sub hjy]; ring
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  have hD : #((P2 \ P1).image (· + v)) ≤ #(P2 \ P1) := card_image_le
  calc #(P1 \ P1.image (· + v)) ≤ #(((P1 \ P2) ∪ (P2 \ P2.image (· + v))) ∪ (P2 \ P1).image (· + v)) :=
        card_le_card hsub
    _ ≤ #(P1 \ P2) + #(P2 \ P2.image (· + v)) + #((P2 \ P1).image (· + v)) :=
        (card_union_le _ _).trans (by have := card_union_le (P1 \ P2) (P2 \ P2.image (· + v)); omega)
    _ ≤ _ := by omega

lemma exists_q {δ : ZMod p} (h0 : δ ≠ 0) (h1 : δ ≠ 1) (hm : δ ≠ -1) :
    ∃ q : ℕ, 2 ≤ q ∧ 2 * q ≤ p ∧ (δ = q ∨ δ = -(q : ZMod p)) := by
  have hpos : 0 < p := hp.out.pos
  set v := δ.val with hvdef
  have hvlt : v < p := ZMod.val_lt δ
  have hδv : δ = (v : ZMod p) := (ZMod.natCast_zmod_val δ).symm
  have hv0 : v ≠ 0 := fun h => h0 (by rw [hδv, h, Nat.cast_zero])
  have hv1 : v ≠ 1 := fun h => h1 (by rw [hδv, h, Nat.cast_one])
  have hvm : v ≠ p - 1 := by
    intro h
    apply hm
    rw [hδv, h, Nat.cast_sub (by omega), ZMod.natCast_self, Nat.cast_one, zero_sub]
  by_cases hv : 2 * v ≤ p
  · exact ⟨v, by omega, hv, Or.inl hδv⟩
  · refine ⟨p - v, by omega, by omega, Or.inr ?_⟩
    rw [Nat.cast_sub hvlt.le, ZMod.natCast_self, zero_sub, neg_neg]
    exact hδv

/-- Overlap estimate (7). -/
theorem overlap (c r : ℕ) (e δ : ZMod p) (h0 : δ ≠ 0) (h1 : δ ≠ 1) (hm : δ ≠ -1)
    (hr : 2 * r < p) (hr20 : 20 ≤ r) : 10 * #(Pint c r ∩ Prog e δ r) ≤ 9 * r := by
  by_contra hcon
  push Not at hcon
  set I := #(Pint (p := p) c r ∩ Prog e δ r)
  have hIr : I ≤ r := (card_le_card inter_subset_left).trans (card_Pint_le c r)
  set b := r - I with hb
  have h10 : 10 * b < r := by omega
  obtain ⟨q, hq2, hqp, hδq⟩ := exists_q h0 h1 hm
  -- step j = 1
  have hup1 := sdiff_shift_le c r e δ 1
  have hlo1 := card_le_sdiff_shift c r q (by omega) (by omega) (((1 : ℕ) : ZMod p) * δ)
    (by rcases hδq with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> ring)
  have hqb : q ≤ 2 * b + 1 := by
    have := min_le_iff.1 (le_refl (min q r))
    rcases le_total q r with hqr | hqr
    · rw [min_eq_left hqr] at hlo1; omega
    · rw [min_eq_right hqr] at hlo1; omega
  -- step j = r/(2q) + 1
  set k := r / (2 * q)
  have hk1 : k * (2 * q) ≤ r := Nat.div_mul_le_self r (2 * q)
  have hk2 : r < k * (2 * q) + 2 * q := Nat.lt_div_mul_add (by omega)
  set P := k * q
  have hP1 : 2 * P ≤ r := by simp only [P]; nlinarith
  have hP2 : r < 2 * P + 2 * q := by simp only [P]; nlinarith
  have hP3 : 2 * k ≤ P := by simp only [P]; nlinarith
  have hjq : (k + 1) * q = P + q := by simp only [P]; ring
  have hup := sdiff_shift_le c r e δ (k + 1)
  have hlo := card_le_sdiff_shift c r ((k + 1) * q) (by omega) (by omega)
    (((k + 1 : ℕ) : ZMod p) * δ)
    (by rcases hδq with h | h <;> [left; right] <;> rw [h] <;> push_cast <;> ring)
  rw [hjq, min_eq_left (by omega)] at hlo
  omega

lemma sum_card_le_biUnion {α ι : Type*} [DecidableEq α] [DecidableEq ι] (R : Finset ι)
    (U : ι → Finset α) (M : ℕ) (hM : ∀ i ∈ R, ∀ j ∈ R, i ≠ j → #(U i ∩ U j) ≤ M) :
    ∑ i ∈ R, #(U i) ≤ #(R.biUnion U) + #R * #R * M := by
  induction R using Finset.induction_on with
  | empty => simp
  | @insert j R hj ih =>
    have ih' := ih (fun i hi k hk hik => hM i (mem_insert_of_mem hi) k (mem_insert_of_mem hk) hik)
    rw [sum_insert hj, biUnion_insert, card_insert_of_notMem hj]
    have h1 := card_union_add_card_inter (U j) (R.biUnion U)
    have h2 : #(U j ∩ R.biUnion U) ≤ #R * M := by
      rw [inter_biUnion]
      refine (card_biUnion_le).trans ?_
      calc ∑ i ∈ R, #(U j ∩ U i) ≤ ∑ _i ∈ R, M :=
            sum_le_sum (fun i hi => hM j (mem_insert_self _ _) i (mem_insert_of_mem hi)
              (fun h => hj (h ▸ hi)))
        _ = #R * M := by rw [sum_const, smul_eq_mul]
    have h3 : #R * #R * M + #R * M ≤ (#R + 1) * (#R + 1) * M := by nlinarith
    omega

/-- All affine images `a + d D`, `a ∈ ℤ_p`, `D ∈ F`, for one direction `d`. -/
def Ufam (F : Finset (Finset (ZMod p))) (d : ZMod p) : Finset (Finset (ZMod p)) :=
  (univ ×ˢ F).image (fun aD : ZMod p × Finset (ZMod p) => aff aD.1 d aD.2)

/-- Estimate (6): each output occurs for at most `r - g` translations. -/
theorem fiber_bound (F : Finset (Finset (ZMod p))) (c r g e1 : ℕ) {d : ZMod p} (hd : d ≠ 0)
    (hcompl : ∀ D ∈ F, ∀ x, x ∉ D → x ∈ Pint c r)
    (he1 : ∀ D ∈ F, (e1 : ZMod p) ∉ D) (he2 : ∀ D ∈ F, ((e1 + g : ℕ) : ZMod p) ∉ D)
    (hrg : r + g ≤ p) : p * #F ≤ (r - g) * #(Ufam F d) := by
  have hcard : #((univ : Finset (ZMod p)) ×ˢ F) = p * #F := by rw [card_product, card_univ, ZMod.card]
  rw [← hcard]
  apply card_le_mul_card_image
  intro E hE
  obtain ⟨⟨a0, D0⟩, h0, rfl⟩ := mem_image.1 hE
  simp only [mem_product, mem_univ, true_and] at h0
  set W := (univ : Finset (ZMod p)).filter
    (fun w => w ∈ Pint c r ∧ w + (g : ZMod p) ∈ Pint c r) with hWdef
  have hW : #W ≤ r - g := by
    have hs : W ⊆ (range (r - g)).image (fun y : ℕ => (c : ZMod p) + y) := by
      intro w hw
      simp only [hWdef, Pint, mem_filter, mem_univ, true_and, mem_image, mem_range] at hw
      obtain ⟨⟨y1, hy1, rfl⟩, ⟨y2, hy2, h2⟩⟩ := hw
      have h3 : ((y1 + g : ℕ) : ZMod p) = (y2 : ZMod p) := by
        push_cast; linear_combination -h2
      have := natCast_inj_lt (by omega) (by omega) h3
      exact mem_image.2 ⟨y1, mem_range.2 (by omega), rfl⟩
    exact (card_le_card hs).trans (card_image_le.trans (by simp))
  refine le_trans (card_le_card_of_injOn
    (fun aD : ZMod p × Finset (ZMod p) => (e1 : ZMod p) + (a0 - aD.1) * d⁻¹) ?_ ?_) hW
  · rintro ⟨a, D⟩ hx
    simp only [coe_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq] at hx
    obtain ⟨hD, hE'⟩ := hx
    simp only [hWdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
    constructor
    · apply hcompl D hD
      intro hw
      have : a + d * ((e1 : ZMod p) + (a0 - a) * d⁻¹) ∈ aff a0 d D0 := by
        rw [← hE']; exact mem_image_of_mem _ hw
      rw [mem_aff hd] at this
      have heq : (a + d * ((e1 : ZMod p) + (a0 - a) * d⁻¹) - a0) * d⁻¹ = e1 := by
        field_simp; ring
      exact he1 D0 h0 (heq ▸ this)
    · apply hcompl D hD
      intro hw
      have : a + d * ((e1 : ZMod p) + (a0 - a) * d⁻¹ + g) ∈ aff a0 d D0 := by
        rw [← hE']; exact mem_image_of_mem _ hw
      rw [mem_aff hd] at this
      have heq : (a + d * ((e1 : ZMod p) + (a0 - a) * d⁻¹ + g) - a0) * d⁻¹ =
          ((e1 + g : ℕ) : ZMod p) := by
        push_cast; field_simp; ring
      exact he2 D0 h0 (heq ▸ this)
  · rintro ⟨a, D⟩ hx ⟨a', D'⟩ hx' heq
    simp only [coe_filter, mem_product, mem_univ, true_and, Set.mem_ofPred_eq] at hx hx'
    simp only [add_right_inj] at heq
    have ha : a = a' := by
      have := mul_right_cancel₀ (inv_ne_zero hd) heq
      linear_combination -this
    subst ha
    have : aff a d D = aff a d D' := hx.2.trans hx'.2.symm
    rw [aff_inj hd this]

lemma compl_sub_aff {F : Finset (Finset (ZMod p))} {c r : ℕ}
    (hcompl : ∀ D ∈ F, ∀ x, x ∉ D → x ∈ Pint c r) {a d : ZMod p} (hd : d ≠ 0)
    {D : Finset (ZMod p)} (hD : D ∈ F) {x : ZMod p} (hx : x ∉ aff a d D) :
    x ∈ aff a d (Pint c r) := by
  rw [mem_aff hd] at hx ⊢
  exact hcompl D hD _ hx

theorem inter_bound (F : Finset (Finset (ZMod p))) (c r : ℕ) {d d' : ZMod p} (hd : d ≠ 0)
    (hd' : d' ≠ 0) (h1 : d' * d⁻¹ ≠ 1) (hm : d' * d⁻¹ ≠ -1)
    (hcompl : ∀ D ∈ F, ∀ x, x ∉ D → x ∈ Pint c r) (hr : 2 * r < p) (hr20 : 20 ≤ r) :
    #(Ufam F d ∩ Ufam F d') ≤ p ^ 2 * 2 ^ (9 * r / 10) := by
  have hQ : ∀ a a' : ZMod p, #(aff a d (Pint c r) ∩ aff a' d' (Pint c r)) ≤ 9 * r / 10 := by
    intro a a'
    rw [Nat.le_div_iff_mul_le (by norm_num)]
    have hδ0 : d' * d⁻¹ ≠ 0 := mul_ne_zero hd' (inv_ne_zero hd)
    have hov := overlap c r ((a' - a) * d⁻¹ + d' * d⁻¹ * (c : ZMod p)) (d' * d⁻¹) hδ0 h1 hm hr hr20
    have hle : #(aff a d (Pint c r) ∩ aff a' d' (Pint c r)) ≤
        #(Pint c r ∩ Prog ((a' - a) * d⁻¹ + d' * d⁻¹ * (c : ZMod p)) (d' * d⁻¹) r) := by
      refine card_le_card_of_injOn (fun x => (x - a) * d⁻¹) ?_ ?_
      · intro x hx
        simp only [coe_inter, Set.mem_inter_iff, mem_coe] at hx ⊢
        refine ⟨(mem_aff hd).1 hx.1, ?_⟩
        obtain ⟨z, hz, rfl⟩ := mem_image.1 hx.2
        obtain ⟨y, hy, rfl⟩ := mem_image.1 hz
        exact mem_image.2 ⟨y, hy, by ring⟩
      · intro x _ y _ hxy
        have := mul_right_cancel₀ (inv_ne_zero hd) hxy
        linear_combination this
    omega
  have hsub : Ufam F d ∩ Ufam F d' ⊆ (univ ×ˢ univ : Finset (ZMod p × ZMod p)).biUnion
      (fun aa => ((aff aa.1 d (Pint c r) ∩ aff aa.2 d' (Pint c r)).powerset).image compl) := by
    intro E hE
    rw [mem_inter] at hE
    obtain ⟨⟨a, D⟩, hD, rfl⟩ := mem_image.1 hE.1
    obtain ⟨⟨a', D'⟩, hD', hE2⟩ := mem_image.1 hE.2
    simp only [mem_product, mem_univ, true_and] at hD hD'
    rw [mem_biUnion]
    refine ⟨(a, a'), mem_product.2 ⟨mem_univ _, mem_univ _⟩, mem_image.2 ⟨(aff a d D)ᶜ, ?_, compl_compl _⟩⟩
    rw [mem_powerset]
    intro x hx
    rw [mem_compl] at hx
    refine mem_inter.2 ⟨compl_sub_aff hcompl hd hD hx, ?_⟩
    rw [← hE2] at hx
    exact compl_sub_aff hcompl hd' hD' hx
  refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
  calc ∑ aa ∈ (univ ×ˢ univ : Finset (ZMod p × ZMod p)),
        #(((aff aa.1 d (Pint c r) ∩ aff aa.2 d' (Pint c r)).powerset).image compl)
      ≤ ∑ _aa ∈ (univ ×ˢ univ : Finset (ZMod p × ZMod p)), 2 ^ (9 * r / 10) := by
        refine sum_le_sum (fun aa _ => card_image_le.trans ?_)
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by norm_num) (hQ _ _)
    _ = p ^ 2 * 2 ^ (9 * r / 10) := by
        rw [sum_const, smul_eq_mul, card_product, card_univ, ZMod.card]; ring

/-- The affine-image count of Section 3. -/
theorem affine_count (hp2 : p ≠ 2) (F : Finset (Finset (ZMod p))) (c r g e1 : ℕ)
    (hsum : ∀ D ∈ F, ∃ A : Finset (ZMod p), D = A + A)
    (hcompl : ∀ D ∈ F, ∀ x, x ∉ D → x ∈ Pint c r)
    (he1 : ∀ D ∈ F, (e1 : ZMod p) ∉ D) (he2 : ∀ D ∈ F, ((e1 + g : ℕ) : ZMod p) ∉ D)
    (hrg : r + g ≤ p) (hr : 2 * r < p) (hr20 : 20 ≤ r) :
    (p - 1) / 2 * (p * #F) ≤ (r - g) * (#(SS p) + p ^ 4 * 2 ^ (9 * r / 10)) := by
  have hpp := hp.out
  have hp1 : 1 < p := hpp.one_lt
  have h2 : (2 : ZMod p) ≠ 0 := by
    intro h
    have : ((2 : ℕ) : ZMod p) = 0 := by exact_mod_cast h
    rw [ZMod.natCast_eq_zero_iff] at this
    have := (Nat.prime_dvd_prime_iff_eq hpp Nat.prime_two).1 this
    exact hp2 this
  set R := (univ : Finset (ZMod p)).filter (fun d => 1 ≤ d.val ∧ d.val ≤ (p - 1) / 2) with hRdef
  have hR1 : (p - 1) / 2 ≤ #R := by
    have := card_le_card_of_injOn (s := Icc 1 ((p - 1) / 2)) (t := R) (fun n : ℕ => (n : ZMod p))
      (by
        intro n hn
        simp only [coe_Icc, Set.mem_Icc] at hn
        simp only [hRdef, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq]
        rw [ZMod.val_natCast_of_lt (by omega)]; exact hn)
      (by
        intro n hn n' hn' h
        simp only [coe_Icc, Set.mem_Icc] at hn hn'
        exact natCast_inj_lt (by omega) (by omega) h)
    simpa using this
  have hR2 : #R ≤ p := (card_le_univ R).trans (by rw [ZMod.card])
  have hRne : ∀ d ∈ R, d ≠ 0 := by
    intro d hd h0
    simp only [hRdef, mem_filter, mem_univ, true_and] at hd
    rw [h0, ZMod.val_zero] at hd; omega
  have hsubSS : R.biUnion (Ufam F) ⊆ SS p := by
    intro E hE
    obtain ⟨d, hd, hE⟩ := mem_biUnion.1 hE
    obtain ⟨⟨a, D⟩, hD, rfl⟩ := mem_image.1 hE
    simp only [mem_product, mem_univ, true_and] at hD
    obtain ⟨A, rfl⟩ := hsum D hD
    exact mem_image.2 ⟨aff (a / 2) d A, mem_univ _, (aff_sumset h2 A).symm⟩
  have hpair : ∀ d ∈ R, ∀ d' ∈ R, d ≠ d' →
      #(Ufam F d ∩ Ufam F d') ≤ p ^ 2 * 2 ^ (9 * r / 10) := by
    intro d hd d' hd' hdd'
    have hd0 := hRne d hd
    have hd0' := hRne d' hd'
    refine inter_bound F c r hd0 hd0' ?_ ?_ hcompl hr hr20
    · intro h
      apply hdd'
      have : d' = d := by
        have := congrArg (· * d) h
        simp only [one_mul] at this
        rw [← this]; field_simp
      exact this.symm
    · intro h
      have hdd : d' = -d := by
        have := congrArg (· * d) h
        rw [← neg_one_mul, ← this]; field_simp
      simp only [hRdef, mem_filter, mem_univ, true_and] at hd hd'
      have := ZMod.neg_val d
      simp only [hd0, ↓reduceIte] at this
      rw [hdd, this] at hd'
      have := ZMod.val_lt d
      omega
  have hbon := sum_card_le_biUnion R (Ufam F) _ hpair
  have hfib : ∀ d ∈ R, p * #F ≤ (r - g) * #(Ufam F d) := fun d hd =>
    fiber_bound F c r g e1 (hRne d hd) hcompl he1 he2 hrg
  have hsum' : #R * (p * #F) ≤ (r - g) * ∑ d ∈ R, #(Ufam F d) := by
    rw [mul_sum, ← smul_eq_mul, ← sum_const]
    exact sum_le_sum hfib
  have hRR : #R * #R * (p ^ 2 * 2 ^ (9 * r / 10)) ≤ p ^ 4 * 2 ^ (9 * r / 10) := by
    have : #R * #R ≤ p * p := Nat.mul_le_mul hR2 hR2
    calc #R * #R * (p ^ 2 * 2 ^ (9 * r / 10)) ≤ p * p * (p ^ 2 * 2 ^ (9 * r / 10)) :=
          Nat.mul_le_mul_right _ this
      _ = p ^ 4 * 2 ^ (9 * r / 10) := by ring
  have hU := card_le_card hsubSS
  calc (p - 1) / 2 * (p * #F) ≤ #R * (p * #F) := Nat.mul_le_mul_right _ hR1
    _ ≤ (r - g) * ∑ d ∈ R, #(Ufam F d) := hsum'
    _ ≤ (r - g) * (#(SS p) + p ^ 4 * 2 ^ (9 * r / 10)) := by
        apply Nat.mul_le_mul_left
        omega

end Affine

section Counting
variable {m : ℕ} [NeZero m]

instance trialDec (L : ℕ) (π : Finset ℕ) (C : Fin m → Bool) (t : ℕ) (W : Finset ℕ) :
    Decidable (trial L π C t W) := by unfold trial; infer_instance

instance BBDec (C : Fin m → Bool) (t u : ℕ) : Decidable (BB C t u) := by
  unfold BB; infer_instance

lemma val_cast_lt {x : ℕ} (hx : x < m) : ((x : ℕ) : Fin m).val = x := by
  rw [Fin.val_natCast, Nat.mod_eq_of_lt hx]

lemma cast_inj_lt {x y : ℕ} (hx : x < m) (hy : y < m) (h : (x : Fin m) = (y : Fin m)) :
    x = y := by
  have := congrArg Fin.val h; rwa [val_cast_lt hx, val_cast_lt hy] at this

lemma cast_ne_of_lt {x y : ℕ} (h1 : x < y) (h2 : y < x + m) : (x : Fin m) ≠ (y : Fin m) := by
  intro h
  have := congrArg Fin.val h
  rw [Fin.val_natCast, Fin.val_natCast] at this
  have h3 := Nat.sub_mod_eq_zero_of_mod_eq this.symm
  have h4 := Nat.le_of_dvd (by omega) (Nat.dvd_of_mod_eq_zero h3)
  omega

lemma disj_image_cast {A B : Finset ℕ} (hA : ∀ x ∈ A, x < m) (hB : ∀ x ∈ B, x < m)
    (h : Disjoint A B) :
    Disjoint (A.image (fun x : ℕ => (x : Fin m))) (B.image (fun x : ℕ => (x : Fin m))) := by
  rw [disjoint_left]
  intro z hzA hzB
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hzA
  obtain ⟨y, hy, hxy⟩ := mem_image.1 hzB
  have := cast_inj_lt (hB y hy) (hA x hx) hxy
  subst this
  exact disjoint_left.1 h hx hy

variable (m) in
/-- The specified positions `{0, m-1} ∪ (s + H)`. -/
def S0nat (s L : ℕ) : Finset ℕ := insert 0 (insert (m - 1) ((Ico L (2 * L)).image (s + ·)))

/-- The specified positions as coordinates of the word. -/
def S0 (s L : ℕ) : Finset (Fin m) := (S0nat m s L).image (fun x : ℕ => (x : Fin m))

/-- The prescribed pattern: zeros exactly at `s + π` inside `s + H`, and at `0`, `m-1`. -/
def vpat (s L : ℕ) (π : Finset ℕ) : Fin m → Bool :=
  fun x => decide (s ≤ (x : ℕ) ∧ (x : ℕ) - s ∈ Ico L (2 * L) ∧ (x : ℕ) - s ∉ π)

/-- Words agreeing with the pattern on the specified positions. -/
def Omega (s L : ℕ) (π : Finset ℕ) : Finset (Fin m → Bool) :=
  univ.filter (fun C => ∀ x ∈ S0 s L, C x = vpat s L π x)

/-- `Z = {z ∈ H : C_{s+z} = 0}`. -/
def Zc (s L : ℕ) (C : Fin m → Bool) : Finset ℕ :=
  (Ico L (2 * L)).filter (fun z => C ((s + z : ℕ) : Fin m) = false)

lemma card_S0_le (s L : ℕ) : #(S0 (m := m) s L) ≤ L + 2 := by
  unfold S0 S0nat
  refine card_image_le.trans ?_
  refine (card_insert_le _ _).trans ?_
  have := card_insert_le (m - 1) ((Ico L (2 * L)).image (s + ·))
  have h2 : #((Ico L (2 * L)).image (s + ·)) ≤ L := card_image_le.trans (by simp; omega)
  omega

lemma Omega_card (s L : ℕ) (π : Finset ℕ) : 2 ^ m ≤ #(Omega (m := m) s L π) * 2 ^ (L + 2) := by
  have h := card_agree (S0 (m := m) s L) (vpat s L π)
  rw [Fintype.card_fin] at h
  have h' : #(Omega (m := m) s L π) * 2 ^ #(S0 (m := m) s L) = 2 ^ m := by
    unfold Omega; exact h
  rw [← h']
  exact Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) (card_S0_le s L))

lemma Omega_props {s L : ℕ} (hL : 1 ≤ L) (hm : s + 2 * L + 1 < m) {π : Finset ℕ}
    (hπ : π ⊆ Ico L (2 * L)) {C : Fin m → Bool} (hC : C ∈ Omega s L π) :
    C ((0 : ℕ) : Fin m) = false ∧ C ((m - 1 : ℕ) : Fin m) = false ∧ Zc s L C = π := by
  have hC' := (mem_filter.1 hC).2
  have key : ∀ x ∈ S0nat m s L, C (x : Fin m) = vpat s L π (x : Fin m) :=
    fun x hx => hC' _ (mem_image_of_mem _ hx)
  refine ⟨?_, ?_, ?_⟩
  · rw [key 0 (by simp [S0nat])]
    simp only [vpat, decide_eq_false_iff_not, mem_Ico]
    rw [val_cast_lt (by omega)]; omega
  · rw [key (m - 1) (by simp [S0nat])]
    simp only [vpat, decide_eq_false_iff_not, mem_Ico]
    rw [val_cast_lt (by omega)]; omega
  · ext z
    simp only [Zc, mem_filter]
    constructor
    · rintro ⟨hz, h⟩
      rw [key (s + z) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz)))] at h
      simp only [vpat, decide_eq_false_iff_not] at h
      rw [val_cast_lt (by simp at hz; omega), Nat.add_sub_cancel_left] at h
      by_contra hzπ
      exact h ⟨by omega, hz, hzπ⟩
    · intro hz
      refine ⟨hπ hz, ?_⟩
      have hz' := hπ hz
      rw [key (s + z) (mem_insert_of_mem (mem_insert_of_mem (mem_image_of_mem _ hz')))]
      simp only [vpat, decide_eq_false_iff_not]
      rw [val_cast_lt (by simp at hz'; omega), Nat.add_sub_cancel_left]
      rintro ⟨_, _, h2⟩
      exact h2 hz

/-- Positions read by the trial at cut `t`. -/
def supp (L t : ℕ) : Finset (Fin m) := (insert (2 * t) (Ico t (t + 2 * L))).image (fun x : ℕ => (x : Fin m))

lemma trial_dep {L t : ℕ} (hL : 1 ≤ L) {π W : Finset ℕ} (hπ : π ⊆ Ico L (2 * L)) :
    DepOn (supp (m := m) L t) (fun C => trial L π C t W) := by
  intro f g hfg
  have key : ∀ y ∈ insert (2 * t) (Ico t (t + 2 * L)), f (y : Fin m) = g (y : Fin m) :=
    fun y hy => hfg _ (mem_image_of_mem _ hy)
  have k2 := key (2 * t) (mem_insert_self _ _)
  have k1 := key t (mem_insert_of_mem (mem_Ico.2 ⟨le_rfl, by omega⟩))
  have kj : ∀ j ∈ Ico 1 L, f ((t + j : ℕ) : Fin m) = g ((t + j : ℕ) : Fin m) := by
    intro j hj; simp only [mem_Ico] at hj
    exact key _ (mem_insert_of_mem (mem_Ico.2 ⟨by omega, by omega⟩))
  have kz : ∀ z ∈ π, f ((t + z : ℕ) : Fin m) = g ((t + z : ℕ) : Fin m) := by
    intro z hz; have := mem_Ico.1 (hπ hz)
    exact key _ (mem_insert_of_mem (mem_Ico.2 ⟨by omega, by omega⟩))
  simp only [trial]
  rw [k2, k1]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => (kj j hj) ▸ h3 j hj, fun z hz => (kz z hz) ▸ h4 z hz⟩
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨h1, h2, fun j hj => (kj j hj).symm ▸ h3 j hj, fun z hz => (kz z hz).symm ▸ h4 z hz⟩

lemma trial_card {L t : ℕ} (hL : 1 ≤ L) {π W : Finset ℕ} (hπ : π ⊆ Ico L (2 * L)) (hW : W ⊆ π)
    (ht : 2 * L ≤ t) (ht2 : 2 * t < m) :
    2 ^ m ≤ #(univ.filter (fun C : Fin m → Bool => trial L π C t W)) * 2 ^ (1 + L + #π) := by
  set Spt : Finset (Fin m) := (insert (2 * t) (insert t ((Ico 1 L).image (t + ·) ∪
    π.image (t + ·)))).image (fun x : ℕ => (x : Fin m)) with hSpt
  set w : Fin m → Bool := fun x => decide ((x : ℕ) = 2 * t ∨ (x : ℕ) = t ∨ ∃ z ∈ W, (x : ℕ) = t + z)
  have hcard : #Spt ≤ 1 + L + #π := by
    refine card_image_le.trans ((card_insert_le _ _).trans ?_)
    have := card_insert_le t ((Ico 1 L).image (t + ·) ∪ π.image (t + ·))
    have := card_union_le ((Ico 1 L).image (t + ·)) (π.image (t + ·))
    have h1 : #((Ico 1 L).image (t + ·)) ≤ L - 1 := card_image_le.trans (by simp)
    have h2 : #(π.image (t + ·)) ≤ #π := card_image_le
    omega
  have hsub : univ.filter (fun C : Fin m → Bool => ∀ x ∈ Spt, C x = w x) ⊆
      univ.filter (fun C : Fin m → Bool => trial L π C t W) := by
    intro C hC
    simp only [mem_filter, mem_univ, true_and] at hC ⊢
    have key : ∀ y ∈ insert (2 * t) (insert t ((Ico 1 L).image (t + ·) ∪ π.image (t + ·))),
        C (y : Fin m) = w (y : Fin m) := fun y hy => hC _ (mem_image_of_mem _ hy)
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [key _ (mem_insert_self _ _)]
      simp only [w, decide_eq_true_eq]; left; rw [val_cast_lt ht2]
    · rw [key t (mem_insert_of_mem (mem_insert_self _ _))]
      simp only [w, decide_eq_true_eq]; right; left; rw [val_cast_lt (by omega)]
    · intro j hj
      have hj' := mem_Ico.1 hj
      rw [key (t + j) (mem_insert_of_mem (mem_insert_of_mem (mem_union_left _ (mem_image_of_mem _ hj))))]
      simp only [w, decide_eq_false_iff_not, not_or, not_exists, not_and]
      rw [val_cast_lt (by omega)]
      refine ⟨by omega, by omega, fun z hz h => ?_⟩
      have := mem_Ico.1 (hπ (hW hz)); omega
    · intro z hz
      have hz' := mem_Ico.1 (hπ hz)
      rw [key (t + z) (mem_insert_of_mem (mem_insert_of_mem (mem_union_right _ (mem_image_of_mem _ hz))))]
      simp only [w]
      rw [val_cast_lt (by omega)]
      congr 1
      apply propext
      constructor
      · rintro (h | h | ⟨z', hz'', h⟩)
        · omega
        · omega
        · rwa [show z = z' by omega]
      · intro h; right; right; exact ⟨z, h, rfl⟩
  have h1 := card_agree Spt w
  rw [Fintype.card_fin] at h1
  rw [← h1]
  exact le_trans (Nat.mul_le_mul_right _ (by convert card_le_card hsub))
    (Nat.mul_le_mul_left _ (pow_le_pow_right₀ (by norm_num : (1:ℕ) ≤ 2) hcard))

end Counting

section Bounds
variable {m : ℕ} [NeZero m]

lemma disj_nat_S0 {s L t : ℕ} (hL : 1 ≤ L) (h1 : 2 * L + s ≤ t) (h2 : 2 * t + 2 ≤ m) :
    Disjoint (insert (2 * t) (Ico t (t + 2 * L))) (S0nat m s L) := by
  rw [disjoint_left]
  intro x hx hx'
  simp only [S0nat, mem_insert, mem_Ico, mem_image] at hx hx'
  rcases hx' with rfl | rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩ <;> omega

lemma S0nat_lt {s L : ℕ} (hm : s + 2 * L + 1 < m) : ∀ x ∈ S0nat m s L, x < m := by
  intro x hx
  simp only [S0nat, mem_insert, mem_Ico, mem_image] at hx
  have := NeZero.pos m
  rcases hx with rfl | rfl | ⟨a, ⟨ha1, ha2⟩, rfl⟩ <;> omega

lemma supp_lt {L t : ℕ} (h1 : 2 * L ≤ t) (h2 : 2 * t + 2 ≤ m) :
    ∀ x ∈ insert (2 * t) (Ico t (t + 2 * L)), x < m := by
  intro x hx
  simp only [mem_insert, mem_Ico] at hx
  omega

lemma depOn_Omega (s L : ℕ) (π : Finset ℕ) :
    DepOn (S0 (m := m) s L) (fun C => ∀ x ∈ S0 s L, C x = vpat s L π x) := by
  intro f g hfg
  constructor
  · intro h x hx; rw [← hfg x hx]; exact h x hx
  · intro h x hx; rw [hfg x hx]; exact h x hx

/-- Estimate (3) for one requested subset `W`. -/
theorem trial_bad {s L : ℕ} (T : Finset ℕ) (hL : 1 ≤ L) (hm : s + 2 * L + 1 < m)
    (hT1 : ∀ t ∈ T, 2 * L + s ≤ t) (hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m)
    (hT3 : ∀ t ∈ T, ∀ t' ∈ T, t' + 2 * L ≤ 2 * t)
    (hT4 : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + 2 * L ≤ t')
    {π W : Finset ℕ} (hπ : π ⊆ Ico L (2 * L)) (hW : W ⊆ π) :
    (#((Omega (m := m) s L π).filter (fun C => ∀ t ∈ T, ¬ trial L π C t W)) : ℝ) ≤
      #(Omega (m := m) s L π) * (1 - 1 / 2 ^ (1 + L + #π)) ^ #T := by
  have hme := multi_events T (S0 (m := m) s L) (fun C => ∀ x ∈ S0 s L, C x = vpat s L π x)
    (supp L) (fun t C => ¬ trial L π C t W) (depOn_Omega s L π)
    (fun t _ => (trial_dep hL hπ).not)
    (fun t ht => disj_image_cast (supp_lt (by have := hT1 t ht; omega) (hT2 t ht))
      (S0nat_lt hm) (disj_nat_S0 hL (hT1 t ht) (hT2 t ht)))
    (by
      intro t ht t' ht' htt'
      refine disj_image_cast (supp_lt (by have := hT1 t ht; omega) (hT2 t ht))
        (supp_lt (by have := hT1 t' ht'; omega) (hT2 t' ht')) ?_
      rw [disjoint_left]
      intro x hx hx'
      simp only [mem_insert, mem_Ico] at hx hx'
      have h33 := hT3 t ht t' ht'
      have h33' := hT3 t' ht' t ht
      rcases lt_or_gt_of_ne htt' with h | h
      · have := hT4 t ht t' ht' h; omega
      · have := hT4 t' ht' t ht h; omega)
  rw [Fintype.card_fin] at hme
  have hfil : (Omega (m := m) s L π).filter (fun C => ∀ t ∈ T, ¬ trial L π C t W) =
      univ.filter (fun C => (∀ x ∈ S0 s L, C x = vpat s L π x) ∧ ∀ t ∈ T, ¬ trial L π C t W) := by
    ext C; simp [Omega]
  have hΩ : #(Omega (m := m) s L π) = #(univ.filter (fun C : Fin m → Bool =>
      ∀ x ∈ S0 s L, C x = vpat s L π x)) := by rfl
  rw [hfil, hΩ]
  set X := #(univ.filter (fun C : Fin m → Bool =>
      (∀ x ∈ S0 s L, C x = vpat s L π x) ∧ ∀ t ∈ T, ¬ trial L π C t W))
  set ω := #(univ.filter (fun C : Fin m → Bool => ∀ x ∈ S0 s L, C x = vpat s L π x))
  set k := 1 + L + #π
  have he : ∀ t ∈ T, (#(univ.filter (fun C : Fin m → Bool => ¬ trial L π C t W)) : ℝ) ≤
      2 ^ m * (1 - 1 / 2 ^ k) := by
    intro t ht
    have h1 := trial_card (m := m) (t := t) hL hπ hW (by have := hT1 t ht; omega)
      (by have := hT2 t ht; omega)
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool)))
      (fun C => trial L π C t W)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    have h1' : (2 : ℝ) ^ m ≤ #(univ.filter (fun C : Fin m → Bool => trial L π C t W)) * 2 ^ k := by
      exact_mod_cast h1
    have h2' : (#(univ.filter (fun C : Fin m → Bool => trial L π C t W)) : ℝ) +
        #(univ.filter (fun C : Fin m → Bool => ¬ trial L π C t W)) = 2 ^ m := by
      exact_mod_cast h2
    have hk : (0 : ℝ) < 2 ^ k := by positivity
    rw [mul_sub, mul_one, mul_one_div]
    have : (2 : ℝ) ^ m / 2 ^ k ≤ #(univ.filter (fun C : Fin m → Bool => trial L π C t W)) := by
      rw [div_le_iff₀ hk]; exact h1'
    linarith
  have hme' : (X : ℝ) * ((2 : ℝ) ^ m) ^ #T = ω * ∏ t ∈ T,
      (#(univ.filter (fun C : Fin m → Bool => ¬ trial L π C t W)) : ℝ) := by
    exact_mod_cast hme
  have hq : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [sub_nonneg, div_le_one (by positivity)]; exact this
  have hprod : ∏ t ∈ T, (#(univ.filter (fun C : Fin m → Bool => ¬ trial L π C t W)) : ℝ) ≤
      (2 ^ m * (1 - 1 / 2 ^ k)) ^ #T := by
    rw [← prod_const]
    exact prod_le_prod₀ (fun _ _ => by positivity) he
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ #T := by positivity
  have : (X : ℝ) * ((2 : ℝ) ^ m) ^ #T ≤ (ω * (1 - 1 / 2 ^ k) ^ #T) * ((2 : ℝ) ^ m) ^ #T := by
    rw [hme']
    calc (ω : ℝ) * ∏ t ∈ T, (#(univ.filter (fun C : Fin m → Bool => ¬ trial L π C t W)) : ℝ)
        ≤ ω * (2 ^ m * (1 - 1 / 2 ^ k)) ^ #T := by gcongr
      _ = (ω * (1 - 1 / 2 ^ k) ^ #T) * ((2 : ℝ) ^ m) ^ #T := by rw [mul_pow]; ring
  exact le_of_mul_le_mul_right this hpos

end Bounds

section Cover
variable {m : ℕ} [NeZero m]

/-- Estimate (4) for one cut `t` and one target `u`. -/
theorem cov_bad {s L K : ℕ} (π : Finset ℕ) (t u : ℕ) (hKu : K ≤ u) (huK : u + 2 + K ≤ 2 * m) :
    (#((Omega (m := m) s L π).filter (fun C => ¬ BB C t u)) : ℝ) ≤
      #(Omega (m := m) s L π) * (3 / 4) ^ (K / 2 - 2 * (L + 2)) := by
  set pos : ℕ → Fin m := fun a => ((a + t : ℕ) : Fin m) with hpos
  set A0 := Ico (u + 1 - m) ((u + 1) / 2) with hA0
  set Pairs := A0.filter (fun a => pos a ∉ S0 (m := m) s L ∧ pos (u - a) ∉ S0 (m := m) s L)
    with hPairs
  have hA0mem : ∀ a ∈ A0, a < m ∧ u - a < m ∧ 2 * a < u := by
    intro a ha; rw [hA0, mem_Ico] at ha; omega
  -- distinctness of positions
  have hposne : ∀ x y : ℕ, x < y → y < x + m → pos x ≠ pos y := by
    intro x y h1 h2 h
    exact cast_ne_of_lt (m := m) (x := x + t) (y := y + t) (by omega) (by omega) h
  have hposinj : ∀ x y : ℕ, x < m → y < m → pos x = pos y → x = y := by
    intro x y hx hy h
    by_contra hxy
    rcases lt_or_gt_of_ne hxy with h' | h'
    · exact hposne x y h' (by omega) h
    · exact hposne y x h' (by omega) h.symm
  -- the number of pairs
  have hcardA0 : K / 2 ≤ #A0 := by rw [hA0, Nat.card_Ico]; omega
  have hcardP : K / 2 - 2 * (L + 2) ≤ #Pairs := by
    have hsplit : A0 ⊆ Pairs ∪ (A0.filter (fun a => pos a ∈ S0 (m := m) s L) ∪
        A0.filter (fun a => pos (u - a) ∈ S0 (m := m) s L)) := by
      intro a ha
      by_cases h1 : pos a ∈ S0 (m := m) s L
      · exact mem_union_right _ (mem_union_left _ (mem_filter.2 ⟨ha, h1⟩))
      by_cases h2 : pos (u - a) ∈ S0 (m := m) s L
      · exact mem_union_right _ (mem_union_right _ (mem_filter.2 ⟨ha, h2⟩))
      exact mem_union_left _ (mem_filter.2 ⟨ha, h1, h2⟩)
    have hb1 : #(A0.filter (fun a => pos a ∈ S0 (m := m) s L)) ≤ L + 2 := by
      refine le_trans (card_le_card_of_injOn pos (fun a ha => (mem_filter.1 ha).2) ?_)
        (card_S0_le s L)
      intro a ha b hb hab
      exact hposinj a b (hA0mem a (mem_filter.1 ha).1).1 (hA0mem b (mem_filter.1 hb).1).1 hab
    have hb2 : #(A0.filter (fun a => pos (u - a) ∈ S0 (m := m) s L)) ≤ L + 2 := by
      refine le_trans (card_le_card_of_injOn (fun a => pos (u - a))
        (fun a ha => (mem_filter.1 ha).2) ?_) (card_S0_le s L)
      intro a ha b hb hab
      have ha' := hA0mem a (mem_filter.1 ha).1
      have hb' := hA0mem b (mem_filter.1 hb).1
      have := hposinj (u - a) (u - b) ha'.2.1 hb'.2.1 hab
      omega
    have := card_le_card hsplit
    have := card_union_le Pairs (A0.filter (fun a => pos a ∈ S0 (m := m) s L) ∪
        A0.filter (fun a => pos (u - a) ∈ S0 (m := m) s L))
    have := card_union_le (A0.filter (fun a => pos a ∈ S0 (m := m) s L))
        (A0.filter (fun a => pos (u - a) ∈ S0 (m := m) s L))
    omega
  -- the events
  set E : ℕ → (Fin m → Bool) → Prop := fun a C => ¬ (C (pos a) = true ∧ C (pos (u - a)) = true)
  set Sp : ℕ → Finset (Fin m) := fun a => {pos a, pos (u - a)}
  have hPmem : ∀ a ∈ Pairs, a ∈ A0 ∧ pos a ∉ S0 (m := m) s L ∧ pos (u - a) ∉ S0 (m := m) s L :=
    fun a ha => mem_filter.1 ha
  have hme := multi_events Pairs (S0 (m := m) s L) (fun C => ∀ x ∈ S0 s L, C x = vpat s L π x)
    Sp E (depOn_Omega s L π)
    (by
      intro a _ f g hfg
      simp only [E]
      rw [hfg (pos a) (by simp [Sp]), hfg (pos (u - a)) (by simp [Sp])])
    (by
      intro a ha
      rw [disjoint_left]
      intro x hx
      simp only [Sp, mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact (hPmem a ha).2.1
      · exact (hPmem a ha).2.2)
    (by
      intro a ha b hb hab
      have ha' := hA0mem a (hPmem a ha).1
      have hb' := hA0mem b (hPmem b hb).1
      have haa := (hPmem a ha).1
      have hbb := (hPmem b hb).1
      rw [hA0, mem_Ico] at haa hbb
      rw [disjoint_left]
      intro x hx hx'
      simp only [Sp, mem_insert, mem_singleton] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with h | h
      · exact hab (hposinj a b ha'.1 hb'.1 h)
      · rcases lt_or_ge a (u - b) with h1 | h1
        · exact hposne a (u - b) h1 (by omega) h
        · omega
      · rcases lt_or_ge b (u - a) with h1 | h1
        · exact hposne b (u - a) h1 (by omega) h.symm
        · omega
      · have := hposinj (u - a) (u - b) ha'.2.1 hb'.2.1 h
        omega)
  rw [Fintype.card_fin] at hme
  -- each event
  have hEcard : ∀ a ∈ Pairs, (#(univ.filter (E a)) : ℝ) = 3 / 4 * 2 ^ m := by
    intro a ha
    have ha' := hA0mem a (hPmem a ha).1
    have hne : pos a ≠ pos (u - a) := hposne a (u - a) (by omega) (by omega)
    have h1 := card_agree (Sp a) (fun _ => true)
    have hSp : #(Sp a) = 2 := by simp only [Sp]; rw [card_pair hne]
    rw [hSp, Fintype.card_fin] at h1
    have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin m → Bool))) (E a)
    rw [card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin] at h2
    have h3 : univ.filter (fun C : Fin m → Bool => ¬ E a C) =
        univ.filter (fun C : Fin m → Bool => ∀ x ∈ Sp a, C x = (fun _ => true) x) := by
      ext C; simp [E, Sp]
    rw [h3] at h2
    have h1' : (#(univ.filter (fun C : Fin m → Bool => ∀ x ∈ Sp a, C x = (fun _ => true) x)) : ℝ)
        * 4 = 2 ^ m := by norm_num at h1; exact_mod_cast h1
    have h2' : (#(univ.filter (E a)) : ℝ) +
        #(univ.filter (fun C : Fin m → Bool => ∀ x ∈ Sp a, C x = (fun _ => true) x)) = 2 ^ m := by
      exact_mod_cast h2
    linarith
  have hfil : (Omega (m := m) s L π).filter (fun C => ¬ BB C t u) ⊆
      univ.filter (fun C => (∀ x ∈ S0 s L, C x = vpat s L π x) ∧ ∀ a ∈ Pairs, E a C) := by
    intro C hC
    simp only [Omega, mem_filter, mem_univ, true_and] at hC ⊢
    refine ⟨hC.1, fun a ha ⟨h1, h2⟩ => hC.2 ?_⟩
    have ha' := hA0mem a (hPmem a ha).1
    exact ⟨a, mem_Bset.2 ⟨ha'.1, h1⟩, u - a, mem_Bset.2 ⟨ha'.2.1, h2⟩, by omega⟩
  have hΩ : #(Omega (m := m) s L π) = #(univ.filter (fun C : Fin m → Bool =>
      ∀ x ∈ S0 s L, C x = vpat s L π x)) := by rfl
  rw [hΩ]
  set X := #(univ.filter (fun C : Fin m → Bool =>
      (∀ x ∈ S0 s L, C x = vpat s L π x) ∧ ∀ a ∈ Pairs, E a C))
  set ω := #(univ.filter (fun C : Fin m → Bool => ∀ x ∈ S0 s L, C x = vpat s L π x))
  have hme' : (X : ℝ) * ((2 : ℝ) ^ m) ^ #Pairs = ω * ∏ a ∈ Pairs, (#(univ.filter (E a)) : ℝ) := by
    exact_mod_cast hme
  rw [prod_congr rfl hEcard, prod_const, mul_pow] at hme'
  have hpos : (0 : ℝ) < ((2 : ℝ) ^ m) ^ #Pairs := by positivity
  have hX : (X : ℝ) ≤ ω * (3 / 4) ^ #Pairs := by
    have : (X : ℝ) * ((2 : ℝ) ^ m) ^ #Pairs = (ω * (3 / 4) ^ #Pairs) * ((2 : ℝ) ^ m) ^ #Pairs := by
      rw [hme']; ring
    exact le_of_eq (mul_right_cancel₀ hpos.ne' this)
  have hsub : (#((Omega (m := m) s L π).filter (fun C => ¬ BB C t u)) : ℝ) ≤ X := by
    exact_mod_cast card_le_card hfil
  refine hsub.trans (hX.trans ?_)
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one (by norm_num) (by norm_num) hcardP)
    (by positivity)

end Cover

section Family
variable {m : ℕ} [NeZero m]

/-- The good words: specified bits, `|Z| = h`, a successful trial for every `W ⊆ Z`, and
`I ⊆ B_t + B_t` for every trial cut. -/
noncomputable def Good (s L h K : ℕ) (T : Finset ℕ) : Finset (Fin m → Bool) :=
  @Finset.filter _ (fun C : Fin m → Bool => C ((0 : ℕ) : Fin m) = false ∧
    C ((m - 1 : ℕ) : Fin m) = false ∧
    #(Zc s L C) = h ∧ (∀ W ∈ (Zc s L C).powerset, ∃ t ∈ T, trial L (Zc s L C) C t W) ∧
    ∀ t ∈ T, ∀ u ∈ Icc K (2 * m - 2 - K), BB C t u) (fun _ => Classical.propDecidable _) univ

lemma mem_Good {s L h K : ℕ} {T : Finset ℕ} {C : Fin m → Bool} :
    C ∈ Good (m := m) s L h K T ↔ (C ((0 : ℕ) : Fin m) = false ∧
      C ((m - 1 : ℕ) : Fin m) = false ∧ #(Zc s L C) = h ∧
      (∀ W ∈ (Zc s L C).powerset, ∃ t ∈ T, trial L (Zc s L C) C t W) ∧
      ∀ t ∈ T, ∀ u ∈ Icc K (2 * m - 2 - K), BB C t u) := by
  unfold Good
  exact (@Finset.mem_filter _ _ (fun _ => Classical.propDecidable _) _ _).trans
    (by simp only [mem_univ, true_and])

/-- At least half of the completions of each pattern are good. -/
theorem fiber_good {s L h K : ℕ} (T : Finset ℕ) (hL : 1 ≤ L) (hm : s + 2 * L + 1 < m)
    (hT1 : ∀ t ∈ T, 2 * L + s ≤ t) (hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m)
    (hT3 : ∀ t ∈ T, ∀ t' ∈ T, t' + 2 * L ≤ 2 * t)
    (hT4 : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + 2 * L ≤ t')
    (hprob : (2 : ℝ) ^ h * (1 - 1 / 2 ^ (1 + L + h)) ^ #T +
      #T * (2 * m) * (3 / 4) ^ (K / 2 - 2 * (L + 2)) ≤ 1 / 2)
    {π : Finset ℕ} (hπ : π ∈ powersetCard h (Ico L (2 * L))) :
    (#(Omega (m := m) s L π) : ℝ) / 2 ≤
      #((Good (m := m) s L h K T).filter (fun C => Zc s L C = π)) := by
  rw [mem_powersetCard] at hπ
  obtain ⟨hπH, hπh⟩ := hπ
  set Ω := Omega (m := m) s L π
  set I := Icc K (2 * m - 2 - K)
  set G' := Ω.filter (fun C => (∀ W ∈ π.powerset, ∃ t ∈ T, trial L π C t W) ∧
    ∀ t ∈ T, ∀ u ∈ I, BB C t u)
  have hG' : G' ⊆ (Good (m := m) s L h K T).filter (fun C => Zc s L C = π) := by
    intro C hC
    rw [mem_filter] at hC
    obtain ⟨h0, h1, hZ⟩ := Omega_props hL hm hπH hC.1
    rw [mem_filter, mem_Good, hZ]
    exact ⟨⟨h0, h1, hπh, hC.2.1, hC.2.2⟩, rfl⟩
  have hcover : Ω ⊆ G' ∪ (π.powerset.biUnion (fun W => Ω.filter (fun C => ∀ t ∈ T, ¬ trial L π C t W)) ∪
      T.biUnion (fun t => I.biUnion (fun u => Ω.filter (fun C => ¬ BB C t u)))) := by
    intro C hC
    by_cases h1 : ∀ W ∈ π.powerset, ∃ t ∈ T, trial L π C t W
    · by_cases h2 : ∀ t ∈ T, ∀ u ∈ I, BB C t u
      · exact mem_union_left _ (mem_filter.2 ⟨hC, h1, h2⟩)
      · push Not at h2
        obtain ⟨t, ht, u, hu, hb⟩ := h2
        refine mem_union_right _ (mem_union_right _ ?_)
        exact mem_biUnion.2 ⟨t, ht, mem_biUnion.2 ⟨u, hu, mem_filter.2 ⟨hC, hb⟩⟩⟩
    · push Not at h1
      obtain ⟨W, hW, hb⟩ := h1
      refine mem_union_right _ (mem_union_left _ ?_)
      exact mem_biUnion.2 ⟨W, hW, mem_filter.2 ⟨hC, fun t ht => hb t ht⟩⟩
  have hc := card_le_card hcover
  have hc1 := card_union_le G' (π.powerset.biUnion (fun W => Ω.filter
    (fun C => ∀ t ∈ T, ¬ trial L π C t W)) ∪
      T.biUnion (fun t => I.biUnion (fun u => Ω.filter (fun C => ¬ BB C t u))))
  have hc2 := card_union_le (π.powerset.biUnion (fun W => Ω.filter
    (fun C => ∀ t ∈ T, ¬ trial L π C t W)))
      (T.biUnion (fun t => I.biUnion (fun u => Ω.filter (fun C => ¬ BB C t u))))
  have hc3 := card_biUnion_le (s := π.powerset) (t := fun W => Ω.filter
    (fun C => ∀ t ∈ T, ¬ trial L π C t W))
  have hc4 := card_biUnion_le (s := T) (t := fun t => I.biUnion (fun u => Ω.filter
    (fun C => ¬ BB C t u)))
  have hc5 : ∀ t ∈ T, #(I.biUnion (fun u => Ω.filter (fun C => ¬ BB C t u))) ≤
      ∑ u ∈ I, #(Ω.filter (fun C => ¬ BB C t u)) := fun t _ => card_biUnion_le
  -- real estimates
  set ω : ℝ := (#Ω : ℝ)
  have hb3 : (∑ W ∈ π.powerset, #(Ω.filter (fun C => ∀ t ∈ T, ¬ trial L π C t W)) : ℝ) ≤
      2 ^ h * (ω * (1 - 1 / 2 ^ (1 + L + h)) ^ #T) := by
    calc (∑ W ∈ π.powerset, #(Ω.filter (fun C => ∀ t ∈ T, ¬ trial L π C t W)) : ℝ)
        ≤ ∑ _W ∈ π.powerset, ω * (1 - 1 / 2 ^ (1 + L + h)) ^ #T := by
          refine sum_le_sum (fun W hW => ?_)
          have := trial_bad (m := m) T hL hm hT1 hT2 hT3 hT4 hπH (mem_powerset.1 hW)
          rw [hπh] at this; exact this
      _ = 2 ^ h * (ω * (1 - 1 / 2 ^ (1 + L + h)) ^ #T) := by
          rw [sum_const, card_powerset, hπh, nsmul_eq_mul]; push_cast; ring
  have hIc : (#I : ℝ) ≤ 2 * m := by
    have : #I ≤ 2 * m := by simp only [I, Nat.card_Icc]; omega
    exact_mod_cast this
  have hb4 : (∑ t ∈ T, ∑ u ∈ I, #(Ω.filter (fun C => ¬ BB C t u)) : ℝ) ≤
      #T * (2 * m) * (ω * (3 / 4) ^ (K / 2 - 2 * (L + 2))) := by
    have hρ : 0 ≤ ω * (3 / 4 : ℝ) ^ (K / 2 - 2 * (L + 2)) := by positivity
    calc (∑ t ∈ T, ∑ u ∈ I, #(Ω.filter (fun C => ¬ BB C t u)) : ℝ)
        ≤ ∑ _t ∈ T, ∑ _u ∈ I, ω * (3 / 4 : ℝ) ^ (K / 2 - 2 * (L + 2)) := by
          refine sum_le_sum (fun t _ => sum_le_sum (fun u hu => ?_))
          have hu' := mem_Icc.1 hu
          have hmK : u + 2 + K ≤ 2 * m := by omega
          exact cov_bad (m := m) (s := s) (L := L) (K := K) π t u hu'.1 hmK
      _ = #T * (#I * (ω * (3 / 4 : ℝ) ^ (K / 2 - 2 * (L + 2)))) := by
          rw [sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
      _ ≤ #T * (2 * m * (ω * (3 / 4 : ℝ) ^ (K / 2 - 2 * (L + 2)))) := by gcongr
      _ = _ := by ring
  have hc' : (#Ω : ℝ) ≤ #G' + ((∑ W ∈ π.powerset,
      #(Ω.filter (fun C => ∀ t ∈ T, ¬ trial L π C t W)) : ℕ) +
      (∑ t ∈ T, ∑ u ∈ I, #(Ω.filter (fun C => ¬ BB C t u)) : ℕ) : ℕ) := by
    have h5 := sum_le_sum hc5
    exact_mod_cast (by omega)
  push_cast at hc'
  have hG'' : (#G' : ℝ) ≤ #((Good (m := m) s L h K T).filter (fun C => Zc s L C = π)) := by
    exact_mod_cast card_le_card hG'
  have hω : 0 ≤ ω := by positivity
  nlinarith

/-- Lower bound for the number of good words. -/
theorem good_card {s L h K : ℕ} (T : Finset ℕ) (hL : 1 ≤ L) (hm : s + 2 * L + 1 < m)
    (hT1 : ∀ t ∈ T, 2 * L + s ≤ t) (hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m)
    (hT3 : ∀ t ∈ T, ∀ t' ∈ T, t' + 2 * L ≤ 2 * t)
    (hT4 : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + 2 * L ≤ t')
    (hprob : (2 : ℝ) ^ h * (1 - 1 / 2 ^ (1 + L + h)) ^ #T +
      #T * (2 * m) * (3 / 4) ^ (K / 2 - 2 * (L + 2)) ≤ 1 / 2) :
    (Nat.choose L h : ℝ) * (2 ^ m / 2 ^ (L + 2)) / 2 ≤ #(Good (m := m) s L h K T) := by
  have hfib := card_eq_sum_card_fiberwise (s := Good (m := m) s L h K T)
    (t := powersetCard h (Ico L (2 * L))) (f := fun C => Zc s L C) (by
      intro C hC
      rw [mem_coe] at hC
      rw [mem_Good] at hC
      exact mem_coe.2 (mem_powersetCard.2 ⟨filter_subset _ _, hC.2.2.1⟩))
  rw [hfib]
  push_cast
  calc (Nat.choose L h : ℝ) * (2 ^ m / 2 ^ (L + 2)) / 2
      = ∑ _π ∈ powersetCard h (Ico L (2 * L)), ((2 : ℝ) ^ m / 2 ^ (L + 2)) / 2 := by
        rw [sum_const, card_powersetCard, Nat.card_Ico, nsmul_eq_mul]
        rw [show 2 * L - L = L by omega]; ring
    _ ≤ ∑ π ∈ powersetCard h (Ico L (2 * L)),
        (#((Good (m := m) s L h K T).filter (fun C => Zc s L C = π)) : ℝ) := by
        refine sum_le_sum (fun π hπ => le_trans ?_ (fiber_good T hL hm hT1 hT2 hT3 hT4 hprob hπ))
        have h1 := Omega_card (m := m) s L π
        have h1' : (2 : ℝ) ^ m ≤ #(Omega (m := m) s L π) * 2 ^ (L + 2) := by exact_mod_cast h1
        have : (2 : ℝ) ^ m / 2 ^ (L + 2) ≤ #(Omega (m := m) s L π) := by
          rw [div_le_iff₀ (by positivity)]; exact h1'
        linarith

/-- The constructed family of sumsets. -/
noncomputable def Fam (p s L h K : ℕ) (T : Finset ℕ) : Finset (Finset (ZMod p)) :=
  ((Good (m := m) s L h K T ×ˢ T).filter (fun Ct => Ct.1 ((2 * Ct.2 : ℕ) : Fin m) = true)).image
    (fun Ct => Dset p Ct.1 Ct.2)

theorem Fam_card {p s L h K : ℕ} (hp : p = 3 * m + s) (T : Finset ℕ) (hL : 1 ≤ L)
    (hT1 : ∀ t ∈ T, 2 * L + s ≤ t) (hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m) :
    #(Good (m := m) s L h K T) * 2 ^ h ≤ #(Fam (m := m) p s L h K T) := by
  set Q := (Good (m := m) s L h K T).sigma (fun C => (Zc s L C).powerset)
  have hQ : #Q = #(Good (m := m) s L h K T) * 2 ^ h := by
    rw [card_sigma]
    calc ∑ C ∈ Good (m := m) s L h K T, #(Zc s L C).powerset
        = ∑ _C ∈ Good (m := m) s L h K T, 2 ^ h := sum_congr rfl (fun C hC => by
          rw [mem_Good] at hC
          rw [card_powerset, hC.2.2.1])
      _ = _ := by rw [sum_const, smul_eq_mul]
  let g : Finset (ZMod p) → (Σ _ : Fin m → Bool, Finset ℕ) := fun D =>
    ⟨decode p m D, (Zc s L (decode p m D)).filter (fun z => (z : ZMod p) ∈ D)⟩
  have hsub : Q ⊆ (Fam (m := m) p s L h K T).image g := by
    intro x hCW
    obtain ⟨C, W⟩ := x
    rw [mem_sigma] at hCW
    obtain ⟨hC, hW⟩ := hCW
    have hC' := hC
    rw [mem_Good] at hC'
    obtain ⟨t, ht, htr⟩ := hC'.2.2.2.1 W hW
    rw [mem_powerset] at hW
    have h1 := hT1 t ht
    have h2 := hT2 t ht
    have hdec : decode p m (Dset p C t) = C :=
      decode_Dset hp (by omega) (by omega) (by omega) htr.1
    refine mem_image.2 ⟨Dset p C t, mem_image.2 ⟨(C, t), mem_filter.2
      ⟨mem_product.2 ⟨hC, ht⟩, htr.1⟩, rfl⟩, ?_⟩
    simp only [g]
    rw [Sigma.mk.inj_iff]
    refine ⟨hdec, heq_of_eq ?_⟩
    rw [hdec]
    ext z
    rw [mem_filter]
    constructor
    · rintro ⟨hz, hzD⟩
      exact (mem_D_of_trial hp htr (filter_subset _ _) hW
        (fun z hz => (mem_filter.1 hz).2) (by omega) (by omega) hz).1 hzD
    · intro hz
      exact ⟨hW hz, (mem_D_of_trial hp htr (filter_subset _ _) hW
        (fun z hz => (mem_filter.1 hz).2) (by omega) (by omega) (hW hz)).2 hz⟩
  rw [← hQ]
  exact (card_le_card hsub).trans card_image_le

theorem Fam_props {p s L h K : ℕ} (hp : p = 3 * m + s) (hs : s ≤ 2) (T : Finset ℕ) (hL : 1 ≤ L)
    (hT1 : ∀ t ∈ T, 2 * L + s ≤ t) (hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m) {D : Finset (ZMod p)}
    (hD : D ∈ Fam (m := m) p s L h K T) :
    (∃ A : Finset (ZMod p), D = A + A) ∧ (∀ u ∈ Icc K (2 * m - 2 - K), (u : ZMod p) ∈ D) ∧
      ((2 * m : ℕ) : ZMod p) ∉ D ∧ ((2 * m + (m - 1) : ℕ) : ZMod p) ∉ D := by
  obtain ⟨⟨C, t⟩, hCt, rfl⟩ := mem_image.1 hD
  dsimp only at hCt ⊢
  rw [mem_filter, mem_product] at hCt
  obtain ⟨⟨hC, ht⟩, h2t⟩ := hCt
  rw [mem_Good] at hC
  have h1 := hT1 t ht
  have h2 := hT2 t ht
  dsimp only at hC h2t ht
  refine ⟨⟨_, rfl⟩, fun u hu => ?_, ?_, ?_⟩
  · have hu' := mem_Icc.1 hu
    exact mem_D_of_BB (hC.2.2.2.2 t ht u hu) (by omega)
  · intro hmem
    have := (mem_D_J hp (C := C) (t := t) (by omega) (by omega) (by omega) h2t (i := 0)
      (NeZero.pos m)).1 (by rwa [add_zero])
    rw [hC.1] at this; exact absurd this (by simp)
  · intro hmem
    have := (mem_D_J hp (C := C) (t := t) (by omega) (by omega) (by omega) h2t (i := m - 1)
      (by have := NeZero.pos m; omega)).1 hmem
    rw [hC.2.1] at this; exact absurd this (by simp)

end Family

lemma compl_in_Pint {p m s K : ℕ} [Fact p.Prime] (hp : p = 3 * m + s) (hK : K + 1 ≤ 2 * m)
    {D : Finset (ZMod p)} (hI : ∀ u ∈ Icc K (2 * m - 2 - K), (u : ZMod p) ∈ D) :
    ∀ x, x ∉ D → x ∈ Pint (2 * m - 1 - K) (m + s + 1 + 2 * K) := by
  intro x hx
  have hxv : x = ((x.val : ℕ) : ZMod p) := (ZMod.natCast_zmod_val x).symm
  have hxlt : x.val < p := ZMod.val_lt x
  unfold Pint
  rw [mem_image]
  by_cases h1 : K ≤ x.val ∧ x.val ≤ 2 * m - 2 - K
  · exact absurd (hxv ▸ hI x.val (mem_Icc.2 h1)) hx
  · rcases le_or_gt (2 * m - 1 - K) x.val with h2 | h2
    · refine ⟨x.val - (2 * m - 1 - K), mem_range.2 (by omega), ?_⟩
      rw [← Nat.cast_add, show 2 * m - 1 - K + (x.val - (2 * m - 1 - K)) = x.val by omega,
        ZMod.natCast_zmod_val]
    · refine ⟨x.val + p - (2 * m - 1 - K), mem_range.2 (by omega), ?_⟩
      rw [← Nat.cast_add, show 2 * m - 1 - K + (x.val + p - (2 * m - 1 - K)) = x.val + p by
        omega, Nat.cast_add, ZMod.natCast_self, add_zero, ZMod.natCast_zmod_val]

section Params

/-- The maximizing index `h` of `binom(L,h) 2^h`, with (2). -/
lemma exists_h (L : ℕ) : ∃ h, h ≤ L ∧ 3 * h ≤ 2 * L + 2 ∧ 3 ^ L ≤ (L + 1) * (Nat.choose L h * 2 ^ h) := by
  obtain ⟨h, hmem, hmax⟩ := Finset.exists_max_image (range (L + 1))
    (fun k => Nat.choose L k * 2 ^ k) ⟨0, by simp⟩
  rw [mem_range] at hmem
  refine ⟨h, by omega, ?_, ?_⟩
  · by_contra hcon
    push Not at hcon
    have hh1 : 1 ≤ h := by omega
    have h1 := hmax (h - 1) (mem_range.2 (by omega))
    have h2 := Nat.choose_succ_right_eq L (h - 1)
    rw [Nat.sub_add_cancel hh1] at h2
    have hpos : 0 < Nat.choose L (h - 1) := Nat.choose_pos (by omega)
    have h3 : 2 ^ h = 2 * 2 ^ (h - 1) := by
      rw [← pow_succ']; congr 1; omega
    -- term(h) * h = term(h-1) * 2 * (L - h + 1) < term(h-1) * h
    have key : Nat.choose L h * 2 ^ h * h < Nat.choose L (h - 1) * 2 ^ (h - 1) * h := by
      calc Nat.choose L h * 2 ^ h * h = (Nat.choose L h * h) * 2 ^ h := by ring
        _ = Nat.choose L (h - 1) * (L - (h - 1)) * (2 * 2 ^ (h - 1)) := by rw [h2, h3]
        _ = Nat.choose L (h - 1) * 2 ^ (h - 1) * (2 * (L - (h - 1))) := by ring
        _ < Nat.choose L (h - 1) * 2 ^ (h - 1) * h := by
          apply Nat.mul_lt_mul_of_pos_left (by omega) (by positivity)
    have := Nat.lt_of_mul_lt_mul_right key
    omega
  · have hsum : 3 ^ L = ∑ k ∈ range (L + 1), Nat.choose L k * 2 ^ k := by
      have := add_pow (2 : ℕ) 1 L
      rw [show (2 : ℕ) + 1 = 3 by norm_num] at this
      rw [this]
      exact sum_congr rfl (fun k _ => by rw [one_pow, mul_one, mul_comm, Nat.cast_id])
    rw [hsum]
    have := sum_le_card_nsmul (range (L + 1)) (fun k => Nat.choose L k * 2 ^ k)
      (Nat.choose L h * 2 ^ h) hmax
    simpa using this

/-- Exponentials beat polynomials. -/
lemma exp_beats (C : ℕ) : ∃ N, ∀ q ≥ N, C * (q + 1) ^ 2 ≤ 2 ^ q := by
  have ht := tendsto_pow_const_div_const_pow_of_one_lt 2 (by norm_num : (1 : ℝ) < 2)
  have hε : (0 : ℝ) < 1 / (4 * C + 4) := by positivity
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 ((tendsto_order.1 ht).2 _ hε)
  refine ⟨max N 1, fun q hq => ?_⟩
  have h1 := hN q (le_of_max_le_left hq)
  have hq1 : 1 ≤ q := le_of_max_le_right hq
  have h2q : (0 : ℝ) < 2 ^ q := by positivity
  rw [div_lt_iff₀ h2q] at h1
  have hq' : (1 : ℝ) ≤ q := by exact_mod_cast hq1
  have : (C : ℝ) * (q + 1) ^ 2 ≤ 2 ^ q := by
    have h4 : ((q : ℝ) + 1) ^ 2 ≤ 4 * (q : ℝ) ^ 2 := by nlinarith
    have h5 : (C : ℝ) * (4 * (q : ℝ) ^ 2) ≤ 2 ^ q := by
      have h6 : (4 * (C : ℝ) + 4) * (q : ℝ) ^ 2 < 2 ^ q := by
        have := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < 4 * C + 4)
        rwa [← mul_assoc, mul_one_div_cancel (by positivity), one_mul] at this
      nlinarith [sq_nonneg (q : ℝ)]
    calc (C : ℝ) * (q + 1) ^ 2 ≤ C * (4 * (q : ℝ) ^ 2) := by gcongr
      _ ≤ 2 ^ q := h5
  exact_mod_cast this

/-- The size conditions on `ℓ = ⌊log₂ m⌋` used for large primes. -/
def EllOK (ℓ : ℕ) : Prop :=
  12 ≤ ℓ ∧ (80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000) * 2 ^ ((60 + 35 * ℓ) / 36) ≤ 2 ^ ℓ

lemma ellOK_eventually : ∃ ℓ0, ∀ ℓ ≥ ℓ0, EllOK ℓ := by
  obtain ⟨N, hN⟩ := exp_beats 369520
  refine ⟨36 * N + 72, fun ℓ hℓ => ⟨by omega, ?_⟩⟩
  set a := (60 + 35 * ℓ) / 36
  set b := ℓ - a
  have hab : ℓ = a + b := by omega
  have hb : N ≤ b := by omega
  have hℓb : ℓ ≤ 36 * b + 60 := by omega
  have h1 := hN b hb
  have h2 : 80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000 ≤ 369520 * (b + 1) ^ 2 := by
    have : ℓ + 2 ≤ 62 * (b + 1) := by omega
    have : (ℓ + 2) ^ 2 ≤ (62 * (b + 1)) ^ 2 := Nat.pow_le_pow_left this 2
    nlinarith
  calc (80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000) * 2 ^ a ≤ 2 ^ b * 2 ^ a :=
        Nat.mul_le_mul_right _ (h2.trans h1)
    _ = 2 ^ ℓ := by rw [← pow_add, hab, add_comm]

end Params

section Assembly

lemma prob_ok {h k n ℓ m X : ℕ} (hk : (h + 2) * 2 ^ k ≤ n) (hnm : n ≤ m) (hm : m < 2 ^ (ℓ + 1))
    (hX : 3 * (2 * ℓ + 5) ≤ X) :
    (2 : ℝ) ^ h * (1 - 1 / 2 ^ k) ^ n + n * (2 * m) * (3 / 4) ^ X ≤ 1 / 2 := by
  have hk0 : (0 : ℝ) < 2 ^ k := by positivity
  have hq0 : 0 ≤ 1 - 1 / (2 : ℝ) ^ k := by
    rw [sub_nonneg, div_le_one hk0]; exact one_le_pow₀ (by norm_num)
  -- first term
  have hexp1 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg, inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) (by linarith)
  have ht1 : (1 - 1 / (2 : ℝ) ^ k) ^ n ≤ (1 / 2) ^ (h + 2) := by
    calc (1 - 1 / (2 : ℝ) ^ k) ^ n ≤ (Real.exp (-(1 / 2 ^ k))) ^ n := by
          apply pow_le_pow_left₀ hq0
          have := Real.add_one_le_exp (-(1 / (2 : ℝ) ^ k)); linarith
      _ = Real.exp (-(n / 2 ^ k)) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ Real.exp (-((h + 2 : ℕ) : ℝ)) := by
          apply Real.exp_le_exp.2
          have : ((h + 2 : ℕ) : ℝ) * 2 ^ k ≤ n := by exact_mod_cast hk
          rw [neg_le_neg_iff, le_div_iff₀ hk0]; exact this
      _ = (Real.exp (-1)) ^ (h + 2) := by rw [← Real.exp_nat_mul]; congr 1; ring
      _ ≤ (1 / 2) ^ (h + 2) := pow_le_pow_left₀ (Real.exp_pos _).le hexp1 _
  have hterm1 : (2 : ℝ) ^ h * (1 - 1 / 2 ^ k) ^ n ≤ 1 / 4 := by
    calc (2 : ℝ) ^ h * (1 - 1 / 2 ^ k) ^ n ≤ 2 ^ h * (1 / 2) ^ (h + 2) := by gcongr
      _ = 1 / 4 := by rw [pow_add, ← mul_assoc, ← mul_pow]; norm_num
  -- second term
  have hnm' : (n : ℝ) * (2 * m) ≤ 2 ^ (2 * ℓ + 3) := by
    have h1 : n * (2 * m) ≤ 2 ^ (2 * ℓ + 3) := by
      have h2 : m * m ≤ 2 ^ (ℓ + 1) * 2 ^ (ℓ + 1) := Nat.mul_le_mul hm.le hm.le
      calc n * (2 * m) ≤ m * (2 * m) := Nat.mul_le_mul_right _ hnm
        _ = 2 * (m * m) := by ring
        _ ≤ 2 * (2 ^ (ℓ + 1) * 2 ^ (ℓ + 1)) := Nat.mul_le_mul_left _ h2
        _ = 2 ^ (2 * ℓ + 3) := by rw [← pow_add, ← pow_succ']; congr 1; omega
    exact_mod_cast h1
  have h34 : ((3 : ℝ) / 4) ^ X ≤ (1 / 2) ^ (2 * ℓ + 5) := by
    calc ((3 : ℝ) / 4) ^ X ≤ (3 / 4) ^ (3 * (2 * ℓ + 5)) :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hX
      _ = ((3 / 4) ^ 3) ^ (2 * ℓ + 5) := by rw [pow_mul]
      _ ≤ (1 / 2) ^ (2 * ℓ + 5) := pow_le_pow_left₀ (by norm_num) (by norm_num) _
  have hterm2 : (n : ℝ) * (2 * m) * (3 / 4) ^ X ≤ 1 / 4 := by
    calc (n : ℝ) * (2 * m) * (3 / 4) ^ X ≤ 2 ^ (2 * ℓ + 3) * (1 / 2) ^ (2 * ℓ + 5) := by
          gcongr
      _ = 1 / 4 := by
          rw [one_div_pow, show 2 * ℓ + 5 = (2 * ℓ + 3) + 2 by omega, pow_add (2 : ℝ) (2 * ℓ + 3) 2]
          field_simp; norm_num
  linarith

/-- The finite form of the theorem: an explicit inequality for every prime with
`ℓ = ⌊log₂ ⌊p/3⌋⌋` large enough. -/
theorem SS_bound_finite (p : ℕ) [hpf : Fact p.Prime] (hℓ : EllOK (Nat.log 2 (p / 3))) :
    ((p - 1) / 2 : ℕ) * (p : ℝ) * 2 ^ (p / 3) * 3 ^ (7 * Nat.log 2 (p / 3) / 12) ≤
      16 * ((7 * Nat.log 2 (p / 3) / 12 + 1 : ℕ) : ℝ) *
        ((p % 3 + 2 + 2 * (16 * Nat.log 2 (p / 3) + 40) : ℕ) : ℝ) *
        2 ^ (7 * Nat.log 2 (p / 3) / 12) * #(SS p) := by
  set m := p / 3 with hmdef
  set s := p % 3 with hsdef
  set ℓ := Nat.log 2 m with hℓdef
  set L := 7 * ℓ / 12 with hLdef
  set K := 16 * ℓ + 40 with hKdef
  have hp : p = 3 * m + s := (Nat.div_add_mod p 3).symm
  have hs : s ≤ 2 := by have := Nat.mod_lt p (by norm_num : 3 > 0); omega
  obtain ⟨hℓ12, hpoly⟩ := hℓ
  have hm0 : m ≠ 0 := by
    intro h0
    have : ℓ = 0 := by rw [hℓdef, h0, Nat.log_zero_right]
    omega
  have : NeZero m := ⟨hm0⟩
  have hm2l : 2 ^ ℓ ≤ m := Nat.pow_log_le_self 2 hm0
  have hml : m < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hA : 1 ≤ 2 ^ ((60 + 35 * ℓ) / 36) := Nat.one_le_two_pow
  have hmbig : 80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000 ≤ m := by
    have := Nat.le_mul_of_pos_right (80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000) hA
    omega
  have hLℓ : 12 * L ≤ 7 * ℓ := by omega
  have hL1 : 1 ≤ L := by omega
  have hp2 : p ≠ 2 := by omega
  obtain ⟨h, hhL, hh3, hbin⟩ := exists_h L
  set n := m / (40 * L + 40) with hndef
  set t0 := m / 5 + 1 with ht0
  set T : Finset ℕ := (range n).image (fun i => t0 + 2 * (L * i)) with hTdef
  have hn : n * (40 * L + 40) ≤ m := Nat.div_mul_le_self m _
  have hLn : 40 * (L * n) + 40 * n ≤ m := by nlinarith
  have hTcard : #T = n := by
    rw [hTdef, card_image_of_injective _ (fun i j hij => by
      have : L * i = L * j := by omega
      exact Nat.eq_of_mul_eq_mul_left (by omega) this), card_range]
  have hTmem : ∀ t ∈ T, ∃ i < n, t = t0 + 2 * (L * i) ∧ L * i ≤ L * n := by
    intro t ht
    obtain ⟨i, hi, rfl⟩ := mem_image.1 ht
    rw [mem_range] at hi
    exact ⟨i, hi, rfl, Nat.mul_le_mul_left _ hi.le⟩
  have hT1 : ∀ t ∈ T, 2 * L + s ≤ t := by
    intro t ht; obtain ⟨i, _, rfl, _⟩ := hTmem t ht; omega
  have hT2 : ∀ t ∈ T, 2 * t + 2 ≤ m := by
    intro t ht; obtain ⟨i, _, rfl, hi⟩ := hTmem t ht; omega
  have hT3 : ∀ t ∈ T, ∀ t' ∈ T, t' + 2 * L ≤ 2 * t := by
    intro t ht t' ht'
    obtain ⟨i, _, rfl, hi⟩ := hTmem t ht
    obtain ⟨i', _, rfl, hi'⟩ := hTmem t' ht'
    omega
  have hT4 : ∀ t ∈ T, ∀ t' ∈ T, t < t' → t + 2 * L ≤ t' := by
    intro t ht t' ht' htt'
    obtain ⟨i, _, rfl, _⟩ := hTmem t ht
    obtain ⟨i', _, rfl, _⟩ := hTmem t' ht'
    have hii : i < i' := by
      by_contra hc; push Not at hc
      have := Nat.mul_le_mul_left L hc; omega
    have := Nat.mul_le_mul_left L (show i + 1 ≤ i' by omega)
    rw [mul_add, mul_one] at this
    omega
  have hm' : s + 2 * L + 1 < m := by omega
  -- the probability condition
  have hk : (h + 2) * 2 ^ (1 + L + h) ≤ n := by
    rw [hndef, Nat.le_div_iff_mul_le (by omega)]
    have hkk : 1 + L + h ≤ (60 + 35 * ℓ) / 36 := by omega
    have h2k : 2 ^ (1 + L + h) ≤ 2 ^ ((60 + 35 * ℓ) / 36) :=
      Nat.pow_le_pow_right (by norm_num) hkk
    set A := 2 ^ ((60 + 35 * ℓ) / 36)
    have hLl : 40 * L + 40 ≤ 40 * ℓ + 40 := by omega
    have hhl : h + 2 ≤ ℓ + 2 := by omega
    calc (h + 2) * 2 ^ (1 + L + h) * (40 * L + 40) ≤ (ℓ + 2) * A * (40 * ℓ + 40) := by
          gcongr
      _ ≤ (80 * (ℓ + 2) ^ 2 + 1000 * ℓ + 2000) * A := by nlinarith
      _ ≤ 2 ^ ℓ := hpoly
      _ ≤ m := hm2l
  have hnm : n ≤ m := Nat.div_le_self _ _
  have hprob : (2 : ℝ) ^ h * (1 - 1 / 2 ^ (1 + L + h)) ^ #T +
      #T * (2 * m) * (3 / 4) ^ (K / 2 - 2 * (L + 2)) ≤ 1 / 2 := by
    rw [hTcard]
    exact prob_ok hk hnm hml (by omega)
  -- counting the family
  have hgood := good_card (m := m) (s := s) (L := L) (h := h) (K := K) T hL1 hm' hT1 hT2 hT3 hT4
    hprob
  have hfam := Fam_card (m := m) (p := p) (s := s) (L := L) (h := h) (K := K) hp T hL1 hT1 hT2
  set F := Fam (m := m) p s L h K T with hFdef
  have hF : (3 : ℝ) ^ L * 2 ^ m ≤ (L + 1) * 2 ^ (L + 3) * #F := by
    have h1 : ((#(Good (m := m) s L h K T) * 2 ^ h : ℕ) : ℝ) ≤ #F := by exact_mod_cast hfam
    push_cast at h1
    have h2 : ((3 ^ L : ℕ) : ℝ) ≤ ((L + 1) * (Nat.choose L h * 2 ^ h) : ℕ) := by exact_mod_cast hbin
    push_cast at h2
    have h3 : (Nat.choose L h : ℝ) * 2 ^ h * 2 ^ m ≤ 2 ^ (L + 3) * #F := by
      have e : (Nat.choose L h : ℝ) * (2 ^ m / 2 ^ (L + 2)) / 2 =
          Nat.choose L h * 2 ^ m / 2 ^ (L + 3) := by rw [pow_succ]; field_simp; ring
      have := hgood
      rw [e, div_le_iff₀ (by positivity)] at this
      calc (Nat.choose L h : ℝ) * 2 ^ h * 2 ^ m = (Nat.choose L h * 2 ^ m) * 2 ^ h := by ring
        _ ≤ (#(Good (m := m) s L h K T) * 2 ^ (L + 3)) * 2 ^ h := by gcongr
        _ = (#(Good (m := m) s L h K T) * 2 ^ h) * 2 ^ (L + 3) := by ring
        _ ≤ #F * 2 ^ (L + 3) := by gcongr
        _ = 2 ^ (L + 3) * #F := by ring
    calc (3 : ℝ) ^ L * 2 ^ m ≤ ((L + 1) * (Nat.choose L h * 2 ^ h)) * 2 ^ m := by gcongr
      _ = (L + 1) * ((Nat.choose L h : ℝ) * 2 ^ h * 2 ^ m) := by ring
      _ ≤ (L + 1) * (2 ^ (L + 3) * #F) := by gcongr
      _ = (L + 1) * 2 ^ (L + 3) * #F := by ring
  -- affine images
  have hcompl : ∀ D ∈ F, ∀ x, x ∉ D → x ∈ Pint (2 * m - 1 - K) (m + s + 1 + 2 * K) := by
    intro D hD
    exact compl_in_Pint hp (by omega) (Fam_props hp hs T hL1 hT1 hT2 hD).2.1
  have haff := affine_count hp2 F (2 * m - 1 - K) (m + s + 1 + 2 * K) (m - 1) (2 * m)
    (fun D hD => (Fam_props hp hs T hL1 hT1 hT2 hD).1) hcompl
    (fun D hD => (Fam_props hp hs T hL1 hT1 hT2 hD).2.2.1)
    (fun D hD => (Fam_props hp hs T hL1 hT1 hT2 hD).2.2.2) (by omega) (by omega) (by omega)
  have hrg : m + s + 1 + 2 * K - (m - 1) = s + 2 + 2 * K := by omega
  rw [hrg] at haff
  set r := m + s + 1 + 2 * K
  -- the overlap term is small
  have hstepC : 16 * (L + 1) * (s + 2 + 2 * K) * p ^ 4 * 2 ^ (9 * r / 10) ≤ 2 ^ m := by
    have h1 : 16 * (L + 1) * (s + 2 + 2 * K) * p ^ 4 ≤ 2 ^ 12 * m ^ 6 := by
      have hp4 : p ≤ 4 * m := by omega
      have : p ^ 4 ≤ (4 * m) ^ 4 := Nat.pow_le_pow_left hp4 4
      have hL' : L + 1 ≤ m := by omega
      have hK' : s + 2 + 2 * K ≤ m := by omega
      calc 16 * (L + 1) * (s + 2 + 2 * K) * p ^ 4 ≤ 16 * m * m * (4 * m) ^ 4 := by gcongr
        _ = 2 ^ 12 * m ^ 6 := by ring
    have h2 : m ^ 6 ≤ (2 ^ (ℓ + 1)) ^ 6 := Nat.pow_le_pow_left hml.le 6
    have h3 : 6 * ℓ + 18 + 9 * r / 10 ≤ m := by omega
    calc 16 * (L + 1) * (s + 2 + 2 * K) * p ^ 4 * 2 ^ (9 * r / 10)
        ≤ 2 ^ 12 * (2 ^ (ℓ + 1)) ^ 6 * 2 ^ (9 * r / 10) :=
          Nat.mul_le_mul_right _ (h1.trans (Nat.mul_le_mul_left _ h2))
      _ = 2 ^ (6 * ℓ + 18 + 9 * r / 10) := by rw [← pow_mul, ← pow_add, ← pow_add]; congr 1; ring
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) h3
  -- combine
  have hp1 : 1 ≤ (p - 1) / 2 := by omega
  set A : ℝ := ((p - 1) / 2 : ℕ) * (p * #F) with hAdef
  have haff' : A ≤ (s + 2 + 2 * K) * (#(SS p) + p ^ 4 * 2 ^ (9 * r / 10)) := by
    rw [hAdef]; exact_mod_cast haff
  have hC' : (16 : ℝ) * (L + 1) * (s + 2 + 2 * K) * p ^ 4 * 2 ^ (9 * r / 10) ≤ 2 ^ m := by
    exact_mod_cast hstepC
  have h2m : (2 : ℝ) ^ m ≤ 8 * (L + 1) * #F := by
    have : (2 : ℝ) ^ L ≤ 3 ^ L := pow_le_pow_left₀ (by norm_num) (by norm_num) _
    have h5 : (2 : ℝ) ^ L * 2 ^ m ≤ (L + 1) * 2 ^ (L + 3) * #F :=
      le_trans (by gcongr) hF
    have e : (L + 1 : ℝ) * 2 ^ (L + 3) * #F = 2 ^ L * (8 * (L + 1) * #F) := by
      rw [pow_add]; ring
    rw [e] at h5
    exact le_of_mul_le_mul_left h5 (by positivity)
  have hFA : (#F : ℝ) ≤ A := by
    rw [hAdef]
    have hp1' : (1 : ℝ) ≤ ((p - 1) / 2 : ℕ) := Nat.one_le_cast.2 hp1
    have hpp : (1 : ℝ) ≤ p := Nat.one_le_cast.2 hpf.out.one_lt.le
    have hF0 : (0 : ℝ) ≤ #F := Nat.cast_nonneg _
    calc (#F : ℝ) = 1 * (1 * #F) := by ring
      _ ≤ ((p - 1) / 2 : ℕ) * (p * #F) :=
        mul_le_mul hp1' (mul_le_mul_of_nonneg_right hpp hF0) (by linarith) (Nat.cast_nonneg _)
  have hsmall : (s + 2 + 2 * K : ℝ) * (p ^ 4 * 2 ^ (9 * r / 10)) ≤ A / 2 := by
    have hL0 : (0 : ℝ) < L + 1 := by have := (Nat.cast_nonneg L : (0 : ℝ) ≤ L); linarith
    have : (16 : ℝ) * (L + 1) * ((s + 2 + 2 * K) * (p ^ 4 * 2 ^ (9 * r / 10))) ≤
        8 * (L + 1) * #F := by
      calc (16 : ℝ) * (L + 1) * ((s + 2 + 2 * K) * (p ^ 4 * 2 ^ (9 * r / 10)))
          = 16 * (L + 1) * (s + 2 + 2 * K) * p ^ 4 * 2 ^ (9 * r / 10) := by ring
        _ ≤ 2 ^ m := hC'
        _ ≤ 8 * (L + 1) * #F := h2m
    have h8 : (s + 2 + 2 * K : ℝ) * (p ^ 4 * 2 ^ (9 * r / 10)) ≤ #F / 2 := by
      have e : (16 : ℝ) * (L + 1) * ((s + 2 + 2 * K) * (p ^ 4 * 2 ^ (9 * r / 10))) =
          (16 * (L + 1)) * ((s + 2 + 2 * K) * (p ^ 4 * 2 ^ (9 * r / 10))) := by ring
      have e2 : (8 : ℝ) * (L + 1) * #F = (16 * (L + 1)) * (#F / 2) := by ring
      rw [e, e2] at this
      exact le_of_mul_le_mul_left this (by linarith)
    linarith
  have hAS : A ≤ 2 * (s + 2 + 2 * K) * #(SS p) := by
    have := haff'
    rw [mul_add] at this
    linarith
  -- final
  have hpos2 : (0 : ℝ) ≤ ((p - 1) / 2 : ℕ) * (p : ℝ) :=
    mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  calc ((p - 1) / 2 : ℕ) * (p : ℝ) * 2 ^ m * 3 ^ L
      = ((p - 1) / 2 : ℕ) * (p : ℝ) * (3 ^ L * 2 ^ m) := by ring
    _ ≤ ((p - 1) / 2 : ℕ) * (p : ℝ) * ((L + 1) * 2 ^ (L + 3) * #F) := by gcongr
    _ = (L + 1) * 2 ^ (L + 3) * A := by rw [hAdef]; ring
    _ ≤ (L + 1) * 2 ^ (L + 3) * (2 * (s + 2 + 2 * K) * #(SS p)) := by gcongr
    _ = 16 * ((L + 1 : ℕ) : ℝ) * ((s + 2 + 2 * K : ℕ) : ℝ) * 2 ^ L * #(SS p) := by
        push_cast; rw [pow_add]; ring

end Assembly

section Asymptotics

/-- The exponent `α = (7/12) log₂(3/2)` of the theorem. -/
noncomputable def alpha : ℝ := 7 / 12 * Real.logb 2 (3 / 2)

lemma alpha_nonneg : 0 ≤ alpha := by
  unfold alpha
  have := Real.logb_nonneg (b := 2) (x := 3 / 2) (by norm_num) (by norm_num)
  positivity

lemma alpha_le_one : alpha ≤ 1 := by
  unfold alpha
  have h := (Real.logb_le_logb (b := 2) (x := 3 / 2) (y := 2) (by norm_num) (by norm_num)
    (by norm_num)).2 (by norm_num)
  rw [Real.logb_self_eq_one (by norm_num)] at h
  linarith

/-- `α > 1/3`, since `(3/2)^7 > 16`. -/
lemma alpha_gt_third : 1 / 3 < alpha := by
  unfold alpha
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h : Real.log ((2 : ℝ) ^ 4) < Real.log ((3 / 2 : ℝ) ^ 7) :=
    Real.log_lt_log (by norm_num) (by norm_num)
  rw [Real.log_pow, Real.log_pow] at h
  push_cast at h
  rw [Real.logb, mul_div_assoc', lt_div_iff₀ h2]
  linarith

lemma rpow_alpha_eq {M : ℝ} (hM : 0 < M) :
    (3 / 2 : ℝ) ^ (7 / 12 * Real.logb 2 M) = M ^ alpha := by
  rw [Real.rpow_def_of_pos (by norm_num), Real.rpow_def_of_pos hM]
  congr 1
  unfold alpha Real.logb
  ring

/-- **Main theorem** (Green–Ruzsa prediction disproved). For all sufficiently large primes,
`|SS(ℤ_p)| ≥ c p^(2+α) 2^(p/3) / (log p)^2` with `α = (7/12) log₂(3/2)`. -/
theorem green_ruzsa_sumset_lower_bound :
    ∃ c : ℝ, 0 < c ∧ ∃ N0 : ℕ, ∀ (p : ℕ) [Fact p.Prime], N0 ≤ p →
      c * (p : ℝ) ^ (2 + alpha) / Real.log p ^ 2 * (2 : ℝ) ^ ((p : ℝ) / 3) ≤ #(SS p) := by
  obtain ⟨ℓ0, hℓ0⟩ := ellOK_eventually
  refine ⟨Real.log 2 ^ 2 / 267264, by have := Real.log_pos (by norm_num : (1 : ℝ) < 2); positivity,
    3 * 2 ^ (ℓ0 + 1) + 16, fun p hpf hpN => ?_⟩
  set m := p / 3 with hmdef
  set s := p % 3 with hsdef
  set ℓ := Nat.log 2 m with hℓdef
  set L := 7 * ℓ / 12 with hLdef
  set K := 16 * ℓ + 40 with hKdef
  have hp : p = 3 * m + s := (Nat.div_add_mod p 3).symm
  have hs : s ≤ 2 := by have := Nat.mod_lt p (by norm_num : 3 > 0); omega
  have hm0 : 2 ^ ℓ0 ≤ m := by
    have : 2 ^ (ℓ0 + 1) = 2 * 2 ^ ℓ0 := by rw [pow_succ']
    omega
  have hℓℓ0 : ℓ0 ≤ ℓ := Nat.le_log_of_pow_le (by norm_num) hm0
  have hℓ := hℓ0 ℓ hℓℓ0
  have hfin := SS_bound_finite p hℓ
  obtain ⟨hℓ12, hpoly⟩ := hℓ
  have hmpos : m ≠ 0 := by
    intro h0; have : (1 : ℕ) ≤ 2 ^ ℓ0 := Nat.one_le_two_pow; omega
  have hm2l : 2 ^ ℓ ≤ m := Nat.pow_log_le_self 2 hmpos
  have hml : m < 2 ^ (ℓ + 1) := Nat.lt_pow_succ_log_self (by norm_num) m
  have hm4 : p ≤ 4 * m := by
    have : 2 ≤ m := le_trans (by have := Nat.one_le_two_pow (n := ℓ); omega) hm2l
    omega
  -- real quantities
  set P : ℝ := (p : ℝ) with hPdef
  set M : ℝ := (m : ℝ) with hMdef
  have hP16 : (16 : ℝ) ≤ P := by rw [hPdef]; exact_mod_cast (by omega : 16 ≤ p)
  have hPpos : 0 < P := by linarith
  have hMpos : 0 < M := by rw [hMdef]; exact_mod_cast Nat.pos_of_ne_zero hmpos
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- (B1)
  have hB1 : P / 4 ≤ ((p - 1) / 2 : ℕ) := by
    have : p ≤ (p - 1) / 2 * 4 := by omega
    have : (p : ℝ) ≤ ((p - 1) / 2 : ℕ) * 4 := by exact_mod_cast this
    rw [hPdef]; linarith
  -- (B2)
  have hB2 : (2 : ℝ) ^ (P / 3) / 2 ≤ 2 ^ m := by
    have h1 : P / 3 ≤ (m : ℝ) + 1 := by
      have : (p : ℝ) ≤ 3 * m + 2 := by exact_mod_cast (by omega : p ≤ 3 * m + 2)
      rw [hPdef]; linarith
    have h2 : (2 : ℝ) ^ (P / 3) ≤ 2 ^ ((m : ℝ) + 1) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) h1
    rw [Real.rpow_add (by norm_num), Real.rpow_natCast, Real.rpow_one] at h2
    linarith
  -- (B3)
  have hB3 : P ^ alpha / 9 ≤ (3 / 2 : ℝ) ^ L := by
    have hlb : Real.logb 2 M < ℓ + 1 := by
      rw [Real.logb_lt_iff_lt_rpow (by norm_num) hMpos]
      have : M < (2 : ℝ) ^ (ℓ + 1) := by rw [hMdef]; exact_mod_cast hml
      rw [show ((ℓ : ℝ) + 1) = ((ℓ + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      exact this
    have hL12 : (7 : ℝ) * ℓ - 11 ≤ 12 * L := by
      have : 7 * ℓ ≤ 12 * L + 11 := by omega
      have : ((7 * ℓ : ℕ) : ℝ) ≤ ((12 * L + 11 : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this; linarith
    have hexp : 7 / 12 * Real.logb 2 M - 2 ≤ (L : ℝ) := by nlinarith
    have h1 : (3 / 2 : ℝ) ^ (7 / 12 * Real.logb 2 M - 2) ≤ (3 / 2 : ℝ) ^ L := by
      rw [← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
    rw [Real.rpow_sub (by norm_num), rpow_alpha_eq hMpos] at h1
    have h2 : (P / 4) ^ alpha ≤ M ^ alpha :=
      Real.rpow_le_rpow (by positivity) (by
        have : (p : ℝ) ≤ 4 * m := by exact_mod_cast hm4
        rw [hPdef, hMdef]; linarith) alpha_nonneg
    rw [Real.div_rpow hPpos.le (by norm_num)] at h2
    have h4 : (4 : ℝ) ^ alpha ≤ 4 := by
      have := Real.rpow_le_rpow_of_exponent_le (x := 4) (by norm_num) alpha_le_one
      rwa [Real.rpow_one] at this
    have h4pos : (0 : ℝ) < 4 ^ alpha := by positivity
    have h5 : P ^ alpha / 4 ≤ P ^ alpha / 4 ^ alpha :=
      div_le_div_of_nonneg_left (by positivity) h4pos h4
    have h6 : (3 / 2 : ℝ) ^ (2 : ℝ) = 9 / 4 := by norm_num
    rw [h6] at h1
    have : P ^ alpha / 9 = (P ^ alpha / 4) / (9 / 4) := by ring
    rw [this]
    calc P ^ alpha / 4 / (9 / 4) ≤ M ^ alpha / (9 / 4) := by
          gcongr; exact h5.trans h2
      _ ≤ _ := h1
  -- (B4)
  have hB4 : (16 : ℝ) * ((L + 1 : ℕ) : ℝ) * ((s + 2 + 2 * K : ℕ) : ℝ) ≤
      3712 * (Real.log P / Real.log 2) ^ 2 := by
    have h1 : (L + 1) * (s + 2 + 2 * K) ≤ 232 * ℓ ^ 2 := by
      have : L + 1 ≤ 2 * ℓ := by omega
      have : s + 2 + 2 * K ≤ 116 * ℓ := by omega
      calc (L + 1) * (s + 2 + 2 * K) ≤ (2 * ℓ) * (116 * ℓ) := Nat.mul_le_mul ‹_› ‹_›
        _ = 232 * ℓ ^ 2 := by ring
    have h2 : (ℓ : ℝ) ≤ Real.log P / Real.log 2 := by
      rw [Real.log_div_log, Real.le_logb_iff_rpow_le (by norm_num) hPpos, Real.rpow_natCast]
      have : 2 ^ ℓ ≤ p := hm2l.trans (Nat.div_le_self p 3)
      rw [hPdef]; exact_mod_cast this
    have h3 : ((L + 1 : ℕ) : ℝ) * ((s + 2 + 2 * K : ℕ) : ℝ) ≤ 232 * (ℓ : ℝ) ^ 2 := by
      have := (Nat.cast_le (α := ℝ)).2 h1
      push_cast at this ⊢; linarith
    have h4 : (ℓ : ℝ) ^ 2 ≤ (Real.log P / Real.log 2) ^ 2 :=
      pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
    nlinarith
  -- assemble
  have hSS0 : (0 : ℝ) ≤ #(SS p) := Nat.cast_nonneg _
  set D : ℝ := 16 * ((L + 1 : ℕ) : ℝ) * ((s + 2 + 2 * K : ℕ) : ℝ) with hDdef
  have hDpos : 0 < D := by rw [hDdef]; positivity
  have hfin' : ((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 / 2 : ℝ) ^ L ≤ D * #(SS p) := by
    have e : ((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 : ℝ) ^ L =
        (((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 / 2 : ℝ) ^ L) * 2 ^ L := by
      rw [div_pow, mul_div_assoc', div_mul_cancel₀ _ (by positivity)]
    rw [e] at hfin
    have e2 : D * #(SS p) * 2 ^ L = 16 * ((L + 1 : ℕ) : ℝ) * ((s + 2 + 2 * K : ℕ) : ℝ) *
        2 ^ L * #(SS p) := by rw [hDdef]; ring
    rw [← e2] at hfin
    exact le_of_mul_le_mul_right hfin (by positivity)
  have hN : P ^ (2 + alpha) * 2 ^ (P / 3) / 72 ≤ ((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 / 2 : ℝ) ^ L := by
    rw [Real.rpow_add hPpos]
    have hq : (0 : ℝ) ≤ P ^ alpha := by positivity
    have h2q : (0 : ℝ) ≤ 2 ^ (P / 3) := by positivity
    calc P ^ (2 : ℝ) * P ^ alpha * 2 ^ (P / 3) / 72 = (P / 4) * P * (2 ^ (P / 3) / 2) * (P ^ alpha / 9) := by
          rw [Real.rpow_two]; ring
      _ ≤ ((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 / 2 : ℝ) ^ L := by
          gcongr
  calc Real.log 2 ^ 2 / 267264 * P ^ (2 + alpha) / Real.log P ^ 2 * 2 ^ (P / 3)
      = (P ^ (2 + alpha) * 2 ^ (P / 3) / 72) / (3712 * (Real.log P / Real.log 2) ^ 2) := by
        field_simp; ring
    _ ≤ (((p - 1) / 2 : ℕ) * P * 2 ^ m * (3 / 2 : ℝ) ^ L) / D := by
        apply div_le_div₀ (by positivity) hN hDpos hB4
    _ ≤ #(SS p) := by rw [div_le_iff₀ hDpos]; linarith [hfin']

end Asymptotics

section Disproof

/-- **Green–Ruzsa's prediction is false.** There is no bound
`|SS(ℤ_p)| ≤ C p^2 2^(p/3)` valid for all sufficiently large primes `p`. -/
theorem green_ruzsa_prediction_false :
    ¬ ∃ C : ℝ, ∃ N : ℕ, ∀ (p : ℕ) [Fact p.Prime], N ≤ p →
      (#(SS p) : ℝ) ≤ C * (p : ℝ) ^ 2 * (2 : ℝ) ^ ((p : ℝ) / 3) := by
  rintro ⟨C, N, hC⟩
  obtain ⟨c, hc, N0, hlow⟩ := green_ruzsa_sumset_lower_bound
  have hapos : 0 < alpha := lt_trans (by norm_num) alpha_gt_third
  set δ : ℝ := c / (|C| + 1) with hδ
  have hδpos : 0 < δ := by positivity
  set ε : ℝ := min 1 δ / 2 with hε
  have hεpos : 0 < ε := by positivity
  have hε1 : ε ≤ 1 := by have := min_le_left 1 δ; linarith
  have hεδ : ε < δ := by have := min_le_right 1 δ; linarith
  have hlo := (isLittleO_log_rpow_atTop (r := alpha / 2) (by positivity)).bound hεpos
  obtain ⟨X, hX⟩ := Filter.eventually_atTop.1 hlo
  obtain ⟨p, hpge, hpp⟩ := Nat.exists_infinite_primes (max (max N N0) (max (⌈X⌉₊) 3))
  have : Fact p.Prime := ⟨hpp⟩
  have hpN : N ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hpge
  have hpN0 : N0 ≤ p := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hpge
  have hpX' : ⌈X⌉₊ ≤ p := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hpge
  have hpX : X ≤ (p : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hpX')
  have hp3 : (3 : ℝ) ≤ p := by
    exact_mod_cast le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hpge
  set P : ℝ := (p : ℝ) with hP
  have hPpos : 0 < P := by linarith
  have hlogP : 0 < Real.log P := Real.log_pos (by linarith)
  have hb := hX P hpX
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hlogP,
    abs_of_pos (Real.rpow_pos_of_pos hPpos _)] at hb
  have hsq : Real.log P ^ 2 ≤ ε ^ 2 * P ^ alpha := by
    have h2 : (P ^ (alpha / 2)) ^ 2 = P ^ alpha := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hPpos.le]; norm_num
    calc Real.log P ^ 2 ≤ (ε * P ^ (alpha / 2)) ^ 2 := pow_le_pow_left₀ hlogP.le hb 2
      _ = ε ^ 2 * P ^ alpha := by rw [mul_pow, h2]
  have h1 := (hlow p hpN0).trans (hC p hpN)
  have hq : 0 < P ^ alpha := Real.rpow_pos_of_pos hPpos _
  have h2p : 0 < (2 : ℝ) ^ (P / 3) := by positivity
  have hP2 : 0 < P ^ 2 := by positivity
  rw [Real.rpow_add hPpos, Real.rpow_two] at h1
  have h3 : c * P ^ alpha ≤ C * Real.log P ^ 2 := by
    have e : c * (P ^ 2 * P ^ alpha) / Real.log P ^ 2 * 2 ^ (P / 3) =
        (c * P ^ alpha) * (P ^ 2 * 2 ^ (P / 3)) / Real.log P ^ 2 := by ring
    rw [e, div_le_iff₀ (by positivity)] at h1
    have e2 : C * P ^ 2 * 2 ^ (P / 3) * Real.log P ^ 2 =
        (C * Real.log P ^ 2) * (P ^ 2 * 2 ^ (P / 3)) := by ring
    rw [e2] at h1
    exact le_of_mul_le_mul_right h1 (by positivity)
  have h4 : C * Real.log P ^ 2 ≤ (|C| + 1) * (ε ^ 2 * P ^ alpha) := by
    calc C * Real.log P ^ 2 ≤ |C| * Real.log P ^ 2 :=
          mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity)
      _ ≤ (|C| + 1) * (ε ^ 2 * P ^ alpha) := by
          apply mul_le_mul (by linarith) hsq (by positivity) (by positivity)
  have h5 : ε ^ 2 < δ := by nlinarith
  have h6 : (|C| + 1) * δ = c := by rw [hδ]; field_simp
  have h7 : (|C| + 1) * (ε ^ 2 * P ^ alpha) < c * P ^ alpha := by
    rw [← h6, ← mul_assoc]
    apply mul_lt_mul_of_pos_right _ hq
    exact mul_lt_mul_of_pos_left h5 (by positivity)
  linarith

end Disproof

end GreenRuzsaPrimeSumsets

