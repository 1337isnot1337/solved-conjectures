import Conjectures.RelayInitialSlope.ExponentMin
import Conjectures.RelayInitialSlope.TwoAuxConverse

/-!
# The primitive relay channel and its capacity

The destination sees `Y` through `W`, the relay sees `Z` through `V`, and the two observations are
independent given the input. The relay sends an index through a noiseless pipe after the block.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] {n M ℓ : ℕ}

/-- The primitive relay channel: independent observations through `W` and `V`. The relay has no
channel input. -/
def prim (W : X → Y → ℝ) (V : X → Z → ℝ) (x : X) (_ : Unit) (v : Y × Z) : ℝ := W x v.1 * V x v.2

/-- The rate `r` is achievable at pipe rate `R`: for every error level, all long enough block lengths
`n` have a code with at least `2 ^ (n r)` messages, a pipe alphabet of size at most `2 ^ (n R)` and
average error at most this level. -/
def Achievable (W : X → Y → ℝ) (V : X → Z → ℝ) (R r : ℝ) : Prop :=
  ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ∃ (M ℓ : ℕ) (c : RelayCode X Unit Y Z n M ℓ),
    (2 : ℝ) ^ (n * r) ≤ M ∧ (ℓ : ℝ) ≤ 2 ^ (n * R) ∧ 1 - ε ≤ c.success (prim W V)

/-- The average-error capacity in bits per use at pipe rate `R`. -/
noncomputable def capacity (W : X → Y → ℝ) (V : X → Z → ℝ) (R : ℝ) : ℝ :=
  sSup {r | Achievable W V R r}

/-- The joint law of input and output. -/
def ioLaw (P : X → ℝ) (W : X → Y → ℝ) (v : X × Y) : ℝ := P v.1 * W v.1 v.2

/-- The mutual information between input and output in bits. -/
noncomputable def mutInfo (P : X → ℝ) (W : X → Y → ℝ) : ℝ := MI (ioLaw P W) Prod.fst Prod.snd

/-- The input law `P` achieves the capacity of `W`. -/
def CapacityAchieving (W : X → Y → ℝ) (P : X → ℝ) : Prop :=
  IsLaw P ∧ ∀ P', IsLaw P' → mutInfo P' W ≤ mutInfo P W

variable {W : X → Y → ℝ} {V : X → Z → ℝ}

lemma prim_isRelayChannel (hW : IsChannel W) (hV : IsChannel V) : IsRelayChannel (prim W V) :=
  fun x _ => ⟨fun v => mul_nonneg ((hW x).nonneg _) ((hV x).nonneg _), by
    rw [Fintype.sum_prod_type]
    simp only [prim, ← mul_sum, (hV x).sum_one, mul_one]
    exact (hW x).sum_one⟩

lemma ioLaw_isLaw {P : X → ℝ} (hP : IsLaw P) (hW : IsChannel W) : IsLaw (ioLaw P W) where
  nonneg v := mul_nonneg (hP.nonneg _) ((hW _).nonneg _)
  sum_one := by
    rw [Fintype.sum_prod_type]
    simp only [ioLaw, ← mul_sum, (hW _).sum_one, mul_one]
    exact hP.sum_one

/-- There is a capacity-achieving input law. -/
theorem exists_capacityAchieving [Nonempty X] (W : X → Y → ℝ) : ∃ P, CapacityAchieving W P := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hne : {P : X → ℝ | IsLaw P}.Nonempty := ⟨fun x => if x = x₀ then 1 else 0,
    fun x => by split_ifs <;> norm_num, by simp⟩
  have hc : Continuous fun P : X → ℝ => mutInfo P W := by
    have h1 : Continuous fun P : X → ℝ => ioLaw P W :=
      continuous_pi fun v => (continuous_apply v.1).mul continuous_const
    unfold mutInfo MI
    exact (((continuous_H _).comp h1).add ((continuous_H _).comp h1)).sub ((continuous_H _).comp h1)
  obtain ⟨P, hP, h⟩ := isCompact_laws.exists_isMaxOn hne hc.continuousOn
  exact ⟨P, hP, fun P' hP' => isMaxOn_iff.1 h P' hP'⟩

lemma exponent_mono [Nonempty X] {A : Type*} [Fintype A] [Nonempty A] {K : X → A → Y × Z → ℝ}
    (hK : IsRelayChannel K) {r r' : ℝ} (h : r ≤ r') (R : ℝ) : exponent K r R ≤ exponent K r' R := by
  obtain ⟨-, Q, hQ, he⟩ := exponent_isLeast hK r' R
  refine ((exponent_isLeast hK r R).1.2 ⟨_, Q, hQ, rfl⟩).trans (le_trans ?_ he.le)
  unfold lawObj
  gcongr

/-- No rate above the threshold is achievable. -/
theorem Achievable.le_threshold [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R r : ℝ}
    (h : Achievable W V R r) : r ≤ threshold (prim W V) R := by
  have hK := prim_isRelayChannel hW hV
  by_contra hr
  push Not at hr
  have hE := (exponent_pos_iff hK r R).2 hr
  set E := exponent (prim W V) r R
  obtain ⟨N, hN⟩ := h (1 / 2) (by norm_num)
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / E)
  obtain ⟨n, hnN, hnm⟩ : ∃ n, N ≤ n ∧ m + 1 ≤ n := ⟨_, le_max_left _ _, le_max_right _ _⟩
  obtain ⟨M, ℓ, c, h1, h2, h3⟩ := hN n hnN
  have hn : 0 < n := by omega
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hM' : (0 : ℝ) < M := (Real.rpow_pos_of_pos (by norm_num) _).trans_le h1
  have h4 := success_le hK c hn (by exact_mod_cast hM') h2
  have h5 : E ≤ exponent (prim W V) (Real.logb 2 M / n) R := exponent_mono hK (by
    rw [le_div_iff₀' hn']
    exact (Real.le_logb_iff_rpow_le (by norm_num) hM').2 h1) R
  have h6 : 1 < n * E := by
    have : (m : ℝ) ≤ n := by exact_mod_cast (by omega : m ≤ n)
    rw [div_lt_iff₀ hE] at hm
    nlinarith
  have h7 : (2 : ℝ) ^ (-(n * exponent (prim W V) (Real.logb 2 M / n) R)) < 2 ^ (-1 : ℝ) :=
    Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by nlinarith)
  rw [Real.rpow_neg_one] at h7
  linarith

lemma achievable_zero [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R : ℝ} (hR : 0 ≤ R) :
    Achievable W V R 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  have hY : Nonempty Y := by
    obtain ⟨y, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := W x₀)
      (by rw [(hW x₀).sum_one]; exact one_ne_zero)
    exact ⟨y⟩
  have hZ : Nonempty Z := by
    obtain ⟨y, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := V x₀)
      (by rw [(hV x₀).sum_one]; exact one_ne_zero)
    exact ⟨y⟩
  intro ε hε
  refine ⟨0, fun n _ => ⟨1, 1, ⟨fun _ _ => x₀, fun _ _ => (), fun _ => 0, fun _ _ => 0⟩, by simp,
    ?_, ?_⟩⟩
  · simpa using Real.one_le_rpow (x := 2) (by norm_num) (by positivity)
  · refine (sub_le_self _ hε.le).trans_eq ?_
    rw [← (RelayCode.joint_isLaw (prim_isRelayChannel hW hV) _ Nat.one_pos).sum_one]
    exact sum_congr rfl fun ω _ => (ite_eq_left (Subsingleton.elim _ _)).symm

lemma bddAbove_achievable [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) (R : ℝ) :
    BddAbove {r | Achievable W V R r} := ⟨_, fun _ h => h.le_threshold hW hV⟩

lemma Achievable.le_capacity [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R r : ℝ}
    (h : Achievable W V R r) : r ≤ capacity W V R := le_csSup (bddAbove_achievable hW hV R) h

/-- The capacity is at most the one-auxiliary threshold. -/
theorem capacity_le_threshold [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R : ℝ}
    (hR : 0 ≤ R) : capacity W V R ≤ threshold (prim W V) R :=
  csSup_le ⟨0, achievable_zero hW hV hR⟩ fun _ h => h.le_threshold hW hV

lemma Achievable.mono {R R' r r' : ℝ} (h : Achievable W V R r) (hR : R ≤ R') (hr : r' ≤ r) :
    Achievable W V R' r' := fun ε hε => by
  obtain ⟨N, hN⟩ := h ε hε
  refine ⟨N, fun n hn => ?_⟩
  obtain ⟨M, ℓ, c, h1, h2, h3⟩ := hN n hn
  have hn' : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  exact ⟨M, ℓ, c, le_trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hr hn')) h1, h2.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (mul_le_mul_of_nonneg_left hR hn')), h3⟩

/-! ### The single-letter expressions for conditionally independent observations -/

section letter
variable {Ω 𝒰 : Type*} [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {a : Ω → Unit} {y : Ω → Y} {z : Ω → Z}
  {u : Ω → 𝒰}

/-- The single-letter consequences of the channel law and of the Markov condition. -/
structure Letter (W : X → Y → ℝ) (V : X → Z → ℝ) (p : Ω → ℝ) (x : Ω → X) (y : Ω → Y) (z : Ω → Z)
    (u : Ω → 𝒰) : Prop where
  law : IsLaw p
  joint : ∀ x₀ y₀ z₀, push p (x ⋈ y ⋈ z) (x₀, y₀, z₀) = push p x x₀ * (W x₀ y₀ * V x₀ z₀)
  markov : Hc p y (x ⋈ z ⋈ u) = Hc p y x

variable (hW : IsChannel W) (hV : IsChannel V)
include hW hV

lemma Letter.xy (h : Letter W V p x y z u) : push p (x ⋈ y) = ioLaw (push p x) W := by
  funext v
  have e : push p (x ⋈ y) v = ∑ z₀, push p (x ⋈ y ⋈ z) (v.1, v.2, z₀) := by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : x ω = v.1 ∧ y ω = v.2
    · simp [pr, h1, Prod.ext_iff]
    · have h2 : ∀ z₀, ¬ (x ω = v.1 ∧ y ω = v.2 ∧ z ω = z₀) := fun z₀ h => h1 ⟨h.1, h.2.1⟩
      simp [pr, Prod.ext_iff, h1, h2]
  rw [e]
  simp only [h.joint, ← mul_sum, (hV _).sum_one, mul_one, ioLaw]

lemma Letter.xz (h : Letter W V p x y z u) : push p (x ⋈ z) = ioLaw (push p x) V := by
  funext v
  have e : push p (x ⋈ z) v = ∑ y₀, push p (x ⋈ y ⋈ z) (v.1, y₀, v.2) := by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    by_cases h1 : x ω = v.1 ∧ z ω = v.2
    · simp [pr, h1, Prod.ext_iff]
    · have h2 : ∀ y₀, ¬ (x ω = v.1 ∧ y ω = y₀ ∧ z ω = v.2) := fun z₀ h => h1 ⟨h.1, h.2.2⟩
      simp [pr, Prod.ext_iff, h1, h2]
  rw [e]
  simp only [h.joint, ← mul_sum, ← sum_mul, (hW _).sum_one, one_mul, ioLaw]

lemma Letter.mutInfo_eq (h : Letter W V p x y z u) : MI p x y = mutInfo (push p x) W := by
  have h1 := MI_lift (F := x ⋈ y) (h.xy hW hV) Prod.fst Prod.snd
  exact h1

lemma Letter.ofChannel (hp : IsLaw p) (hK : HasChannel (prim W V) p x a y z)
    (hL : Lq p x a y z u = 0) : Letter W V p x y z u := by
  have hj : ∀ x₀ y₀ z₀, push p (x ⋈ y ⋈ z) (x₀, y₀, z₀) = push p x x₀ * (W x₀ y₀ * V x₀ z₀) := by
    intro x₀ y₀ z₀
    have h1 := hK x₀ () y₀ z₀
    have e1 : push p (x ⋈ a ⋈ y ⋈ z) (x₀, (), y₀, z₀) = push p (x ⋈ y ⋈ z) (x₀, y₀, z₀) := by
      unfold push; simp [pr, Prod.ext_iff]
    have e2 : push p (x ⋈ a) (x₀, ()) = push p x x₀ := by
      unfold push; simp [pr, Prod.ext_iff]
    rw [e1, e2] at h1; exact h1
  refine ⟨hp, hj, ?_⟩
  -- the destination letter is independent of the relay letter given the input
  have h2 : Hc p y (x ⋈ z) = Hc p y x := by
    have c1 : Hc p y (x ⋈ z) = -∑ ω, p ω * Real.logb 2 (W (x ω) (y ω)) := by
      refine Hc_eq_cross hp _ fun ω hω => ?_
      have e1 : mass p (y ⋈ x ⋈ z) ω = push p (x ⋈ y ⋈ z) (x ω, y ω, z ω) := by
        rw [show (x ω, y ω, z ω) = (x ⋈ y ⋈ z) ω from rfl, ← mass_eq_push]
        exact congrFun (mass_congr _ fun _ _ => by simp only [pr_apply, Prod.mk.injEq]; tauto) _
      have e2 : mass p (x ⋈ z) ω = ∑ y₀, push p (x ⋈ y ⋈ z) (x ω, y₀, z ω) := by
        unfold push mass
        rw [sum_comm]
        refine sum_congr rfl fun ω' _ => ?_
        by_cases h1 : x ω' = x ω ∧ z ω' = z ω
        · simp [pr, h1, Prod.ext_iff]
        · have h2 : ∀ y₀, ¬ (x ω' = x ω ∧ y ω' = y₀ ∧ z ω' = z ω) := fun z₀ h => h1 ⟨h.1, h.2.2⟩
          simp [pr, Prod.ext_iff, h1, h2]
      rw [e1, e2]
      simp only [hj, ← mul_sum, ← sum_mul, (hW _).sum_one]; ring
    have c2 : Hc p y x = -∑ ω, p ω * Real.logb 2 (W (x ω) (y ω)) := by
      refine Hc_eq_cross hp _ fun ω hω => ?_
      have e1 : mass p (y ⋈ x) ω = ∑ z₀, push p (x ⋈ y ⋈ z) (x ω, y ω, z₀) := by
        unfold push mass
        rw [sum_comm]
        refine sum_congr rfl fun ω' _ => ?_
        by_cases h1 : y ω' = y ω ∧ x ω' = x ω
        · simp [pr, h1, Prod.ext_iff]
        · have h2 : ∀ z₀, ¬ (x ω' = x ω ∧ y ω' = y ω ∧ z ω' = z₀) := fun z₀ h => h1 ⟨h.2.1, h.1⟩
          simp [pr, Prod.ext_iff, h1, h2]
      rw [e1]
      simp only [hj, ← mul_sum, (hV _).sum_one, mul_one]; rfl
    rw [c1, c2]
  have h3 : Lq p x a y z u = Hc p y (x ⋈ z) - Hc p y (x ⋈ z ⋈ u) := by
    unfold Lq MIc Hc
    have e1 : H p (u ⋈ y ⋈ x ⋈ a ⋈ z) = H p (y ⋈ x ⋈ z ⋈ u) := by hc
    have e2 : H p (u ⋈ x ⋈ a ⋈ z) = H p (x ⋈ z ⋈ u) := by hc
    have e3 : H p (y ⋈ x ⋈ a ⋈ z) = H p (y ⋈ x ⋈ z) := by hc
    have e4 : H p (x ⋈ a ⋈ z) = H p (x ⋈ z) := by hc
    rw [e1, e2, e3, e4]; ring
  linarith

/-- The expression `B` is `I(X; Y) - I(U; Z ∣ X)`. -/
lemma Letter.Bq_eq (h : Letter W V p x y z u) :
    Bq p x a y z u = MI p x y - MIc p u z x := by
  have h1 := h.markov
  have h2 : Hc p y (x ⋈ u) = Hc p y x := le_antisymm
    (Hc_anti h.law _ fun _ _ e => (Prod.ext_iff.1 e).1) (h1.symm.le.trans
      (Hc_anti h.law _ fun _ _ e => by simp only [pr_apply, Prod.mk.injEq] at e ⊢; tauto))
  have h3 : Hc p y (x ⋈ z) = Hc p y x := le_antisymm
    (Hc_anti h.law _ fun _ _ e => (Prod.ext_iff.1 e).1) (h1.symm.le.trans
      (Hc_anti h.law _ fun _ _ e => by simp only [pr_apply, Prod.mk.injEq] at e ⊢; tauto))
  unfold Bq MI MIc
  unfold Hc at *
  have e1 : H p (u ⋈ x ⋈ a ⋈ y) = H p (y ⋈ x ⋈ u) := by hc
  have e2 : H p (x ⋈ a ⋈ y) = H p (y ⋈ x) := by hc
  have e3 : H p (u ⋈ z ⋈ x ⋈ a ⋈ y) = H p (y ⋈ x ⋈ z ⋈ u) := by hc
  have e4 : H p (z ⋈ x ⋈ a ⋈ y) = H p (y ⋈ x ⋈ z) := by hc
  have e5 : H p (x ⋈ a) = H p x := by hc
  have e6 : H p ((x ⋈ a) ⋈ y) = H p (x ⋈ y) := by hc
  have e7 : H p (u ⋈ x) = H p (x ⋈ u) := by hc
  have e8 : H p (u ⋈ z ⋈ x) = H p (x ⋈ z ⋈ u) := by hc
  have e9 : H p (z ⋈ x) = H p (x ⋈ z) := by hc
  rw [e1, e2, e3, e4, e5, e6, e7, e8, e9]; linarith

/-- The expression `F` is `I(X; Y) + I(U; Z) - I(U; Y) - I(U; Z ∣ X)`. -/
lemma Letter.Fq_eq (h : Letter W V p x y z u) :
    Fq p x a y z u = MI p x y + dq p y z u - MIc p u z x := by
  have h1 := h.Bq_eq hW hV (a := a)
  have h2 := Fq_eq_Bq p x a y z u
  have h3 : dq p y z (u ⋈ a) = dq p y z u := by
    unfold dq MI
    have e1 : H p (u ⋈ a) = H p u := by hc
    have e2 : H p ((u ⋈ a) ⋈ z) = H p (u ⋈ z) := by hc
    have e3 : H p ((u ⋈ a) ⋈ y) = H p (u ⋈ y) := by hc
    rw [e1, e2, e3]
  have h4 : MI p a z = 0 := by
    unfold MI
    have e1 : H p a = 0 := H_const h.law fun _ _ => rfl
    have e2 : H p (a ⋈ z) = H p z := by hc
    rw [e1, e2]; ring
  rw [h2, h1, h3, h4]; ring

end letter

lemma Letter.ofDK {Ω 𝒰 : Type*} [Fintype Ω] {p : Ω → ℝ} {x : Ω → X} {a : Ω → Unit} {y : Ω → Y}
    {z : Ω → Z} {u : Ω → 𝒰} (hW : IsChannel W) (hV : IsChannel V) (hp : IsLaw p)
    (hpos : ∀ w, 0 < p w → 0 < prim W V (x w) (a w) (y w, z w))
    (h1 : DK p (prim W V) x a y z = 0) (h2 : Lq p x a y z u = 0) : Letter W V p x y z u := by
  refine Letter.ofChannel hW hV (a := a) hp ?_ h2
  refine hasChannel_of_cross hp (prim_isRelayChannel hW hV) hpos ?_
  have h4 := DK_eq hp hpos
  rw [h1] at h4
  linarith

lemma letter_of_feas (hW : IsChannel W) (hV : IsChannel V) {k : ℕ}
    (Q : (X × Unit × Y × Z) × Fin k → ℝ) (hQ : Q ∈ Feas (prim W V) k) (h1 : lawD (prim W V) Q = 0)
    (h2 : lawL Q = 0) :
    Letter W V Q (fun w => w.1.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd := by
  have hp : IsLaw Q := hQ.1
  have hpos := Feas.pos (prim_isRelayChannel hW hV) hQ
  have h1' : DK Q (prim W V) (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1)
    (fun v => v.1.2.2.2) = 0 := h1
  have h2' : Lq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2)
    Prod.snd = 0 := h2
  have h := Letter.ofDK hW hV hp hpos h1' h2'
  exact h

/-- A bound on the single-letter expressions bounds the threshold. -/
lemma threshold_le [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {R v : ℝ}
    (h : ∀ (k : ℕ) (Q : (X × Unit × Y × Z) × Fin k → ℝ),
      Letter W V Q (fun w => w.1.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2) Prod.snd →
      min (lawF Q) (lawB Q + R) ≤ v) : threshold (prim W V) R ≤ v := by
  refine csSup_le ⟨_, (threshold_isGreatest (prim_isRelayChannel hW hV) R).1.1⟩ ?_
  rintro _ ⟨k, Q, hQ, h1, h2, rfl⟩
  exact h k Q (letter_of_feas hW hV Q hQ h1 h2)

/-- The cut-set bound `C(R) ≤ C + R`. -/
theorem capacity_le_add [Nonempty X] (hW : IsChannel W) (hV : IsChannel V) {P : X → ℝ}
    (hP : CapacityAchieving W P) {R : ℝ} (hR : 0 ≤ R) : capacity W V R ≤ mutInfo P W + R := by
  refine (capacity_le_threshold hW hV hR).trans (threshold_le hW hV fun k Q hQ => ?_)
  refine (min_le_right _ _).trans ?_
  have h1 := hQ.Bq_eq hW hV (a := fun w => w.1.2.1)
  have h2 := MIc_nonneg hQ.law Prod.snd (fun w => w.1.2.2.2) (fun w => w.1.1)
  have h3 := hP.2 _ (push_isLaw hQ.law fun w => w.1.1)
  rw [← hQ.mutInfo_eq hW hV] at h3
  unfold lawB
  linarith

end RelayInitialSlope
