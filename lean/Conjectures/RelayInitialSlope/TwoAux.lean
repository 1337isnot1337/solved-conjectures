import Conjectures.RelayInitialSlope.TwoAuxEntropy
import Conjectures.RelayInitialSlope.Reduction

/-!
# The bound with both relay auxiliaries

`twoAux K` is the supremum of `min {G(U), F(V), B(V)}` over finite auxiliaries with the stated Markov
conditions and the matching constraint `d(U) = d(V, A)`. Two independent erasures turn an
approximately matched pair into an exactly matched one.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] {n : ℕ}
  {K : X → A → Y × Z → ℝ}

/-- The observations have the conditional law `K` given the inputs. -/
def HasChannel {Ω : Type*} [Fintype Ω] (K : X → A → Y × Z → ℝ) (p : Ω → ℝ) (x : Ω → X) (a : Ω → A)
    (y : Ω → Y) (z : Ω → Z) : Prop :=
  ∀ x₀ a₀ y₀ z₀, push p (x ⋈ a ⋈ y ⋈ z) (x₀, a₀, y₀, z₀) =
    push p (x ⋈ a) (x₀, a₀) * K x₀ a₀ (y₀, z₀)

/-- The requirements on a pair of auxiliaries: both respect `(X, A, Z) → Y`, the first one is
independent of `(Y, Z)` given `(X, A)` when there is no self-interference, and the two differences
match. -/
structure Admissible {Ω σ τ : Type*} [Fintype Ω] (K : X → A → Y × Z → ℝ) (p : Ω → ℝ) (x : Ω → X)
    (a : Ω → A) (y : Ω → Y) (z : Ω → Z) (u : Ω → σ) (v : Ω → τ) : Prop where
  law : IsLaw p
  channel : HasChannel K p x a y z
  markovV : MIc p v y (x ⋈ a ⋈ z) = 0
  markovU : MIc p u y (x ⋈ a ⋈ z) = 0
  strong : NoSelfInterference K → MIc p u (y ⋈ z) (x ⋈ a) = 0
  matched : dq p y z u = dq p y z (v ⋈ a)

/-- The rate of a pair of auxiliaries. -/
noncomputable def twoRate {Ω σ τ : Type*} [Fintype Ω] (p : Ω → ℝ) (x : Ω → X)
    (a : Ω → A) (y : Ω → Y) (z : Ω → Z) (u : Ω → σ) (v : Ω → τ) : ℝ :=
  min (Gq p x a y z u) (min (Fq p x a y z v) (Bq p x a y z v))

/-- The values of `min {G(U), F(V), B(V)}` over joint laws of `(X, A, Y, Z, U, V)`. -/
def twoAuxValues (K : X → A → Y × Z → ℝ) : Set ℝ :=
  {r | ∃ k k', ∃ Q : (X × A × Y × Z) × Fin k × Fin k' → ℝ,
    Admissible K Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
      (fun w => w.2.1) (fun w => w.2.2) ∧
    twoRate Q (fun w => w.1.1) (fun w => w.1.2.1) (fun w => w.1.2.2.1) (fun w => w.1.2.2.2)
      (fun w => w.2.1) (fun w => w.2.2) = r}

/-- The two-auxiliary bound `T` of El Gamal, Gohari and Nair, with the Markov constraint kept under
self-interference. -/
noncomputable def twoAux (K : X → A → Y × Z → ℝ) : ℝ := sSup (twoAuxValues K)

section general
variable {Ω Ω₁ σ τ : Type*} [Fintype Ω] [Fintype Ω₁] {p : Ω → ℝ}
  {x : Ω → X} {a : Ω → A} {y : Ω → Y} {z : Ω → Z}

lemma MIc_comm {α β γ : Type*} (p : Ω → ℝ) (f : Ω → α) (g : Ω → β) (h : Ω → γ) :
    MIc p f g h = MIc p g f h := by
  unfold MIc Hc
  have e1 : H p (f ⋈ g ⋈ h) = H p (g ⋈ f ⋈ h) := by hc
  rw [e1]; ring

lemma hasChannel_of_cross (hp : IsLaw p) (hc : IsRelayChannel K)
    (hK : ∀ ω, 0 < p ω → 0 < K (x ω) (a ω) (y ω, z ω))
    (h : -∑ ω, p ω * Real.logb 2 (K (x ω) (a ω) (y ω, z ω)) ≤ Hc p (y ⋈ z) (x ⋈ a)) :
    HasChannel K p x a y z := by
  intro x₀ a₀
  have key : ∀ yz ∈ (univ : Finset (Y × Z)),
      push p (x ⋈ a ⋈ y ⋈ z) (x₀, a₀, yz.1, yz.2) ≤ push p (x ⋈ a) (x₀, a₀) * K x₀ a₀ yz := by
    intro yz _
    have h0 := (push_isLaw hp (x ⋈ a ⋈ y ⋈ z)).nonneg (x₀, a₀, yz.1, yz.2)
    rcases h0.eq_or_lt with h0 | h0
    · rw [← h0]; exact mul_nonneg ((push_isLaw hp _).nonneg _) ((hc _ _).nonneg _)
    obtain ⟨ω, -, h5⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
    have h6 : (x ⋈ a ⋈ y ⋈ z) ω = (x₀, a₀, yz.1, yz.2) := by
      by_contra h; exact h5 (ite_eq_right h)
    rw [ite_eq_left h6] at h5
    have hω : 0 < p ω := (hp.nonneg _).lt_of_ne h5.symm
    have := mass_eq_of_cross hp (f := y ⋈ z) (g := x ⋈ a) (fun yz xa => K xa.1 xa.2 yz)
      (fun yz xa => (hc _ _).nonneg _) (fun xa t => (hc _ _).sum_le t) hK h hω
    have e : mass p ((y ⋈ z) ⋈ x ⋈ a) ω = push p (x ⋈ a ⋈ y ⋈ z) (x₀, a₀, yz.1, yz.2) := by
      rw [← h6, ← mass_eq_push]
      refine congrFun (mass_congr _ fun _ _ => ?_) _
      simp only [pr_apply, Prod.mk.injEq]; tauto
    simp only [pr_apply, Prod.mk.injEq] at h6
    obtain ⟨rfl, rfl, h7, h8⟩ := h6
    rw [← e, this]
    have e2 : ((y ⋈ z) ω) = yz := Prod.ext h7 h8
    rw [e2]; rfl
  have hsum : ∑ yz : Y × Z, push p (x ⋈ a ⋈ y ⋈ z) (x₀, a₀, yz.1, yz.2) = push p (x ⋈ a) (x₀, a₀) := by
    unfold push
    rw [sum_comm]
    refine sum_congr rfl fun ω _ => ?_
    simp only [pr_apply, Prod.mk.injEq]
    by_cases h1 : x ω = x₀ ∧ a ω = a₀
    · rw [sum_eq_single (y ω, z ω)]
      · simp [h1]
      · intro b _ hb
        refine ite_eq_right fun h => hb (Prod.ext h.2.2.1.symm h.2.2.2.symm)
      · simp
    · rw [ite_eq_right h1]
      exact sum_eq_zero fun b _ => ite_eq_right fun h => h1 ⟨h.1, h.2.1⟩
  intro y₀ z₀
  refine (eq_of_sum_le key ?_ (mem_univ (y₀, z₀))).symm
  rw [hsum, ← mul_sum, (hc _ _).sum_one, mul_one]

lemma H_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) {α : Type*} (f : Ω → α) :
    H p₁ (fun ω => f (F ω)) = H p f := by rw [← h, H_push]; rfl

lemma Hc_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) {α β : Type*} (f : Ω → α) (g : Ω → β) :
    Hc p₁ (fun ω => f (F ω)) (fun ω => g (F ω)) = Hc p f g := by
  unfold Hc; rw [← H_lift h, ← H_lift h]; rfl

/-- Replace `s` by `a` when the coin shows `false`. -/
def erase (s : Ω → σ) (a : Ω → A) (w : Ω × Bool) : σ ⊕ A :=
  if w.2 then Sum.inl (s w.1) else Sum.inr (a w.1)

/-- A coin with probability `θ` of `true`. -/
noncomputable def coin (θ : ℝ) (b : Bool) : ℝ := if b then θ else 1 - θ

lemma coin_isLaw {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) : IsLaw (coin θ) :=
  ⟨fun b => by cases b <;> simp [coin, h0, h1], by simp [coin]⟩

lemma erase_reveals {s : Ω → σ} {a : Ω → A} {w w' : Ω × Bool} (h : erase s a w = erase s a w') :
    w.2 = w'.2 := by
  unfold erase at h
  cases h1 : w.2 <;> cases h2 : w'.2 <;> simp [h1, h2] at h ⊢

lemma Hc_erase (hp : IsLaw p) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) {α β γ δ : Type*} (f : Ω → α)
    (g : Ω × Bool → β) (hg : ∀ w w', g w = g w' → w.2 = w'.2) (g₁ : Ω → γ) (g₀ : Ω → δ)
    (e1 : ∀ ω ω', g (ω, true) = g (ω', true) ↔ g₁ ω = g₁ ω')
    (e0 : ∀ ω ω', g (ω, false) = g (ω', false) ↔ g₀ ω = g₀ ω') :
    Hc (mixLaw (coin θ) fun _ => p) (fun w => f w.1) g = θ * Hc p f g₁ + (1 - θ) * Hc p f g₀ := by
  rw [Hc_mixLaw_gen (coin_isLaw h0 h1) (fun _ => hp) _ _ hg, Fintype.sum_bool]
  have h2 : Hc p (fun b => f b) (fun b => g (b, true)) = Hc p f g₁ := by
    unfold Hc; congr 1 <;> refine H_congr _ fun ω ω' => ?_ <;> simp [pr, e1]
  have h3 : Hc p (fun b => f b) (fun b => g (b, false)) = Hc p f g₀ := by
    unfold Hc; congr 1 <;> refine H_congr _ fun ω ω' => ?_ <;> simp [pr, e0]
  rw [h2, h3]; rfl

lemma push_coin {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    push (mixLaw (coin θ) fun _ => p) Prod.fst = p := by
  funext b
  rw [push_mixLaw, ← sum_mul, (coin_isLaw h0 h1).sum_one, one_mul]

/-- The effect of an erasure on all expressions. -/
lemma erase_effect (hp : IsLaw p) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (s : Ω → σ) :
    ∃ p₁ : Ω × Bool → ℝ, IsLaw p₁ ∧ push p₁ Prod.fst = p ∧
      Gq p x a y z s ≤ Gq p₁ (fun w => x w.1) (fun w => a w.1) (fun w => y w.1) (fun w => z w.1)
        (erase s a) ∧
      Bq p x a y z s ≤ Bq p₁ (fun w => x w.1) (fun w => a w.1) (fun w => y w.1) (fun w => z w.1)
        (erase s a) ∧
      dq p₁ (fun w => y w.1) (fun w => z w.1) (erase s a) = θ * dq p y z s + (1 - θ) * dq p y z a ∧
      dq p₁ (fun w => y w.1) (fun w => z w.1) (erase s a ⋈ fun w => a w.1) =
        θ * dq p y z (s ⋈ a) + (1 - θ) * dq p y z a ∧
      (MIc p s y (x ⋈ a ⋈ z) = 0 → MIc p₁ (erase s a) (fun w => y w.1)
        ((fun w => x w.1) ⋈ (fun w => a w.1) ⋈ (fun w => z w.1)) = 0) ∧
      (MIc p s (y ⋈ z) (x ⋈ a) = 0 → MIc p₁ (erase s a) ((fun w => y w.1) ⋈ (fun w => z w.1))
        ((fun w => x w.1) ⋈ (fun w => a w.1)) = 0) := by
  have hl := push_coin (p := p) h0 h1
  have hp₁ : IsLaw (mixLaw (coin θ) fun _ => p) := mixLaw_isLaw (coin_isLaw h0 h1) fun _ => hp
  refine ⟨mixLaw (coin θ) fun _ => p, hp₁, hl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Gq_eq, Gq_eq]
    have e1 := Hc_lift hl z a
    have e2 := Hc_lift hl (y ⋈ z) (x ⋈ a)
    have e3 := Hc_erase hp h0 h1 y ((fun w => a w.1) ⋈ (fun w => z w.1) ⋈ erase s a)
      (fun w w' e => erase_reveals (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2) (a ⋈ z ⋈ s) (a ⋈ z)
      (fun _ _ => by simp [erase]) (fun _ _ => by simp [erase]; tauto)
    have e6 : Hc p y (a ⋈ z ⋈ s) ≤ Hc p y (a ⋈ z) := Hc_anti hp _ fun _ _ h => by
      simp only [pr_apply, Prod.mk.injEq] at h ⊢; tauto
    rw [e3]
    change _ ≤ Hc (mixLaw (coin θ) fun _ => p) (fun w => z w.1) (fun w => a w.1) + _ -
      Hc (mixLaw (coin θ) fun _ => p) (fun w => (y ⋈ z) w.1) (fun w => (x ⋈ a) w.1)
    rw [e1, e2]; nlinarith
  · rw [Bq_eq, Bq_eq]
    have e1 := H_lift hl y
    have e2 := Hc_lift hl (y ⋈ z) (x ⋈ a)
    have e3 := Hc_erase hp h0 h1 z
      ((fun w => x w.1) ⋈ (fun w => a w.1) ⋈ (fun w => y w.1) ⋈ erase s a)
      (fun w w' e => erase_reveals (Prod.ext_iff.1 (Prod.ext_iff.1 (Prod.ext_iff.1 e).2).2).2)
      (x ⋈ a ⋈ y ⋈ s) (x ⋈ a ⋈ y)
      (fun _ _ => by simp [erase]) (fun _ _ => by simp [erase]; tauto)
    have e6 : Hc p z (x ⋈ a ⋈ y ⋈ s) ≤ Hc p z (x ⋈ a ⋈ y) := Hc_anti hp _ fun _ _ h => by
      simp only [pr_apply, Prod.mk.injEq] at h ⊢; tauto
    rw [e3, e1]
    change _ ≤ _ - Hc (mixLaw (coin θ) fun _ => p) (fun w => (y ⋈ z) w.1) (fun w => (x ⋈ a) w.1)
    rw [e2]; nlinarith
  · rw [dq_eq, dq_eq, dq_eq, H_lift hl, H_lift hl,
      Hc_erase hp h0 h1 z (erase s a) (fun _ _ => erase_reveals) s a (fun _ _ => by simp [erase])
        (fun _ _ => by simp [erase]),
      Hc_erase hp h0 h1 y (erase s a) (fun _ _ => erase_reveals) s a (fun _ _ => by simp [erase])
        (fun _ _ => by simp [erase])]
    ring
  · rw [dq_eq, dq_eq, dq_eq, H_lift hl, H_lift hl,
      Hc_erase hp h0 h1 z (erase s a ⋈ fun w => a w.1)
        (fun _ _ e => erase_reveals (Prod.ext_iff.1 e).1) (s ⋈ a) a (fun _ _ => by simp [erase])
        (fun _ _ => by simp [erase]),
      Hc_erase hp h0 h1 y (erase s a ⋈ fun w => a w.1)
        (fun _ _ e => erase_reveals (Prod.ext_iff.1 e).1) (s ⋈ a) a (fun _ _ => by simp [erase])
        (fun _ _ => by simp [erase])]
    ring
  · intro h
    rw [MIc_comm] at h ⊢
    unfold MIc at h ⊢
    rw [Hc_erase hp h0 h1 y (erase s a ⋈ (fun w => x w.1) ⋈ (fun w => a w.1) ⋈ fun w => z w.1)
      (fun _ _ e => erase_reveals (Prod.ext_iff.1 e).1) (s ⋈ x ⋈ a ⋈ z) (x ⋈ a ⋈ z)
      (fun _ _ => by simp [erase]) (fun _ _ => by simp [erase]; tauto)]
    change Hc (mixLaw (coin θ) fun _ => p) (fun w => y w.1) (fun w => (x ⋈ a ⋈ z) w.1) - _ = 0
    rw [Hc_lift hl]
    linear_combination θ * h
  · intro h
    rw [MIc_comm] at h ⊢
    unfold MIc at h ⊢
    have := Hc_erase hp h0 h1 (y ⋈ z) (erase s a ⋈ (fun w => x w.1) ⋈ (fun w => a w.1))
      (fun _ _ e => erase_reveals (Prod.ext_iff.1 e).1) (s ⋈ x ⋈ a) (x ⋈ a)
      (fun _ _ => by simp [erase]) (fun _ _ => by simp [erase])
    change Hc (mixLaw (coin θ) fun _ => p) (fun w => (y ⋈ z) w.1) (fun w => (x ⋈ a) w.1) -
      Hc (mixLaw (coin θ) fun _ => p) (fun w => (y ⋈ z) w.1) _ = 0
    rw [Hc_lift hl, this]
    linear_combination θ * h

lemma Gq_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) (s : Ω → σ) :
    Gq p₁ (fun w => x (F w)) (fun w => a (F w)) (fun w => y (F w)) (fun w => z (F w))
      (fun w => s (F w)) = Gq p x a y z s := by
  subst h; unfold Gq MIc Hc; simp only [H_push]; rfl

lemma Bq_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) (s : Ω → σ) :
    Bq p₁ (fun w => x (F w)) (fun w => a (F w)) (fun w => y (F w)) (fun w => z (F w))
      (fun w => s (F w)) = Bq p x a y z s := by
  subst h; unfold Bq MIc MI Hc; simp only [H_push]; rfl

lemma Fq_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) (s : Ω → σ) :
    Fq p₁ (fun w => x (F w)) (fun w => a (F w)) (fun w => y (F w)) (fun w => z (F w))
      (fun w => s (F w)) = Fq p x a y z s := by
  subst h; unfold Fq MIc Hc; simp only [H_push]; rfl

lemma dq_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) (s : Ω → σ) :
    dq p₁ (fun w => y (F w)) (fun w => z (F w)) (fun w => s (F w)) = dq p y z s := by
  subst h; unfold dq MI; simp only [H_push]; rfl

lemma MIc_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) {α β γ : Type*} (f : Ω → α)
    (g : Ω → β) (k : Ω → γ) :
    MIc p₁ (fun w => f (F w)) (fun w => g (F w)) (fun w => k (F w)) = MIc p f g k := by
  subst h; unfold MIc Hc; simp only [H_push]; rfl

lemma HasChannel.lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) (hK : HasChannel K p x a y z) :
    HasChannel K p₁ (fun w => x (F w)) (fun w => a (F w)) (fun w => y (F w)) (fun w => z (F w)) := by
  intro x₀ a₀ y₀ z₀
  have := hK x₀ a₀ y₀ z₀
  rw [← h, push_comp, push_comp] at this
  exact this

lemma MI_lift {p₁ : Ω₁ → ℝ} {F : Ω₁ → Ω} (h : push p₁ F = p) {α β : Type*} (f : Ω → α)
    (g : Ω → β) : MI p₁ (fun w => f (F w)) (fun w => g (F w)) = MI p f g := by
  subst h; unfold MI; simp only [H_push]; rfl

lemma exists_coin {D d₀ d : ℝ} (h : (d₀ ≤ d ∧ d ≤ D) ∨ d = d₀) :
    ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ 1 ∧ θ * D + (1 - θ) * d₀ = d := by
  rcases h with ⟨h1, h2⟩ | rfl
  · rcases (h1.trans h2).eq_or_lt with h3 | h3
    · exact ⟨0, le_rfl, zero_le_one, by linarith⟩
    · have h4 : 0 < D - d₀ := by linarith
      refine ⟨(d - d₀) / (D - d₀), div_nonneg (by linarith) h4.le,
        (div_le_one h4).2 (by linarith), ?_⟩
      field_simp; ring
  · exact ⟨0, le_rfl, zero_le_one, by ring⟩

/-- **Exact matching by random erasure.** -/
theorem match_aux (hp : IsLaw p) (hK : HasChannel K p x a y z) (u : Ω → σ) (v : Ω → τ)
    (mV : MIc p v y (x ⋈ a ⋈ z) = 0) (mU : MIc p u y (x ⋈ a ⋈ z) = 0)
    (st : NoSelfInterference K → MIc p u (y ⋈ z) (x ⋈ a) = 0) {δ s : ℝ} (hδ : 0 ≤ δ)
    (hd : dq p y z (v ⋈ a) - dq p y z u ≤ δ) (hG : s ≤ Gq p x a y z u + δ)
    (hF : s ≤ Fq p x a y z v + δ) (hB : s ≤ Bq p x a y z v + δ) :
    ∃ (p₂ : (Ω × Bool) × Bool → ℝ) (u₂ : (Ω × Bool) × Bool → σ ⊕ A)
      (v₂ : (Ω × Bool) × Bool → τ ⊕ A),
      Admissible K p₂ (fun w => x w.1.1) (fun w => a w.1.1) (fun w => y w.1.1) (fun w => z w.1.1)
        u₂ v₂ ∧
      s ≤ twoRate p₂ (fun w => x w.1.1) (fun w => a w.1.1) (fun w => y w.1.1) (fun w => z w.1.1)
        u₂ v₂ + 2 * δ := by
  set dA := dq p y z a with hdA
  set dU := dq p y z u with hdU
  set dV := dq p y z (v ⋈ a) with hdV
  set d := max dA (min dU dV) with hdd
  have h1 : (dA ≤ d ∧ d ≤ dU) ∨ d = dA := by
    rcases le_total dA (min dU dV) with h | h
    · left; rw [hdd, max_eq_right h]; exact ⟨h, min_le_left _ _⟩
    · right; rw [hdd, max_eq_left h]
  have h2 : (dA ≤ d ∧ d ≤ dV) ∨ d = dA := by
    rcases le_total dA (min dU dV) with h | h
    · left; rw [hdd, max_eq_right h]; exact ⟨h, min_le_right _ _⟩
    · right; rw [hdd, max_eq_left h]
  have h3 : dV - δ ≤ d := by
    refine le_trans (le_min ?_ ?_) (le_max_right _ _) <;> linarith
  obtain ⟨θ, t0, t1, t2⟩ := exists_coin h1
  obtain ⟨θ', t0', t1', t2'⟩ := exists_coin h2
  obtain ⟨p₁, q1, q2, qG, -, qd, -, qM, qS⟩ := erase_effect (x := x) (a := a) (y := y) (z := z) hp t0 t1 u
  obtain ⟨p₂, r1, r2, -, rB, -, rd, rM, -⟩ := erase_effect (x := fun w : Ω × Bool => x w.1)
    (a := fun w => a w.1) (y := fun w => y w.1) (z := fun w => z w.1) q1 t0' t1' (fun w => v w.1)
  have r3 : push p₂ (fun w => w.1.1) = p := by
    have := push_comp p₂ (Prod.fst : (Ω × Bool) × Bool → Ω × Bool) Prod.fst
    rw [r2, q2] at this; exact this.symm
  have lU := dq_lift (y := fun w : Ω × Bool => y w.1) (z := fun w => z w.1) r2 (erase u a)
  have lA := dq_lift (y := y) (z := z) q2 a
  have lV := dq_lift (y := y) (z := z) q2 (v ⋈ a)
  have lB := Bq_lift (x := x) (a := a) (y := y) (z := z) q2 v
  have lG := Gq_lift (x := fun w : Ω × Bool => x w.1) (a := fun w => a w.1) (y := fun w => y w.1)
    (z := fun w => z w.1) r2 (erase u a)
  have hdU2 := lU.trans (qd.trans t2)
  have rd' : dq p₂ (fun w => y w.1.1) (fun w => z w.1.1)
      (erase (fun w : Ω × Bool => v w.1) (fun w => a w.1) ⋈ fun w => a w.1.1) = d := by
    refine rd.trans ?_
    rw [lA]
    change θ' * dq p₁ (fun w => y w.1) (fun w => z w.1) (fun w => (v ⋈ a) w.1) + _ = d
    rw [lV]; exact t2'
  rw [lB] at rB
  refine ⟨p₂, fun w => erase u a w.1, erase (fun w => v w.1) (fun w => a w.1), ⟨r1, hK.lift r3, ?_, ?_,
    fun hs => ?_, hdU2.trans rd'.symm⟩, ?_⟩
  · exact rM ((MIc_lift q2 v y (x ⋈ a ⋈ z)).trans mV)
  · exact (MIc_lift r2 (erase u a) (fun w => y w.1)
      ((fun w => x w.1) ⋈ (fun w => a w.1) ⋈ (fun w => z w.1))).trans (qM mU)
  · exact (MIc_lift r2 (erase u a) ((fun w => y w.1) ⋈ (fun w => z w.1))
      ((fun w => x w.1) ⋈ (fun w => a w.1))).trans (qS (st hs))
  · have hI := MI_lift r3 a z
    have f1 := Fq_eq_Bq p x a y z v
    have f2 := Fq_eq_Bq p₂ (fun w => x w.1.1) (fun w => a w.1.1) (fun w => y w.1.1)
      (fun w => z w.1.1) (erase (fun w : Ω × Bool => v w.1) (fun w => a w.1))
    rw [rd', hI] at f2
    have : s - 2 * δ ≤ twoRate p₂ (fun w => x w.1.1) (fun w => a w.1.1) (fun w => y w.1.1)
        (fun w => z w.1.1) (fun w => erase u a w.1) (erase (fun w => v w.1) (fun w => a w.1)) := by
      refine le_min ?_ (le_min ?_ ?_)
      · rw [lG]; linarith
      · rw [f2]; linarith
      · linarith
    linarith

lemma MIc_name {σ' β γ : Type*} {s : Ω → σ} {s' : Ω → σ'} (h : ∀ ω ω', s ω = s ω' ↔ s' ω = s' ω')
    (g : Ω → β) (k : Ω → γ) : MIc p s g k = MIc p s' g k := by
  unfold MIc Hc
  congr 1 <;> congr 1 <;> refine H_congr _ fun _ _ => ?_ <;> simp [pr, h]

lemma Hc_name {σ' β : Type*} {s : Ω → σ} {s' : Ω → σ'} (h : ∀ ω ω', s ω = s ω' ↔ s' ω = s' ω')
    (f : Ω → β) : Hc p f s = Hc p f s' := by
  unfold Hc
  congr 1 <;> refine H_congr _ fun _ _ => ?_ <;> simp [pr, h]

/-- Rates do not depend on the names of the values of the auxiliaries. -/
lemma Admissible.values [Fintype σ] [Fintype τ] {u : Ω → σ} {v : Ω → τ}
    (h : Admissible K p x a y z u v) : twoRate p x a y z u v ∈ twoAuxValues K := by
  let eu := Fintype.equivFin σ
  let ev := Fintype.equivFin τ
  have iu : ∀ s t : σ, eu s = eu t ↔ s = t := fun s t => eu.injective.eq_iff
  have iv : ∀ s t : τ, ev s = ev t ↔ s = t := fun s t => ev.injective.eq_iff
  let F : Ω → (X × A × Y × Z) × Fin (Fintype.card σ) × Fin (Fintype.card τ) :=
    fun ω => ((x ω, a ω, y ω, z ω), eu (u ω), ev (v ω))
  have nu : ∀ ω ω', eu (u ω) = eu (u ω') ↔ u ω = u ω' := fun _ _ => iu _ _
  have nv : ∀ ω ω', ev (v ω) = ev (v ω') ↔ v ω = v ω' := fun _ _ => iv _ _
  have c3 : MIc p x z (a ⋈ y ⋈ fun ω => ev (v ω)) = MIc p x z (a ⋈ y ⋈ v) := by
    unfold MIc Hc
    congr 1 <;> congr 1 <;> refine H_congr _ fun _ _ => ?_ <;> simp [pr, iv]
  have nva : ∀ ω ω', ((fun ω => ev (v ω)) ⋈ a) ω = ((fun ω => ev (v ω)) ⋈ a) ω' ↔
      (v ⋈ a) ω = (v ⋈ a) ω' := fun _ _ => by simp [pr, iv]
  have c4 : dq p y z (fun ω => eu (u ω)) = dq p y z u := by
    rw [dq_eq, dq_eq, Hc_name nu, Hc_name nu]
  have c5 : dq p y z ((fun ω => ev (v ω)) ⋈ a) = dq p y z (v ⋈ a) := by
    rw [dq_eq, dq_eq, Hc_name nva, Hc_name nva]
  have hF : push p F = push p F := rfl
  have m1 := MIc_lift hF (fun w => w.2.2) (fun w => w.1.2.2.1)
    ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2)
  have m2 := MIc_lift hF (fun w => w.2.1) (fun w => w.1.2.2.1)
    ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.2)
  have m3 := MIc_lift hF (fun w => w.2.1) ((fun w => w.1.2.2.1) ⋈ fun w => w.1.2.2.2)
    ((fun w => w.1.1) ⋈ (fun w => w.1.2.1))
  have m4 := dq_lift (y := fun w => w.1.2.2.1) (z := fun w => w.1.2.2.2) hF (fun w => w.2.1)
  have m5 := dq_lift (y := fun w => w.1.2.2.1) (z := fun w => w.1.2.2.2) hF
    ((fun w => w.2.2) ⋈ fun w => w.1.2.1)
  refine ⟨_, _, push p F, ⟨push_isLaw h.law F, ?_, ?_, ?_, fun hs => ?_, ?_⟩, ?_⟩
  · intro x₀ a₀ y₀ z₀
    rw [push_comp, push_comp]; exact h.channel x₀ a₀ y₀ z₀
  · rw [← m1]; exact (MIc_name nv y (x ⋈ a ⋈ z)).trans h.markovV
  · rw [← m2]; exact (MIc_name nu y (x ⋈ a ⋈ z)).trans h.markovU
  · rw [← m3]; exact (MIc_name nu (y ⋈ z) (x ⋈ a)).trans (h.strong hs)
  · rw [← m4, ← m5]; exact c4.trans (h.matched.trans c5.symm)
  · have g1 := Gq_lift (x := fun w => w.1.1) (a := fun w => w.1.2.1) (y := fun w => w.1.2.2.1)
      (z := fun w => w.1.2.2.2) hF (fun w => w.2.1)
    have g2 := Fq_lift (x := fun w => w.1.1) (a := fun w => w.1.2.1) (y := fun w => w.1.2.2.1)
      (z := fun w => w.1.2.2.2) hF (fun w => w.2.2)
    have g3 := Bq_lift (x := fun w => w.1.1) (a := fun w => w.1.2.1) (y := fun w => w.1.2.2.1)
      (z := fun w => w.1.2.2.2) hF (fun w => w.2.2)
    have g1' : Gq p x a y z (fun ω => eu (u ω)) = Gq p x a y z u := by unfold Gq; rw [MIc_name nu]
    have g2' : Fq p x a y z (fun ω => ev (v ω)) = Fq p x a y z v := by unfold Fq; rw [MIc_name nv, c3]
    have g3' : Bq p x a y z (fun ω => ev (v ω)) = Bq p x a y z v := by unfold Bq; rw [MIc_name nv]
    unfold twoRate
    rw [← g1, ← g2, ← g3, ← g1', ← g2', ← g3']

end general

lemma bddAbove_twoAuxValues : BddAbove (twoAuxValues K) := by
  refine ⟨Real.logb 2 (Fintype.card Y), ?_⟩
  rintro r ⟨k, k', Q, h, rfl⟩
  have hY : Nonempty Y := by
    obtain ⟨w, -, -⟩ := exists_ne_zero_of_sum_ne_zero (s := univ) (f := Q)
      (by rw [h.law.sum_one]; exact one_ne_zero)
    exact ⟨w.1.2.2.1⟩
  refine ((min_le_right _ _).trans (min_le_right _ _)).trans ?_
  unfold Bq
  have h1 := MIc_nonneg h.law (fun w => w.2.2) (fun w => w.1.2.2.2)
    ((fun w => w.1.1) ⋈ (fun w => w.1.2.1) ⋈ fun w => w.1.2.2.1)
  have h2 := H_le_card h.law fun w => w.1.2.2.1
  have h3 := Hc_nonneg h.law (fun w => w.1.2.2.1) ((fun w => w.1.1) ⋈ fun w => w.1.2.1)
  unfold Hc at h3
  unfold MI
  have e : H Q ((fun w => w.1.2.2.1) ⋈ (fun w => w.1.1) ⋈ fun w => w.1.2.1) =
    H Q (((fun w => w.1.1) ⋈ fun w => w.1.2.1) ⋈ fun w => w.1.2.2.1) := by hc
  linarith

/-- A pair of auxiliaries with the Markov conditions which matches up to `δ`, and whose three rate
expressions reach `s` up to `δ`, shows `s ≤ T + 2δ`. -/
theorem le_twoAux_of_near {Ω σ τ : Type*} [Fintype Ω] [Fintype σ] [Fintype τ] {p : Ω → ℝ}
    {x : Ω → X} {a : Ω → A} {y : Ω → Y} {z : Ω → Z} (hp : IsLaw p) (hK : HasChannel K p x a y z)
    (u : Ω → σ) (v : Ω → τ) (mV : MIc p v y (x ⋈ a ⋈ z) = 0) (mU : MIc p u y (x ⋈ a ⋈ z) = 0)
    (st : NoSelfInterference K → MIc p u (y ⋈ z) (x ⋈ a) = 0) {δ s : ℝ} (hδ : 0 ≤ δ)
    (hd : dq p y z (v ⋈ a) - dq p y z u ≤ δ) (hG : s ≤ Gq p x a y z u + δ)
    (hF : s ≤ Fq p x a y z v + δ) (hB : s ≤ Bq p x a y z v + δ) : s ≤ twoAux K + 2 * δ := by
  obtain ⟨p₂, u₂, v₂, h1, h2⟩ := match_aux hp hK u v mV mU st hδ hd hG hF hB
  have := le_csSup bddAbove_twoAuxValues h1.values
  unfold twoAux; linarith

end RelayInitialSlope
