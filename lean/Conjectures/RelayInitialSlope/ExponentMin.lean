import Conjectures.RelayInitialSlope.Exponent
import Conjectures.RelayInitialSlope.Reduction

/-!
# The exponent as an attained minimum

The exponent `E_K(r, R)` is the minimum of the objective over the laws which charge no impossible
channel transition. It is attained with at most `|X||A||Y||Z| + 3` values of the auxiliary, it bounds
the success probability of every code at every block length, and it is positive exactly above the
one-auxiliary threshold.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] {n M ℓ k : ℕ}

/-- The size bound for the auxiliary. -/
def auxCard (X A Y Z : Type*) [Fintype X] [Fintype A] [Fintype Y] [Fintype Z] : ℕ :=
  Fintype.card (X × A × Y × Z) + 3

/-- The size bound in the form of the written statement. -/
lemma auxCard_eq : auxCard X A Y Z =
    Fintype.card X * Fintype.card A * Fintype.card Y * Fintype.card Z + 3 := by
  simp only [Fintype.card_prod, auxCard]; ring

/-- Laws of `(X, A, Y, Z, U)`, with `k` values of `U`, which charge no impossible transition. -/
def Feas (K : X → A → Y × Z → ℝ) (k : ℕ) : Set ((X × A × Y × Z) × Fin k → ℝ) :=
  {Q | IsLaw Q ∧ ∀ v, K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2) = 0 → Q v = 0}

/-- The channel penalty `D_K` of a joint law. -/
noncomputable def lawD (K : X → A → Y × Z → ℝ) (Q : (X × A × Y × Z) × Fin k → ℝ) : ℝ :=
  DK Q K (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2)
/-- The penalty `L` of a joint law. -/
noncomputable def lawL (Q : (X × A × Y × Z) × Fin k → ℝ) : ℝ :=
  Lq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd
/-- The expression `F` of a joint law. -/
noncomputable def lawF (Q : (X × A × Y × Z) × Fin k → ℝ) : ℝ :=
  Fq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd
/-- The expression `B` of a joint law. -/
noncomputable def lawB (Q : (X × A × Y × Z) × Fin k → ℝ) : ℝ :=
  Bq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd

/-- `D_K + max {L, r - F, r - R - B}`. -/
noncomputable def lawObj (K : X → A → Y × Z → ℝ) (r R : ℝ) (Q : (X × A × Y × Z) × Fin k → ℝ) : ℝ :=
  lawD K Q + max (lawL Q) (max (r - lawF Q) (r - R - lawB Q))

/-- All values of the objective, over auxiliaries of every finite size. -/
def objValues (K : X → A → Y × Z → ℝ) (r R : ℝ) : Set ℝ :=
  {v | ∃ k, ∃ Q ∈ Feas K k, lawObj K r R Q = v}

/-- The exponent `E_K(r, R)`. -/
noncomputable def exponent (K : X → A → Y × Z → ℝ) (r R : ℝ) : ℝ := sInf (objValues K r R)

/-- The values `min {F, B + R}` over laws with the given channel for which `U → (X, A, Z) → Y` is a
Markov chain. -/
def thresholdValues (K : X → A → Y × Z → ℝ) (R : ℝ) : Set ℝ :=
  {v | ∃ k, ∃ Q ∈ Feas K k, lawD K Q = 0 ∧ lawL Q = 0 ∧ min (lawF Q) (lawB Q + R) = v}

/-- The one-auxiliary threshold. -/
noncomputable def threshold (K : X → A → Y × Z → ℝ) (R : ℝ) : ℝ := sSup (thresholdValues K R)

variable {K : X → A → Y × Z → ℝ}

/-! ### The expressions depend on the base law and three averages -/

section transport
variable {Ω Ω₁ ι κ : Type*} [Fintype Ω] [Fintype Ω₁] {p : Ω → ℝ} {p₁ : Ω₁ → ℝ}
  {b : Ω → X × A × Y × Z} {b₁ : Ω₁ → X × A × Y × Z} {u : Ω → ι} {u₁ : Ω₁ → κ}

lemma H_base (h : push p b = push p₁ b₁) {α : Type*} (f : X × A × Y × Z → α) :
    H p (f ∘ b) = H p₁ (f ∘ b₁) := by rw [← H_push, ← H_push, h]

lemma DK_base (h : push p b = push p₁ b₁) :
    DK p K (fun v => (b v).1) (fun v => (b v).2.1) (fun v => (b v).2.2.1) (fun v => (b v).2.2.2) =
    DK p₁ K (fun v => (b₁ v).1) (fun v => (b₁ v).2.1) (fun v => (b₁ v).2.2.1)
      (fun v => (b₁ v).2.2.2) := by
  let G : X × A × Y × Z → ((Y × Z) × X × A) := fun c => ((c.2.2.1, c.2.2.2), c.1, c.2.1)
  let G₂ : X × A × Y × Z → X × A := fun c => (c.1, c.2.1)
  have e : ∀ {Ω₂ : Type _} [Fintype Ω₂] (p₂ : Ω₂ → ℝ) (b₂ : Ω₂ → X × A × Y × Z),
      DK p₂ K (fun v => (b₂ v).1) (fun v => (b₂ v).2.1) (fun v => (b₂ v).2.2.1)
        (fun v => (b₂ v).2.2.2) = ∑ c, push p₂ b₂ c * Real.logb 2 (mass (push p₂ b₂) G c /
          mass (push p₂ b₂) G₂ c / K c.1 c.2.1 (c.2.2.1, c.2.2.2)) := fun p₂ b₂ => by
    rw [sum_push p₂ b₂]
    simp only [mass_push]; rfl
  rw [e]
  have e' : DK p₁ K (fun v => (b₁ v).1) (fun v => (b₁ v).2.1) (fun v => (b₁ v).2.2.1)
        (fun v => (b₁ v).2.2.2) = ∑ c, push p₁ b₁ c * Real.logb 2 (mass (push p₁ b₁) G c /
          mass (push p₁ b₁) G₂ c / K c.1 c.2.1 (c.2.2.1, c.2.2.2)) := by
    rw [sum_push p₁ b₁]
    simp only [mass_push]; rfl
  rw [e', h]

/-- The three functionals which are averaged over the auxiliary. -/
noncomputable def φ₃ (j : Fin 3) (q : X × A × Y × Z → ℝ) : ℝ :=
  ![Hc q (fun c => c.2.2.1) (fun c => (c.1, c.2.1, c.2.2.2)),
    Hc q (fun c => c.2.2.2) (fun c => (c.1, c.2.1, c.2.2.1)),
    Hc q (fun c => c.2.2.1) (fun c => c.2.1) - Hc q (fun c => c.2.2.2) (fun c => c.2.1)] j

variable (x : Ω → X) (a : Ω → A) (y : Ω → Y) (z : Ω → Z)

lemma LFB_of_avg [Fintype ι] [Fintype κ] (hp : IsLaw p) (hp₁ : IsLaw p₁)
    (x₁ : Ω₁ → X) (a₁ : Ω₁ → A) (y₁ : Ω₁ → Y) (z₁ : Ω₁ → Z)
    (h : push p (x ⋈ a ⋈ y ⋈ z) = push p₁ (x₁ ⋈ a₁ ⋈ y₁ ⋈ z₁))
    {q : ι → X × A × Y × Z → ℝ} {q₁ : κ → X × A × Y × Z → ℝ}
    (hq : ∀ i, IsLaw (q i)) (hq₁ : ∀ i, IsLaw (q₁ i))
    (d : push p ((x ⋈ a ⋈ y ⋈ z) ⋈ u) = mixLaw (push p u) q)
    (d₁ : push p₁ ((x₁ ⋈ a₁ ⋈ y₁ ⋈ z₁) ⋈ u₁) = mixLaw (push p₁ u₁) q₁)
    (hφ : ∀ j, ∑ i, push p u i * φ₃ j (q i) = ∑ i, push p₁ u₁ i * φ₃ j (q₁ i)) :
    Lq p x a y z u = Lq p₁ x₁ a₁ y₁ z₁ u₁ ∧ Fq p x a y z u = Fq p₁ x₁ a₁ y₁ z₁ u₁ ∧
      Bq p x a y z u = Bq p₁ x₁ a₁ y₁ z₁ u₁ := by
  have r1 : Hc p y (x ⋈ a ⋈ z ⋈ u) = Hc p₁ y₁ (x₁ ⋈ a₁ ⋈ z₁ ⋈ u₁) := by
    have e1 := Hc_disintegrate hp hq d (fun c => c.2.2.1) (fun c => (c.1, c.2.1, c.2.2.2))
    have e2 := Hc_disintegrate hp₁ hq₁ d₁ (fun c => c.2.2.1) (fun c => (c.1, c.2.1, c.2.2.2))
    have e3 := hφ 0
    simp only [φ₃, Matrix.cons_val_zero] at e3
    rw [← e1, ← e2] at e3
    convert e3 using 1 <;>
    · unfold Hc
      congr 1 <;> refine H_congr _ fun _ _ => ?_ <;>
      · simp only [pr_apply, Prod.mk.injEq, Function.comp]; tauto
  have r2 : Hc p z (x ⋈ a ⋈ y ⋈ u) = Hc p₁ z₁ (x₁ ⋈ a₁ ⋈ y₁ ⋈ u₁) := by
    have e1 := Hc_disintegrate hp hq d (fun c => c.2.2.2) (fun c => (c.1, c.2.1, c.2.2.1))
    have e2 := Hc_disintegrate hp₁ hq₁ d₁ (fun c => c.2.2.2) (fun c => (c.1, c.2.1, c.2.2.1))
    have e3 := hφ 1
    simp only [φ₃, Matrix.cons_val_one, Matrix.cons_val_zero] at e3
    rw [← e1, ← e2] at e3
    convert e3 using 1 <;>
    · unfold Hc
      congr 1 <;> refine H_congr _ fun _ _ => ?_ <;>
      · simp only [pr_apply, Prod.mk.injEq, Function.comp]; tauto
  have r3 : Hc p y (u ⋈ a) - Hc p z (u ⋈ a) = Hc p₁ y₁ (u₁ ⋈ a₁) - Hc p₁ z₁ (u₁ ⋈ a₁) := by
    have e1 := Hc_disintegrate hp hq d (fun c => c.2.2.1) (fun c => c.2.1)
    have e2 := Hc_disintegrate hp₁ hq₁ d₁ (fun c => c.2.2.1) (fun c => c.2.1)
    have e1' := Hc_disintegrate hp hq d (fun c => c.2.2.2) (fun c => c.2.1)
    have e2' := Hc_disintegrate hp₁ hq₁ d₁ (fun c => c.2.2.2) (fun c => c.2.1)
    have e3 := hφ 2
    simp only [φ₃, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons,
      mul_sub, sum_sub_distrib] at e3
    rw [← e1, ← e2, ← e1', ← e2'] at e3
    convert e3 using 2 <;>
    · unfold Hc
      congr 1 <;> refine H_congr _ fun _ _ => ?_ <;>
      · simp only [pr_apply, Prod.mk.injEq, Function.comp]; tauto
  have s1 : Hc p (y ⋈ z) (x ⋈ a) = Hc p₁ (y₁ ⋈ z₁) (x₁ ⋈ a₁) := by
    unfold Hc
    exact congrArg₂ (· - ·) (H_base h fun c => ((c.2.2.1, c.2.2.2), c.1, c.2.1))
      (H_base h fun c => (c.1, c.2.1))
  have s2 : Hc p z (x ⋈ a) = Hc p₁ z₁ (x₁ ⋈ a₁) := by
    unfold Hc
    exact congrArg₂ (· - ·) (H_base h fun c => (c.2.2.2, c.1, c.2.1)) (H_base h fun c => (c.1, c.2.1))
  have s3 : Hc p z a = Hc p₁ z₁ a₁ := by
    unfold Hc
    exact congrArg₂ (· - ·) (H_base h fun c => (c.2.2.2, c.2.1)) (H_base h fun c => c.2.1)
  have s4 : H p y = H p₁ y₁ := H_base h fun c => c.2.2.1
  rw [Lq_eq, Lq_eq, Fq_eq, Fq_eq, Bq_eq, Bq_eq, r1, r2, s1, s2, s3, s4]
  refine ⟨rfl, by linarith, rfl⟩

end transport

lemma reduce_aux {Ω 𝒰 κ : Type*} [Fintype Ω] [Fintype 𝒰] [Fintype κ] {p : Ω → ℝ} (hp : IsLaw p)
    (x : Ω → X) (a : Ω → A) (y : Ω → Y) (z : Ω → Z) (u : Ω → 𝒰)
    (hK : ∀ ω, 0 < p ω → K (x ω) (a ω) (y ω, z ω) ≠ 0)
    {q : 𝒰 → X × A × Y × Z → ℝ} (hq : ∀ i, IsLaw (q i))
    (hd : push p ((x ⋈ a ⋈ y ⋈ z) ⋈ u) = mixLaw (push p u) q)
    {w' : κ → ℝ} {s : κ → 𝒰} (hw' : IsLaw w') (hs : ∀ j, 0 < push p u (s j))
    (h1 : ∀ b, ∑ j, w' j * q (s j) b = ∑ i, push p u i * q i b)
    (h2 : ∀ k, ∑ j, w' j * φ₃ k (q (s j)) = ∑ i, push p u i * φ₃ k (q i)) :
    ∃ Q : (X × A × Y × Z) × κ → ℝ,
      (IsLaw Q ∧ ∀ v, K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2) = 0 → Q v = 0) ∧
      DK Q K (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) =
        DK p K x a y z ∧
      Lq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd =
        Lq p x a y z u ∧
      Fq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd =
        Fq p x a y z u ∧
      Bq Q (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) Prod.snd =
        Bq p x a y z u := by
  have hq' : ∀ i, IsLaw (q (s i)) := fun i => hq _
  have hQ := mixLaw_isLaw hw' hq'
  have hb : push (mixLaw w' fun i => q (s i)) Prod.fst = push p (x ⋈ a ⋈ y ⋈ z) := by
    funext b
    rw [push_mixLaw, h1, ← push_mixLaw, ← hd, push_comp]; rfl
  have hsnd : push (mixLaw w' fun i => q (s i)) Prod.snd = w' := push_mixLaw_snd w' hq'
  have hid : push (mixLaw w' fun i => q (s i)) (Prod.fst ⋈ Prod.snd) = mixLaw w' fun i => q (s i) := by
    funext v
    simp [push, pr]
  have key := LFB_of_avg (p := mixLaw w' fun i => q (s i)) (p₁ := p) (u := Prod.snd) (u₁ := u)
    (fun v => v.1.1) (fun v => v.1.2.1) (fun v => v.1.2.2.1) (fun v => v.1.2.2.2) hQ hp x a y z
    hb hq' hq (by rw [hsnd]; exact hid) hd (fun j => by rw [hsnd]; exact h2 j)
  have hDK := DK_base (K := K) (b := (Prod.fst : (X × A × Y × Z) × κ → X × A × Y × Z))
    (b₁ := x ⋈ a ⋈ y ⋈ z) hb
  refine ⟨mixLaw w' fun i => q (s i), ⟨hQ, fun v hv => ?_⟩, hDK, key⟩
  by_contra hne
  have h3 : 0 < q (s v.2) v.1 := ((hq _).nonneg _).lt_of_ne fun h => hne (by simp [mixLaw, ← h])
  have h4 : 0 < push p ((x ⋈ a ⋈ y ⋈ z) ⋈ u) (v.1, s v.2) := by rw [hd]; exact mul_pos (hs _) h3
  obtain ⟨ω, -, h5⟩ := exists_ne_zero_of_sum_ne_zero h4.ne'
  have h6 : ((x ⋈ a ⋈ y ⋈ z) ⋈ u) ω = (v.1, s v.2) := by
    by_contra h; exact h5 (ite_eq_right h)
  rw [ite_eq_left h6] at h5
  refine hK ω ((hp.nonneg _).lt_of_ne h5.symm) ?_
  simp only [pr_apply, Prod.mk.injEq] at h6
  rw [← h6.1] at hv; exact hv

/-- Any auxiliary may be replaced by one with at most `|X||A||Y||Z| + 3` values. -/
theorem reduce {Ω 𝒰 : Type*} [Fintype Ω] [Fintype 𝒰] {p : Ω → ℝ} (hp : IsLaw p)
    (x : Ω → X) (a : Ω → A) (y : Ω → Y) (z : Ω → Z) (u : Ω → 𝒰)
    (hK : ∀ ω, 0 < p ω → K (x ω) (a ω) (y ω, z ω) ≠ 0) :
    ∃ Q ∈ Feas K (auxCard X A Y Z), lawD K Q = DK p K x a y z ∧ lawL Q = Lq p x a y z u ∧
      lawF Q = Fq p x a y z u ∧ lawB Q = Bq p x a y z u := by
  obtain ⟨q, hq, hd⟩ := disintegrate hp (x ⋈ a ⋈ y ⋈ z) u
  obtain ⟨w', s, hw', hs, h1, h2⟩ := caratheodory (push_isLaw hp u) hq φ₃
  exact reduce_aux hp x a y z u hK hq hd hw' hs h1 h2

/-! ### Attained optima -/

lemma Feas.pos (hc : IsRelayChannel K) {Q : (X × A × Y × Z) × Fin k → ℝ} (hQ : Q ∈ Feas K k) :
    ∀ v, 0 < Q v → 0 < K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2) := fun v h =>
  ((hc _ _).nonneg _).lt_of_ne fun h0 => h.ne' (hQ.2 v h0.symm)

lemma lawD_nonneg (hc : IsRelayChannel K) {Q : (X × A × Y × Z) × Fin k → ℝ} (hQ : Q ∈ Feas K k) :
    0 ≤ lawD K Q := DK_nonneg hQ.1 hc (Feas.pos hc hQ)

lemma lawL_nonneg {Q : (X × A × Y × Z) × Fin k → ℝ} (hQ : Q ∈ Feas K k) : 0 ≤ lawL Q :=
  Lq_nonneg hQ.1 _

lemma isCompact_Feas : IsCompact (Feas K k) := by
  have : Feas K k = {p | IsLaw p} ∩
      ⋂ v : (X × A × Y × Z) × Fin k, {Q | K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2) = 0 → Q v = 0} := by
    ext Q; simp [Feas]
  rw [this]
  refine isCompact_laws.inter_right (isClosed_iInter fun v => ?_)
  by_cases h : K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2) = 0
  · simp only [h, true_imp_iff]
    exact isClosed_eq (continuous_apply v) continuous_const
  · simp [h]

lemma continuousOn_lawD (hc : IsRelayChannel K) : ContinuousOn (lawD K) (Feas K k) := by
  refine ContinuousOn.congr (f := fun Q : (X × A × Y × Z) × Fin k → ℝ =>
    -Hc Q ((fun v => v.1.2.2.1) ⋈ (fun v => v.1.2.2.2)) ((fun v => v.1.1) ⋈ (fun v => v.1.2.1)) -
      ∑ v, Q v * Real.logb 2 (K v.1.1 v.1.2.1 (v.1.2.2.1, v.1.2.2.2))) ?_
    fun Q hQ => DK_eq hQ.1 (Feas.pos hc hQ)
  exact ((continuous_Hc _ _).neg.sub
    (continuous_finsetSum _ fun v _ => (continuous_apply v).mul continuous_const)).continuousOn

lemma continuous_lawL : Continuous (lawL (X := X) (A := A) (Y := Y) (Z := Z) (k := k)) := by
  unfold lawL Lq MIc
  exact (continuous_Hc _ _).sub (continuous_Hc _ _)

lemma continuous_lawF : Continuous (lawF (X := X) (A := A) (Y := Y) (Z := Z) (k := k)) := by
  unfold lawF Fq MIc
  exact (((continuous_Hc _ _).sub (continuous_Hc _ _)).sub
    ((continuous_Hc _ _).sub (continuous_Hc _ _))).sub ((continuous_Hc _ _).sub (continuous_Hc _ _))

lemma continuous_lawB : Continuous (lawB (X := X) (A := A) (Y := Y) (Z := Z) (k := k)) := by
  unfold lawB Bq MIc MI
  exact (((continuous_H _).add (continuous_H _)).sub (continuous_H _)).sub
    ((continuous_Hc _ _).sub (continuous_Hc _ _))

/-- There is a law with the prescribed channel and a constant auxiliary. -/
lemma exists_feas [Nonempty X] [Nonempty A] (hc : IsRelayChannel K) :
    ∃ Q ∈ Feas K (auxCard X A Y Z), lawD K Q = 0 ∧ lawL Q = 0 := by
  obtain ⟨x₀⟩ := ‹Nonempty X›
  obtain ⟨a₀⟩ := ‹Nonempty A›
  obtain ⟨Q, hQ, h1, h2, -⟩ := reduce (K := K) (hc x₀ a₀) (fun _ => x₀) (fun _ => a₀) Prod.fst
    Prod.snd (fun _ => ()) fun ω h => h.ne'
  refine ⟨Q, hQ, h1.trans ?_, h2.trans ?_⟩
  · refine sum_eq_zero fun ω _ => ?_
    rcases ((hc x₀ a₀).nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have e1 : mass (K x₀ a₀) ((Prod.fst ⋈ Prod.snd) ⋈ (fun _ => x₀) ⋈ fun _ => a₀) ω = K x₀ a₀ ω := by
        unfold mass
        rw [sum_eq_single ω]
        · simp
        · intro v _ hv
          refine ite_eq_right fun h => hv ?_
          simpa [Prod.ext_iff] using h
        · simp
      have e2 : mass (K x₀ a₀) ((fun _ => x₀) ⋈ fun _ => a₀) ω = 1 := by
        unfold mass; simpa using (hc x₀ a₀).sum_one
      rw [e1, e2, div_one, Prod.mk.eta, div_self h0.ne', Real.logb_one, mul_zero]
  · unfold Lq MIc Hc
    have e1 : H (K x₀ a₀) ((fun _ => ()) ⋈ (fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.snd) =
      H (K x₀ a₀) ((fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.snd) := by hc
    have e2 : H (K x₀ a₀) ((fun _ => ()) ⋈ Prod.fst ⋈ (fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.snd) =
      H (K x₀ a₀) (Prod.fst ⋈ (fun _ => x₀) ⋈ (fun _ => a₀) ⋈ Prod.snd) := by hc
    rw [e1, e2]; ring

lemma reduce_law (hc : IsRelayChannel K) {Q : (X × A × Y × Z) × Fin k → ℝ} (hQ : Q ∈ Feas K k) :
    ∃ Q' ∈ Feas K (auxCard X A Y Z), lawD K Q' = lawD K Q ∧ lawL Q' = lawL Q ∧
      lawF Q' = lawF Q ∧ lawB Q' = lawB Q :=
  reduce hQ.1 _ _ _ _ _ fun v h => (Feas.pos hc hQ v h).ne'

/-- The minimum defining the exponent is attained with at most `|X||A||Y||Z| + 3` values of the
auxiliary. -/
theorem exponent_isLeast [Nonempty X] [Nonempty A] (hc : IsRelayChannel K) (r R : ℝ) :
    IsLeast (objValues K r R) (exponent K r R) ∧
      ∃ Q ∈ Feas K (auxCard X A Y Z), lawObj K r R Q = exponent K r R := by
  have hcont : ContinuousOn (lawObj K r R) (Feas K (auxCard X A Y Z)) :=
    (continuousOn_lawD hc).add (continuous_lawL.max ((continuous_const.sub continuous_lawF).max
      (continuous_const.sub continuous_lawB))).continuousOn
  obtain ⟨Q₀, h₀, -⟩ := exists_feas hc
  obtain ⟨Q, hQ, hmin⟩ := isCompact_Feas.exists_isMinOn ⟨Q₀, h₀⟩ hcont
  have hl : IsLeast (objValues K r R) (lawObj K r R Q) := by
    refine ⟨⟨_, Q, hQ, rfl⟩, ?_⟩
    rintro v ⟨k, Q₁, h₁, rfl⟩
    obtain ⟨Q₂, h₂, e1, e2, e3, e4⟩ := reduce_law hc h₁
    have := isMinOn_iff.1 hmin Q₂ h₂
    simp only [lawObj, e1, e2, e3, e4] at this ⊢
    exact this
  have he : exponent K r R = lawObj K r R Q := hl.csInf_eq
  exact ⟨he ▸ hl, Q, hQ, he.symm⟩

/-- The maximum defining the threshold is attained with at most `|X||A||Y||Z| + 3` values of the
auxiliary. -/
theorem threshold_isGreatest [Nonempty X] [Nonempty A] (hc : IsRelayChannel K) (R : ℝ) :
    IsGreatest (thresholdValues K R) (threshold K R) ∧
      ∃ Q ∈ Feas K (auxCard X A Y Z), lawD K Q = 0 ∧ lawL Q = 0 ∧
        min (lawF Q) (lawB Q + R) = threshold K R := by
  have hcomp : IsCompact (Feas K (auxCard X A Y Z) ∩
      {Q | Q ∈ Feas K (auxCard X A Y Z) ∧ lawD K Q = 0 ∧ lawL Q = 0}) := by
    have h1 : IsCompact (Feas K (auxCard X A Y Z) ∩ lawD K ⁻¹' {0}) :=
      (continuousOn_lawD hc).preimage_isClosed_of_isClosed isCompact_Feas.isClosed isClosed_singleton
        |> isCompact_Feas.of_isClosed_subset <| Set.inter_subset_left
    have h2 := h1.inter_right (isClosed_eq
      (continuous_lawL (X := X) (A := A) (Y := Y) (Z := Z) (k := auxCard X A Y Z))
      (continuous_const (y := (0 : ℝ))))
    convert h2 using 1
    ext Q; simp; tauto
  obtain ⟨Q₀, h₀, h₁, h₂⟩ := exists_feas hc
  obtain ⟨Q, ⟨hQ, -, hD, hL⟩, hmax⟩ := hcomp.exists_isMaxOn ⟨Q₀, h₀, h₀, h₁, h₂⟩
    (f := fun Q => min (lawF Q) (lawB Q + R))
    (continuous_lawF.min (continuous_lawB.add continuous_const)).continuousOn
  have hg : IsGreatest (thresholdValues K R) (min (lawF Q) (lawB Q + R)) := by
    refine ⟨⟨_, Q, hQ, hD, hL, rfl⟩, ?_⟩
    rintro v ⟨k, Q₁, h₁, d₁, l₁, rfl⟩
    obtain ⟨Q₂, h₂, e1, e2, e3, e4⟩ := reduce_law hc h₁
    have := isMaxOn_iff.1 hmax Q₂ ⟨h₂, h₂, e1.trans d₁, e2.trans l₁⟩
    simpa only [e3, e4] using this
  have he : threshold K R = min (lawF Q) (lawB Q + R) := hg.csSup_eq
  exact ⟨he ▸ hg, Q, hQ, hD, hL, he.symm⟩

/-- The exponent is positive exactly above the threshold. -/
theorem exponent_pos_iff [Nonempty X] [Nonempty A] (hc : IsRelayChannel K) (r R : ℝ) :
    0 < exponent K r R ↔ threshold K R < r := by
  obtain ⟨hl, Q, hQ, he⟩ := exponent_isLeast hc r R
  obtain ⟨hg, Q', hQ', hD, hL, ht⟩ := threshold_isGreatest hc R
  constructor
  · intro h
    by_contra hr
    rw [not_lt, ← ht, le_min_iff] at hr
    have h1 : exponent K r R ≤ lawObj K r R Q' := hl.2 ⟨_, Q', hQ', rfl⟩
    have h2 : lawObj K r R Q' ≤ 0 := by
      unfold lawObj
      rw [hD, hL, zero_add]
      exact max_le le_rfl (max_le (by linarith) (by linarith))
    linarith
  · intro h
    by_contra h0
    have d := lawD_nonneg hc hQ
    have l := lawL_nonneg hQ
    rw [← he] at h0
    unfold lawObj at h0
    have m1 := le_max_left (lawL Q) (max (r - lawF Q) (r - R - lawB Q))
    have m2 := le_max_right (lawL Q) (max (r - lawF Q) (r - R - lawB Q))
    have m3 := le_max_left (r - lawF Q) (r - R - lawB Q)
    have m4 := le_max_right (r - lawF Q) (r - R - lawB Q)
    have : min (lawF Q) (lawB Q + R) ≤ threshold K R :=
      hg.2 ⟨_, Q, hQ, by linarith, by linarith, rfl⟩
    have : r ≤ min (lawF Q) (lawB Q + R) := le_min (by linarith) (by linarith)
    linarith

/-- **Exponential converse for finite relay channels.** The average probability of correct decoding
of a code of length `n` with `M` messages and a pipe carrying one of `ℓ ≤ 2^(nR)` indices is at most
`2^(-n E_K(r, R))`, where `r = log₂ M / n`. -/
theorem success_le (hc : IsRelayChannel K) (c : RelayCode X A Y Z n M ℓ) (hn : 0 < n) (hM : 0 < M)
    {R : ℝ} (hR : (ℓ : ℝ) ≤ 2 ^ (n * R)) :
    c.success K ≤ 2 ^ (-(n * exponent K (Real.logb 2 M / n) R)) := by
  by_cases hs : 0 < c.success K
  swap
  · exact (not_lt.1 hs).trans (by positivity)
  have hp := RelayCode.tilt_isLaw hc hs
  have hω : Nonempty (Fin M × (Fin n → Y) × (Fin n → Z)) := by
    by_contra h
    rw [not_nonempty_iff] at h
    have := hp.sum_one
    simp at this
  obtain ⟨ω⟩ := hω
  have hX : Nonempty X := ⟨c.enc ω.1 ⟨0, hn⟩⟩
  have hA : Nonempty A := ⟨c.act ⟨0, hn⟩ ω.2.2⟩
  have hℓ : 0 < ℓ := (Nat.zero_le _).trans_lt (c.index ω.2.2).2
  have hR' : Real.logb 2 ℓ ≤ n * R := by
    rw [Real.logb_le_iff_le_rpow (by norm_num) (by exact_mod_cast hℓ)]; exact hR
  have h1 := RelayCode.objective_le hc hs hM hn hR'
  obtain ⟨Q, hQ, e1, e2, e3, e4⟩ := reduce (K := K) (timed_isLaw hp hn) (at_ c.Xs) (at_ c.As)
    (at_ RelayCode.Ys) (at_ RelayCode.Zs) (taux c.Js RelayCode.Ys RelayCode.Zs)
    fun ω h => (RelayCode.timed_factor_pos hc hs hn ω h).ne'
  have h2 : exponent K (Real.logb 2 M / n) R ≤ lawObj K (Real.logb 2 M / n) R Q :=
    (exponent_isLeast hc _ _).1.2 ⟨_, Q, hQ, rfl⟩
  have h3 : lawObj K (Real.logb 2 M / n) R Q ≤ -Real.logb 2 (c.success K) / n := by
    unfold lawObj; rw [e1, e2, e3, e4]; exact h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have h4 := (le_div_iff₀' hn').1 (h2.trans h3)
  rw [← Real.logb_le_iff_le_rpow (by norm_num) hs]
  linarith

/-- A randomized code is a finite mixture of deterministic codes. This covers private randomness at
the source, at the relay and at the destination as well as shared randomness. The bound holds for its
average success probability. -/
theorem randomized_success_le {S : Type*} [Fintype S] (hc : IsRelayChannel K) {σ : S → ℝ}
    (hσ : IsLaw σ) (c : S → RelayCode X A Y Z n M ℓ) (hn : 0 < n) (hM : 0 < M)
    {R : ℝ} (hR : (ℓ : ℝ) ≤ 2 ^ (n * R)) :
    ∑ s, σ s * (c s).success K ≤ 2 ^ (-(n * exponent K (Real.logb 2 M / n) R)) := by
  calc _ ≤ ∑ s, σ s * (2 : ℝ) ^ (-(n * exponent K (Real.logb 2 M / n) R)) :=
        sum_le_sum fun s _ => mul_le_mul_of_nonneg_left (success_le hc (c s) hn hM hR) (hσ.nonneg s)
    _ = _ := by rw [← sum_mul, hσ.sum_one, one_mul]

/-- Under the Markov condition of the threshold, `F = I(X; Y, U ∣ A) - I(U; X ∣ A, Z)`. This is the
form of the auxiliary bound of El Gamal, Gohari and Nair. -/
theorem Fq_eq_of_markov {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (x : Ω → X) (a : Ω → A) (y : Ω → Y)
    (z : Ω → Z) (u : Ω → 𝒰) (h : Lq p x a y z u = 0) :
    Fq p x a y z u = MIc p x (y ⋈ u) a - MIc p u x (a ⋈ z) := by
  have e : Fq p x a y z u = MIc p x (y ⋈ u) a - MIc p u x (a ⋈ z) - Lq p x a y z u := by
    rw [Fq_eq, Lq_eq]
    unfold MIc Hc
    have e1 : H p (x ⋈ (y ⋈ u) ⋈ a) = H p (x ⋈ a ⋈ y ⋈ u) := by hc
    have e2 : H p ((y ⋈ u) ⋈ a) = H p (y ⋈ u ⋈ a) := by hc
    have e3 : H p (u ⋈ a ⋈ z) = H p (z ⋈ u ⋈ a) := by hc
    have e4 : H p (a ⋈ z) = H p (z ⋈ a) := by hc
    have e5 : H p (u ⋈ x ⋈ a ⋈ z) = H p (x ⋈ a ⋈ z ⋈ u) := by hc
    have e6 : H p (x ⋈ a ⋈ z) = H p (z ⋈ x ⋈ a) := by hc
    have e7 : H p (z ⋈ x ⋈ a ⋈ y ⋈ u) = H p (y ⋈ x ⋈ a ⋈ z ⋈ u) := by hc
    rw [e1, e2, e3, e4, e5, e6, e7]; ring
  rw [e, h, sub_zero]

end RelayInitialSlope
