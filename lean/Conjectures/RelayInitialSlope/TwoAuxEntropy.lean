import Conjectures.RelayInitialSlope.Exponent

/-!
# Entropy bounds for a repaired block experiment

The experiment carries the original relay observations `Z`, which drive the relay, and barred
observations `Zb, Yb` which follow the channel. A correction variable `E` recovers `Z` from `Zb`
causally. All statements here are consequences of entropy inequalities.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype Y] [Fintype Z] {n : ℕ}

/-- The relay marginal of the channel. -/
noncomputable def KZ (K : X → A → Y × Z → ℝ) (x : X) (a : A) (z : Z) : ℝ := ∑ y, K x a (y, z)

/-- The conditional law of the destination observation given the relay observation. -/
noncomputable def KY (K : X → A → Y × Z → ℝ) (x : X) (a : A) (z : Z) (y : Y) : ℝ :=
  if 0 < KZ K x a z then K x a (y, z) / KZ K x a z else ∑ z', K x a (y, z')

/-- There is no self-interference: the relay marginal does not depend on the relay input. -/
def NoSelfInterference (K : X → A → Y × Z → ℝ) : Prop := ∀ x a a' z, KZ K x a z = KZ K x a' z

variable {K : X → A → Y × Z → ℝ}

lemma KZ_isLaw (hc : IsRelayChannel K) (x : X) (a : A) : IsLaw (KZ K x a) where
  nonneg z := sum_nonneg fun y _ => (hc x a).nonneg _
  sum_one := by
    rw [← (hc x a).sum_one, Fintype.sum_prod_type_right]; rfl

lemma KY_isLaw (hc : IsRelayChannel K) (x : X) (a : A) (z : Z) : IsLaw (KY K x a z) := by
  by_cases h : 0 < KZ K x a z
  · have e : KY K x a z = fun y => K x a (y, z) / KZ K x a z := by funext y; simp [KY, h]
    rw [e]
    exact ⟨fun y => div_nonneg ((hc x a).nonneg _) h.le, by rw [← sum_div]; exact div_self h.ne'⟩
  · have e : KY K x a z = fun y => ∑ z', K x a (y, z') := by funext y; simp [KY, h]
    rw [e]
    refine ⟨fun y => sum_nonneg fun z' _ => (hc x a).nonneg _, ?_⟩
    rw [← (hc x a).sum_one, Fintype.sum_prod_type]

lemma K_eq_mul (hc : IsRelayChannel K) (x : X) (a : A) (y : Y) (z : Z) :
    K x a (y, z) = KZ K x a z * KY K x a z y := by
  by_cases h : 0 < KZ K x a z
  · simp only [KY, h, ite_true]; field_simp
  · have h0 := le_antisymm (not_lt.1 h) ((KZ_isLaw hc x a).nonneg z)
    rw [h0, zero_mul]
    exact (sum_eq_zero_iff_of_nonneg fun y _ => (hc x a).nonneg (y, z)).1 h0 y (mem_univ y)

lemma IsLaw.sum_le {S : Type*} [Fintype S] {p : S → ℝ} (hp : IsLaw p) (t : Finset S) :
    ∑ s ∈ t, p s ≤ 1 :=
  (sum_le_sum_of_subset_of_nonneg (subset_univ t) fun i _ _ => hp.nonneg i).trans_eq hp.sum_one

/-- The expression `G = I(X; Y, Z ∣ A) - I(U; Y ∣ A, Z)`. -/
noncomputable def Gq {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (x : Ω → X) (a : Ω → A) (y : Ω → Y)
    (z : Ω → Z) (u : Ω → 𝒰) : ℝ := MIc p x (y ⋈ z) a - MIc p u y (a ⋈ z)

/-- The difference `d(S) = I(S; Z) - I(S; Y)`. -/
noncomputable def dq {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (y : Ω → Y) (z : Ω → Z) (s : Ω → 𝒰) : ℝ :=
  MI p s z - MI p s y

lemma Gq_eq {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (x : Ω → X) (a : Ω → A) (y : Ω → Y)
    (z : Ω → Z) (u : Ω → 𝒰) :
    Gq p x a y z u = Hc p z a + Hc p y (a ⋈ z ⋈ u) - Hc p (y ⋈ z) (x ⋈ a) := by
  unfold Gq MIc Hc
  have e1 : H p (x ⋈ (y ⋈ z) ⋈ a) = H p ((y ⋈ z) ⋈ x ⋈ a) := by hc
  have e2 : H p (u ⋈ y ⋈ a ⋈ z) = H p (y ⋈ a ⋈ z ⋈ u) := by hc
  have e3 : H p (u ⋈ a ⋈ z) = H p (a ⋈ z ⋈ u) := by hc
  have e4 : H p ((y ⋈ z) ⋈ a) = H p (y ⋈ a ⋈ z) := by hc
  have e5 : H p (a ⋈ z) = H p (z ⋈ a) := by hc
  rw [e1, e2, e3, e4, e5]; ring

lemma dq_eq {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (y : Ω → Y) (z : Ω → Z) (s : Ω → 𝒰) :
    dq p y z s = H p z - Hc p z s - (H p y - Hc p y s) := by
  unfold dq MI Hc
  have e1 : H p (s ⋈ z) = H p (z ⋈ s) := by hc
  have e2 : H p (s ⋈ y) = H p (y ⋈ s) := by hc
  rw [e1, e2]; ring

/-- The identity `F(V) = B(V) + d(V, A) - I(A; Z)`. -/
lemma Fq_eq_Bq {Ω 𝒰 : Type*} [Fintype Ω] (p : Ω → ℝ) (x : Ω → X) (a : Ω → A) (y : Ω → Y)
    (z : Ω → Z) (v : Ω → 𝒰) :
    Fq p x a y z v = Bq p x a y z v + dq p y z (v ⋈ a) - MI p a z := by
  rw [Fq_eq, Bq_eq, dq_eq]
  unfold MI Hc
  have e1 : H p (a ⋈ z) = H p (z ⋈ a) := by hc
  rw [e1]; ring

lemma eq_of_sum_le {ι : Type*} {s : Finset ι} {f g : ι → ℝ} (h : ∀ i ∈ s, f i ≤ g i)
    (h' : ∑ i ∈ s, g i ≤ ∑ i ∈ s, f i) {i : ι} (hi : i ∈ s) : g i = f i := by
  have h1 : ∑ i ∈ s, (g i - f i) = 0 := by
    have := sum_le_sum h
    rw [sum_sub_distrib]; linarith
  have := (sum_eq_zero_iff_of_nonneg fun i hi => sub_nonneg.2 (h i hi)).1 h1 i hi
  linarith

/-- The block experiment after the observations have been repaired. -/
structure Repaired {Ω μ ℰ : Type*} [Fintype Ω] (K : X → A → Y × Z → ℝ) (p : Ω → ℝ) (msg : Ω → μ)
    (Xs : Fin n → Ω → X) (As : Fin n → Ω → A) (Zs Zb : Fin n → Ω → Z) (Yb : Fin n → Ω → Y)
    (E : Ω → ℰ) : Prop where
  law : IsLaw p
  input : ∀ i ω ω', msg ω = msg ω' → Xs i ω = Xs i ω'
  relay : ∀ i : Fin n, ∀ ω ω', pre i.val Zs ω = pre i.val Zs ω' → As i ω = As i ω'
  posZ : ∀ i ω, 0 < p ω → 0 < KZ K (Xs i ω) (As i ω) (Zb i ω)
  posY : ∀ i ω, 0 < p ω → 0 < KY K (Xs i ω) (As i ω) (Zb i ω) (Yb i ω)
  lawZ : ∀ i : Fin n, -∑ ω, p ω * Real.logb 2 (KZ K (Xs i ω) (As i ω) (Zb i ω)) ≤
    Hc p (Zb i) (pre i.val Zs ⋈ pre i.val Zb ⋈ msg)
  lawY : ∀ i : Fin n, -∑ ω, p ω * Real.logb 2 (KY K (Xs i ω) (As i ω) (Zb i ω) (Yb i ω)) ≤
    Hc p (Yb i) (pre i.val Yb ⋈ all Zs ⋈ all Zb ⋈ msg)
  corr : ∀ ω ω', all Zs ω = all Zs ω' → all Zb ω = all Zb ω' → E ω = E ω'
  recover : ∀ i : Fin n, ∀ ω ω', E ω = E ω' → pre i.val Zb ω = pre i.val Zb ω' →
    pre i.val Zs ω = pre i.val Zs ω'

namespace Repaired

variable {Ω μ ℰ : Type*} [Fintype Ω] {p : Ω → ℝ} {msg : Ω → μ}
  {Xs : Fin n → Ω → X} {As : Fin n → Ω → A} {Zs Zb : Fin n → Ω → Z} {Yb : Fin n → Ω → Y} {E : Ω → ℰ}

/-- Cross entropy of the relay letter at time `i`. -/
noncomputable def cZ (K : X → A → Y × Z → ℝ) (p : Ω → ℝ) (Xs : Fin n → Ω → X) (As : Fin n → Ω → A)
    (Zb : Fin n → Ω → Z) (i : Fin n) : ℝ :=
  -∑ ω, p ω * Real.logb 2 (KZ K (Xs i ω) (As i ω) (Zb i ω))

/-- Cross entropy of the destination letter at time `i`. -/
noncomputable def cY (K : X → A → Y × Z → ℝ) (p : Ω → ℝ) (Xs : Fin n → Ω → X) (As : Fin n → Ω → A)
    (Zb : Fin n → Ω → Z) (Yb : Fin n → Ω → Y) (i : Fin n) : ℝ :=
  -∑ ω, p ω * Real.logb 2 (KY K (Xs i ω) (As i ω) (Zb i ω) (Yb i ω))

/-- The auxiliary built from the destination past and the relay future. -/
def Uaux (Zb : Fin n → Ω → Z) (Yb : Fin n → Ω → Y) :
    Fin n × Ω → Fin n × Unit × (Fin n → Option Y) × (Fin n → Option Z) :=
  taux (fun _ => ()) Zb Yb

variable (r : Repaired K p msg Xs As Zs Zb Yb E) (hc : IsRelayChannel K) (hn : 0 < n)
include r hc

lemma gibbsZ (hs : NoSelfInterference K) {γ : Type*} (i : Fin n) (g : Ω → γ)
    (hg : ∀ ω ω', g ω = g ω' → Xs i ω = Xs i ω') : Hc p (Zb i) g ≤ cZ K p Xs As Zb i := by
  refine (Hc_anti r.law (g := Xs i) _ fun ω ω' h => hg _ _ h).trans ?_
  have hA : Nonempty A := by
    by_contra h
    rw [not_nonempty_iff] at h
    have : IsEmpty Ω := ⟨fun ω => h.elim (As i ω)⟩
    have := r.law.sum_one
    simp at this
  obtain ⟨a₀⟩ := hA
  have h1 := Hc_le_cross r.law (f := Zb i) (g := Xs i) (fun z x => KZ K x a₀ z)
    (fun z x => (KZ_isLaw hc _ _).nonneg z)
    (fun xa t => (KZ_isLaw hc _ _).sum_le t) fun ω h => by rw [hs _ _ (As i ω)]; exact r.posZ i ω h
  refine h1.trans_eq ?_
  unfold cZ
  congr 1
  exact sum_congr rfl fun ω _ => by rw [hs _ a₀ (As i ω)]

lemma gibbsY {γ : Type*} (i : Fin n) (g : Ω → γ) (hg : ∀ ω ω', g ω = g ω' →
    Xs i ω = Xs i ω' ∧ As i ω = As i ω' ∧ Zb i ω = Zb i ω') :
    Hc p (Yb i) g ≤ cY K p Xs As Zb Yb i := by
  refine (Hc_anti r.law (g := Xs i ⋈ As i ⋈ Zb i) _ fun ω ω' h => by
    obtain ⟨h1, h2, h3⟩ := hg _ _ h
    simp [h1, h2, h3]).trans ?_
  have h := Hc_le_cross r.law (f := Yb i) (g := Xs i ⋈ As i ⋈ Zb i)
    (fun y xa => KY K xa.1 xa.2.1 xa.2.2 y)
    (fun z xa => (KY_isLaw hc _ _ _).nonneg z) (fun xa t => (KY_isLaw hc _ _ _).sum_le t) (r.posY i)
  exact h

/-- Given everything about the relay, the destination letter still has its channel law when the
destination future is revealed. -/
lemma futureY (i : Fin n) : cY K p Xs As Zb Yb i ≤
    Hc p (Yb i) (suf (i.val + 1) Yb ⋈ all Zs ⋈ all Zb ⋈ msg) := by
  have h1 := chain_pre p Yb (all Zs ⋈ all Zb ⋈ msg)
  have h2 := chain_suf p Yb (all Zs ⋈ all Zb ⋈ msg)
  refine (eq_of_sum_le (s := univ) (g := cY K p Xs As Zb Yb)
    (f := fun i => Hc p (Yb i) (suf (i.val + 1) Yb ⋈ all Zs ⋈ all Zb ⋈ msg))
    (fun i _ => r.gibbsY hc i _ ?_) ?_
    (mem_univ i)).le
  · intro ω ω' h
    simp only [pr_apply, Prod.mk.injEq] at h
    exact ⟨r.input _ _ _ h.2.2.2, r.relay _ _ _ (pre_eq.2 fun j _ => all_eq.1 h.2.1 j),
      all_eq.1 h.2.2.1 i⟩
  · rw [← h2, h1]; exact sum_le_sum fun i _ => r.lawY i

/-- Without self-interference the relay letter keeps its law when its future is revealed. -/
lemma futureZ (hs : NoSelfInterference K) (i : Fin n) : cZ K p Xs As Zb i ≤
    Hc p (Zb i) (suf (i.val + 1) Zb ⋈ pre i.val Zs ⋈ pre i.val Zb ⋈ msg) := by
  let W := pre i.val Zs ⋈ pre i.val Zb ⋈ msg
  let Zc : Fin n → Ω → Option Z := fun j ω => if i ≤ j then some (Zb j ω) else none
  let c' : Fin n → ℝ := fun j => if i ≤ j then cZ K p Xs As Zb j else 0
  have zc : ∀ j, i ≤ j → ∀ ω ω', Zc j ω = Zc j ω' ↔ Zb j ω = Zb j ω' := fun j hj ω ω' => by
    simp [Zc, hj]
  have zc' : ∀ j, ¬ i ≤ j → ∀ ω ω', Zc j ω = Zc j ω' := fun j hj ω ω' => by simp [Zc, hj]
  have h1 := chain_pre p Zc W
  have h2 := chain_suf p Zc W
  have conv : ∀ {γ : Type _} (j) (_ : i ≤ j) (g : Ω → γ), Hc p (Zc j) g = Hc p (Zb j) g :=
    fun j hj g => by
      unfold Hc; congr 1; refine H_congr _ fun ω ω' => ?_
      simp only [pr_apply, Prod.mk.injEq, zc j hj]
  have zero : ∀ {γ : Type _} (j) (_ : ¬ i ≤ j) (g : Ω → γ), Hc p (Zc j) g = 0 :=
    fun j hj g => by
      unfold Hc; rw [sub_eq_zero]; refine H_congr _ fun ω ω' => ?_
      simp only [pr_apply, Prod.mk.injEq, zc' j hj ω ω', true_and]
  have key := eq_of_sum_le (s := univ) (g := c') (f := fun j => Hc p (Zc j) (suf (j.val + 1) Zc ⋈ W))
    (fun j _ => ?_) ?_ (mem_univ i)
  · have e : c' i = cZ K p Xs As Zb i := by simp [c']
    rw [← e, key, conv i le_rfl]
    refine Hc_anti r.law _ fun ω ω' h => ?_
    simp only [pr_apply, Prod.mk.injEq, W] at h ⊢
    refine ⟨suf_eq.2 fun j hj => ?_, h.2⟩
    have hij : i ≤ j := by rw [Fin.le_def]; omega
    exact (zc j hij _ _).1 (suf_eq.1 h.1 j hj)
  · by_cases hj : i ≤ j
    · simp only [c', hj, ite_true]
      rw [conv j hj]
      refine r.gibbsZ hc hs j _ fun ω ω' h => r.input _ _ _ ?_
      simp only [pr_apply, Prod.mk.injEq, W] at h
      exact h.2.2.2
    · simp only [c', hj, ite_false]; rw [zero j hj]
  · rw [← h2, h1]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : i ≤ j
    · simp only [c', hj, ite_true]
      rw [conv j hj]
      refine (r.lawZ j).trans (Hc_anti r.law _ fun ω ω' h => ?_)
      simp only [pr_apply, Prod.mk.injEq, W] at h ⊢
      have hij : i.val ≤ j.val := hj
      refine ⟨pre_eq.2 fun l hl => ?_, pre_eq.2 fun l hl => pre_eq.1 h.1 l (by omega),
        pre_eq.2 fun l hl => pre_eq.1 h.2.1 l (by omega), h.2.2⟩
      by_cases hl' : i ≤ l
      · exact (zc l hl' _ _).2 (pre_eq.1 h.2.1 l hl)
      · exact zc' l hl' _ _
    · simp only [c', hj, ite_false]; rw [zero j hj]

/-- Without self-interference the relay letter also keeps its law when the destination past is
revealed in addition. -/
lemma futureZ_past (hs : NoSelfInterference K) (i : Fin n) : cZ K p Xs As Zb i ≤
    Hc p (Zb i) (pre i.val Yb ⋈ suf (i.val + 1) Zb ⋈ pre i.val Zs ⋈ pre i.val Zb ⋈ msg) := by
  refine (r.futureZ hc hs i).trans ?_
  let W := suf (i.val + 1) Zb ⋈ pre i.val Zs ⋈ pre i.val Zb ⋈ msg
  let full := all Zs ⋈ all Zb ⋈ msg
  let Yc : Fin n → Ω → Option Y := fun j ω => if j < i then some (Yb j ω) else none
  have yc : ∀ j, j < i → ∀ ω ω', Yc j ω = Yc j ω' ↔ Yb j ω = Yb j ω' := fun j hj ω ω' => by
    simp [Yc, hj]
  have yc' : ∀ j, ¬ j < i → ∀ ω ω', Yc j ω = Yc j ω' := fun j hj ω ω' => by simp [Yc, hj]
  have conv : ∀ {γ : Type _} (j) (_ : j < i) (g : Ω → γ), Hc p (Yc j) g = Hc p (Yb j) g :=
    fun j hj g => by
      unfold Hc; congr 1; refine H_congr _ fun ω ω' => ?_
      simp only [pr_apply, Prod.mk.injEq, yc j hj]
  have zero : ∀ {γ : Type _} (j) (_ : ¬ j < i) (g : Ω → γ), Hc p (Yc j) g = 0 :=
    fun j hj g => by
      unfold Hc; rw [sub_eq_zero]; refine H_congr _ fun ω ω' => ?_
      simp only [pr_apply, Prod.mk.injEq, yc' j hj ω ω', true_and]
  have upper : Hc p (all Yc) W ≤ ∑ j, if j < i then cY K p Xs As Zb Yb j else 0 := by
    rw [chain_pre]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j < i
    · simp only [hj, ite_true]; rw [conv j hj]
      refine r.gibbsY hc j _ fun ω ω' h => ?_
      simp only [pr_apply, Prod.mk.injEq, W] at h
      have hij : j.val < i.val := hj
      exact ⟨r.input _ _ _ h.2.2.2.2,
        r.relay _ _ _ (pre_eq.2 fun l hl => pre_eq.1 h.2.2.1 l (by omega)),
        pre_eq.1 h.2.2.2.1 j hij⟩
    · simp only [hj, ite_false]; rw [zero j hj]
  have lower : (∑ j, if j < i then cY K p Xs As Zb Yb j else 0) ≤ Hc p (all Yc) full := by
    rw [chain_pre]
    refine sum_le_sum fun j _ => ?_
    by_cases hj : j < i
    · simp only [hj, ite_true]; rw [conv j hj]
      refine (r.lawY j).trans (Hc_anti r.law _ fun ω ω' h => ?_)
      simp only [pr_apply, Prod.mk.injEq, full] at h ⊢
      exact ⟨pre_eq.2 fun l hl => (yc l (lt_trans hl hj) _ _).2 (pre_eq.1 h.1 l hl), h.2⟩
    · simp only [hj, ite_false]; rw [zero j hj]
  have mid : Hc p (all Yc) full ≤ Hc p (all Yc) (Zb i ⋈ W) := by
    refine Hc_anti r.law _ fun ω ω' h => ?_
    simp only [pr_apply, Prod.mk.injEq, W, full] at h ⊢
    exact ⟨all_eq.1 h.2.1 i, suf_eq.2 fun j _ => all_eq.1 h.2.1 j,
      pre_eq.2 fun j _ => all_eq.1 h.1 j, pre_eq.2 fun j _ => all_eq.1 h.2.1 j, h.2.2⟩
  have hYc : ∀ ω ω', all Yc ω = all Yc ω' ↔ pre i.val Yb ω = pre i.val Yb ω' := fun ω ω' => by
    rw [all_eq, pre_eq]
    refine forall_congr' fun j => ?_
    by_cases hj : j < i
    · simp [yc j hj, show j.val < i.val from hj]
    · simp [yc' j hj ω ω', show ¬ j.val < i.val from hj]
  have e1 : H p (all Yc ⋈ Zb i ⋈ W) = H p (Zb i ⋈ pre i.val Yb ⋈ W) := by
    refine H_congr _ fun ω ω' => ?_
    simp only [pr_apply, Prod.mk.injEq, hYc]; tauto
  have e2 : H p (all Yc ⋈ W) = H p (pre i.val Yb ⋈ W) := by
    refine H_congr _ fun ω ω' => ?_
    simp only [pr_apply, Prod.mk.injEq, hYc]
  have := (upper.trans lower).trans mid
  change Hc p (Zb i) W ≤ Hc p (Zb i) (pre i.val Yb ⋈ W)
  unfold Hc at this ⊢
  rw [e1, e2] at this
  linarith

/-! ### Single-letter laws at a uniform time -/

include hn

/-- The average cross entropy bounds the conditional entropy at a random time from below. -/
lemma avg_ge {β γ : Type*} (f : Fin n → Ω → β) (g : Fin n → Ω → γ) (c : Fin n → ℝ)
    (h : ∀ i, c i ≤ Hc p (f i) (g i)) : (∑ i, c i) / n ≤ Hc (timed n p) (at_ f) (at_ g) := by
  rw [div_le_iff₀' (by exact_mod_cast hn)]
  exact (sum_le_sum fun i _ => h i).trans (avg_le r.law hn f g)

lemma tgibbsZ : Hc (timed n p) (at_ Zb) (at_ Xs ⋈ at_ As) ≤ (∑ i, cZ K p Xs As Zb i) / n := by
  have hp' := timed_isLaw r.law hn
  have h := Hc_le_cross hp' (f := at_ Zb) (g := at_ Xs ⋈ at_ As) (fun z xa => KZ K xa.1 xa.2 z)
    (fun z xa => (KZ_isLaw hc _ _).nonneg z) (fun xa t => (KZ_isLaw hc _ _).sum_le t)
    fun ω h => r.posZ _ _ ((div_pos_iff_of_pos_right (by exact_mod_cast hn)).1 h)
  refine h.trans_eq ?_
  rw [sum_timed, ← neg_div, ← sum_neg_distrib]; rfl

lemma tgibbsY : Hc (timed n p) (at_ Yb) (at_ Xs ⋈ at_ As ⋈ at_ Zb) ≤
    (∑ i, cY K p Xs As Zb Yb i) / n := by
  have hp' := timed_isLaw r.law hn
  have h := Hc_le_cross hp' (f := at_ Yb) (g := at_ Xs ⋈ at_ As ⋈ at_ Zb)
    (fun y xa => KY K xa.1 xa.2.1 xa.2.2 y)
    (fun z xa => (KY_isLaw hc _ _ _).nonneg z) (fun xa t => (KY_isLaw hc _ _ _).sum_le t)
    fun ω h => r.posY _ _ ((div_pos_iff_of_pos_right (by exact_mod_cast hn)).1 h)
  refine h.trans_eq ?_
  rw [sum_timed, ← neg_div, ← sum_neg_distrib]; rfl

lemma tZ : Hc (timed n p) (at_ Zb) (at_ Xs ⋈ at_ As) = (∑ i, cZ K p Xs As Zb i) / n := by
  refine le_antisymm (r.tgibbsZ hc hn) (r.avg_ge hc hn Zb (fun i => Xs i ⋈ As i) _ fun i => ?_)
  refine (r.lawZ i).trans (Hc_anti r.law _ fun ω ω' h => ?_)
  simp only [pr_apply, Prod.mk.injEq] at h ⊢
  exact ⟨r.input _ _ _ h.2.2, r.relay _ _ _ h.1⟩

lemma tYV : (∑ i, cY K p Xs As Zb Yb i) / n ≤
    Hc (timed n p) (at_ Yb) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ taux E Yb Zb) := by
  refine r.avg_ge hc hn Yb (fun i => (Xs i ⋈ As i ⋈ Zb i) ⋈ (fun _ => i) ⋈ aux E Yb Zb i) _
    fun i => (r.futureY hc i).trans (Hc_anti r.law _ fun ω ω' h => ?_)
  simp only [pr_apply, Prod.mk.injEq, aux] at h ⊢
  exact ⟨⟨r.input _ _ _ h.2.2.2, r.relay _ _ _ (pre_eq.2 fun j _ => all_eq.1 h.2.1 j),
    all_eq.1 h.2.2.1 i⟩, trivial, r.corr _ _ h.2.1 h.2.2.1,
    pre_eq.2 fun j _ => all_eq.1 h.2.2.1 j, h.1⟩

lemma tYU : (∑ i, cY K p Xs As Zb Yb i) / n ≤
    Hc (timed n p) (at_ Yb) ((at_ Xs ⋈ at_ As ⋈ at_ Zb) ⋈ Uaux Zb Yb) := by
  refine r.avg_ge hc hn Yb (fun i => (Xs i ⋈ As i ⋈ Zb i) ⋈ (fun _ => i) ⋈
    aux (fun _ => ()) Zb Yb i) _ fun i => (r.lawY i).trans (Hc_anti r.law _ fun ω ω' h => ?_)
  simp only [pr_apply, Prod.mk.injEq, aux] at h ⊢
  exact ⟨⟨r.input _ _ _ h.2.2.2, r.relay _ _ _ (pre_eq.2 fun j _ => all_eq.1 h.2.1 j),
    all_eq.1 h.2.2.1 i⟩, trivial, trivial, h.1, suf_eq.2 fun j _ => all_eq.1 h.2.2.1 j⟩

lemma tZU (hs : NoSelfInterference K) : (∑ i, cZ K p Xs As Zb i) / n ≤
    Hc (timed n p) (at_ Zb) ((at_ Xs ⋈ at_ As) ⋈ Uaux Zb Yb) := by
  refine r.avg_ge hc hn Zb (fun i => (Xs i ⋈ As i) ⋈ (fun _ => i) ⋈
    aux (fun _ => ()) Zb Yb i) _ fun i => (r.futureZ_past hc hs i).trans
      (Hc_anti r.law _ fun ω ω' h => ?_)
  simp only [pr_apply, Prod.mk.injEq, aux] at h ⊢
  exact ⟨⟨r.input _ _ _ h.2.2.2.2, r.relay _ _ _ h.2.2.1⟩, trivial, trivial, h.1, h.2.1⟩

lemma tY : Hc (timed n p) (at_ Yb) (at_ Xs ⋈ at_ As ⋈ at_ Zb) =
    (∑ i, cY K p Xs As Zb Yb i) / n :=
  le_antisymm (r.tgibbsY hc hn) ((r.tYV hc hn).trans (Hc_anti (timed_isLaw r.law hn) _
    fun _ _ h => (Prod.ext_iff.1 h).1))

end Repaired

end RelayInitialSlope
