import Conjectures.RelayInitialSlope.Model
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The one-auxiliary exponent bound for a single code

The experiment is conditioned on correct decoding. A uniform random time and the auxiliary made of
the pipe index, the relay past and the destination future turn it into a single-letter law whose
objective is at most the exponent of the code.
-/

set_option linter.unusedSectionVars false

open Finset
open scoped Classical

namespace RelayInitialSlope

variable {X A Y Z : Type*} [Fintype Y] [Fintype Z] {n M ℓ : ℕ}

/-! ### Expansions for an abstract block experiment -/

section block
variable {Ω μ 𝒥 : Type*} [Fintype Ω] {p : Ω → ℝ}

/-- The sum of conditional entropies is at most `n` times the one at a random time. -/
lemma avg_le (hp : IsLaw p) (hn : 0 < n) {β γ : Type*} (f : Fin n → Ω → β) (g : Fin n → Ω → γ) :
    ∑ i, Hc p (f i) (g i) ≤ n * Hc (timed n p) (at_ f) (at_ g) := by
  have := avg_Hc_le hp hn (at_ f) (at_ g)
  rwa [div_le_iff₀' (by exact_mod_cast hn)] at this

lemma Hc_unit (hp : IsLaw p) {β : Type*} (f : Ω → β) : Hc p f (fun _ => ()) = H p f := by
  unfold Hc
  rw [H_const hp (f := fun _ => ()) fun _ _ => rfl, sub_zero]; hc

lemma block_le (hp : IsLaw p) (hn : 0 < n) {β γ : Type*} (f : Fin n → Ω → β) (g : Fin n → Ω → γ)
    (h : ∀ i ω ω', pre i.val f ω = pre i.val f ω' → g i ω = g i ω') :
    H p (all f) ≤ n * Hc (timed n p) (at_ f) (at_ g) := by
  rw [← Hc_unit hp (all f), chain_pre]
  exact le_trans (sum_le_sum fun i _ => Hc_anti hp _ fun _ _ e => h i _ _ (Prod.ext_iff.1 e).1)
    (avg_le hp hn f g)

lemma block_le_H (hp : IsLaw p) (hn : 0 < n) {β : Type*} (f : Fin n → Ω → β) :
    H p (all f) ≤ n * H (timed n p) (at_ f) := by
  rw [← Hc_unit (timed_isLaw hp hn)]
  exact block_le hp hn f (fun _ _ => ()) fun _ _ _ _ => rfl

/-- A variable which is a function of another one on the support adds no entropy. -/
lemma H_of_dec (hp : IsLaw p) {β γ : Type*} (f : Ω → β) (g : Ω → γ) (d : γ → β)
    (h : ∀ ω, 0 < p ω → d (g ω) = f ω) : H p (f ⋈ g) = H p g := by
  have h1 : Hc p f g ≤ 0 := by
    have := Hc_le_cross hp (f := f) (g := g) (fun m yj => if d yj = m then 1 else 0)
      (fun _ _ => by split_ifs <;> norm_num) (fun b t => by
        rw [sum_ite_eq]; split_ifs <;> norm_num) (fun ω h' => by simp [h ω h'])
    refine this.trans ?_
    rw [neg_nonpos]
    refine sum_nonneg fun ω _ => ?_
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · simp [h ω h0]
  have h2 := Hc_nonneg hp f g
  unfold Hc at h1 h2; linarith

variable {msg : Ω → μ} {Xs : Fin n → Ω → X} {As : Fin n → Ω → A} {Ys : Fin n → Ω → Y}
  {Zs : Fin n → Ω → Z} {Js : Ω → 𝒥}

/-- The auxiliary at time `i`: pipe index, relay past and destination future. -/
def aux (Js : Ω → 𝒥) (Ys : Fin n → Ω → Y) (Zs : Fin n → Ω → Z) (i : Fin n) :
    Ω → 𝒥 × (Fin n → Option Z) × (Fin n → Option Y) :=
  Js ⋈ pre i.val Zs ⋈ suf (i.val + 1) Ys

/-- The auxiliary at the random time, together with the time. -/
def taux (Js : Ω → 𝒥) (Ys : Fin n → Ω → Y) (Zs : Fin n → Ω → Z) :
    Fin n × Ω → Fin n × 𝒥 × (Fin n → Option Z) × (Fin n → Option Y) :=
  at_ fun i => (fun _ => i) ⋈ aux Js Ys Zs i

variable (hp : IsLaw p) (hn : 0 < n)
  (hX : ∀ i ω ω', msg ω = msg ω' → Xs i ω = Xs i ω')
  (hA : ∀ i : Fin n, ∀ ω ω', pre i.val Zs ω = pre i.val Zs ω' → As i ω = As i ω')
  (hJ : ∀ ω ω', all Zs ω = all Zs ω' → Js ω = Js ω')
include hp hn

include hX hA in
lemma exp_b1 : Hc p (all Zs) msg ≤ n * Hc (timed n p) (at_ Zs) (at_ Xs ⋈ at_ As) := by
  rw [chain_pre]
  refine le_trans (sum_le_sum fun i _ => ?_) (avg_le hp hn Zs fun i => Xs i ⋈ As i)
  refine Hc_anti hp _ fun ω ω' h => ?_
  simp only [pr_apply, Prod.mk.injEq] at h ⊢
  exact ⟨hX _ _ _ h.2, hA _ _ _ h.1⟩

include hX hA hJ in
lemma exp_b2 : Hc p (all Ys) (all Zs ⋈ msg) ≤
    n * Hc (timed n p) (at_ Ys) (at_ Xs ⋈ at_ As ⋈ at_ Zs ⋈ taux Js Ys Zs) := by
  rw [chain_suf]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (avg_le hp hn Ys fun i => Xs i ⋈ As i ⋈ Zs i ⋈ (fun _ => i) ⋈ aux Js Ys Zs i)
  refine Hc_anti hp _ fun ω ω' h => ?_
  simp only [pr_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3⟩ := h
  have h4 : pre i.val Zs ω = pre i.val Zs ω' := pre_eq.2 fun j _ => all_eq.1 h2 j
  simp only [pr_apply, Prod.mk.injEq, aux]
  exact ⟨hX _ _ _ h3, hA _ _ _ h4, all_eq.1 h2 i, trivial, hJ _ _ h2, h4, h1⟩

include hX hA in
lemma exp_b3 : Hc p (all Zs) (msg ⋈ all Ys ⋈ Js) ≤
    n * Hc (timed n p) (at_ Zs) (at_ Xs ⋈ at_ As ⋈ at_ Ys ⋈ taux Js Ys Zs) := by
  rw [chain_pre]
  refine le_trans (sum_le_sum fun i _ => ?_)
    (avg_le hp hn Zs fun i => Xs i ⋈ As i ⋈ Ys i ⋈ (fun _ => i) ⋈ aux Js Ys Zs i)
  refine Hc_anti hp _ fun ω ω' h => ?_
  simp only [pr_apply, Prod.mk.injEq] at h
  obtain ⟨h1, h2, h3, h4⟩ := h
  have h5 : suf (i.val + 1) Ys ω = suf (i.val + 1) Ys ω' := suf_eq.2 fun j _ => all_eq.1 h3 j
  simp only [pr_apply, Prod.mk.injEq, aux]
  exact ⟨hX _ _ _ h2, hA _ _ _ h1, all_eq.1 h3 i, trivial, h4, h1, h5⟩

lemma exp_b4 [Fintype 𝒥] [Nonempty 𝒥] : H p (all Ys ⋈ Js) ≤
    n * H (timed n p) (at_ Ys) + Real.logb 2 (Fintype.card 𝒥) := by
  have h1 := Hc_le_card hp Js (all Ys)
  have h2 := block_le_H hp hn Ys
  have : H p (all Ys ⋈ Js) = H p (Js ⋈ all Ys) := by hc
  unfold Hc at h1; linarith

lemma exp_cond
    (hA : ∀ i : Fin n, ∀ ω ω', Js ω = Js ω' → pre i.val Zs ω = pre i.val Zs ω' → As i ω = As i ω')
    {β : Type*} (F : Fin n → Ω → β) :
    n * Hc (timed n p) (at_ F) (taux Js Ys Zs ⋈ at_ As) =
      ∑ i, Hc p (F i) (pre i.val Zs ⋈ suf (i.val + 1) Ys ⋈ Js) := by
  have hn' : (n : ℝ) ≠ 0 := by positivity
  have h1 := Hc_timed hp hn (at_ F) (taux Js Ys Zs ⋈ at_ As) fun _ _ h => by
    simp only [pr_apply, Prod.mk.injEq, taux, at_] at h; exact h.1.1
  rw [h1, mul_div_cancel₀ _ hn']
  refine sum_congr rfl fun i _ => ?_
  change Hc p (F i) (((fun _ => i) ⋈ aux Js Ys Zs i) ⋈ As i) = _
  unfold Hc
  congr 1 <;> refine H_congr _ fun ω ω' => ?_ <;>
  · have := hA i ω ω'
    simp only [pr_apply, Prod.mk.injEq, aux]; tauto

/-- The telescoping step, with the auxiliary determining the relay input. -/
lemma exp_tele
    (hA : ∀ i : Fin n, ∀ ω ω', Js ω = Js ω' → pre i.val Zs ω = pre i.val Zs ω' → As i ω = As i ω') : H p (all Zs ⋈ Js) - H p (all Ys ⋈ Js) =
    n * (Hc (timed n p) (at_ Zs) (taux Js Ys Zs ⋈ at_ As) -
      Hc (timed n p) (at_ Ys) (taux Js Ys Zs ⋈ at_ As)) := by
  have t := telescope p Zs Ys Js
  rw [sum_sub_distrib, ← exp_cond hp hn hA, ← exp_cond hp hn hA] at t
  rw [mul_sub]; exact t.symm

end block

namespace RelayCode

variable (c : RelayCode X A Y Z n M ℓ) (K : X → A → Y × Z → ℝ)

/-- The experiment conditioned on correct decoding. -/
noncomputable def tilt (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : ℝ :=
  if c.Ok ω then c.joint K ω / c.success K else 0

/-- The message. -/
def msg (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : Fin M := ω.1
/-- The source input at time `i`. -/
def Xs (i : Fin n) (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : X := c.enc ω.1 i
/-- The relay input at time `i`. -/
def As (i : Fin n) (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : A := c.act i ω.2.2
/-- The destination observation at time `i`. -/
def Ys (i : Fin n) (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : Y := ω.2.1 i
/-- The relay observation at time `i`. -/
def Zs (i : Fin n) (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : Z := ω.2.2 i
/-- The index sent through the pipe. -/
def Js (ω : Fin M × (Fin n → Y) × (Fin n → Z)) : Fin ℓ := c.index ω.2.2

variable {c K}

lemma joint_nonneg (hK : IsRelayChannel K) (ω) : 0 ≤ c.joint K ω :=
  mul_nonneg (by positivity) (prod_nonneg fun _ _ => (hK _ _).nonneg _)

lemma tilt_isLaw (hK : IsRelayChannel K) (hs : 0 < c.success K) : IsLaw (c.tilt K) where
  nonneg ω := by
    unfold tilt; split_ifs; exacts [div_nonneg (joint_nonneg hK ω) hs.le, le_rfl]
  sum_one := by
    have : ∀ ω, c.tilt K ω = (if c.Ok ω then c.joint K ω else 0) / c.success K := fun ω => by
      unfold tilt; split_ifs <;> simp
    simp only [this, ← sum_div]
    exact div_self hs.ne'

lemma tilt_ok {ω} (h : 0 < c.tilt K ω) : c.Ok ω := by
  by_contra h'; simp [tilt, h'] at h

lemma tilt_pos (hs : 0 < c.success K) {ω} (h : 0 < c.tilt K ω) :
    0 < c.joint K ω := by
  have := tilt_ok h
  rw [tilt, ite_eq_left this] at h
  exact (div_pos_iff_of_pos_right hs).1 h

lemma factor_pos (hK : IsRelayChannel K) {ω} (h : 0 < c.joint K ω) (i : Fin n) :
    0 < K (c.Xs i ω) (c.As i ω) (Ys i ω, Zs i ω) := by
  refine ((hK _ _).nonneg _).lt_of_ne fun h0 => ?_
  have : ∏ i, K (c.enc ω.1 i) (c.act i ω.2.2) (ω.2.1 i, ω.2.2 i) = 0 :=
    prod_eq_zero (mem_univ i) h0.symm
  rw [joint, this, mul_zero] at h
  exact lt_irrefl _ h

lemma As_eq {i : Fin n} {ω ω' : Fin M × (Fin n → Y) × (Fin n → Z)}
    (h : pre i.val Zs ω = pre i.val Zs ω') : c.As i ω = c.As i ω' := by
  unfold As act
  congr 1; funext j
  exact pre_eq.1 h j.1 j.2

lemma Xs_eq {i : Fin n} {ω ω' : Fin M × (Fin n → Y) × (Fin n → Z)}
    (h : msg ω = msg ω') : c.Xs i ω = c.Xs i ω' := by
  unfold Xs; rw [show ω.1 = ω'.1 from h]

lemma Js_eq {ω ω' : Fin M × (Fin n → Y) × (Fin n → Z)}
    (h : all Zs ω = all Zs ω') : c.Js ω = c.Js ω' := by
  unfold Js; rw [show ω.2.2 = ω'.2.2 from h]

/-- The entropy of the conditioned experiment. This is the identity (3) of the written proof. -/
lemma tilt_entropy (hK : IsRelayChannel K) (hs : 0 < c.success K) (hM : 0 < M) :
    -Real.logb 2 (c.success K) = Real.logb 2 M - H (c.tilt K) (msg ⋈ all Zs ⋈ all Ys) -
      ∑ i, ∑ ω, c.tilt K ω * Real.logb 2 (K (c.Xs i ω) (c.As i ω) (Ys i ω, Zs i ω)) := by
  have hp := tilt_isLaw hK hs
  have hm : ∀ ω, mass (c.tilt K) (msg ⋈ all Zs ⋈ all Ys) ω = c.tilt K ω := fun ω => by
    unfold mass
    rw [sum_eq_single ω]
    · simp
    · rintro ⟨m, y, z⟩ _ h
      refine ite_eq_right fun h' => h ?_
      simp only [pr_apply, Prod.mk.injEq] at h'
      exact Prod.ext h'.1 (Prod.ext h'.2.2 h'.2.1)
    · simp
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have key : ∀ ω, c.tilt K ω * Real.logb 2 (c.tilt K ω) =
      c.tilt K ω * (-Real.logb 2 M - Real.logb 2 (c.success K)) +
      ∑ i, c.tilt K ω * Real.logb 2 (K (c.Xs i ω) (c.As i ω) (Ys i ω, Zs i ω)) := fun ω => by
    rcases (hp.nonneg ω).eq_or_lt with h0 | h0
    · simp [← h0]
    · have j := tilt_pos hs h0
      have e : c.tilt K ω = c.joint K ω / c.success K := by rw [tilt, ite_eq_left (tilt_ok h0)]
      have hne : ∏ i, K (c.enc ω.1 i) (c.act i ω.2.2) (ω.2.1 i, ω.2.2 i) ≠ 0 :=
        prod_ne_zero_iff.2 fun i _ => (factor_pos hK j i).ne'
      have hl : Real.logb 2 (∏ i, K (c.enc ω.1 i) (c.act i ω.2.2) (ω.2.1 i, ω.2.2 i)) =
          ∑ i, Real.logb 2 (K (c.enc ω.1 i) (c.act i ω.2.2) (ω.2.1 i, ω.2.2 i)) :=
        Real.logb_prod _ _ fun i _ => (factor_pos hK j i).ne'
      rw [← mul_sum, ← mul_add]; congr 1
      rw [e, Real.logb_div j.ne' hs.ne', joint, Real.logb_mul (by positivity) hne, Real.logb_inv, hl]
      simp only [Xs, As, Ys, Zs]; ring
  unfold H
  simp only [hm, key]
  rw [sum_add_distrib, ← sum_mul, hp.sum_one, sum_comm]; ring

lemma timed_factor_pos (hK : IsRelayChannel K) (hs : 0 < c.success K) (hn : 0 < n) :
    ∀ ω, 0 < timed n (c.tilt K) ω →
      0 < K (at_ c.Xs ω) (at_ c.As ω) (at_ Ys ω, at_ Zs ω) := fun ω h =>
  factor_pos hK (tilt_pos hs ((div_pos_iff_of_pos_right (by exact_mod_cast hn)).1 h)) ω.1

/-- The conditioned experiment at a uniform time has objective at most the exponent. -/
theorem objective_le (hK : IsRelayChannel K) (hs : 0 < c.success K) (hM : 0 < M) (hn : 0 < n)
    {R : ℝ} (hR : Real.logb 2 ℓ ≤ n * R) :
    objective (timed n (c.tilt K)) K (at_ c.Xs) (at_ c.As) (at_ Ys) (at_ Zs) (taux c.Js Ys Zs)
      (Real.logb 2 M / n) R ≤ -Real.logb 2 (c.success K) / n := by
  have hp := tilt_isLaw hK hs
  have hp' := timed_isLaw hp hn
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  have hE := tilt_entropy hK hs hM
  have hpos := timed_factor_pos hK hs hn
  have hℓ : Nonempty (Fin ℓ) := by
    obtain ⟨ω, -, -⟩ := Finset.exists_ne_zero_of_sum_ne_zero (s := univ) (f := c.tilt K)
      (by rw [hp.sum_one]; exact one_ne_zero)
    exact ⟨c.index ω.2.2⟩
  have hD := DK_eq hp' hpos
  rw [sum_timed] at hD
  have hD' : ∑ i, ∑ ω, c.tilt K ω * Real.logb 2 (K (c.Xs i ω) (c.As i ω) (Ys i ω, Zs i ω)) =
      n * (-Hc (timed n (c.tilt K)) (at_ Ys ⋈ at_ Zs) (at_ c.Xs ⋈ at_ c.As) -
        DK (timed n (c.tilt K)) K (at_ c.Xs) (at_ c.As) (at_ Ys) (at_ Zs)) := by
    rw [hD]; field_simp; simp only [at_]; ring
  rw [hD'] at hE
  have hX : ∀ i, ∀ ω ω', msg ω = msg ω' → c.Xs i ω = c.Xs i ω' := fun _ _ _ h => Xs_eq h
  have hA : ∀ i : Fin n, ∀ ω ω', pre i.val Zs ω = pre i.val Zs ω' → c.As i ω = c.As i ω' :=
    fun _ _ _ h => As_eq h
  have hJ : ∀ ω ω', all Zs ω = all Zs ω' → c.Js ω = c.Js ω' := fun _ _ h => Js_eq h
  have hdec : H (c.tilt K) (msg ⋈ all Ys ⋈ c.Js) = H (c.tilt K) (all Ys ⋈ c.Js) :=
    H_of_dec hp msg (all Ys ⋈ c.Js) (fun yj => c.dec yj.1 yj.2) fun ω h => tilt_ok h
  have hmsg : H (c.tilt K) msg ≤ Real.logb 2 M := by
    have : Nonempty (Fin M) := ⟨⟨0, hM⟩⟩
    simpa using H_le_card hp (msg (Y := Y) (Z := Z) (n := n) (M := M))
  have b1 := exp_b1 hp hn hX hA
  have b2 := exp_b2 (Ys := Ys) hp hn hX hA hJ
  have b3 := exp_b3 (Ys := Ys) (Js := c.Js) hp hn hX hA
  have b4 := exp_b4 (Ys := Ys) (Js := c.Js) hp hn
  have b5 := exp_tele (Ys := Ys) (Js := c.Js) hp hn fun i ω ω' _ h => hA i ω ω' h
  have b6 := block_le hp hn Zs c.As hA
  have f1 := Lq_eq (timed n (c.tilt K)) (at_ c.Xs) (at_ c.As) (at_ Ys) (at_ Zs) (taux c.Js Ys Zs)
  have f2 := Fq_eq (timed n (c.tilt K)) (at_ c.Xs) (at_ c.As) (at_ Ys) (at_ Zs) (taux c.Js Ys Zs)
  have f3 := Bq_eq (timed n (c.tilt K)) (at_ c.Xs) (at_ c.As) (at_ Ys) (at_ Zs) (taux c.Js Ys Zs)
  rw [Fintype.card_fin] at b4
  generalize timed n (c.tilt K) = p' at *
  generalize c.tilt K = p at *
  have id1 : H p (msg ⋈ all Zs ⋈ all Ys) =
      H p msg + Hc p (all Zs) msg + Hc p (all Ys) (all Zs ⋈ msg) := by
    unfold Hc
    have e1 : H p (msg ⋈ all Zs ⋈ all Ys) = H p (all Ys ⋈ all Zs ⋈ msg) := by hc
    rw [e1]; ring
  have id2 : H p (msg ⋈ all Zs ⋈ all Ys) = H p (all Ys ⋈ c.Js) +
      Hc p (all Zs) (msg ⋈ all Ys ⋈ c.Js) := by
    have e1 : H p (msg ⋈ all Zs ⋈ all Ys) = H p (all Zs ⋈ msg ⋈ all Ys ⋈ c.Js) := by
      refine H_congr _ fun ω ω' => ?_
      have := hJ ω ω'
      simp only [pr_apply, Prod.mk.injEq]; tauto
    unfold Hc; rw [e1, hdec]; ring
  have id3 : H p (all Zs ⋈ c.Js) = H p (all Zs) := by
    refine H_congr _ fun ω ω' => ?_
    have := hJ ω ω'
    simp only [pr_apply, Prod.mk.injEq]; tauto
  rw [le_div_iff₀' hn', hE]
  have hr : n * (Real.logb 2 M / n) = Real.logb 2 M := mul_div_cancel₀ _ hn'.ne'
  unfold objective
  rw [mul_add, mul_max_of_nonneg _ _ hn'.le, mul_max_of_nonneg _ _ hn'.le, ← max_add_add_left,
    ← max_add_add_left]
  refine max_le ?_ (max_le ?_ ?_)
  · rw [f1, id1]; linarith
  · rw [f2, id2, mul_sub, hr]; linarith
  · rw [f3, id2, mul_sub, mul_sub, hr]; linarith

end RelayCode

end RelayInitialSlope
