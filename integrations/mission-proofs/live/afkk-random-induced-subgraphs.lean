import Mathlib
import Definitions.Def_Prove2MeAFKKRegular
set_option maxHeartbeats 20000000
set_option exponentiation.threshold 1000


/-!
# Random induced subgraphs can keep the full independence number

Formalization of `results/afkk-random-induced-subgraphs/proof.md`: the recursive
quadratic-polynomial construction, its deterministic upper bound, the probabilistic lower bound
(averaged over random marks, with a fixed marking chosen by the probabilistic method), the
iteration with the stated constants, and the consequence that Conjecture 2.9 of
Alon–Friedgut–Kalai–Kindler (arXiv:2208.06858v2) is false.

Probabilities are explicit weighted finite sums: product weights over Boolean (or
Boolean-and-mark) configurations, converted to sums over vertex subsets in `retainProb`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedTactic false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.unreachableTactic false

namespace AFKKRandomInducedSubgraphs

open Finset

noncomputable section

/-! ## Finite product measures as explicit weighted sums -/

/-- Real indicator of a proposition. -/
def ind (P : Prop) : ℝ := @ite _ P (Classical.propDecidable P) 1 0

lemma ind_pos {P : Prop} (h : P) : ind P = 1 := by
  simp [ind, h]

lemma ind_neg {P : Prop} (h : ¬P) : ind P = 0 := by
  simp [ind, h]

lemma ind_nonneg (P : Prop) : 0 ≤ ind P := by
  by_cases h : P <;> simp [ind, h]

lemma ind_le_one (P : Prop) : ind P ≤ 1 := by
  by_cases h : P <;> simp [ind, h]

lemma ind_mono {P Q : Prop} (h : P → Q) : ind P ≤ ind Q := by
  by_cases hP : P
  · rw [ind_pos hP, ind_pos (h hP)]
  · rw [ind_neg hP]; exact ind_nonneg Q

lemma ind_not (P : Prop) : ind (¬P) = 1 - ind P := by
  by_cases h : P
  · rw [ind_pos h, ind_neg (not_not_intro h)]; ring
  · rw [ind_neg h, ind_pos h]; ring

lemma ind_and (P Q : Prop) : ind (P ∧ Q) = ind P * ind Q := by
  by_cases hP : P <;> by_cases hQ : Q <;> simp [ind, hP, hQ]

lemma ind_or_le (P Q : Prop) : ind (P ∨ Q) ≤ ind P + ind Q := by
  by_cases hP : P
  · rw [ind_pos (Or.inl hP), ind_pos hP]; linarith [ind_nonneg Q]
  · by_cases hQ : Q
    · rw [ind_pos (Or.inr hQ), ind_pos hQ]; linarith [ind_nonneg P]
    · rw [ind_neg (by tauto)]; linarith [ind_nonneg P, ind_nonneg Q]

lemma ind_exists_le {ι : Type*} (s : Finset ι) (P : ι → Prop) :
    ind (∃ i ∈ s, P i) ≤ ∑ i ∈ s, ind (P i) := by
  by_cases h : ∃ i ∈ s, P i
  · obtain ⟨i, hi, hPi⟩ := h
    rw [ind_pos ⟨i, hi, hPi⟩]
    calc (1 : ℝ) = ind (P i) := (ind_pos hPi).symm
      _ ≤ ∑ i ∈ s, ind (P i) :=
        Finset.single_le_sum (f := fun i => ind (P i)) (fun j _ => ind_nonneg _) hi
  · rw [ind_neg h]; exact Finset.sum_nonneg (fun j _ => ind_nonneg _)

lemma ind_forall {ι : Type*} [Fintype ι] (P : ι → Prop) :
    ind (∀ i, P i) = ∏ i, ind (P i) := by
  by_cases h : ∀ i, P i
  · rw [ind_pos h]; exact (Finset.prod_eq_one (fun i _ => ind_pos (h i))).symm
  · push Not at h
    obtain ⟨i, hi⟩ := h
    rw [ind_neg (fun h' => hi (h' i))]
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ind_neg hi)).symm

/-- Product weight of a configuration `f : J → T` with coordinate weight `ν`. -/
def wt {J T : Type*} [Fintype J] (ν : T → ℝ) (f : J → T) : ℝ := ∏ j, ν (f j)

/-- Expectation of `H` under the product of the coordinate weights `ν`. -/
def ex {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T] (ν : T → ℝ)
    (H : (J → T) → ℝ) : ℝ :=
  ∑ f : J → T, wt ν f * H f

section Prod

variable {J T : Type*} [Fintype J] [DecidableEq J] [Fintype T]

lemma wt_nonneg {ν : T → ℝ} (hν : ∀ t, 0 ≤ ν t) (f : J → T) : 0 ≤ wt ν f :=
  Finset.prod_nonneg (fun j _ => hν _)

lemma ex_mono {ν : T → ℝ} (hν : ∀ t, 0 ≤ ν t) {H H' : (J → T) → ℝ}
    (h : ∀ f, H f ≤ H' f) : ex ν H ≤ ex ν H' :=
  Finset.sum_le_sum (fun f _ => mul_le_mul_of_nonneg_left (h f) (wt_nonneg hν f))

lemma ex_nonneg {ν : T → ℝ} (hν : ∀ t, 0 ≤ ν t) {H : (J → T) → ℝ}
    (h : ∀ f, 0 ≤ H f) : 0 ≤ ex ν H :=
  Finset.sum_nonneg (fun f _ => mul_nonneg (wt_nonneg hν f) (h f))

lemma ex_add (ν : T → ℝ) (H H' : (J → T) → ℝ) :
    ex ν (fun f => H f + H' f) = ex ν H + ex ν H' := by
  simp [ex, mul_add, Finset.sum_add_distrib]

lemma ex_sub (ν : T → ℝ) (H H' : (J → T) → ℝ) :
    ex ν (fun f => H f - H' f) = ex ν H - ex ν H' := by
  simp [ex, mul_sub, Finset.sum_sub_distrib]

lemma ex_const_mul (ν : T → ℝ) (c : ℝ) (H : (J → T) → ℝ) :
    ex ν (fun f => c * H f) = c * ex ν H := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun f _ => by ring)

lemma ex_sum {ι : Type*} (s : Finset ι) (ν : T → ℝ) (H : ι → (J → T) → ℝ) :
    ex ν (fun f => ∑ i ∈ s, H i f) = ∑ i ∈ s, ex ν (H i) := by
  simp only [ex, Finset.mul_sum]
  exact Finset.sum_comm

/-- Product of independent coordinate factors. -/
lemma ex_prod (ν : T → ℝ) (χ : J → T → ℝ) :
    ex ν (fun f => ∏ j, χ j (f j)) = ∏ j, ∑ t, ν t * χ j t := by
  rw [Fintype.prod_sum]
  unfold ex wt
  exact Finset.sum_congr rfl (fun f _ => (Finset.prod_mul_distrib).symm)

lemma ex_one (ν : T → ℝ) (hν : ∑ t, ν t = 1) : ex ν (fun _ : J → T => (1 : ℝ)) = 1 := by
  have := ex_prod (J := J) ν (fun _ _ => 1)
  simp only [Finset.prod_const_one, mul_one, hν] at this
  exact this

/-- Marginal of one coordinate. -/
lemma ex_single (ν : T → ℝ) (hν : ∑ t, ν t = 1) (j₀ : J) (A : T → ℝ) :
    ex ν (fun f => A (f j₀)) = ∑ t, ν t * A t := by
  have h := ex_prod (J := J) ν (fun j t => if j = j₀ then A t else 1)
  have e1 : (fun f : J → T => ∏ j, (if j = j₀ then A (f j) else 1)) = fun f => A (f j₀) := by
    funext f; simp [Finset.prod_ite_eq']
  have e2 : (∏ j, ∑ t, ν t * (if j = j₀ then A t else 1)) = ∑ t, ν t * A t := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₀)]
    rw [Finset.prod_eq_one]
    · simp
    · intro j hj
      simp [Finset.ne_of_mem_erase hj, hν]
  rw [e1, e2] at h
  exact h

/-- Two distinct coordinates are independent. -/
lemma ex_pair (ν : T → ℝ) (hν : ∑ t, ν t = 1) {j₁ j₂ : J} (hne : j₁ ≠ j₂) (A B : T → ℝ) :
    ex ν (fun f => A (f j₁) * B (f j₂)) = (∑ t, ν t * A t) * (∑ t, ν t * B t) := by
  have h := ex_prod (J := J) ν
    (fun j t => if j = j₁ then A t else if j = j₂ then B t else 1)
  have key : ∀ (g : J → ℝ), (∀ j, j ≠ j₁ → j ≠ j₂ → g j = 1) →
      ∏ j, g j = g j₁ * g j₂ := by
    intro g hg
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j₁)]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_erase.2 ⟨hne.symm, Finset.mem_univ j₂⟩)]
    rw [Finset.prod_eq_one, mul_one]
    intro j hj
    have h2 := Finset.ne_of_mem_erase hj
    have h1 := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hj)
    exact hg j h1 h2
  have e1 : (fun f : J → T => ∏ j, (if j = j₁ then A (f j) else if j = j₂ then B (f j) else 1))
      = fun f => A (f j₁) * B (f j₂) := by
    funext f
    rw [key (fun j => if j = j₁ then A (f j) else if j = j₂ then B (f j) else 1)]
    · simp [hne.symm]
    · intro j h1 h2; simp [h1, h2]
  have e2 : (∏ j, ∑ t, ν t * (if j = j₁ then A t else if j = j₂ then B t else 1))
      = (∑ t, ν t * A t) * (∑ t, ν t * B t) := by
    rw [key (fun j => ∑ t, ν t * (if j = j₁ then A t else if j = j₂ then B t else 1))]
    · simp [hne.symm]
    · intro j h1 h2; simp [h1, h2, hν]
  rw [e1, e2] at h
  exact h

/-- Pushing a product measure forward along a coordinatewise map. -/
lemma ex_push {B : Type*} [Fintype B] [DecidableEq B] (ν : T → ℝ) (φ : T → B)
    (H : (J → B) → ℝ) :
    ex ν (fun f => H (fun j => φ (f j))) =
      ex (fun c => ∑ t, ν t * ind (φ t = c)) H := by
  have hH : ∀ f : J → T, H (fun j => φ (f j)) =
      ∑ b : J → B, H b * ∏ j, ind (φ (f j) = b j) := by
    intro f
    rw [Finset.sum_eq_single (fun j => φ (f j))]
    · rw [Finset.prod_eq_one (fun j _ => ind_pos rfl), mul_one]
    · intro b _ hb
      have : ∃ j, φ (f j) ≠ b j := by
        by_contra hc; push Not at hc; exact hb (funext fun j => (hc j).symm)
      obtain ⟨j, hj⟩ := this
      rw [Finset.prod_eq_zero (Finset.mem_univ j) (ind_neg hj), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  calc ex ν (fun f => H (fun j => φ (f j)))
      = ex ν (fun f => ∑ b : J → B, H b * ∏ j, ind (φ (f j) = b j)) := by
        simp only [ex]; exact Finset.sum_congr rfl (fun f _ => by rw [hH f])
    _ = ∑ b : J → B, ex ν (fun f => H b * ∏ j, ind (φ (f j) = b j)) := ex_sum _ _ _
    _ = ∑ b : J → B, H b * ∏ j, ∑ t, ν t * ind (φ t = b j) := by
        refine Finset.sum_congr rfl (fun b _ => ?_)
        rw [ex_const_mul, ex_prod ν (fun j t => ind (φ t = b j))]
    _ = ex (fun c => ∑ t, ν t * ind (φ t = c)) H := by
        simp only [ex, wt]
        exact Finset.sum_congr rfl (fun b _ => by ring)

end Prod

/-- Bernoulli weight. -/
def bern (p : ℝ) (c : Bool) : ℝ := if c then p else 1 - p

lemma bern_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (c : Bool) : 0 ≤ bern p c := by
  cases c <;> simp [bern] <;> linarith

lemma bern_sum (p : ℝ) : ∑ c, bern p c = 1 := by
  simp [bern, Fintype.sum_bool]

/-- Monotonicity in the retention probability for down-closed events (coupling). -/
lemma ex_bern_mono {J : Type*} [Fintype J] [DecidableEq J] {q q' : ℝ}
    (hq : 0 ≤ q) (hqq : q ≤ q') (hq' : q' ≤ 1) (E : (J → Bool) → Prop)
    (hE : ∀ b b' : J → Bool, (∀ j, b j = true → b' j = true) → E b' → E b) :
    ex (bern q') (fun b => ind (E b)) ≤ ex (bern q) (fun b => ind (E b)) := by
  let u : Fin 3 → ℝ := ![1 - q', q' - q, q]
  have hu : ∀ t, 0 ≤ u t := by
    intro t; fin_cases t <;> simp [u] <;> linarith
  let φ' : Fin 3 → Bool := fun x => decide (x ≠ 0)
  let φ : Fin 3 → Bool := fun x => decide (x = 2)
  have h1 : (fun c => ∑ t, u t * ind (φ' t = c)) = bern q' := by
    funext c
    cases c <;> simp [Fin.sum_univ_three, u, φ', bern, ind] <;> ring
  have h2 : (fun c => ∑ t, u t * ind (φ t = c)) = bern q := by
    funext c
    cases c <;> simp [Fin.sum_univ_three, u, φ, bern, ind] <;> ring
  rw [← h1, ← h2, ← ex_push, ← ex_push]
  apply ex_mono hu
  intro f
  apply ind_mono
  apply hE
  intro j hj
  simp only [φ, φ', decide_eq_true_eq] at hj ⊢
  rw [hj]; decide

section Reindex

variable {T : Type*} [Fintype T]

/-- A product over a disjoint union splits into independent factors. -/
lemma ex_sum_split {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : T → ℝ) (H : (α → T) → ℝ) (H' : (β → T) → ℝ) :
    ex ν (fun f : α ⊕ β → T => H (fun a => f (Sum.inl a)) * H' (fun b => f (Sum.inr b))) =
      ex ν H * ex ν H' := by
  unfold ex
  rw [← (Equiv.sumArrowEquivProdArrow α β T).symm.sum_comp, Fintype.sum_prod_type,
    Finset.sum_mul_sum]
  refine Finset.sum_congr rfl (fun g _ => Finset.sum_congr rfl (fun h _ => ?_))
  have : wt ν ((Equiv.sumArrowEquivProdArrow α β T).symm (g, h)) = wt ν g * wt ν h := by
    simp only [wt, Fintype.prod_sum_type]; rfl
  rw [this]
  change wt ν g * wt ν h * (H g * H' h) = _
  ring

lemma ex_inl {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : T → ℝ) (hν : ∑ t, ν t = 1) (H : (α → T) → ℝ) :
    ex ν (fun f : α ⊕ β → T => H (fun a => f (Sum.inl a))) = ex ν H := by
  have := ex_sum_split (β := β) ν H (fun _ => 1)
  rw [ex_one ν hν, mul_one] at this
  simpa using this

lemma ex_inr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : T → ℝ) (hν : ∑ t, ν t = 1) (H : (β → T) → ℝ) :
    ex ν (fun f : α ⊕ β → T => H (fun b => f (Sum.inr b))) = ex ν H := by
  have := ex_sum_split (α := α) ν (fun _ => 1) H
  rw [ex_one ν hν, one_mul] at this
  simpa using this

/-- Currying a product index. -/
lemma ex_curry {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ν : T → ℝ) (H : (α × β → T) → ℝ) :
    ex ν H = ex (wt ν) (fun k : α → β → T => H (fun x => k x.1 x.2)) := by
  unfold ex
  rw [← (Equiv.curry α β T).symm.sum_comp]
  refine Finset.sum_congr rfl (fun k _ => ?_)
  congr 1
  simp only [wt, Fintype.prod_prod_type]
  rfl

/-- Splitting a product state into two independent components. -/
lemma ex_prod_state {J A M : Type*} [Fintype J] [DecidableEq J] [Fintype A] [Fintype M]
    (ν₁ : A → ℝ) (ν₂ : M → ℝ) (H : (J → A) → (J → M) → ℝ) :
    ex (fun s : A × M => ν₁ s.1 * ν₂ s.2) (fun f => H (fun j => (f j).1) (fun j => (f j).2)) =
      ex ν₂ (fun μ => ex ν₁ (fun b => H b μ)) := by
  unfold ex
  rw [← (Equiv.arrowProdEquivProdArrow J (fun _ => A) (fun _ => M)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun μ _ => ?_)
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp only [wt, Equiv.arrowProdEquivProdArrow_symm_apply, Finset.prod_mul_distrib]
  ring

/-- Probabilistic method: some outcome is at most the average. -/
lemma exists_le_of_ex_le {J : Type*} [Fintype J] [DecidableEq J] (ν : T → ℝ)
    (hν0 : ∀ t, 0 ≤ ν t) (hν : ∑ t, ν t = 1) (g : (J → T) → ℝ) (B : ℝ) (h : ex ν g ≤ B) :
    ∃ f, g f ≤ B := by
  by_contra hc
  push Not at hc
  have h1 : ex ν (fun _ : J → T => B) = B := by
    have := ex_const_mul (J := J) ν B (fun _ => 1)
    rw [ex_one ν hν, mul_one] at this
    simpa using this
  have hpos : ∃ f : J → T, 0 < wt ν f := by
    by_contra hc'
    push Not at hc'
    have := ex_one (J := J) ν hν
    unfold ex at this
    have : ∑ f : J → T, wt ν f * 1 ≤ 0 :=
      Finset.sum_nonpos (fun f _ => by rw [mul_one]; exact hc' f)
    linarith
  obtain ⟨f₀, hf₀⟩ := hpos
  have : 0 < ex ν (fun f => g f - B) := by
    unfold ex
    apply Finset.sum_pos'
    · intro f _; exact mul_nonneg (wt_nonneg hν0 f) (by linarith [hc f])
    · exact ⟨f₀, Finset.mem_univ _, mul_pos hf₀ (by linarith [hc f₀])⟩
  rw [ex_sub, h1] at this
  linarith

/-- The image law of a Boolean test is a Bernoulli law. -/
lemma push_bool_eq_bern (ν : T → ℝ) (hν : ∑ t, ν t = 1) (φ : T → Bool) :
    (fun c => ∑ t, ν t * ind (φ t = c)) = bern (∑ t, ν t * ind (φ t = true)) := by
  funext c
  cases c
  · simp only [bern]
    rw [← hν, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun t _ => ?_)
    cases h : φ t <;> simp [ind]
  · rfl

end Reindex

/-! ## Independent sets -/

section Graphs

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The retained set `b` contains an independent set of `G` of size `K`. -/
def succ (G : SimpleGraph V) (K : ℕ) (b : V → Bool) : Prop :=
  ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K ∧ ∀ v ∈ I, b v = true

/-- Every independent set of `G` has at most `K` vertices. -/
def upper (G : SimpleGraph V) (K : ℕ) : Prop :=
  ∀ I : Finset V, G.IsIndepSet (I : Set V) → I.card ≤ K

/-- Probability, under independent retention with probability `p`, that the retained
vertices contain no independent set of size `K`. -/
def Pfail (G : SimpleGraph V) (K : ℕ) (p : ℝ) : ℝ :=
  ex (bern p) (fun b => ind (¬ succ G K b))

lemma not_succ_down (G : SimpleGraph V) (K : ℕ) (b b' : V → Bool)
    (h : ∀ v, b v = true → b' v = true) (h' : ¬ succ G K b') : ¬ succ G K b := by
  rintro ⟨I, hI, hc, hb⟩
  exact h' ⟨I, hI, hc, fun v hv => h v (hb v hv)⟩

lemma Pfail_anti (G : SimpleGraph V) (K : ℕ) {q q' : ℝ} (hq : 0 ≤ q) (hqq : q ≤ q')
    (hq' : q' ≤ 1) : Pfail G K q' ≤ Pfail G K q :=
  ex_bern_mono hq hqq hq' _ (fun b b' h h' => not_succ_down G K b b' h h')

lemma Pfail_nonneg (G : SimpleGraph V) (K : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    0 ≤ Pfail G K p :=
  ex_nonneg (bern_nonneg h0 h1) (fun _ => ind_nonneg _)

end Graphs

/-! ## The single step of the construction -/

/-- Integer quadratic polynomials `a + b x + c x^2` with coefficients in `{0, …, q-1}`. -/
abbrev Poly (q : ℕ) := Fin q × Fin q × Fin q

/-- Evaluation of a polynomial of `Poly q`. -/
def pev {q : ℕ} (P : Poly q) (x : ℕ) : ℕ := P.1.val + P.2.1.val * x + P.2.2.val * x ^ 2

/-- Range for the first label coordinate: `0 ≤ d ≤ (m+1)(q-1)`. -/
abbrev NN (q m : ℕ) : ℕ := (m + 1) * (q - 1) + 1

/-- Allowed labels: group `0` is `A` with labels `(a,b) ∈ D²`; group `x ≥ 1` is `B_x` with labels
`(d,c)`, `0 ≤ d ≤ (x+1)(q-1)`, `c ∈ D`. -/
def allowed (q m : ℕ) (t : Fin (m + 1) × Fin (NN q m) × Fin q) : Bool :=
  if t.1.val = 0 then decide (t.2.1.val < q) else decide (t.2.1.val ≤ (t.1.val + 1) * (q - 1))

/-- A group together with an allowed label of that group. -/
abbrev Lab (q m : ℕ) := {t : Fin (m + 1) × Fin (NN q m) × Fin q // allowed q m t = true}

/-- Clique vertices: (group-label, slot), and one of `s` copies. -/
abbrev GV (q m K s : ℕ) := (Lab q m × Fin K) × Fin s

/-- Vertex type of the new graph: `q^3` copies of `V` plus the clique vertices. -/
abbrev VG (V : Type*) (q m K s : ℕ) := (Poly q × V) ⊕ GV q m K s

instance instDecEqGV (q m K s : ℕ) : DecidableEq (GV q m K s) := instDecidableEqProd

instance instDecEqVG (V : Type*) [DecidableEq V] (q m K s : ℕ) : DecidableEq (VG V q m K s) :=
  instDecidableEqSum

instance instFintypeVG (V : Type*) [Fintype V] (q m K s : ℕ) : Fintype (VG V q m K s) :=
  instFintypeSum _ _

section Step

variable {V : Type*} [Fintype V] [DecidableEq V] {q m K s : ℕ}

def grp (u : GV q m K s) : Fin (m + 1) := u.1.1.1.1
def lab (u : GV q m K s) : Fin (NN q m) × Fin q := u.1.1.1.2
def dl (u : GV q m K s) : ℕ := u.1.1.1.2.1.val
def cl (u : GV q m K s) : ℕ := u.1.1.1.2.2.val
def slot (u : GV q m K s) : Fin K := u.1.2

/-- Edges among clique vertices (rules: slot cliques, rule 1, rule 2, rule 3). -/
def grpRel (u u' : GV q m K s) : Prop :=
  (grp u = grp u' ∧ (slot u = slot u' ∨ lab u ≠ lab u')) ∨
  ((grp u).val = 0 ∧ (grp u').val ≠ 0 ∧ dl u' ≠ dl u + cl u * (grp u').val) ∨
  ((grp u).val ≠ 0 ∧ (grp u').val ≠ 0 ∧ grp u ≠ grp u' ∧ cl u ≠ cl u')

/-- Rule 4: a vertex of copy `P` with mark `x` sees the vertices of `B_x` with label `(d,c)`,
`d + c x^2 = P(x)`. Marks are `σ + 1 ∈ {1, …, m}`. -/
def crossRel (σ : Poly q × V → Fin m) (x : Poly q × V) (u : GV q m K s) : Prop :=
  (grp u).val = (σ x).val + 1 ∧ dl u + cl u * (grp u).val ^ 2 = pev x.1 (grp u).val

/-- The (one-directional) edge relation of the new graph. -/
def rel (F : SimpleGraph V) (σ : Poly q × V → Fin m) : VG V q m K s → VG V q m K s → Prop
  | Sum.inl x, Sum.inl y => x.1 = y.1 ∧ F.Adj x.2 y.2
  | Sum.inl x, Sum.inr u => crossRel σ x u
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr u, Sum.inr u' => grpRel u u'

/-- The graph `G` of the single step, for the marking `σ`. -/
def stepGraph (F : SimpleGraph V) (q m K s : ℕ) (σ : Poly q × V → Fin m) :
    SimpleGraph (VG V q m K s) :=
  SimpleGraph.fromRel (rel F σ)

lemma no_rel_of_indep {F : SimpleGraph V} {σ : Poly q × V → Fin m} {I : Finset (VG V q m K s)}
    (hI : (stepGraph F q m K s σ).IsIndepSet (I : Set (VG V q m K s)))
    {x y : VG V q m K s} (hx : x ∈ I) (hy : y ∈ I) (hne : x ≠ y) : ¬ rel F σ x y := by
  intro h
  exact hI (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) hne
    ((SimpleGraph.fromRel_adj _ _ _).2 ⟨hne, Or.inl h⟩)

lemma card_poly (q : ℕ) : Fintype.card (Poly q) = q ^ 3 := by
  simp [Fintype.card_prod]; ring

/-- Deterministic upper bound `α(G) ≤ (L+m)K` for every marking. -/
theorem step_upper (F : SimpleGraph V) (hm : 1 ≤ m) (hF : upper F K)
    (σ : Poly q × V → Fin m) : upper (stepGraph F q m K s σ) ((q ^ 3 + m) * K) := by
  intro I hI
  set A := I.toLeft with hAdef
  set B := I.toRight with hBdef
  have hcard : I.card = A.card + B.card := card_toLeft_add_card_toRight.symm
  -- copy fibres
  let AP : Poly q → Finset V := fun P => univ.filter (fun v => (P, v) ∈ A)
  have hA : A.card = ∑ P, (AP P).card := by
    rw [Finset.card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_univ _)]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    refine Finset.card_bij (fun x _ => x.2) ?_ ?_ ?_
    · intro x hx
      simp only [Finset.mem_filter] at hx
      simp only [AP, Finset.mem_filter, mem_univ, true_and]
      rw [← hx.2]; exact hx.1
    · intro x hx y hy hxy
      simp only [Finset.mem_filter] at hx hy
      exact Prod.ext (hx.2.trans hy.2.symm) hxy
    · intro v hv
      simp only [AP, Finset.mem_filter, mem_univ, true_and] at hv
      exact ⟨(P, v), by simp [hv], rfl⟩
  have hAP : ∀ P, (AP P).card ≤ K := by
    intro P
    apply hF
    intro v hv w hw hvw hadj
    simp only [AP, Finset.coe_filter, mem_univ, true_and, Set.mem_ofPred_eq, hAdef,
      Finset.mem_toLeft] at hv hw
    exact no_rel_of_indep hI hv hw (by simp [hvw]) ⟨rfl, hadj⟩
  -- group fibres
  let BG : Fin (m + 1) → Finset (GV q m K s) := fun g => B.filter (fun u => grp u = g)
  have hB : B.card = ∑ g, (BG g).card :=
    Finset.card_eq_sum_card_fiberwise (f := grp) (t := univ) (fun _ _ => mem_univ _)
  have hBG : ∀ g, (BG g).card ≤ K := by
    intro g
    have : (BG g).card ≤ (univ : Finset (Fin K)).card := by
      apply Finset.card_le_card_of_injOn slot (fun _ _ => mem_univ _)
      intro u hu u' hu' hs
      by_contra hne
      simp only [BG, Finset.coe_filter, hBdef, Finset.mem_toRight] at hu hu'
      exact no_rel_of_indep hI hu.1 hu'.1 (by simpa using hne)
        (Or.inl ⟨hu.2.trans hu'.2.symm, Or.inl hs⟩)
    simpa using this
  have hAle : A.card ≤ q ^ 3 * K := by
    rw [hA]
    calc ∑ P, (AP P).card ≤ ∑ _P : Poly q, K := Finset.sum_le_sum (fun P _ => hAP P)
      _ = q ^ 3 * K := by rw [Finset.sum_const, Finset.card_univ, card_poly, smul_eq_mul]
  by_cases hall : ∀ g, (BG g).Nonempty
  · -- every group is represented
    let u : Fin (m + 1) → GV q m K s := fun g => (hall g).choose
    have hu : ∀ g, u g ∈ B ∧ grp (u g) = g := by
      intro g
      have := (hall g).choose_spec
      simpa [BG] using this
    have huI : ∀ g, Sum.inr (u g) ∈ I := fun g => Finset.mem_toRight.1 (hu g).1
    let g0 : Fin (m + 1) := 0
    let g1 : Fin (m + 1) := ⟨1, by omega⟩
    have hal := (u g0).1.1.2
    have hg0 : (u g0).1.1.1.1 = g0 := (hu g0).2
    have ha : dl (u g0) < q := by
      simp only [allowed, hg0, g0, Fin.val_zero, ↓reduceIte, decide_eq_true_eq] at hal
      exact hal
    have hb : cl (u g0) < q := (u g0).1.1.1.2.2.isLt
    have hc : cl (u g1) < q := (u g1).1.1.1.2.2.isLt
    let T : Poly q := (⟨dl (u g0), ha⟩, ⟨cl (u g0), hb⟩, ⟨cl (u g1), hc⟩)
    have hd : ∀ g : Fin (m + 1), g.val ≠ 0 → dl (u g) = dl (u g0) + cl (u g0) * g.val := by
      intro g hg
      have hne : (Sum.inr (u g0) : VG V q m K s) ≠ Sum.inr (u g) := by
        intro h; have := congrArg grp (Sum.inr_injective h)
        rw [(hu g0).2, (hu g).2] at this; exact hg (by rw [← this]; rfl)
      have := no_rel_of_indep hI (huI g0) (huI g) hne
      simp only [rel, grpRel] at this
      by_contra h'
      exact this (Or.inr (Or.inl ⟨by rw [(hu g0).2]; rfl, by rw [(hu g).2]; exact hg, by
        rw [(hu g).2]; exact h'⟩))
    have hcc : ∀ g : Fin (m + 1), g.val ≠ 0 → cl (u g) = cl (u g1) := by
      intro g hg
      by_cases hg1 : g = g1
      · rw [hg1]
      have hne : (Sum.inr (u g) : VG V q m K s) ≠ Sum.inr (u g1) := by
        intro h; have := congrArg grp (Sum.inr_injective h)
        rw [(hu g).2, (hu g1).2] at this; exact hg1 this
      have := no_rel_of_indep hI (huI g) (huI g1) hne
      simp only [rel, grpRel] at this
      by_contra h'
      refine this (Or.inr (Or.inr ⟨by rw [(hu g).2]; exact hg, by rw [(hu g1).2]; simp [g1],
        by rw [(hu g).2, (hu g1).2]; exact hg1, h'⟩))
    have hT : AP T = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro v hv
      simp only [AP, Finset.mem_filter, mem_univ, true_and, hAdef, Finset.mem_toLeft] at hv
      let x : Fin (m + 1) := ⟨(σ (T, v)).val + 1, by omega⟩
      have hx0 : x.val ≠ 0 := by simp [x]
      have := no_rel_of_indep hI hv (huI x) (by simp)
      apply this
      simp only [rel, crossRel]
      rw [(hu x).2]
      refine ⟨rfl, ?_⟩
      rw [hd x hx0, hcc x hx0]
      simp only [pev, T]
      try ring
    have hAle' : A.card ≤ (q ^ 3 - 1) * K := by
      rw [hA, ← Finset.add_sum_erase _ _ (mem_univ T), hT, Finset.card_empty, zero_add]
      calc ∑ P ∈ univ.erase T, (AP P).card ≤ ∑ _P ∈ univ.erase T, K :=
            Finset.sum_le_sum (fun P _ => hAP P)
        _ = (q ^ 3 - 1) * K := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
              card_poly, smul_eq_mul]
    have hBle : B.card ≤ (m + 1) * K := by
      rw [hB]
      calc ∑ g, (BG g).card ≤ ∑ _g : Fin (m + 1), K := Finset.sum_le_sum (fun g _ => hBG g)
        _ = (m + 1) * K := by simp
    have hq1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [hcard]
    calc A.card + B.card ≤ (q ^ 3 - 1) * K + (m + 1) * K := Nat.add_le_add hAle' hBle
      _ = (q ^ 3 + m) * K := by
        rw [← Nat.add_mul]; congr 1; omega
  · push Not at hall
    obtain ⟨g0, hg0⟩ := hall
    have hBle : B.card ≤ m * K := by
      rw [hB, ← Finset.add_sum_erase _ _ (mem_univ g0), hg0, Finset.card_empty, zero_add]
      calc ∑ g ∈ univ.erase g0, (BG g).card ≤ ∑ _g ∈ univ.erase g0, K :=
            Finset.sum_le_sum (fun g _ => hBG g)
        _ = m * K := by
            rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
              Fintype.card_fin, smul_eq_mul]; simp
    rw [hcard]
    calc A.card + B.card ≤ q ^ 3 * K + m * K := Nat.add_le_add hAle hBle
      _ = (q ^ 3 + m) * K := by ring

/-- A vertex of copy `P` with state `st = (retained, mark - 1)` survives the test against `T`
when it is retained and `P` and `T` differ at its mark. -/
def survive (P T : Poly q) (st : Bool × Fin m) : Bool :=
  st.1 && !(decide (pev P (st.2.val + 1) = pev T (st.2.val + 1)))

/-- Copy `P` fails the test against target `T`. -/
def testFail (F : SimpleGraph V) (K : ℕ) (P T : Poly q) (g : V → Bool × Fin m) : Prop :=
  ¬ succ F K (fun v => survive P T (g v))

/-- Copy `P` is bad: it fails the test against some other target. -/
def bad (F : SimpleGraph V) (K : ℕ) (P : Poly q) (g : V → Bool × Fin m) : Prop :=
  ∃ T ∈ univ.erase P, testFail F K P T g

/-- At least two copies are bad. -/
def twoBad (F : SimpleGraph V) (K : ℕ) (k : Poly q → V → Bool × Fin m) : Prop :=
  ∃ P ∈ (univ : Finset (Poly q)), ∃ P' ∈ univ.erase P, bad F K P (k P) ∧ bad F K P' (k P')

/-- Some slot has no retained vertex of some allowed label. -/
def missing (h : Lab q m × Fin K → Fin s → Bool × Fin m) : Prop :=
  ∃ c ∈ (univ : Finset (Lab q m × Fin K)), ∀ t, (h c t).1 = false

/-- The label prescribed by the target polynomial `T` in group `g`. -/
def labOf (T : Poly q) (g : Fin (m + 1)) : Lab q m :=
  ⟨(g, ⟨T.1.val + T.2.1.val * g.val, by
      have ha : T.1.val ≤ q - 1 := by have := T.1.isLt; omega
      have hb : T.2.1.val ≤ q - 1 := by have := T.2.1.isLt; omega
      have hg : g.val ≤ m := by have := g.isLt; omega
      have := Nat.add_le_add ha (Nat.mul_le_mul hb hg)
      show _ < (m + 1) * (q - 1) + 1
      nlinarith⟩,
    if g.val = 0 then T.2.1 else T.2.2), by
      have ha : T.1.val ≤ q - 1 := by have := T.1.isLt; omega
      have hb : T.2.1.val ≤ q - 1 := by have := T.2.1.isLt; omega
      unfold allowed
      split_ifs with hg
      · simp only [decide_eq_true_eq]; rw [hg]; simp
      · simp only [decide_eq_true_eq]
        have := Nat.add_le_add ha (Nat.mul_le_mul_right g.val hb)
        nlinarith⟩

/-- Deterministic lower bound: outside the two failure events the retained vertices contain an
independent set of size `(L+m)K`. -/
theorem step_lower (F : SimpleGraph V) (hq : 1 ≤ q) (f : VG V q m K s → Bool × Fin m)
    (h2 : ¬ twoBad F K (fun P v => f (Sum.inl (P, v))))
    (hmiss : ¬ missing (fun c t => f (Sum.inr (c, t)))) :
    succ (stepGraph F q m K s (fun x => (f (Sum.inl x)).2)) ((q ^ 3 + m) * K)
      (fun v => (f v).1) := by
  classical
  set k : Poly q → V → Bool × Fin m := fun P v => f (Sum.inl (P, v)) with hk
  set σ : Poly q × V → Fin m := fun x => (f (Sum.inl x)).2 with hσ
  have hT : ∃ T : Poly q, ∀ P, P ≠ T → ¬ bad F K P (k P) := by
    by_cases hb : ∃ P, bad F K P (k P)
    · obtain ⟨T, hT⟩ := hb
      exact ⟨T, fun P hP hbP => h2 ⟨T, mem_univ _, P, mem_erase.2 ⟨hP, mem_univ _⟩, hT, hbP⟩⟩
    · push Not at hb
      exact ⟨(⟨0, hq⟩, ⟨0, hq⟩, ⟨0, hq⟩), fun P _ => hb P⟩
  obtain ⟨T, hT⟩ := hT
  have hJ : ∀ P, P ≠ T → ∃ I : Finset V, F.IsIndepSet (I : Set V) ∧ I.card = K ∧
      ∀ v ∈ I, survive P T (k P v) = true := by
    intro P hP
    by_contra hc
    exact hT P hP ⟨T, mem_erase.2 ⟨fun h => hP h.symm, mem_univ _⟩, hc⟩
  choose! J hJind hJcard hJsurv using hJ
  have hsel : ∀ c : Lab q m × Fin K, ∃ t, (f (Sum.inr (c, t))).1 = true := by
    intro c
    by_contra hc
    push Not at hc
    exact hmiss ⟨c, mem_univ _, fun t => by simpa using hc t⟩
  choose tsel htsel using hsel
  let gv : Fin (m + 1) × Fin K → GV q m K s :=
    fun gk => ((labOf T gk.1, gk.2), tsel (labOf T gk.1, gk.2))
  have gv_grp : ∀ gk, grp (gv gk) = gk.1 := fun gk => rfl
  have gv_slot : ∀ gk, slot (gv gk) = gk.2 := fun gk => rfl
  have gv_dl : ∀ gk, dl (gv gk) = T.1.val + T.2.1.val * gk.1.val := fun gk => rfl
  have gv_cl : ∀ gk, cl (gv gk) = if gk.1.val = 0 then T.2.1.val else T.2.2.val := by
    intro gk; simp only [cl, gv, labOf]; split_ifs <;> rfl
  let emb : Poly q → V ↪ Poly q × V := fun P => ⟨fun v => (P, v), fun a b h => by
    simpa using h⟩
  let C : Finset (Poly q × V) := (univ.erase T).biUnion (fun P => (J P).map (emb P))
  let D : Finset (GV q m K s) := univ.image gv
  have memC : ∀ a : Poly q × V, a ∈ C ↔ a.1 ≠ T ∧ a.2 ∈ J a.1 := by
    intro a
    simp only [C, Finset.mem_biUnion, Finset.mem_erase, mem_univ, and_true, Finset.mem_map]
    constructor
    · rintro ⟨P, hP, w, hw, rfl⟩; exact ⟨hP, hw⟩
    · rintro ⟨h1, h2⟩; exact ⟨a.1, h1, a.2, h2, rfl⟩
  have memD : ∀ u, u ∈ D ↔ ∃ gk, gv gk = u := by
    intro u; simp [D]
  have gv_inj : Function.Injective gv := by
    intro a b h
    have h1 : a.1 = b.1 := by rw [← gv_grp a, ← gv_grp b, h]
    have h2 : a.2 = b.2 := by rw [← gv_slot a, ← gv_slot b, h]
    exact Prod.ext h1 h2
  have hCcard : C.card = (q ^ 3 - 1) * K := by
    rw [Finset.card_biUnion]
    · rw [Finset.sum_congr rfl (fun P hP => by
          rw [Finset.card_map, hJcard P (Finset.ne_of_mem_erase hP)])]
      rw [Finset.sum_const, Finset.card_erase_of_mem (mem_univ _), Finset.card_univ,
        card_poly, smul_eq_mul]
    · intro P _ P' _ hPP'
      show Disjoint _ _
      rw [Finset.disjoint_left]
      intro a ha ha'
      simp only [Finset.mem_map] at ha ha'
      obtain ⟨w, _, rfl⟩ := ha
      obtain ⟨w', _, hw'⟩ := ha'
      exact hPP' (congrArg Prod.fst hw').symm
  have hDcard : D.card = (m + 1) * K := by
    rw [Finset.card_image_of_injective _ gv_inj]; simp
  refine ⟨C.disjSum D, ?_, ?_, ?_⟩
  · -- independence
    have key : ∀ x y, x ∈ C.disjSum D → y ∈ C.disjSum D → x ≠ y → ¬ rel F σ x y := by
      intro x y hx hy hne
      rcases x with a | u <;> rcases y with b | u'
      · simp only [Finset.inl_mem_disjSum, memC] at hx hy
        rintro ⟨h1, h2⟩
        have hb2 : b.2 ∈ J a.1 := by rw [h1]; exact hy.2
        have hne' : a.2 ≠ b.2 := by
          intro h; exact hne (by rw [Prod.ext h1 h])
        exact hJind a.1 hx.1 (Finset.mem_coe.2 hx.2) (Finset.mem_coe.2 hb2) hne' h2
      · simp only [Finset.inl_mem_disjSum, Finset.inr_mem_disjSum, memC, memD] at hx hy
        obtain ⟨gk, rfl⟩ := hy
        rintro ⟨h1, h2⟩
        rw [gv_grp] at h1 h2
        rw [gv_dl, gv_cl] at h2
        have hg0 : gk.1.val ≠ 0 := by rw [h1]; omega
        simp only [hg0, ↓reduceIte] at h2
        have hs := hJsurv a.1 hx.1 a.2 hx.2
        simp only [survive, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at hs
        apply hs.2
        have : (k a.1 a.2).2.val + 1 = gk.1.val := by rw [h1]
        rw [this, ← h2]
        simp only [pev]
      · simp [rel]
      · simp only [Finset.inr_mem_disjSum, memD] at hx hy
        obtain ⟨gk, rfl⟩ := hx
        obtain ⟨gk', rfl⟩ := hy
        simp only [rel, grpRel, gv_grp, gv_slot, gv_dl, gv_cl]
        rintro (⟨h1, h2⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3, h4⟩)
        · rcases h2 with h2 | h2
          · exact hne (by rw [Prod.ext h1 h2])
          · apply h2
            simp only [lab, gv, labOf, h1]
        · simp only [h1, h2, ↓reduceIte] at h3
          exact h3 (by ring)
        · simp only [h1, h2, ↓reduceIte] at h4
          exact h4 rfl
    intro x hx y hy hne hadj
    rw [stepGraph, SimpleGraph.fromRel_adj] at hadj
    rcases hadj.2 with h | h
    · exact key x y hx hy hne h
    · exact key y x hy hx (Ne.symm hne) h
  · rw [Finset.card_disjSum, hCcard, hDcard]
    have hq1 : 1 ≤ q ^ 3 := Nat.one_le_pow _ _ (by omega)
    rw [← Nat.add_mul]; congr 1; omega
  · intro x hx
    rcases x with a | u
    · simp only [Finset.inl_mem_disjSum, memC] at hx
      have hs := hJsurv a.1 hx.1 a.2 hx.2
      simp only [survive, Bool.and_eq_true] at hs
      exact hs.1
    · simp only [Finset.inr_mem_disjSum, memD] at hx
      obtain ⟨gk, rfl⟩ := hx
      exact htsel _

/-! ### Probability estimates of the single step -/

/-- Coordinate weight of the joint law: retained with probability `p`, uniform mark. -/
def jw (p : ℝ) (m : ℕ) (st : Bool × Fin m) : ℝ := bern p st.1 * (1 / (m : ℝ))

omit [Fintype V] [DecidableEq V] in
lemma jw_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (st : Bool × Fin m) : 0 ≤ jw p m st :=
  mul_nonneg (bern_nonneg h0 h1 _) (by positivity)

omit [Fintype V] [DecidableEq V] in
lemma jw_sum (p : ℝ) (hm : 1 ≤ m) : ∑ st, jw p m st = 1 := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have h : ∀ b : Bool, ∑ x : Fin m, jw p m (b, x) = bern p b := by
    intro b
    simp only [jw, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  rw [Fintype.sum_prod_type]
  simp only [h]
  exact bern_sum p

omit [Fintype V] [DecidableEq V] in
lemma sum_ind_eq_card {α : Type*} [Fintype α] (R : α → Prop) [DecidablePred R] :
    ∑ x, ind (R x) = ((univ.filter R).card : ℝ) := by
  rw [Finset.card_filter]
  push_cast
  refine Finset.sum_congr rfl (fun x _ => ?_)
  by_cases h : R x <;> simp [ind, h]

/-- Distinct quadratics agree at most at two arguments. -/
lemma quad_eq_of_three {a b c a' b' c' x y z : ℤ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (e1 : a + b * x + c * x ^ 2 = a' + b' * x + c' * x ^ 2)
    (e2 : a + b * y + c * y ^ 2 = a' + b' * y + c' * y ^ 2)
    (e3 : a + b * z + c * z ^ 2 = a' + b' * z + c' * z ^ 2) :
    a = a' ∧ b = b' ∧ c = c' := by
  have h1 : (x - y) * ((b - b') + (c - c') * (x + y)) = 0 := by linear_combination e1 - e2
  have h1' : (b - b') + (c - c') * (x + y) = 0 :=
    (mul_eq_zero.1 h1).resolve_left (sub_ne_zero.2 hxy)
  have h2 : (x - z) * ((b - b') + (c - c') * (x + z)) = 0 := by linear_combination e1 - e3
  have h2' : (b - b') + (c - c') * (x + z) = 0 :=
    (mul_eq_zero.1 h2).resolve_left (sub_ne_zero.2 hxz)
  have h3 : (y - z) * (c - c') = 0 := by linear_combination h1' - h2'
  have hc : c - c' = 0 := (mul_eq_zero.1 h3).resolve_left (sub_ne_zero.2 hyz)
  have hb : b - b' = 0 := by linear_combination h1' - (x + y) * hc
  have ha : a - a' = 0 := by linear_combination e1 - x * hb - x ^ 2 * hc
  exact ⟨by linarith, by linarith, by linarith⟩

lemma roots_card_le {P T : Poly q} (hPT : P ≠ T) :
    (univ.filter (fun x : Fin m => pev P (x.val + 1) = pev T (x.val + 1))).card ≤ 2 := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx, y, hy, z, hz, hxy, hxz, hyz⟩ := Finset.two_lt_card.1 hc
  replace hx := (Finset.mem_filter.1 hx).2
  replace hy := (Finset.mem_filter.1 hy).2
  replace hz := (Finset.mem_filter.1 hz).2
  simp only [pev] at hx hy hz
  have cx := congrArg (fun n : ℕ => (n : ℤ)) hx
  have cy := congrArg (fun n : ℕ => (n : ℤ)) hy
  have cz := congrArg (fun n : ℕ => (n : ℤ)) hz
  push_cast at cx cy cz
  have hxy' : ((x.val : ℤ) + 1) ≠ (y.val : ℤ) + 1 := by
    intro h; apply hxy; exact Fin.ext (by exact_mod_cast (by linarith : (x.val : ℤ) = y.val))
  have hxz' : ((x.val : ℤ) + 1) ≠ (z.val : ℤ) + 1 := by
    intro h; apply hxz; exact Fin.ext (by exact_mod_cast (by linarith : (x.val : ℤ) = z.val))
  have hyz' : ((y.val : ℤ) + 1) ≠ (z.val : ℤ) + 1 := by
    intro h; apply hyz; exact Fin.ext (by exact_mod_cast (by linarith : (y.val : ℤ) = z.val))
  obtain ⟨ha, hb, hc⟩ := quad_eq_of_three hxy' hxz' hyz' cx cy cz
  apply hPT
  refine Prod.ext (Fin.ext (by exact_mod_cast ha)) (Prod.ext (Fin.ext (by exact_mod_cast hb))
    (Fin.ext (by exact_mod_cast hc)))

omit [Fintype V] [DecidableEq V] in
/-- The survival probability of a vertex in a test is at least `p₀`. -/
lemma survive_prob {p0 p1 : ℝ} (hm : 1 ≤ m) (hp1 : 0 ≤ p1) (hpm : p0 * m ≤ p1 * (m - 2))
    {P T : Poly q} (hPT : P ≠ T) :
    p0 ≤ ∑ st, jw p1 m st * ind (survive P T st = true) := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have e : ∑ st, jw p1 m st * ind (survive P T st = true) =
      p1 * (1 / (m : ℝ)) * ∑ x : Fin m, ind (¬ (pev P (x.val + 1) = pev T (x.val + 1))) := by
    rw [Finset.mul_sum, Fintype.sum_prod_type, Fintype.sum_bool]
    simp only [jw, bern, survive, ↓reduceIte, Bool.true_and, Bool.false_and,
      Bool.false_eq_true, ind_neg (not_false), mul_zero, Finset.sum_const_zero, add_zero]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    congr 1
    by_cases h : pev P (x.val + 1) = pev T (x.val + 1) <;> simp [h, ind]
  rw [e]
  have hcnt : (m : ℝ) - 2 ≤ ∑ x : Fin m, ind (¬ (pev P (x.val + 1) = pev T (x.val + 1))) := by
    have h1 : ∑ x : Fin m, ind (¬ (pev P (x.val + 1) = pev T (x.val + 1))) =
        m - ∑ x : Fin m, ind (pev P (x.val + 1) = pev T (x.val + 1)) := by
      simp only [ind_not, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul, mul_one]
    rw [h1, sum_ind_eq_card]
    have := roots_card_le (m := m) hPT
    have : ((univ.filter (fun x : Fin m => pev P (x.val + 1) = pev T (x.val + 1))).card : ℝ)
        ≤ 2 := by exact_mod_cast this
    linarith
  have : p1 * (m - 2) ≤ p1 * ∑ x : Fin m, ind (¬ (pev P (x.val + 1) = pev T (x.val + 1))) :=
    mul_le_mul_of_nonneg_left hcnt hp1
  rw [show ∀ S : ℝ, p1 * (1 / (m : ℝ)) * S = (p1 * S) / m from fun S => by ring,
    le_div_iff₀ hm']
  nlinarith

/-- A single test fails with probability at most `η`. -/
lemma prob_test (F : SimpleGraph V) (K : ℕ) {p0 p1 η : ℝ} (hm : 1 ≤ m) (hp0 : 0 ≤ p0)
    (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hpm : p0 * m ≤ p1 * (m - 2))
    (hη : Pfail F K p0 ≤ η) {P T : Poly q} (hPT : P ≠ T) :
    ex (jw p1 m) (fun g : V → Bool × Fin m => ind (testFail F K P T g)) ≤ η := by
  have h1 := ex_push (J := V) (jw p1 m) (survive P T) (fun b => ind (¬ succ F K b))
  rw [push_bool_eq_bern _ (jw_sum p1 hm)] at h1
  unfold testFail
  rw [h1]
  refine le_trans ?_ hη
  apply ex_bern_mono hp0 (survive_prob hm hp1 hpm hPT)
  · calc ∑ st, jw p1 m st * ind (survive P T st = true) ≤ ∑ st, jw p1 m st :=
          Finset.sum_le_sum (fun st _ => by
            have := jw_nonneg (m := m) hp1 hp1' st
            nlinarith [ind_le_one (survive P T st = true)])
      _ = 1 := jw_sum p1 hm
  · exact fun b b' h h' => not_succ_down F K b b' h h'

lemma prob_bad (F : SimpleGraph V) (K : ℕ) {p0 p1 η : ℝ} (hm : 1 ≤ m) (hp0 : 0 ≤ p0)
    (hp0' : p0 ≤ 1) (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hpm : p0 * m ≤ p1 * (m - 2))
    (hη : Pfail F K p0 ≤ η) (P : Poly q) :
    ex (jw p1 m) (fun g : V → Bool × Fin m => ind (bad F K P g)) ≤ (q : ℝ) ^ 3 * η := by
  have hη0 : 0 ≤ η := le_trans (Pfail_nonneg F K hp0 hp0') hη
  calc ex (jw p1 m) (fun g : V → Bool × Fin m => ind (bad F K P g))
      ≤ ex (jw p1 m) (fun g => ∑ T ∈ univ.erase P, ind (testFail F K P T g)) :=
        ex_mono (jw_nonneg hp1 hp1') (fun g => ind_exists_le _ _)
    _ = ∑ T ∈ univ.erase P, ex (jw p1 m) (fun g => ind (testFail F K P T g)) := ex_sum _ _ _
    _ ≤ ∑ T ∈ univ.erase P, η := Finset.sum_le_sum (fun T hT =>
        prob_test F K hm hp0 hp1 hp1' hpm hη (Finset.ne_of_mem_erase hT).symm)
    _ ≤ ∑ _T : Poly q, η := Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
        (fun _ _ _ => hη0)
    _ = (q : ℝ) ^ 3 * η := by
        rw [Finset.sum_const, Finset.card_univ, card_poly, nsmul_eq_mul]; push_cast; ring

lemma prob_twoBad (F : SimpleGraph V) (K : ℕ) {p0 p1 η : ℝ} (hm : 1 ≤ m) (hp0 : 0 ≤ p0)
    (hp0' : p0 ≤ 1) (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) (hpm : p0 * m ≤ p1 * (m - 2))
    (hη : Pfail F K p0 ≤ η) :
    ex (wt (jw p1 m)) (fun k : Poly q → V → Bool × Fin m => ind (twoBad F K k)) ≤
      ((q : ℝ) ^ 3) ^ 4 * η ^ 2 := by
  have hν : ∑ g : V → Bool × Fin m, wt (jw p1 m) g = 1 := by
    have := ex_one (J := V) (jw p1 m) (jw_sum p1 hm)
    simpa [ex] using this
  have hwt : ∀ g : V → Bool × Fin m, 0 ≤ wt (jw p1 m) g := wt_nonneg (jw_nonneg hp1 hp1')
  have hpb : ∀ P : Poly q, ∑ g : V → Bool × Fin m, wt (jw p1 m) g * ind (bad F K P g) ≤
      (q : ℝ) ^ 3 * η := fun P => prob_bad F K hm hp0 hp0' hp1 hp1' hpm hη P
  have hpb0 : ∀ P : Poly q, 0 ≤ ∑ g : V → Bool × Fin m, wt (jw p1 m) g * ind (bad F K P g) :=
    fun P => Finset.sum_nonneg (fun g _ => mul_nonneg (hwt g) (ind_nonneg _))
  have hpt : ∀ k : Poly q → V → Bool × Fin m, ind (twoBad F K k) ≤
      ∑ P, ∑ P' ∈ univ.erase P, ind (bad F K P (k P)) * ind (bad F K P' (k P')) := by
    intro k
    refine le_trans (ind_exists_le _ _) (Finset.sum_le_sum (fun P _ => ?_))
    refine le_trans (ind_exists_le _ _) (Finset.sum_le_sum (fun P' _ => ?_))
    rw [ind_and]
  have hLη : 0 ≤ (q : ℝ) ^ 3 * η :=
    mul_nonneg (by positivity) (le_trans (Pfail_nonneg F K hp0 hp0') hη)
  calc ex (wt (jw p1 m)) (fun k : Poly q → V → Bool × Fin m => ind (twoBad F K k))
      ≤ ex (wt (jw p1 m)) (fun k => ∑ P, ∑ P' ∈ univ.erase P,
          ind (bad F K P (k P)) * ind (bad F K P' (k P'))) := ex_mono hwt hpt
    _ = ∑ P, ∑ P' ∈ univ.erase P, ex (wt (jw p1 m))
          (fun k : Poly q → V → Bool × Fin m => ind (bad F K P (k P)) * ind (bad F K P' (k P')))
        := by
          rw [ex_sum]; exact Finset.sum_congr rfl (fun P _ => ex_sum _ _ _)
    _ ≤ ∑ _P : Poly q, ∑ _P' : Poly q, ((q : ℝ) ^ 3 * η) ^ 2 := by
          refine Finset.sum_le_sum (fun P _ => ?_)
          refine le_trans (Finset.sum_le_sum (fun P' hP' => ?_))
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _)
              (fun _ _ _ => sq_nonneg _))
          rw [ex_pair _ hν (Finset.ne_of_mem_erase hP').symm (fun g => ind (bad F K P g))
            (fun g => ind (bad F K P' g)), sq]
          exact mul_le_mul (hpb P) (hpb P') (hpb0 P') hLη
    _ = ((q : ℝ) ^ 3) ^ 4 * η ^ 2 := by
          simp only [Finset.sum_const, Finset.card_univ, card_poly, nsmul_eq_mul]
          push_cast; ring

omit [Fintype V] [DecidableEq V] in
lemma prob_missing {p1 : ℝ} (hm : 1 ≤ m) (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1) :
    ex (wt (jw p1 m)) (fun k : Lab q m × Fin K → Fin s → Bool × Fin m => ind (missing k)) ≤
      (Fintype.card (Lab q m) : ℝ) * K * (1 - p1) ^ s := by
  have hm' : (m : ℝ) ≠ 0 := by positivity
  have hν : ∑ g : Fin s → Bool × Fin m, wt (jw p1 m) g = 1 := by
    have := ex_one (J := Fin s) (jw p1 m) (jw_sum p1 hm)
    simpa [ex] using this
  have hwt : ∀ g : Fin s → Bool × Fin m, 0 ≤ wt (jw p1 m) g := wt_nonneg (jw_nonneg hp1 hp1')
  have hone : ∑ st, jw p1 m st * ind (st.1 = false) = 1 - p1 := by
    simp only [jw, Fintype.sum_prod_type, Fintype.sum_bool, bern, ↓reduceIte,
      Bool.false_eq_true, Bool.true_eq_false, ind_neg (not_false), ind_pos, mul_zero,
      Finset.sum_const_zero, zero_add, mul_one, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp
  calc ex (wt (jw p1 m)) (fun k : Lab q m × Fin K → Fin s → Bool × Fin m => ind (missing k))
      ≤ ex (wt (jw p1 m)) (fun k : Lab q m × Fin K → Fin s → Bool × Fin m =>
          ∑ c, ind (∀ t, (k c t).1 = false)) :=
        ex_mono hwt (fun k => ind_exists_le _ _)
    _ = ∑ c : Lab q m × Fin K, ex (wt (jw p1 m))
          (fun k : Lab q m × Fin K → Fin s → Bool × Fin m => ind (∀ t, (k c t).1 = false)) :=
        ex_sum _ _ _
    _ = ∑ _c : Lab q m × Fin K, (1 - p1) ^ s := by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [ex_single _ hν c (fun g => ind (∀ t, (g t).1 = false))]
        have := ex_prod (J := Fin s) (jw p1 m) (fun _ st => ind (st.1 = false))
        simp only [hone, Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
        rw [← this]
        unfold ex
        refine Finset.sum_congr rfl (fun g _ => ?_)
        rw [ind_forall]
    _ = (Fintype.card (Lab q m) : ℝ) * K * (1 - p1) ^ s := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
          nsmul_eq_mul]
        push_cast; ring

/-- **Single step.** Some fixed marking gives a graph with `α ≤ (L+m)K` whose failure probability
at retention `p₁` is at most `L⁴η² + |labels|·K·(1-p₁)^s` (inequality (1) of the proof). -/
theorem step_exists (F : SimpleGraph V) (K q m s : ℕ) (p0 p1 η : ℝ) (hq : 1 ≤ q) (hm : 1 ≤ m)
    (hp0 : 0 ≤ p0) (hp0' : p0 ≤ 1) (hp1 : 0 ≤ p1) (hp1' : p1 ≤ 1)
    (hpm : p0 * m ≤ p1 * (m - 2)) (hF : upper F K) (hη : Pfail F K p0 ≤ η) :
    ∃ σ : Poly q × V → Fin m, upper (stepGraph F q m K s σ) ((q ^ 3 + m) * K) ∧
      Pfail (stepGraph F q m K s σ) ((q ^ 3 + m) * K) p1 ≤
        ((q : ℝ) ^ 3) ^ 4 * η ^ 2 + (Fintype.card (Lab q m) : ℝ) * K * (1 - p1) ^ s := by
  set B : ℝ := ((q : ℝ) ^ 3) ^ 4 * η ^ 2 + (Fintype.card (Lab q m) : ℝ) * K * (1 - p1) ^ s
  have hjw := jw_nonneg (m := m) hp1 hp1'
  have joint : ex (jw p1 m) (fun f : VG V q m K s → Bool × Fin m =>
      ind (¬ succ (stepGraph F q m K s (fun x => (f (Sum.inl x)).2)) ((q ^ 3 + m) * K)
        (fun v => (f v).1))) ≤ B := by
    have hpt : ∀ f : VG V q m K s → Bool × Fin m,
        ind (¬ succ (stepGraph F q m K s (fun x => (f (Sum.inl x)).2)) ((q ^ 3 + m) * K)
          (fun v => (f v).1)) ≤
        ind (twoBad F K (fun P v => f (Sum.inl (P, v)))) +
          ind (missing (fun c t => f (Sum.inr (c, t)))) := by
      intro f
      refine le_trans (ind_mono ?_) (ind_or_le _ _)
      intro h
      by_contra hc
      push Not at hc
      exact h (step_lower F hq f hc.1 hc.2)
    refine le_trans (ex_mono hjw hpt) ?_
    rw [ex_add]
    have e1 : ex (jw p1 m) (fun f : VG V q m K s → Bool × Fin m =>
        ind (twoBad F K (fun P v => f (Sum.inl (P, v))))) =
        ex (wt (jw p1 m)) (fun k : Poly q → V → Bool × Fin m => ind (twoBad F K k)) := by
      rw [ex_inl (β := GV q m K s) (jw p1 m) (jw_sum p1 hm)
        (fun g : Poly q × V → Bool × Fin m => ind (twoBad F K (fun P v => g (P, v))))]
      rw [ex_curry]
    have e2 : ex (jw p1 m) (fun f : VG V q m K s → Bool × Fin m =>
        ind (missing (fun c t => f (Sum.inr (c, t))))) =
        ex (wt (jw p1 m)) (fun k : Lab q m × Fin K → Fin s → Bool × Fin m => ind (missing k)) := by
      rw [ex_inr (α := Poly q × V) (jw p1 m) (jw_sum p1 hm)
        (fun g : GV q m K s → Bool × Fin m => ind (missing (fun c t => g (c, t))))]
      rw [ex_curry]
    rw [e1, e2]
    exact add_le_add (prob_twoBad F K hm hp0 hp0' hp1 hp1' hpm hη) (prob_missing hm hp1 hp1')
  have hsplit := ex_prod_state (J := VG V q m K s) (bern p1) (fun _ : Fin m => 1 / (m : ℝ))
    (fun b μ => ind (¬ succ (stepGraph F q m K s (fun x => μ (Sum.inl x))) ((q ^ 3 + m) * K) b))
  have hjw' : (fun st : Bool × Fin m => bern p1 st.1 * (fun _ : Fin m => 1 / (m : ℝ)) st.2) =
      jw p1 m := rfl
  rw [hjw'] at hsplit
  rw [hsplit] at joint
  have hu : ∑ _x : Fin m, 1 / (m : ℝ) = 1 := by
    have : (m : ℝ) ≠ 0 := by positivity
    simp [Finset.sum_const, Finset.card_univ]; field_simp
  obtain ⟨μ, hμ⟩ := exists_le_of_ex_le (fun _ : Fin m => 1 / (m : ℝ)) (fun _ => by positivity)
    hu _ B joint
  exact ⟨fun x => μ (Sum.inl x), step_upper F hm hF _, hμ⟩

end Step

/-! ## Parameters of the iteration and arithmetic -/

/-- `h_j = (j+8)^3`. -/
def hh (j : ℕ) : ℕ := (j + 8) ^ 3
/-- `η_j = 2^{-h_j}`. -/
def eta (j : ℕ) : ℝ := (1 / 2 : ℝ) ^ hh j
/-- `p_j = p (1 - 1/(2(j+1)))`. -/
def pp (p : ℝ) (j : ℕ) : ℝ := p * (1 - 1 / (2 * ((j : ℝ) + 1)))
/-- `s_j = ⌈4 h_j / p⌉`. -/
def ss (p : ℝ) (j : ℕ) : ℕ := ⌈4 * (hh j : ℝ) / p⌉₊
/-- `q_j = 2^{j+16}`. -/
def qq (j : ℕ) : ℕ := 2 ^ (j + 16)
/-- `m_j = 4 j (j+1)`. -/
def mm (j : ℕ) : ℕ := 4 * j * (j + 1)
/-- Numerator of the ratio increments. -/
def ff (i : ℕ) : ℕ := (i + 8) ^ 3 * (4 * i * (i + 1) + 1) ^ 2
/-- The bound `2049 + 5·2^{-16} Σ_{i ≤ j} f(i)/2^i` on `p n_j / K_j`. -/
def RR (j : ℕ) : ℝ := 2049 + 5 / 2 ^ 16 * ∑ i ∈ range j, (ff (i + 1) : ℝ) / 2 ^ (i + 1)

/-- Telescoping polynomial for the series. -/
def gg (x : ℝ) : ℝ :=
  16 * x ^ 7 + 640 * x ^ 6 + 10872 * x ^ 5 + 105560 * x ^ 4 + 672705 * x ^ 3 +
    2982270 * x ^ 2 + 8640354 * x + 12471466

lemma series_identity (j : ℕ) :
    ∑ i ∈ range j, (ff (i + 1) : ℝ) / 2 ^ (i + 1) + gg j / 2 ^ j = 12471466 := by
  induction j with
  | zero => simp [gg]
  | succ j ih =>
    rw [Finset.sum_range_succ, ← ih]
    have h2 : (2 : ℝ) ^ (j + 1) = 2 * 2 ^ j := by ring
    rw [h2]
    have hpos : (0 : ℝ) < 2 ^ j := by positivity
    field_simp
    simp only [ff, gg]
    push_cast
    ring

lemma RR_le (j : ℕ) : RR j ≤ 4096 := by
  have h := series_identity j
  have hg : 0 ≤ gg j / 2 ^ j := by
    apply div_nonneg _ (by positivity)
    simp only [gg]; positivity
  unfold RR
  nlinarith

lemma RR_nonneg (j : ℕ) : 0 ≤ RR j := by
  unfold RR
  have : 0 ≤ ∑ i ∈ range j, (ff (i + 1) : ℝ) / 2 ^ (i + 1) :=
    Finset.sum_nonneg (fun i _ => by positivity)
  positivity

lemma RR_succ (j : ℕ) : RR (j + 1) = RR j + 5 * ff (j + 1) / 2 ^ (j + 17) := by
  unfold RR
  rw [Finset.sum_range_succ]
  have : (2 : ℝ) ^ (j + 17) = 2 ^ 16 * 2 ^ (j + 1) := by ring
  rw [this]
  field_simp
  ring

lemma pow_half_bound {a b c : ℕ} (h : a + c ≤ b) :
    (2 : ℝ) ^ a * (1 / 2) ^ b ≤ (1 / 2) ^ c := by
  have e : (1 / 2 : ℝ) ^ b = (1 / 2) ^ (a + c) * (1 / 2) ^ (b - (a + c)) := by
    rw [← pow_add]; congr 1; omega
  rw [e, pow_add]
  have h1 : (2 : ℝ) ^ a * (1 / 2) ^ a = 1 := by
    rw [← mul_pow]; norm_num
  have h2 : (1 / 2 : ℝ) ^ (b - (a + c)) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have h3 : (0 : ℝ) ≤ (1 / 2) ^ c := by positivity
  calc (2 : ℝ) ^ a * ((1 / 2) ^ a * (1 / 2) ^ c * (1 / 2) ^ (b - (a + c)))
      = (2 ^ a * (1 / 2) ^ a) * (1 / 2) ^ c * (1 / 2) ^ (b - (a + c)) := by ring
    _ ≤ (1 / 2) ^ c := by rw [h1, one_mul]; exact mul_le_of_le_one_right h3 h2

lemma two_mul_add_three_le (j : ℕ) : 2 * j + 3 ≤ 2 ^ (j + 2) := by
  induction j with
  | zero => norm_num
  | succ j ih => rw [pow_succ]; omega

lemma mm_succ_add_one (j : ℕ) : mm (j + 1) + 1 ≤ 2 ^ (2 * j + 5) := by
  have h := two_mul_add_three_le j
  have e : mm (j + 1) + 1 = (2 * j + 3) ^ 2 := by unfold mm; ring
  rw [e]
  calc (2 * j + 3) ^ 2 ≤ (2 ^ (j + 2)) ^ 2 := Nat.pow_le_pow_left h 2
    _ = 2 ^ (2 * j + 4) := by rw [← pow_mul]; ring_nf
    _ ≤ 2 ^ (2 * j + 5) := Nat.pow_le_pow_right (by norm_num) (by omega)

lemma pp_ge (p : ℝ) (hp : 0 < p) (j : ℕ) : p / 2 ≤ pp p j := by
  unfold pp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : 1 / (2 * ((j : ℝ) + 1)) ≤ 1 / 2 := by
    apply one_div_le_one_div_of_le (by norm_num); linarith
  nlinarith

lemma pp_le (p : ℝ) (hp : 0 < p) (j : ℕ) : pp p j ≤ p := by
  unfold pp
  have : 0 ≤ 1 / (2 * ((j : ℝ) + 1)) := by positivity
  nlinarith

lemma pp_mono (p : ℝ) (hp : 0 < p) (j : ℕ) : pp p j ≤ pp p (j + 1) := by
  unfold pp
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have : 1 / (2 * (((j + 1 : ℕ) : ℝ) + 1)) ≤ 1 / (2 * ((j : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  nlinarith

lemma pp_step (p : ℝ) (hp : 0 < p) (j : ℕ) :
    pp p j * (mm (j + 1) : ℝ) ≤ pp p (j + 1) * ((mm (j + 1) : ℝ) - 2) := by
  unfold pp mm
  push_cast
  have hj : (0 : ℝ) ≤ j := Nat.cast_nonneg j
  have e1 : (1 : ℝ) - 1 / (2 * ((j : ℝ) + 1)) = (2 * j + 1) / (2 * (j + 1)) := by
    field_simp; ring
  have e2 : (1 : ℝ) - 1 / (2 * ((j : ℝ) + 1 + 1)) = (2 * j + 3) / (2 * (j + 2)) := by
    field_simp; ring
  rw [e1, e2]
  have l : p * ((2 * j + 1) / (2 * (j + 1))) * (4 * (j + 1) * (j + 1 + 1)) =
      p * (2 * (2 * j + 1) * (j + 2)) := by field_simp; ring
  have r : p * ((2 * j + 3) / (2 * (j + 2))) * (4 * (j + 1) * (j + 1 + 1) - 2) =
      p * ((2 * j + 3) * (2 * (j + 1) * (j + 2) - 1) / (j + 2)) := by field_simp; ring
  rw [l, r]
  apply mul_le_mul_of_nonneg_left _ hp.le
  rw [le_div_iff₀ (by linarith)]
  nlinarith

lemma ss_pos (p : ℝ) (hp : 0 < p) (j : ℕ) : 1 ≤ ss p j := by
  unfold ss
  apply Nat.one_le_iff_ne_zero.2
  intro h
  rw [Nat.ceil_eq_zero] at h
  have : (0 : ℝ) < 4 * (hh j : ℝ) / p := by
    have : (0 : ℝ) < hh j := by unfold hh; positivity
    positivity
  linarith

lemma p_ss_le' (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    p * ss p j ≤ 4 * hh j + 1 := by
  unfold ss
  have h1 := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ 4 * (hh j : ℝ) / p by positivity)
  have : p * (⌈4 * (hh j : ℝ) / p⌉₊ : ℝ) < p * (4 * hh j / p + 1) :=
    mul_lt_mul_of_pos_left h1 hp
  have e : p * (4 * (hh j : ℝ) / p + 1) = 4 * hh j + p := by field_simp
  linarith

lemma p_ss_le (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    p * ss p j ≤ 5 * hh j := by
  have hh1 : (1 : ℝ) ≤ hh j := by unfold hh; exact_mod_cast Nat.one_le_pow _ _ (by omega)
  linarith [p_ss_le' p hp hp1 j]

lemma pp_ss_ge (p : ℝ) (hp : 0 < p) (j : ℕ) : 2 * (hh j : ℝ) ≤ pp p j * ss p j := by
  have h1 := pp_ge p hp j
  have h2 : 4 * (hh j : ℝ) / p ≤ ss p j := Nat.le_ceil _
  have h3 : (0 : ℝ) ≤ ss p j := Nat.cast_nonneg _
  have e : p / 2 * (4 * (hh j : ℝ) / p) = 2 * hh j := by field_simp; ring
  calc 2 * (hh j : ℝ) = p / 2 * (4 * (hh j : ℝ) / p) := e.symm
    _ ≤ pp p j * ss p j := mul_le_mul h1 h2 (by positivity) (by linarith)

lemma decay (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    (1 - pp p j) ^ ss p j ≤ (1 / 2) ^ (2 * hh j) := by
  have hpp0 : 0 ≤ pp p j := le_trans (by linarith) (pp_ge p hp j)
  have hpp1 : pp p j ≤ 1 := le_trans (pp_le p hp j) hp1
  have h1 : 1 - pp p j ≤ Real.exp (-pp p j) := by linarith [Real.add_one_le_exp (-pp p j)]
  have h2 : (1 - pp p j) ^ ss p j ≤ Real.exp (-pp p j) ^ ss p j :=
    pow_le_pow_left₀ (by linarith) h1 _
  rw [← Real.exp_nat_mul] at h2
  have h3 : Real.exp (ss p j * -pp p j) ≤ Real.exp (-(2 * hh j : ℝ)) := by
    apply Real.exp_le_exp.2
    have := pp_ss_ge p hp j
    nlinarith
  have h4 : Real.exp (-(2 * hh j : ℝ)) = Real.exp (-1) ^ (2 * hh j) := by
    rw [← Real.exp_nat_mul]; push_cast; ring_nf
  have h5 : Real.exp (-1) ≤ 1 / 2 := by
    have := Real.add_one_le_exp 1
    rw [Real.exp_neg]
    rw [inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    norm_num at this ⊢; linarith
  have h6 : Real.exp (-1) ^ (2 * hh j) ≤ (1 / 2) ^ (2 * hh j) :=
    pow_le_pow_left₀ (Real.exp_pos _).le h5 _
  linarith

/-! ## The iteration -/

section Iter

lemma exists_of_Pfail_lt {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) (K : ℕ)
    {p : ℝ} (h : Pfail G K p < 1) : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K := by
  by_contra hc
  have h1 : ∀ b, ind (¬ succ G K b) = 1 :=
    fun b => ind_pos (fun ⟨I, hI, hc', _⟩ => hc ⟨I, hI, hc'⟩)
  have : Pfail G K p = 1 := by
    unfold Pfail; simp only [h1]; exact ex_one _ (bern_sum p)
  linarith

lemma card_VG {V : Type*} [Fintype V] (q m K s : ℕ) :
    Fintype.card (VG V q m K s) =
      q ^ 3 * Fintype.card V + Fintype.card (Lab q m) * K * s := by
  rw [instFintypeVG, Fintype.card_sum]
  simp only [Fintype.card_prod, card_poly, Fintype.card_fin]
  ring

lemma card_Lab_le (q m : ℕ) (hq : 1 ≤ q) : Fintype.card (Lab q m) ≤ (m + 1) ^ 2 * q ^ 2 := by
  refine le_trans (Fintype.card_subtype_le _) ?_
  simp only [Fintype.card_prod, Fintype.card_fin]
  have : NN q m ≤ (m + 1) * q := by
    unfold NN
    calc (m + 1) * (q - 1) + 1 ≤ (m + 1) * (q - 1) + (m + 1) := by omega
      _ = (m + 1) * q := by rw [← Nat.mul_succ]; congr 1; omega
  calc (m + 1) * (NN q m * q) ≤ (m + 1) * ((m + 1) * q * q) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ this)
    _ = (m + 1) ^ 2 * q ^ 2 := by ring

lemma ineq1 (j : ℕ) : 12 * (j + 17) + ((j + 1 + 8) ^ 3 + 1) ≤ 2 * (j + 8) ^ 3 := by
  ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

lemma ineq2 (j : ℕ) : 2 * (2 * j + 5) + 2 * (j + 17) + (2 * j ^ 2 + 51 * j) +
    ((j + 1 + 8) ^ 3 + 1) ≤ 2 * (j + 1 + 8) ^ 3 := by
  ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]

lemma ineq3 (j : ℕ) :
    3 * (j + 17) + 1 + (2 * j ^ 2 + 51 * j) ≤ 2 * (j + 1) ^ 2 + 51 * (j + 1) := by
  ring_nf; nlinarith

/-- Inductive invariant at level `j`. -/
def Inv (p : ℝ) (j : ℕ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (G : SimpleGraph V) (K : ℕ),
    upper G K ∧ (∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K) ∧
    Pfail G K (pp p j) ≤ eta j ∧ 2 ^ j ≤ K ∧ K ≤ 2 ^ (2 * j ^ 2 + 51 * j) ∧
    p * Fintype.card V ≤ RR j * K

theorem inv_zero (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) : Inv p 0 := by
  have hn := ss_pos p hp 0
  refine ⟨Fin (ss p 0), inferInstance, inferInstance, ⊤, 1, ?_, ?_, ?_, by norm_num, by norm_num,
    ?_⟩
  · intro I hI
    rw [Finset.card_le_one]
    intro a ha b hb
    by_contra hne
    exact hI (Finset.mem_coe.2 ha) (Finset.mem_coe.2 hb) hne (by simp [hne])
  · refine ⟨{⟨0, hn⟩}, ?_, by simp⟩
    rw [Finset.coe_singleton]
    exact Set.pairwise_singleton _ _
  · have hpp0 : 0 ≤ pp p 0 := le_trans (by linarith) (pp_ge p hp 0)
    have hpp1 : pp p 0 ≤ 1 := le_trans (pp_le p hp 0) hp1
    have hpt : ∀ b : Fin (ss p 0) → Bool, ind (¬ succ (⊤ : SimpleGraph (Fin (ss p 0))) 1 b) ≤
        ∏ v, ind (b v = false) := by
      intro b
      rw [← ind_forall]
      apply ind_mono
      intro h v
      by_contra hv
      apply h
      refine ⟨{v}, by rw [Finset.coe_singleton]; exact Set.pairwise_singleton _ _, by simp, ?_⟩
      intro w hw
      rw [Finset.mem_singleton] at hw
      rw [hw]; simpa using hv
    calc Pfail (⊤ : SimpleGraph (Fin (ss p 0))) 1 (pp p 0)
        ≤ ex (bern (pp p 0)) (fun b : Fin (ss p 0) → Bool => ∏ v, ind (b v = false)) :=
          ex_mono (bern_nonneg hpp0 hpp1) hpt
      _ = (1 - pp p 0) ^ ss p 0 := by
          rw [ex_prod (bern (pp p 0)) (fun _ c => ind (c = false))]
          simp [Fintype.sum_bool, bern, ind]
      _ ≤ (1 / 2) ^ (2 * hh 0) := decay p hp hp1 0
      _ ≤ eta 0 := by
          unfold eta
          exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  · simp only [Fintype.card_fin, RR, Finset.range_zero, Finset.sum_empty, mul_zero, add_zero,
      Nat.cast_one, mul_one]
    have := p_ss_le' p hp hp1 0
    simp only [hh] at this
    norm_num at this
    linarith

theorem inv_succ (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) (h : Inv p j) : Inv p (j + 1) := by
  obtain ⟨V, hV, hVd, G, K, hup, -, hfail, hK1, hK2, hR⟩ := h
  obtain ⟨q, hqdef⟩ : ∃ q, q = qq (j + 1) := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m, m = mm (j + 1) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s, s = ss p (j + 1) := ⟨_, rfl⟩
  have hq : q = 2 ^ (j + 17) := by rw [hqdef, qq]
  have hq1 : 1 ≤ q := by rw [hq]; exact Nat.one_le_two_pow
  have hm1 : 1 ≤ m := by
    rw [hmdef]; unfold mm
    exact Nat.one_le_iff_ne_zero.2 (Nat.mul_ne_zero
      (Nat.mul_ne_zero (by norm_num) (Nat.succ_ne_zero j)) (Nat.succ_ne_zero (j + 1)))
  have hm2 : m + 1 ≤ 2 ^ (2 * j + 5) := hmdef ▸ mm_succ_add_one j
  have hp0 := pp_ge p hp j
  have hp0' := pp_le p hp j
  have hp1' := pp_ge p hp (j + 1)
  have hp1'' := pp_le p hp (j + 1)
  obtain ⟨σ, hup', hfail'⟩ := step_exists G K q m s (pp p j) (pp p (j + 1)) (eta j) hq1 hm1
    (by linarith) (by linarith) (by linarith) (by linarith) (hmdef ▸ pp_step p hp j) hup hfail
  -- the new failure probability
  have hb1 : ((q : ℝ) ^ 3) ^ 4 * eta j ^ 2 ≤ (1 / 2) ^ (hh (j + 1) + 1) := by
    have e : ((q : ℝ) ^ 3) ^ 4 * eta j ^ 2 = 2 ^ (12 * (j + 17)) * (1 / 2) ^ (2 * hh j) := by
      rw [hq, eta]; push_cast
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 2 <;> ring
    rw [e]
    apply pow_half_bound
    simp only [hh]
    exact ineq1 j
  have hcK : Fintype.card (Lab q m) * K ≤ 2 ^ (2 * (2 * j + 5) + 2 * (j + 17) + (2 * j ^ 2 + 51 * j))
      := by
    have h1 := card_Lab_le q m hq1
    have h2 : (m + 1) ^ 2 * q ^ 2 ≤ 2 ^ (2 * (2 * j + 5) + 2 * (j + 17)) := by
      calc (m + 1) ^ 2 * q ^ 2 ≤ (2 ^ (2 * j + 5)) ^ 2 * q ^ 2 :=
            Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hm2 2)
        _ = 2 ^ (2 * (2 * j + 5) + 2 * (j + 17)) := by
            rw [hq, ← pow_mul, ← pow_mul, ← pow_add]; congr 1; ring
    calc Fintype.card (Lab q m) * K ≤ (m + 1) ^ 2 * q ^ 2 * 2 ^ (2 * j ^ 2 + 51 * j) :=
          Nat.mul_le_mul (le_trans h1 le_rfl) hK2
      _ ≤ 2 ^ (2 * (2 * j + 5) + 2 * (j + 17)) * 2 ^ (2 * j ^ 2 + 51 * j) :=
          Nat.mul_le_mul_right _ h2
      _ = _ := by rw [← pow_add]
  have hb2 : (Fintype.card (Lab q m) : ℝ) * K * (1 - pp p (j + 1)) ^ s ≤
      (1 / 2) ^ (hh (j + 1) + 1) := by
    have hd := decay p hp hp1 (j + 1)
    rw [← hsdef] at hd
    have hcK' : (Fintype.card (Lab q m) : ℝ) * K ≤
        (2 : ℝ) ^ (2 * (2 * j + 5) + 2 * (j + 17) + (2 * j ^ 2 + 51 * j)) := by
      exact_mod_cast hcK
    have h0 : (0 : ℝ) ≤ (1 - pp p (j + 1)) ^ s := pow_nonneg (by linarith) _
    calc (Fintype.card (Lab q m) : ℝ) * K * (1 - pp p (j + 1)) ^ s
        ≤ (2 : ℝ) ^ (2 * (2 * j + 5) + 2 * (j + 17) + (2 * j ^ 2 + 51 * j)) *
            (1 / 2) ^ (2 * hh (j + 1)) :=
          mul_le_mul hcK' hd h0 (pow_nonneg (by norm_num : (0 : ℝ) ≤ 2) _)
      _ ≤ (1 / 2) ^ (hh (j + 1) + 1) := by
          apply pow_half_bound
          simp only [hh]
          exact ineq2 j
  have hfail'' : Pfail (stepGraph G q m K s σ) ((q ^ 3 + m) * K) (pp p (j + 1)) ≤ eta (j + 1) := by
    refine le_trans hfail' ?_
    have : (1 / 2 : ℝ) ^ (hh (j + 1) + 1) + (1 / 2) ^ (hh (j + 1) + 1) = eta (j + 1) := by
      rw [eta, pow_succ]; ring
    linarith
  have heta1 : eta (j + 1) < 1 := by
    unfold eta
    have : hh (j + 1) ≠ 0 := by
      unfold hh
      exact pow_ne_zero 3 (by omega)
    exact pow_lt_one₀ (by norm_num) (by norm_num) this
  have hex' := exists_of_Pfail_lt (stepGraph G q m K s σ) ((q ^ 3 + m) * K)
    (lt_of_le_of_lt hfail'' heta1)
  have hq3 : 2 ≤ q ^ 3 := by
    rw [hq, ← pow_mul]
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) (by omega : 1 ≤ (j + 17) * 3))
  have hmq : m ≤ q ^ 3 := by
    rw [hq, ← pow_mul]
    exact le_trans (by omega) (le_trans hm2 (Nat.pow_le_pow_right (by norm_num) (by omega)))
  refine ⟨VG V q m K s, inferInstance, inferInstance, stepGraph G q m K s σ, (q ^ 3 + m) * K, hup',
    hex', hfail'', ?_, ?_, ?_⟩
  · rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul (by omega) hK1
  · calc (q ^ 3 + m) * K ≤ 2 ^ (3 * (j + 17) + 1) * 2 ^ (2 * j ^ 2 + 51 * j) := by
          apply Nat.mul_le_mul _ hK2
          have e : 2 ^ (3 * (j + 17) + 1) = 2 * q ^ 3 := by rw [hq, ← pow_mul]; ring
          omega
      _ ≤ 2 ^ (2 * (j + 1) ^ 2 + 51 * (j + 1)) := by
          rw [← pow_add]
          exact Nat.pow_le_pow_right (by norm_num) (ineq3 j)
  · -- the vertex ratio
    rw [card_VG, RR_succ]
    have hcL : (Fintype.card (Lab q m) : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
      exact_mod_cast card_Lab_le q m hq1
    have hps := p_ss_le p hp hp1 (j + 1)
    rw [← hsdef] at hps
    have hff : (ff (j + 1) : ℝ) = (hh (j + 1) : ℝ) * ((m : ℝ) + 1) ^ 2 := by
      rw [hmdef]; unfold ff hh mm; push_cast; ring
    have hqr : (q : ℝ) = 2 ^ (j + 17) := by rw [hq]; push_cast; ring
    have key : 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (q : ℝ) ^ 3 =
        5 * (hh (j + 1) : ℝ) * ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 := by
      rw [hff, hqr]; field_simp; try ring
    have hRR := RR_nonneg j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg K
    have hs0 : (0 : ℝ) ≤ s := Nat.cast_nonneg s
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
    have hinc : (0 : ℝ) ≤ 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) := by
      apply div_nonneg
      · exact mul_nonneg (by norm_num) (Nat.cast_nonneg _)
      · exact le_of_lt (pow_pos (by norm_num : (0 : ℝ) < 2) (j + 17))
    push_cast
    have hq3 : (0 : ℝ) ≤ (q : ℝ) ^ 3 := pow_nonneg hq0 3
    have t1 : (q : ℝ) ^ 3 * (p * Fintype.card V) ≤ (q : ℝ) ^ 3 * (RR j * K) :=
      mul_le_mul_of_nonneg_left hR hq3
    have hps0 : (0 : ℝ) ≤ p * s := mul_nonneg hp.le hs0
    have hm1 : (0 : ℝ) ≤ (m : ℝ) + 1 := add_nonneg hm0 zero_le_one
    have hRHS0 : (0 : ℝ) ≤ ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K := by
      exact mul_nonneg (mul_nonneg (pow_nonneg hm1 2) (pow_nonneg hq0 2)) hK0
    have t2 : (Fintype.card (Lab q m) : ℝ) * K * (p * s) ≤
        ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K * (5 * hh (j + 1)) := by
      calc
        (Fintype.card (Lab q m) : ℝ) * K * (p * s)
            ≤ (((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K) * (p * s) :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcL hK0) hps0
        _ ≤ (((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K) * (5 * hh (j + 1)) :=
              mul_le_mul_of_nonneg_left hps hRHS0
    have t3 : 0 ≤ RR j * (m : ℝ) * K := by
      exact mul_nonneg (mul_nonneg hRR hm0) hK0
    have t4 : 0 ≤ 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (m : ℝ) * K := by
      exact mul_nonneg (mul_nonneg hinc hm0) hK0
    calc p * ((q : ℝ) ^ 3 * Fintype.card V + Fintype.card (Lab q m) * K * s)
        = (q : ℝ) ^ 3 * (p * Fintype.card V) + Fintype.card (Lab q m) * K * (p * s) := by ring
      _ ≤ (q : ℝ) ^ 3 * (RR j * K) + ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K * (5 * hh (j + 1)) :=
          add_le_add t1 t2
      _ ≤ (RR j + 5 * ff (j + 1) / 2 ^ (j + 17)) * ((q : ℝ) ^ 3 + m) * K := by
          have : (RR j + 5 * ff (j + 1) / 2 ^ (j + 17)) * ((q : ℝ) ^ 3 + m) * K =
              (q : ℝ) ^ 3 * (RR j * K) + (5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (q : ℝ) ^ 3) * K
              + RR j * (m : ℝ) * K + 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (m : ℝ) * K := by ring
          rw [this, key]
          have e2 : (q : ℝ) ^ 3 * (RR j * K) +
              5 * (hh (j + 1) : ℝ) * ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K
              + RR j * (m : ℝ) * K + 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (m : ℝ) * K -
              ((q : ℝ) ^ 3 * (RR j * K) + ((m : ℝ) + 1) ^ 2 * (q : ℝ) ^ 2 * K * (5 * hh (j + 1)))
              = RR j * (m : ℝ) * K + 5 * (ff (j + 1) : ℝ) / 2 ^ (j + 17) * (m : ℝ) * K := by
            ring
          linarith
      _ = (RR j + 5 * ff (j + 1) / 2 ^ (j + 17)) * (((q : ℝ) ^ 3 + m) * K) := by ring

theorem inv_all (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) : Inv p j := by
  induction j with
  | zero => exact inv_zero p hp hp1
  | succ j ih => exact inv_succ p hp hp1 j ih

end Iter

/-! ## From the invariant to independence numbers and explicit probabilities -/

section Final

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `Pr[E(W_p)]`, where `W_p` keeps each vertex independently with probability `p`, written as the
explicit weighted sum over all vertex subsets `W`. -/
def retainProb (p : ℝ) (E : Finset V → Prop) [DecidablePred E] : ℝ :=
  ∑ W : Finset V, if E W then p ^ W.card * (1 - p) ^ (Fintype.card V - W.card) else 0

/-- `E[α(G[W_p])]` as an explicit weighted sum over all vertex subsets. -/
def expectedIndep (G : SimpleGraph V) (p : ℝ) : ℝ :=
  ∑ W : Finset V, p ^ W.card * (1 - p) ^ (Fintype.card V - W.card) *
    ((G.induce (W : Set V)).indepNum : ℝ)

/-- Retained set of a Boolean configuration. -/
def toFin (b : V → Bool) : Finset V := univ.filter (fun v => b v = true)

/-- Boolean configurations are vertex subsets. -/
def boolEquiv : (V → Bool) ≃ Finset V where
  toFun := toFin
  invFun W v := decide (v ∈ W)
  left_inv b := by funext v; simp [toFin]
  right_inv W := by ext v; simp [toFin]

lemma wt_bern_eq (p : ℝ) (b : V → Bool) :
    wt (bern p) b = p ^ (toFin b).card * (1 - p) ^ (Fintype.card V - (toFin b).card) := by
  unfold wt bern
  rw [Finset.prod_ite]
  simp only [Finset.prod_const]
  congr 2
  have h := Finset.card_filter_add_card_filter_not (s := (univ : Finset V)) (fun v => b v = true)
  rw [Finset.card_univ] at h
  unfold toFin
  omega

lemma ex_bern_eq_sum (p : ℝ) (F : Finset V → ℝ) :
    ex (bern p) (fun b => F (toFin b)) =
      ∑ W : Finset V, p ^ W.card * (1 - p) ^ (Fintype.card V - W.card) * F W := by
  unfold ex
  refine Fintype.sum_equiv boolEquiv _ _ (fun b => ?_)
  rw [wt_bern_eq]; rfl

lemma retainProb_eq (p : ℝ) (E : Finset V → Prop) [DecidablePred E] :
    retainProb p E = ex (bern p) (fun b => ind (E (toFin b))) := by
  rw [ex_bern_eq_sum p (fun W => ind (E W))]
  unfold retainProb
  refine Finset.sum_congr rfl (fun W _ => ?_)
  by_cases h : E W <;> simp [h, ind]

lemma indepNum_eq_of (G : SimpleGraph V) (K : ℕ) (hup : upper G K)
    (hex : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K) : G.indepNum = K := by
  apply le_antisymm
  · obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]; exact hup s hs.isIndepSet
  · obtain ⟨I, hI, hc⟩ := hex
    rw [← hc]; exact hI.card_le_indepNum

lemma le_induce_indepNum (G : SimpleGraph V) (K : ℕ) (b : V → Bool) (hs : succ G K b) :
    K ≤ (G.induce ((toFin b : Finset V) : Set V)).indepNum := by
  classical
  obtain ⟨I, hI, hc, hb⟩ := hs
  let W : Set V := ((toFin b : Finset V) : Set V)
  have hmem : ∀ x ∈ I, x ∈ W := by
    intro x hx; simp [W, toFin, hb x hx]
  let I' : Finset W := I.subtype (· ∈ W)
  have hcard : I'.card = K := by
    rw [Finset.card_subtype, Finset.filter_true_of_mem hmem, hc]
  rw [← hcard]
  apply SimpleGraph.IsIndepSet.card_le_indepNum
  intro x hx y hy hxy hadj
  simp only [I', Finset.mem_coe, Finset.mem_subtype] at hx hy
  exact hI (Finset.mem_coe.2 hx) (Finset.mem_coe.2 hy) (fun h => hxy (Subtype.ext h)) hadj

lemma induce_indepNum_le (G : SimpleGraph V) (K : ℕ) (hup : upper G K) (W : Set V) :
    (G.induce W).indepNum ≤ K := by
  obtain ⟨s, hs⟩ := (G.induce W).exists_isNIndepSet_indepNum
  rw [← hs.card_eq, ← Finset.card_map (Function.Embedding.subtype _)]
  apply hup
  intro x hx y hy hxy hadj
  simp only [Finset.coe_map, Function.Embedding.coe_subtype, Set.mem_image, Finset.mem_coe]
    at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact hs.isIndepSet (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy')
    (fun h => hxy (congrArg Subtype.val h)) hadj

lemma ex_ind_succ (G : SimpleGraph V) (K : ℕ) (p : ℝ) :
    ex (bern p) (fun b => ind (succ G K b)) = 1 - Pfail G K p := by
  unfold Pfail
  rw [← ex_one (J := V) (bern p) (bern_sum p), ← ex_sub]
  unfold ex
  refine Finset.sum_congr rfl (fun b _ => ?_)
  show wt (bern p) b * ind (succ G K b) = wt (bern p) b * (1 - ind (¬ succ G K b))
  rw [ind_not]; ring

/-- The success probability of keeping the full independence number. -/
lemma retainProb_ge (G : SimpleGraph V) (K : ℕ) (hup : upper G K)
    (hex : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K) {p : ℝ} (h0 : 0 ≤ p)
    (h1 : p ≤ 1) :
    1 - Pfail G K p ≤
      retainProb p (fun W : Finset V => (G.induce (W : Set V)).indepNum = G.indepNum) := by
  rw [retainProb_eq, ← ex_ind_succ]
  apply ex_mono (bern_nonneg h0 h1)
  intro b
  apply ind_mono
  intro hs
  rw [indepNum_eq_of G K hup hex]
  exact le_antisymm (induce_indepNum_le G K hup _) (le_induce_indepNum G K b hs)

lemma expectedIndep_ge (G : SimpleGraph V) (K : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    K * (1 - Pfail G K p) ≤ expectedIndep G p := by
  unfold expectedIndep
  have h := ex_bern_eq_sum p (fun W : Finset V => ((G.induce (W : Set V)).indepNum : ℝ))
  rw [← h, ← ex_ind_succ, ← ex_const_mul]
  apply ex_mono (bern_nonneg h0 h1)
  intro b
  by_cases hs : succ G K b
  · rw [ind_pos hs, mul_one]; exact_mod_cast le_induce_indepNum G K b hs
  · rw [ind_neg hs, mul_zero]; positivity

end Final

section Transport

variable {V V' : Type*} [Fintype V] [DecidableEq V] [Fintype V'] [DecidableEq V']

lemma succ_comap (e : V ≃ V') (G : SimpleGraph V) (K : ℕ) (b : V → Bool) :
    succ (G.comap e.symm) K (fun v' => b (e.symm v')) ↔ succ G K b := by
  constructor
  · rintro ⟨I, hI, hc, hb⟩
    refine ⟨I.map e.symm.toEmbedding, ?_, by rw [Finset.card_map, hc], ?_⟩
    · intro x hx y hy hxy hadj
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hI (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (by rw [h]))
        (by simpa using hadj)
    · intro v hv
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      exact hb v' hv'
  · rintro ⟨I, hI, hc, hb⟩
    refine ⟨I.map e.toEmbedding, ?_, by rw [Finset.card_map, hc], ?_⟩
    · intro x hx y hy hxy hadj
      simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
      obtain ⟨x', hx', rfl⟩ := hx
      obtain ⟨y', hy', rfl⟩ := hy
      exact hI (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (by rw [h]))
        (by simpa using hadj)
    · intro v hv
      simp only [Finset.mem_map, Equiv.coe_toEmbedding] at hv
      obtain ⟨v', hv', rfl⟩ := hv
      simpa using hb v' hv'

lemma upper_comap (e : V ≃ V') (G : SimpleGraph V) (K : ℕ) (h : upper G K) :
    upper (G.comap e.symm) K := by
  intro I hI
  rw [← Finset.card_map e.symm.toEmbedding]
  apply h
  intro x hx y hy hxy hadj
  simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe] at hx hy
  obtain ⟨x', hx', rfl⟩ := hx
  obtain ⟨y', hy', rfl⟩ := hy
  exact hI (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') (fun h => hxy (by rw [h]))
    (by simpa using hadj)

lemma exists_comap (e : V ≃ V') (G : SimpleGraph V) (K : ℕ)
    (h : ∃ I : Finset V, G.IsIndepSet (I : Set V) ∧ I.card = K) :
    ∃ I : Finset V', (G.comap e.symm).IsIndepSet (I : Set V') ∧ I.card = K := by
  obtain ⟨I, hI, hc⟩ := h
  have := (succ_comap e G K (fun _ => true)).2 ⟨I, hI, hc, fun _ _ => rfl⟩
  obtain ⟨J, hJ, hJc, -⟩ := this
  exact ⟨J, hJ, hJc⟩

lemma Pfail_comap (e : V ≃ V') (G : SimpleGraph V) (K : ℕ) (p : ℝ) :
    Pfail (G.comap e.symm) K p = Pfail G K p := by
  unfold Pfail ex
  symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ (fun b => ?_)
  have hw : wt (bern p) ((e.arrowCongr (Equiv.refl Bool)) b) = wt (bern p) b := by
    unfold wt
    exact Equiv.prod_comp e.symm (fun v => bern p (b v))
  rw [hw]
  congr 2
  show ind (¬ succ G K b) = ind (¬ succ (G.comap e.symm) K (fun v' => b (e.symm v')))
  rw [succ_comap]

end Transport

/-- Level `j` transported to the vertex set `Fin n`. -/
theorem level_fin (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) (j : ℕ) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (K : ℕ), upper G K ∧
      (∃ I : Finset (Fin n), G.IsIndepSet (I : Set (Fin n)) ∧ I.card = K) ∧
      Pfail G K (pp p j) ≤ eta j ∧ 2 ^ j ≤ K ∧ K ≤ 2 ^ (2 * j ^ 2 + 51 * j) ∧
      p * n ≤ RR j * K := by
  obtain ⟨V, hV, hVd, G, K, hup, hex, hfail, hK1, hK2, hR⟩ := inv_all p hp hp1 j
  let e := Fintype.equivFin V
  exact ⟨Fintype.card V, G.comap e.symm, K, upper_comap e G K hup, exists_comap e G K hex,
    by rw [Pfail_comap]; exact hfail, hK1, hK2, hR⟩

/-! ## Main theorem -/

/-- **Main theorem** (proof.md, Theorem). For every fixed `0 < p ≤ 1` there are finite simple
graphs `G_j` on `n_j → ∞` vertices with `α(G_j) ≥ (p/4096) n_j` and
`Pr[α(G_j[W_p]) = α(G_j)] ≥ 1 - 2^{-(j+8)^3}`, where `W_p` keeps each vertex independently with
probability `p` (the probability is the explicit weighted sum `retainProb`). -/
theorem main_theorem (p : ℝ) (hp : 0 < p) (hp1 : p ≤ 1) :
    ∃ n : ℕ → ℕ, ∃ G : (j : ℕ) → SimpleGraph (Fin (n j)),
      Filter.Tendsto n Filter.atTop Filter.atTop ∧
      ∀ j, p / 4096 * (n j : ℝ) ≤ ((G j).indepNum : ℝ) ∧
        1 - (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤
          retainProb p (fun W : Finset (Fin (n j)) =>
            ((G j).induce (W : Set (Fin (n j)))).indepNum = (G j).indepNum) := by
  choose n G K hup hex hfail hK1 hK2 hR using level_fin p hp hp1
  refine ⟨n, G, ?_, fun j => ⟨?_, ?_⟩⟩
  · apply Filter.tendsto_atTop_mono _ Filter.tendsto_id
    intro j
    obtain ⟨I, -, hc⟩ := hex j
    have h1 : I.card ≤ n j := by
      simpa using Finset.card_le_univ I
    have h2 : j ≤ 2 ^ j := (Nat.lt_two_pow_self).le
    have h3 := hK1 j
    simp only [id]
    omega
  · rw [indepNum_eq_of (G j) (K j) (hup j) (hex j)]
    have := RR_le j
    have hK0 : (0 : ℝ) ≤ K j := Nat.cast_nonneg _
    have := hR j
    nlinarith
  · have hpp0 : 0 ≤ pp p j := le_trans (by linarith) (pp_ge p hp j)
    refine le_trans ?_ (retainProb_ge (G j) (K j) (hup j) (hex j) hp.le hp1)
    have := Pfail_anti (G j) (K j) hpp0 (pp_le p hp j) hp1
    exact sub_le_sub_left (le_trans this (hfail j)) 1

/-! ## Consequence: Conjecture 2.9 of Alon–Friedgut–Kalai–Kindler is false -/

/-- Conjecture 2.9 of Alon, Friedgut, Kalai and Kindler (arXiv:2208.06858v2, p. 7–8): there is a
monotone non-decreasing `ε** : (0, 1/2) → (0, 1/2)` such that for every graph `G` on `n` vertices
with maximum independent set of size `α n`, `E_W[|I_W|/n] ≤ α − ε**(α)`, where `W` is a binomial
(fair) random subset of `V(G)` and `I_W` is a maximum independent set contained in `W`. -/
def AFKKConjecture29 : Prop :=
  ∃ ε : ℝ → ℝ, (∀ a : ℝ, 0 < a → a < 1 / 2 → 0 < ε a ∧ ε a < 1 / 2) ∧
    MonotoneOn ε (Set.Ioo 0 (1 / 2)) ∧
    ∀ a : ℝ, 0 < a → a < 1 / 2 → ∀ (n : ℕ), 0 < n → ∀ (G : SimpleGraph (Fin n)),
      (G.indepNum : ℝ) = a * n → expectedIndep G (1 / 2) / n ≤ a - ε a

section Padding

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Add `r` vertices forming a clique joined to every old vertex. -/
def padRel (G : SimpleGraph V) (r : ℕ) : V ⊕ Fin r → V ⊕ Fin r → Prop
  | Sum.inl a, Sum.inl b => G.Adj a b
  | _, _ => True

def pad (G : SimpleGraph V) (r : ℕ) : SimpleGraph (V ⊕ Fin r) := SimpleGraph.fromRel (padRel G r)

lemma upper_pad (G : SimpleGraph V) (K r : ℕ) (hK : 1 ≤ K) (hup : upper G K) :
    upper (pad G r) K := by
  intro I hI
  by_cases h : ∃ x, Sum.inr x ∈ I
  · obtain ⟨x, hx⟩ := h
    refine le_trans (Finset.card_le_one.2 ?_) hK
    have : ∀ y ∈ I, y = Sum.inr x := by
      intro y hy
      by_contra hne
      apply hI (Finset.mem_coe.2 hy) (Finset.mem_coe.2 hx) hne
      rw [pad, SimpleGraph.fromRel_adj]
      refine ⟨hne, Or.inl ?_⟩
      rcases y with a | b <;> trivial
    intro a ha b hb; rw [this a ha, this b hb]
  · push Not at h
    have hr : I.toRight = ∅ := by
      apply Finset.eq_empty_of_forall_notMem; intro x hx
      exact h x (Finset.mem_toRight.1 hx)
    rw [← card_toLeft_add_card_toRight, hr, Finset.card_empty, add_zero]
    apply hup
    intro a ha b hb hab hadj
    simp only [Finset.mem_coe] at ha hb
    exact hI (Finset.mem_coe.2 (Finset.mem_toLeft.1 ha)) (Finset.mem_coe.2 (Finset.mem_toLeft.1 hb))
      (fun h => hab (Sum.inl_injective h))
      ((SimpleGraph.fromRel_adj _ _ _).2 ⟨fun h => hab (Sum.inl_injective h), Or.inl hadj⟩)

lemma succ_pad (G : SimpleGraph V) (K r : ℕ) (b : V ⊕ Fin r → Bool)
    (h : succ G K (fun a => b (Sum.inl a))) : succ (pad G r) K b := by
  obtain ⟨I, hI, hc, hb⟩ := h
  refine ⟨I.map Function.Embedding.inl, ?_, by rw [Finset.card_map, hc], ?_⟩
  · intro x hx y hy hxy hadj
    simp only [Finset.coe_map, Function.Embedding.inl_apply, Set.mem_image,
      Finset.mem_coe] at hx hy
    obtain ⟨x', hx', rfl⟩ := hx
    obtain ⟨y', hy', rfl⟩ := hy
    rw [pad, SimpleGraph.fromRel_adj] at hadj
    have hne : x' ≠ y' := fun h => hxy (by rw [h])
    rcases hadj.2 with h' | h'
    · exact hI (Finset.mem_coe.2 hx') (Finset.mem_coe.2 hy') hne h'
    · exact hI (Finset.mem_coe.2 hy') (Finset.mem_coe.2 hx') hne.symm h'
  · intro v hv
    simp only [Finset.mem_map, Function.Embedding.inl_apply] at hv
    obtain ⟨v', hv', rfl⟩ := hv
    exact hb v' hv'

lemma Pfail_pad_le (G : SimpleGraph V) (K r : ℕ) {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Pfail (pad G r) K p ≤ Pfail G K p := by
  unfold Pfail
  rw [← ex_inl (β := Fin r) (bern p) (bern_sum p) (fun b => ind (¬ succ G K b))]
  apply ex_mono (bern_nonneg h0 h1)
  intro b
  apply ind_mono
  intro h h'
  exact h (succ_pad G K r b h')

end Padding

/-- **Corollary.** For every `j` there is a graph with independence ratio exactly `1/8192`,
independence number at least `2^j`, and expected loss `α(G) - E[α(G[W_{1/2}])] ≤ 2^{-j}`. -/
theorem padded_graphs (j : ℕ) :
    ∃ (N : ℕ) (H : SimpleGraph (Fin N)), (H.indepNum : ℝ) * 8192 = N ∧ 2 ^ j ≤ H.indepNum ∧
      (H.indepNum : ℝ) - expectedIndep H (1 / 2) ≤ (1 / 2) ^ j := by
  obtain ⟨n, G, K, hup, hex, hfail, hK1, hK2, hR⟩ := level_fin (1 / 2) (by norm_num) (by norm_num) j
  have hK : 1 ≤ K := le_trans Nat.one_le_two_pow hK1
  have hn : n ≤ 8192 * K := by
    have := RR_le j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have : (n : ℝ) ≤ 8192 * K := by nlinarith
    exact_mod_cast this
  let r := 8192 * K - n
  let H0 := pad G r
  let e := Fintype.equivFin (Fin n ⊕ Fin r)
  have hcard : Fintype.card (Fin n ⊕ Fin r) = 8192 * K := by
    simp only [Fintype.card_sum, Fintype.card_fin, r]; omega
  let H := H0.comap e.symm
  have hupH : upper H K := upper_comap e H0 K (upper_pad G K r hK hup)
  have hexH : ∃ I : Finset (Fin (Fintype.card (Fin n ⊕ Fin r))),
      H.IsIndepSet (I : Set _) ∧ I.card = K := by
    apply exists_comap e H0 K
    obtain ⟨I, hI, hc⟩ := hex
    obtain ⟨J, hJ, hJc, -⟩ := succ_pad G K r (fun _ => true) ⟨I, hI, hc, fun _ _ => rfl⟩
    exact ⟨J, hJ, hJc⟩
  have hα := indepNum_eq_of H K hupH hexH
  have hPf : Pfail H K (1 / 2) ≤ eta j := by
    rw [Pfail_comap]
    refine le_trans (Pfail_pad_le G K r (by norm_num) (by norm_num)) (le_trans ?_ hfail)
    exact Pfail_anti G K (le_trans (by norm_num) (pp_ge (1 / 2) (by norm_num) j))
      (pp_le (1 / 2) (by norm_num) j) (by norm_num)
  refine ⟨Fintype.card (Fin n ⊕ Fin r), H, ?_, by rw [hα]; exact hK1, ?_⟩
  · rw [hα, hcard]; push_cast; ring
  · rw [hα]
    have hE := expectedIndep_ge H K (p := 1 / 2) (by norm_num) (by norm_num)
    have hKη : (K : ℝ) * eta j ≤ (1 / 2) ^ j := by
      have hK2' : (K : ℝ) ≤ 2 ^ (2 * j ^ 2 + 51 * j) := by exact_mod_cast hK2
      calc (K : ℝ) * eta j ≤ 2 ^ (2 * j ^ 2 + 51 * j) * (1 / 2) ^ hh j :=
            mul_le_mul_of_nonneg_right hK2' (by unfold eta; positivity)
        _ ≤ (1 / 2) ^ j := by
            apply pow_half_bound
            unfold hh
            ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    nlinarith

/-- **Conjecture 2.9 of Alon–Friedgut–Kalai–Kindler is false.** -/
theorem not_AFKKConjecture29 : ¬ AFKKConjecture29 := by
  rintro ⟨ε, hε, -, hconj⟩
  have ha0 : (0 : ℝ) < 1 / 8192 := by norm_num
  have ha1 : (1 / 8192 : ℝ) < 1 / 2 := by norm_num
  obtain ⟨hε0, -⟩ := hε _ ha0 ha1
  obtain ⟨j, hj⟩ := exists_pow_lt_of_lt_one hε0 (show (1 / 2 : ℝ) < 1 by norm_num)
  obtain ⟨N, H, hN, hK, hloss⟩ := padded_graphs j
  have hNpos : (0 : ℝ) < N := by
    have : (1 : ℝ) ≤ H.indepNum := by exact_mod_cast le_trans Nat.one_le_two_pow hK
    linarith
  have h := hconj _ ha0 ha1 N (by exact_mod_cast hNpos) H (by rw [← hN]; ring)
  rw [div_le_iff₀ hNpos] at h
  have : (H.indepNum : ℝ) - expectedIndep H (1 / 2) ≥ ε (1 / 8192) * N := by
    rw [← hN] at h ⊢; nlinarith
  have hN1 : (1 : ℝ) ≤ N := by
    have : (1 : ℝ) ≤ H.indepNum := by exact_mod_cast le_trans Nat.one_le_two_pow hK
    linarith
  nlinarith

end

end AFKKRandomInducedSubgraphs


namespace AFKKSamplingConsequences

open Finset AFKKRandomInducedSubgraphs

noncomputable section

/-! ## The padded graphs with their failure probability -/

/-- The graphs `H_j` of Section 4: `8192 K` vertices, independence number `K ≥ 2^j`, and failure
probability at most `η_j = 2^{-(j+8)^3}` for a uniformly random vertex subset. In contrast to
`padded_graphs`, the failure probability is part of the statement. -/
theorem padded_graphs_fail (j : ℕ) :
    ∃ (N K : ℕ) (H : SimpleGraph (Fin N)), N = 8192 * K ∧ 2 ^ j ≤ K ∧ upper H K ∧
      (∃ I : Finset (Fin N), H.IsIndepSet (I : Set (Fin N)) ∧ I.card = K) ∧
      Pfail H K (1 / 2) ≤ eta j ∧ (K : ℝ) * eta j ≤ (1 / 2) ^ j := by
  obtain ⟨n, G, K, hup, hex, hfail, hK1, hK2, hR⟩ := level_fin (1 / 2) (by norm_num) (by norm_num) j
  have hK : 1 ≤ K := le_trans Nat.one_le_two_pow hK1
  have hn : n ≤ 8192 * K := by
    have := RR_le j
    have hK0 : (0 : ℝ) ≤ K := Nat.cast_nonneg _
    have : (n : ℝ) ≤ 8192 * K := by nlinarith
    exact_mod_cast this
  let e : Fin n ⊕ Fin (8192 * K - n) ≃ Fin (8192 * K) :=
    Fintype.equivFinOfCardEq (by simp only [Fintype.card_sum, Fintype.card_fin]; omega)
  refine ⟨8192 * K, K, (pad G (8192 * K - n)).comap e.symm, rfl, hK1,
    upper_comap e _ K (upper_pad G K _ hK hup), exists_comap e _ K ?_, ?_, ?_⟩
  · obtain ⟨I, hI, hc⟩ := hex
    obtain ⟨J, hJ, hJc, -⟩ := succ_pad G K (8192 * K - n) (fun _ => true)
      ⟨I, hI, hc, fun _ _ => rfl⟩
    exact ⟨J, hJ, hJc⟩
  · rw [Pfail_comap]
    refine le_trans (Pfail_pad_le G K _ (by norm_num) (by norm_num)) (le_trans ?_ hfail)
    exact Pfail_anti G K (le_trans (by norm_num) (pp_ge (1 / 2) (by norm_num) j))
      (pp_le (1 / 2) (by norm_num) j) (by norm_num)
  · have hK2' : (K : ℝ) ≤ 2 ^ (2 * j ^ 2 + 51 * j) := by exact_mod_cast hK2
    calc (K : ℝ) * eta j ≤ 2 ^ (2 * j ^ 2 + 51 * j) * (1 / 2) ^ hh j :=
          mul_le_mul_of_nonneg_right hK2' (by unfold eta; positivity)
      _ ≤ (1 / 2) ^ j := by
          apply pow_half_bound
          unfold hh
          ring_nf; nlinarith [Nat.zero_le (j ^ 3), Nat.zero_le (j ^ 2)]



/-! ## The regular version -/

section Switching

variable {W V : Type*}

/-- The two-layer switching graph of `D` (Bai, Chang and Yan, arXiv:2608.18963v1, Lemma 3.1). Each
layer induces `D`. Vertices in opposite layers are joined exactly when the underlying vertices of
`D` are equal or nonadjacent; as `D` has no loops this means that they are not joined in `D`. -/
def switching (D : SimpleGraph W) : SimpleGraph (Bool × W) where
  Adj x y := (x.1 = y.1 ∧ D.Adj x.2 y.2) ∨ (x.1 ≠ y.1 ∧ ¬ D.Adj x.2 y.2)
  symm := ⟨fun x y h => by rwa [eq_comm, D.adj_comm, ne_comm] at h⟩
  loopless := ⟨fun x h => by simp at h⟩

/-- The disjoint union of three copies of `H`. -/
def threeCopies (H : SimpleGraph V) : SimpleGraph (Fin 3 × V) where
  Adj x y := x.1 = y.1 ∧ H.Adj x.2 y.2
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun x h => H.loopless.irrefl x.2 h.2⟩

variable [Fintype W] [Fintype V] [DecidableEq V]

/-- The switching graph of `D` is regular, and its degree is the order of `D`, half its own. -/
theorem card_neighbors_switching (D : SimpleGraph W) (x : Bool × W)
    [DecidablePred ((switching D).Adj x)] :
    (univ.filter fun y => (switching D).Adj x y).card = Fintype.card W := by
  classical
  obtain ⟨l, w⟩ := x
  have h := card_filter_add_card_filter_not (s := (univ : Finset W)) (fun v => D.Adj w v)
  rw [card_univ] at h
  rw [← h, card_filter, Fintype.sum_prod_type, Fintype.sum_bool, card_filter, card_filter]
  cases l <;> simp [switching, add_comm]

theorem card_eq_sum_fibres {ι X : Type*} [Fintype ι] [DecidableEq ι] [Fintype X] [DecidableEq X]
    (I : Finset (ι × X)) : I.card = ∑ i, (univ.filter fun x => (i, x) ∈ I).card := by
  simp only [card_filter]
  rw [← Fintype.sum_prod_type' fun i x => if (i, x) ∈ I then 1 else 0]
  simp

theorem fibre_le (H : SimpleGraph V) {K : ℕ} (hH : upper H K) {I : Finset (Fin 3 × V)}
    (hI : (threeCopies H).IsIndepSet (I : Set (Fin 3 × V))) (i : Fin 3) :
    (univ.filter fun v => (i, v) ∈ I).card ≤ K := by
  refine hH _ fun u hu v hv huv hadj => ?_
  simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hu hv
  exact hI (mem_coe.2 hu) (mem_coe.2 hv) (fun h => huv (congrArg Prod.snd h)) ⟨rfl, hadj⟩

theorem upper_threeCopies (H : SimpleGraph V) {K : ℕ} (hH : upper H K) :
    upper (threeCopies H) (3 * K) := fun I hI => by
  rw [card_eq_sum_fibres, Fin.sum_univ_three]
  linarith [fibre_le H hH hI 0, fibre_le H hH hI 1, fibre_le H hH hI 2]

/-- An independent set of three copies that lies in one copy has at most `K` vertices. -/
theorem card_le_of_one_copy (H : SimpleGraph V) {K : ℕ} (hH : upper H K) {I : Finset (Fin 3 × V)}
    (hI : (threeCopies H).IsIndepSet (I : Set (Fin 3 × V))) (i : Fin 3) (hi : ∀ x ∈ I, x.1 = i) :
    I.card ≤ K := by
  rw [card_eq_sum_fibres, sum_eq_single i]
  · exact fibre_le H hH hI i
  · intro k _ hk
    rw [card_eq_zero, filter_eq_empty_iff]
    exact fun v _ hv => hk (hi _ hv)
  · simp

/-- Section 5, upper bound: an independent set in one layer has at most `3K` vertices, and one that
uses both layers has at most `2K`. -/
theorem upper_switching (H : SimpleGraph V) {K : ℕ} (hH : upper H K) :
    upper (switching (threeCopies H)) (3 * K) := by
  intro I hI
  have hlayer : ∀ l : Bool, (threeCopies H).IsIndepSet
      ((univ.filter fun x => (l, x) ∈ I : Finset (Fin 3 × V)) : Set (Fin 3 × V)) := by
    intro l x hx y hy hxy hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    exact hI (mem_coe.2 hx) (mem_coe.2 hy) (fun h => hxy (congrArg Prod.snd h))
      (Or.inl ⟨rfl, hadj⟩)
  have hcross : ∀ x y, (true, x) ∈ I → (false, y) ∈ I → (threeCopies H).Adj x y := by
    intro x y hx hy
    by_contra h
    exact hI (mem_coe.2 hx) (mem_coe.2 hy) (by simp) (Or.inr ⟨by simp, h⟩)
  rw [card_eq_sum_fibres, Fintype.sum_bool]
  rcases (univ.filter fun x => (true, x) ∈ I).eq_empty_or_nonempty with h1 | ⟨x, hx⟩
  · rw [h1, card_empty, zero_add]
    exact upper_threeCopies H hH _ (hlayer false)
  rcases (univ.filter fun x => (false, x) ∈ I).eq_empty_or_nonempty with h2 | ⟨y, hy⟩
  · rw [h2, card_empty, add_zero]
    exact upper_threeCopies H hH _ (hlayer true)
  simp only [mem_filter, mem_univ, true_and] at hx hy
  have e1 := card_le_of_one_copy H hH (hlayer true) y.1 fun z hz =>
    (hcross z y (by simpa using hz) hy).1
  have e2 := card_le_of_one_copy H hH (hlayer false) x.1 fun z hz =>
    (hcross x z hx (by simpa using hz)).1.symm
  linarith

/-- Section 5, lower bound: if each of the three copies in the first layer (`false`) retains an
independent set of size `K`, the first layer retains one of size `3K`. -/
theorem succ_switching (H : SimpleGraph V) (K : ℕ) (b : Bool × (Fin 3 × V) → Bool)
    (h : ∀ i, succ H K fun v => b (false, (i, v))) :
    succ (switching (threeCopies H)) (3 * K) b := by
  choose I hI hc hb using h
  refine ⟨univ.filter fun x => x.1 = false ∧ x.2.2 ∈ I x.2.1, ?_, ?_, ?_⟩
  · intro x hx y hy hxy hadj
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
    rcases hadj with ⟨-, h1, h2⟩ | ⟨h1, -⟩
    · refine hI x.2.1 (mem_coe.2 hx.2) (mem_coe.2 (h1 ▸ hy.2)) (fun h => hxy ?_) h2
      exact Prod.ext (hx.1.trans hy.1.symm) (Prod.ext h1 h)
    · exact h1 (hx.1.trans hy.1.symm)
  · rw [card_eq_sum_fibres, Fintype.sum_bool]
    simp only [mem_filter, mem_univ, true_and, Bool.true_eq_false, false_and, filter_false,
      card_empty, zero_add]
    rw [card_eq_sum_fibres]
    simp [hc]
  · rintro ⟨l, i, v⟩ hx
    simp only [mem_filter, mem_univ, true_and] at hx
    obtain ⟨rfl, hv⟩ := hx
    exact hb i v hv

end Switching

/-- Restricting independent bits along an injective map. -/
theorem ex_comp_injective {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (p : ℝ) (φ : X → Y) (hφ : Function.Injective φ) (F : (X → Bool) → ℝ) :
    ex (bern p) (fun b : Y → Bool => F fun x => b (φ x)) = ex (bern p) F := by
  classical
  let e : X ⊕ ↥(Set.range φ)ᶜ ≃ Y :=
    ((Equiv.ofInjective φ hφ).sumCongr (Equiv.refl _)).trans (Equiv.Set.sumCompl _)
  rw [← ex_inl (β := ↥(Set.range φ)ᶜ) (bern p) (bern_sum p) F]
  unfold ex
  symm
  refine Fintype.sum_equiv (e.arrowCongr (Equiv.refl Bool)) _ _ fun b => ?_
  congr 1
  · exact (Equiv.prod_comp e.symm fun v => bern p (b v)).symm
  · refine congrArg F (funext fun x => ?_)
    have : e.symm (φ x) = Sum.inl x := e.symm_apply_eq.2 (by simp [e])
    simp [this]

/-- The failure probability of the switching graph is at most three times that of `H`. -/
theorem Pfail_switching_le {V : Type*} [Fintype V] [DecidableEq V] (H : SimpleGraph V) (K : ℕ)
    {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) :
    Pfail (switching (threeCopies H)) (3 * K) p ≤ 3 * Pfail H K p := by
  have hstep : ∀ b : Bool × (Fin 3 × V) → Bool, ind (¬ succ (switching (threeCopies H)) (3 * K) b) ≤
      ∑ i : Fin 3, ind (¬ succ H K fun v => b (false, (i, v))) := fun b => by
    refine (ind_mono fun h => ?_).trans (ind_exists_le univ _)
    by_contra hc
    push Not at hc
    exact h (succ_switching H K b fun i => hc i (mem_univ i))
  unfold Pfail
  refine (ex_mono (bern_nonneg h0 h1) hstep).trans ?_
  rw [ex_sum, sum_congr rfl fun i _ => ex_comp_injective p (fun v : V => (false, (i, v)))
    (fun u v h => by simpa using h) fun b => ind (¬ succ H K b)]
  simp

open scoped Classical in
/-- The regular graphs of Section 5, with explicit bounds: a graph on `16384 K` vertices, regular of
degree `8192 K`, with independence number `K ≥ 2^j`. A uniformly random vertex subset contains an
independent set of size `K` with probability at least `1 - 3 · 2^{-(j+8)^3}`, and the expected
loss is at most `9 · 2^{-j}`. -/
theorem regular_graphs (j : ℕ) :
    ∃ (K : ℕ) (G : SimpleGraph (Fin (16384 * K))), 2 ^ j ≤ K ∧ G.indepNum = K ∧
      G.IsRegularOfDegree (8192 * K) ∧
      1 - 3 * (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤
        retainProb (1 / 2) (fun W : Finset (Fin (16384 * K)) =>
          ∃ I ⊆ W, G.IsIndepSet (I : Set (Fin (16384 * K))) ∧ I.card = G.indepNum) ∧
      (G.indepNum : ℝ) - expectedIndep G (1 / 2) ≤ 9 * (1 / 2) ^ j := by
  obtain ⟨N, K, H, hN, hK, hup, hex, hfail, hKη⟩ := padded_graphs_fail j
  have hcard : Fintype.card (Bool × (Fin 3 × Fin N)) = 16384 * (3 * K) := by
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]; omega
  let e := Fintype.equivFinOfCardEq hcard
  let S := switching (threeCopies H)
  have hupS := upper_comap e S _ (upper_switching H hup)
  have hexS := exists_comap e S (3 * K) (by
    obtain ⟨I, hI, hc⟩ := hex
    obtain ⟨J, hJ, hJc, -⟩ := succ_switching H K (fun _ => true)
      fun i => ⟨I, hI, hc, fun _ _ => rfl⟩
    exact ⟨J, hJ, hJc⟩)
  have hα := indepNum_eq_of _ _ hupS hexS
  have hPf : Pfail (S.comap e.symm) (3 * K) (1 / 2) ≤ 3 * eta j := by
    rw [Pfail_comap]
    exact (Pfail_switching_le H K (by norm_num) (by norm_num)).trans (by linarith)
  refine ⟨3 * K, S.comap e.symm, by omega, hα, fun v => ?_, ?_, ?_⟩
  · have h := card_neighbors_switching (threeCopies H) (e.symm v)
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin] at h
    rw [← SimpleGraph.card_neighborFinset_eq_degree, show 8192 * (3 * K) = 3 * N by omega, ← h]
    refine card_equiv e.symm fun y => ?_
    simp [S]
  · rw [retainProb_eq, hα]
    refine le_trans ?_ (ex_mono (bern_nonneg (by norm_num) (by norm_num)) fun b =>
      ind_mono (P := succ (S.comap e.symm) (3 * K) b) fun ⟨I, hI, hc, hb⟩ =>
        ⟨I, fun v hv => by simp [toFin, hb v hv], hI, hc⟩)
    rw [ex_ind_succ]
    exact sub_le_sub_left hPf 1
  · rw [hα]
    have hE := expectedIndep_ge (S.comap e.symm) (3 * K) (p := 1 / 2) (by norm_num) (by norm_num)
    have := mul_le_mul_of_nonneg_left hPf (Nat.cast_nonneg (α := ℝ) (3 * K))
    push_cast at *
    linarith
end
end AFKKSamplingConsequences

open scoped Classical
open Finset
open Prove2MeAFKKRegular


private lemma retainProb_half_eq_survives {n : ℕ} (G : SimpleGraph (Fin n)) (K : ℕ) :
    AFKKRandomInducedSubgraphs.retainProb (1 / 2)
      (fun W : Finset (Fin n) =>
        ∃ I ⊆ W, G.IsIndepSet (I : Set (Fin n)) ∧ I.card = K) =
    (Prove2MeAFKKRegular.survives G K : ℝ) / (2 : ℝ) ^ n := by
  classical
  have hpred : ∀ W : Finset (Fin n),
      ((∃ I ⊆ W, G.IsIndepSet (I : Set (Fin n)) ∧ I.card = K) ↔
        (∃ S ⊆ W, S.card = K ∧ Prove2MeAFKKRegular.indep G S)) := by
    intro W
    constructor
    · rintro ⟨I, hsub, hI, hcard⟩
      refine ⟨I, hsub, hcard, ?_⟩
      intro x hx y hy hadj
      exact hI (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
        (by
          intro hxy
          subst hxy
          exact G.loopless.irrefl x hadj) hadj
    · rintro ⟨S, hsub, hcard, hS⟩
      refine ⟨S, hsub, ?_, hcard⟩
      intro x hx y hy _ hadj
      exact hS x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hadj
  unfold AFKKRandomInducedSubgraphs.retainProb Prove2MeAFKKRegular.survives
  simp_rw [hpred]
  have hterm : ∀ W : Finset (Fin n),
      (if (∃ S ⊆ W, S.card = K ∧ Prove2MeAFKKRegular.indep G S) then
        (1 / 2 : ℝ) ^ W.card * (1 - 1 / 2) ^ (Fintype.card (Fin n) - W.card) else 0) =
      (if (∃ S ⊆ W, S.card = K ∧ Prove2MeAFKKRegular.indep G S) then
        (1 / 2 : ℝ) ^ n else 0) := by
    intro W
    split_ifs with h
    · simp only [Fintype.card_fin]
      have hcard : W.card ≤ n := by simpa using Finset.card_le_univ W
      have hhalf : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
      rw [hhalf, ← pow_add, Nat.add_sub_of_le hcard]
    · rfl
  rw [Finset.sum_congr rfl (fun W _ => hterm W)]
  have hsum :
      (∑ W : Finset (Fin n),
        if (∃ S ⊆ W, S.card = K ∧ Prove2MeAFKKRegular.indep G S) then
          (1 / 2 : ℝ) ^ n else 0) =
      ((Finset.univ.filter fun W : Finset (Fin n) =>
        ∃ S ⊆ W, S.card = K ∧ Prove2MeAFKKRegular.indep G S).card : ℝ) *
        (1 / 2 : ℝ) ^ n := by
    rw [← Finset.sum_filter]
    simp [Finset.sum_const, nsmul_eq_mul]
  have hpow : (1 / 2 : ℝ) ^ n = ((2 : ℝ) ^ n)⁻¹ := by
    rw [one_div, inv_pow]
  rw [hsum, hpow, div_eq_mul_inv]

theorem solution (ε : ℝ) (he : 0 < ε) (N : ℕ) :
    ∃ n k : ℕ, N < n ∧ 16384*k = n ∧ ∃ G : SimpleGraph (Fin n),
      (∀ x, 2 * G.degree x = n) ∧
      IsGreatest {j : ℕ | ∃ S : Finset (Fin n), S.card = j ∧ indep G S} k ∧
      (1 - ε) * (2 : ℝ)^n ≤ survives G k := by
  classical
  have hε3 : 0 < ε / 3 := by linarith
  obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε3 (show (1 / 2 : ℝ) < 1 by norm_num)
  let j := max (N + 1) m
  have hmj : m ≤ j := le_max_right _ _
  have hN1j : N + 1 ≤ j := le_max_left _ _
  have hNj : N < 2 ^ j := by
    have h1 : N + 1 < 2 ^ (N + 1) := Nat.lt_two_pow_self
    have h2 : 2 ^ (N + 1) ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hN1j
    omega
  have hpowle : (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤ (1 / 2) ^ m := by
    apply pow_le_pow_of_le_one (by norm_num) (by norm_num)
    exact hmj.trans ((Nat.le_add_right j 8).trans (Nat.le_self_pow three_ne_zero (j + 8)))
  have hsmall : 3 * (1 / 2 : ℝ) ^ ((j + 8) ^ 3) < ε := by
    have h1 : 3 * (1 / 2 : ℝ) ^ ((j + 8) ^ 3) ≤ 3 * (1 / 2) ^ m := by
      gcongr
    linarith
  obtain ⟨K, G, hKpow, hα, hreg, hprob, hloss⟩ := AFKKSamplingConsequences.regular_graphs j
  rw [hα] at hprob
  have hKpos : 0 < K := lt_of_lt_of_le (pow_pos (by norm_num : (0 : ℕ) < 2) j) hKpow
  have hNK : N < 16384 * K := by
    have hKle : K ≤ 16384 * K := by
      calc K = 1 * K := (one_mul K).symm
        _ ≤ 16384 * K := Nat.mul_le_mul_right K (by norm_num)
    exact lt_of_lt_of_le hNj (le_trans hKpow hKle)
  refine ⟨16384 * K, K, hNK, rfl, G, ?_, ?_, ?_⟩
  · intro x
    have hx := hreg x
    omega
  · constructor
    · obtain ⟨I, hI⟩ := G.exists_isNIndepSet_indepNum
      refine ⟨I, ?_, ?_⟩
      · rw [hI.card_eq, hα]
      · intro x hx y hy hadj
        exact hI.isIndepSet (Finset.mem_coe.mpr hx) (Finset.mem_coe.mpr hy)
          (by
            intro hxy
            subst hxy
            exact G.loopless.irrefl x hadj) hadj
    · rintro j ⟨S, rfl, hS⟩
      have hSind : G.IsIndepSet (S : Set (Fin (16384 * K))) := by
        intro x hx y hy _ hadj
        exact hS x (Finset.mem_coe.mp hx) y (Finset.mem_coe.mp hy) hadj
      have hle : S.card ≤ G.indepNum := hSind.card_le_indepNum
      rwa [hα] at hle
  · have h2nonneg : (0 : ℝ) ≤ (2 : ℝ) ^ (16384 * K) := by positivity
    have hprob' : 1 - ε ≤
        AFKKRandomInducedSubgraphs.retainProb (1 / 2)
          (fun W : Finset (Fin (16384 * K)) =>
            ∃ I ⊆ W, G.IsIndepSet (I : Set (Fin (16384 * K))) ∧ I.card = K) := by
      linarith
    calc
      (1 - ε) * (2 : ℝ) ^ (16384 * K)
          ≤ AFKKRandomInducedSubgraphs.retainProb (1 / 2)
              (fun W : Finset (Fin (16384 * K)) =>
                ∃ I ⊆ W, G.IsIndepSet (I : Set (Fin (16384 * K))) ∧ I.card = K) *
              (2 : ℝ) ^ (16384 * K) := mul_le_mul_of_nonneg_right hprob' h2nonneg
      _ = (Prove2MeAFKKRegular.survives G K : ℝ) := by
        rw [retainProb_half_eq_survives]
        field_simp
