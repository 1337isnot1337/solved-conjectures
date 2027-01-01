import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! # Integrals of symmetric functions of independent points

`G ν q Φ` is the integral of `Φ {u_1, …, u_q}` against the `q`-fold product of `ν`. -/

open MeasureTheory Set
open scoped ENNReal

namespace ExcursionCoverage

variable {α : Type*} [MeasurableSpace α]

/-- The multiset of the coordinates. -/
def ms {q : ℕ} (u : Fin q → α) : Multiset α := Finset.univ.val.map u

omit [MeasurableSpace α] in
@[simp] lemma card_ms {q : ℕ} (u : Fin q → α) : (ms u).card = q := by simp [ms]

omit [MeasurableSpace α] in
@[simp] lemma ms_zero (u : Fin 0 → α) : ms u = 0 := by simp [ms]

omit [MeasurableSpace α] in
lemma mem_ms {q : ℕ} {u : Fin q → α} {a : α} : a ∈ ms u ↔ ∃ i, u i = a := by simp [ms]

omit [MeasurableSpace α] in
lemma ms_succAbove {q : ℕ} (u : Fin (q + 1) → α) (i : Fin (q + 1)) :
    ms u = u i ::ₘ ms (fun j => u (i.succAbove j)) := by
  rw [ms, Fin.univ_succAbove q i, Finset.cons_val, Multiset.map_cons, Finset.map_val,
    Multiset.map_map]
  rfl

omit [MeasurableSpace α] in
lemma ms_cons {q : ℕ} (a : α) (u : Fin q → α) : ms (Fin.cons a u : Fin (q + 1) → α) = a ::ₘ ms u := by
  rw [ms_succAbove _ 0]; simp

omit [MeasurableSpace α] in
lemma ms_append {i j : ℕ} (u : Fin i → α) (v : Fin j → α) : ms (Fin.append u v) = ms u + ms v := by
  have : ∀ {q : ℕ} (u : Fin q → α), ms u = (List.ofFn u : Multiset α) := fun u => by
    rw [ms, List.ofFn_eq_map]; rfl
  rw [this, this, this, List.ofFn_fin_append, Multiset.coe_add]

omit [MeasurableSpace α] in
lemma map_ms {β : Type*} {q : ℕ} (g : α → β) (u : Fin q → α) : (ms u).map g = ms fun i => g (u i) := by
  rw [ms, ms, Multiset.map_map]; rfl

omit [MeasurableSpace α] in
lemma sum_map_ms {M : Type*} [AddCommMonoid M] {q : ℕ} (g : α → M) (u : Fin q → α) :
    ((ms u).map g).sum = ∑ i, g (u i) := by rw [map_ms]; rfl

omit [MeasurableSpace α] in
lemma prod_map_ms {M : Type*} [CommMonoid M] {q : ℕ} (g : α → M) (u : Fin q → α) :
    ((ms u).map g).prod = ∏ i, g (u i) := by rw [map_ms]; rfl

/-- Joint measurability in a parameter and the points. -/
def JM {β : Type*} [MeasurableSpace β] (Φ : β → Multiset α → ℝ≥0∞) : Prop :=
  ∀ q, Measurable fun p : β × (Fin q → α) => Φ p.1 (ms p.2)

/-- Measurability in the points. -/
def Mm (Φ : Multiset α → ℝ≥0∞) : Prop := ∀ q, Measurable fun u : Fin q → α => Φ (ms u)

lemma JM.mm {β : Type*} [MeasurableSpace β] {Φ : β → Multiset α → ℝ≥0∞} (h : JM Φ) (b : β) :
    Mm (Φ b) := fun q => (h q).comp measurable_prodMk_left

lemma measurable_finCons {q : ℕ} :
    Measurable fun p : α × (Fin q → α) => (Fin.cons p.1 p.2 : Fin (q + 1) → α) := by
  refine Measurable.of_eval fun i => ?_
  refine Fin.cases ?_ (fun i => ?_) i
  · exact measurable_fst
  · exact (measurable_pi_apply i).comp measurable_snd

lemma Mm.cons {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) : JM fun (v : α) s => Φ (v ::ₘ s) := fun q => by
  have := (h (q + 1)).comp measurable_finCons
  simpa only [Function.comp_def, ms_cons] using this

lemma Mm.add {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) (i j : ℕ) :
    Measurable fun p : (Fin i → α) × (Fin j → α) => Φ (ms p.1 + ms p.2) := by
  have h1 : Measurable fun p : (Fin i → α) × (Fin j → α) => Fin.append p.1 p.2 := by
    refine Measurable.of_eval fun l => ?_
    refine Fin.addCases (fun l => ?_) (fun l => ?_) l
    · simp only [Fin.append_left]; exact (measurable_pi_apply l).comp measurable_fst
    · simp only [Fin.append_right]; exact (measurable_pi_apply l).comp measurable_snd
  simpa only [Function.comp_def, ms_append] using (h (i + j)).comp h1

/-- The integral of `Φ` over `q` independent points. -/
noncomputable def G (ν : Measure α) (q : ℕ) (Φ : Multiset α → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ u : Fin q → α, Φ (ms u) ∂Measure.pi fun _ => ν

lemma G_mono (ν : Measure α) (q : ℕ) {Φ Ψ : Multiset α → ℝ≥0∞}
    (h : ∀ s, s.card = q → Φ s ≤ Ψ s) : G ν q Φ ≤ G ν q Ψ :=
  lintegral_mono fun u => h _ (by simp)

lemma G_congr (ν : Measure α) (q : ℕ) {Φ Ψ : Multiset α → ℝ≥0∞}
    (h : ∀ s, s.card = q → Φ s = Ψ s) : G ν q Φ = G ν q Ψ :=
  lintegral_congr fun u => h _ (by simp)

lemma G_const_mul (ν : Measure α) (q : ℕ) (c : ℝ≥0∞) {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G ν q (fun s => c * Φ s) = c * G ν q Φ := lintegral_const_mul c (h q)

lemma G_add (ν : Measure α) (q : ℕ) {Φ Ψ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G ν q (fun s => Φ s + Ψ s) = G ν q Φ + G ν q Ψ := lintegral_add_left (h q) _

lemma G_sum {ι : Type*} (ν : Measure α) (q : ℕ) (I : Finset ι) {Φ : ι → Multiset α → ℝ≥0∞}
    (h : ∀ i, Mm (Φ i)) : G ν q (fun s => ∑ i ∈ I, Φ i s) = ∑ i ∈ I, G ν q (Φ i) :=
  lintegral_finsetSum _ fun i _ => h i q

section sigma
variable (ν : Measure α) [SigmaFinite ν]

omit [SigmaFinite ν] in
@[simp] lemma G_zero (Φ : Multiset α → ℝ≥0∞) : G ν 0 Φ = Φ 0 := by
  rw [G]; simp

lemma G_succAbove {q : ℕ} (i : Fin (q + 1)) {h : α → Multiset α → ℝ≥0∞} (hh : JM h) :
    ∫⁻ u : Fin (q + 1) → α, h (u i) (ms fun j => u (i.succAbove j)) ∂Measure.pi (fun _ => ν) =
      ∫⁻ v, G ν q (h v) ∂ν := by
  have h1 := (measurePreserving_piFinSuccAbove (fun _ : Fin (q + 1) => ν) i).lintegral_comp (hh q)
  rw [lintegral_prod _ (hh q).aemeasurable] at h1
  exact h1

lemma G_succ (q : ℕ) {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G ν (q + 1) Φ = ∫⁻ v, G ν q (fun s => Φ (v ::ₘ s)) ∂ν := by
  rw [← G_succAbove ν 0 h.cons, G]
  exact lintegral_congr fun u => by rw [← ms_succAbove]

/-- Integration over one marked point (the Mecke formula for a fixed number of points). -/
lemma G_mark [DecidableEq α] (q : ℕ) {h : α → Multiset α → ℝ≥0∞} (hh : JM h) :
    G ν (q + 1) (fun s => (s.map fun v => h v (s.erase v)).sum) =
      (q + 1) * ∫⁻ v, G ν q (h v) ∂ν := by
  have e : ∀ u : Fin (q + 1) → α, ((ms u).map fun v => h v ((ms u).erase v)).sum =
      ∑ i, h (u i) (ms fun j => u (i.succAbove j)) := fun u => by
    rw [sum_map_ms]
    refine Finset.sum_congr rfl fun i _ => ?_
    conv_lhs => rw [ms_succAbove u i, Multiset.erase_cons_head]
  rw [G, lintegral_congr e, lintegral_finsetSum]
  · simp only [G_succAbove ν _ hh]; simp
  · intro i _
    exact (hh q).comp (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (q + 1) => α) i).measurable

lemma G_measurable {β : Type*} [MeasurableSpace β] (q : ℕ) {Φ : β → Multiset α → ℝ≥0∞} (h : JM Φ) :
    Measurable fun b => G ν q (Φ b) := (h q).lintegral_prod_right'

lemma G_append (i j : ℕ) {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G ν i (fun s => G ν j fun t => Φ (s + t)) = G ν (i + j) Φ := by
  induction i generalizing Φ with
  | zero => simp
  | succ i ih =>
    have hm : Mm fun s => G ν j fun t => Φ (s + t) := fun q => (h.add q j).lintegral_prod_right'
    rw [G_succ ν i hm, show i + 1 + j = (i + j) + 1 by ring, G_succ ν _ h]
    refine lintegral_congr fun v => ?_
    rw [← ih (h.cons.mm v)]
    simp only [Multiset.cons_add]

lemma G_prod (q : ℕ) {h : α → ℝ≥0∞} (hh : Measurable h) :
    G ν q (fun s => (s.map h).prod) = (∫⁻ v, h v ∂ν) ^ q := by
  have hm : Mm fun s : Multiset α => (s.map h).prod := fun q => by
    simp only [prod_map_ms]; exact Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
  induction q with
  | zero => simp
  | succ q ih =>
    rw [G_succ ν q hm, pow_succ', ← ih, ← lintegral_mul_const _ hh]
    refine lintegral_congr fun v => ?_
    simp only [Multiset.map_cons, Multiset.prod_cons]
    exact G_const_mul ν q _ hm

lemma G_one (q : ℕ) : G ν q (fun _ => 1) = (ν univ) ^ q := by
  have := G_prod ν q (h := fun _ => 1) measurable_const
  simpa using this

lemma G_withDensity (q : ℕ) {h : α → ℝ≥0∞} (hh : Measurable h) [SigmaFinite (ν.withDensity h)]
    {Φ : Multiset α → ℝ≥0∞} (hΦ : Mm Φ) :
    G (ν.withDensity h) q Φ = G ν q (fun s => (s.map h).prod * Φ s) := by
  have hm : Mm fun s : Multiset α => (s.map h).prod := fun q => by
    simp only [prod_map_ms]; exact Finset.measurable_prod _ fun i _ => hh.comp (measurable_pi_apply i)
  induction q generalizing Φ with
  | zero => simp
  | succ q ih =>
    have hm2 : Mm fun s : Multiset α => (s.map h).prod * Φ s := fun q => (hm q).mul (hΦ q)
    rw [G_succ _ q hΦ, G_succ ν q hm2, lintegral_withDensity_eq_lintegral_mul _ hh]
    · refine lintegral_congr fun v => ?_
      simp only [Pi.mul_apply, Multiset.map_cons, Multiset.prod_cons, mul_assoc]
      rw [ih (hΦ.cons.mm v), G_const_mul ν q _ (fun q => (hm q).mul (hΦ.cons.mm v q))]
    · exact G_measurable _ q hΦ.cons

lemma G_smul (c : ℝ≥0∞) [SigmaFinite (c • ν)] (q : ℕ) {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G (c • ν) q Φ = c ^ q * G ν q Φ := by
  induction q generalizing Φ with
  | zero => simp
  | succ q ih =>
    rw [G_succ _ q h, G_succ ν q h, lintegral_smul_measure, pow_succ', mul_assoc, smul_eq_mul]
    congr 1
    rw [← lintegral_const_mul _ (G_measurable ν q h.cons)]
    exact lintegral_congr fun v => ih (h.cons.mm v)

lemma G_map {γ : Type*} [MeasurableSpace γ] {g : α → γ} (hg : Measurable g)
    [SigmaFinite (ν.map g)] (q : ℕ) {Φ : Multiset γ → ℝ≥0∞} (h : Mm Φ) :
    G (ν.map g) q Φ = G ν q (fun s => Φ (s.map g)) := by
  have h' : ∀ {Φ : Multiset γ → ℝ≥0∞}, Mm Φ → Mm fun s : Multiset α => Φ (s.map g) :=
    fun {Φ} h q => by
      simp only [map_ms]
      exact (h q).comp (Measurable.of_eval fun i => hg.comp (measurable_pi_apply i))
  induction q generalizing Φ with
  | zero => simp
  | succ q ih =>
    rw [G_succ _ q h, G_succ ν q (h' h), lintegral_map (G_measurable _ q h.cons) hg]
    refine lintegral_congr fun v => ?_
    rw [ih (h.cons.mm (g v))]
    simp only [Multiset.map_cons]

/-- Only points of a conull set matter. -/
lemma G_congr_on (q : ℕ) {A : Set α} (hA : ∀ᵐ v ∂ν, v ∈ A) {Φ Ψ : Multiset α → ℝ≥0∞}
    (h : ∀ s, s.card = q → (∀ v ∈ s, v ∈ A) → Φ s = Ψ s) : G ν q Φ = G ν q Ψ := by
  refine lintegral_congr_ae ?_
  have : ∀ᵐ u : Fin q → α ∂Measure.pi (fun _ => ν), ∀ i, u i ∈ A :=
    ae_all_iff.2 fun i => Measure.tendsto_eval_ae_ae.eventually hA
  filter_upwards [this] with u hu
  exact h _ (by simp) fun v hv => by obtain ⟨i, rfl⟩ := mem_ms.1 hv; exact hu i

lemma G_mono_on (q : ℕ) {A : Set α} (hA : ∀ᵐ v ∂ν, v ∈ A) {Φ Ψ : Multiset α → ℝ≥0∞}
    (h : ∀ s, s.card = q → (∀ v ∈ s, v ∈ A) → Φ s ≤ Ψ s) : G ν q Φ ≤ G ν q Ψ := by
  refine lintegral_mono_ae ?_
  have : ∀ᵐ u : Fin q → α ∂Measure.pi (fun _ => ν), ∀ i, u i ∈ A :=
    ae_all_iff.2 fun i => Measure.tendsto_eval_ae_ae.eventually hA
  filter_upwards [this] with u hu
  exact h _ (by simp) fun v hv => by obtain ⟨i, rfl⟩ := mem_ms.1 hv; exact hu i

end sigma

/-- The binomial formula for the sum of two measures. -/
lemma G_add_measure (ν₁ ν₂ : Measure α) [SigmaFinite ν₁] [SigmaFinite ν₂] (q : ℕ)
    {Φ : Multiset α → ℝ≥0∞} (h : Mm Φ) :
    G (ν₁ + ν₂) q Φ = ∑ p ∈ Finset.antidiagonal q,
      (q.choose p.1 : ℝ≥0∞) * G ν₁ p.1 (fun s => G ν₂ p.2 fun t => Φ (s + t)) := by
  induction q generalizing Φ with
  | zero => simp
  | succ q ih =>
    have hm : ∀ j, Mm fun s => G ν₂ j fun t => Φ (s + t) :=
      fun j q => (h.add q j).lintegral_prod_right'
    rw [Finset.sum_antidiagonal_choose_succ_mul
      (fun i j => G ν₁ i (fun s => G ν₂ j fun t => Φ (s + t))), G_succ _ q h, lintegral_add_measure,
      add_comm]
    have hmeas : ∀ (i j : ℕ), Measurable fun v => G ν₁ i fun s => G ν₂ j fun t => Φ (v ::ₘ (s + t)) := by
      intro i j
      refine G_measurable ν₁ i (Φ := fun v s => G ν₂ j fun t => Φ (v ::ₘ (s + t))) fun k => ?_
      have h1 : Measurable fun p : (α × (Fin k → α)) × (Fin j → α) =>
          Φ (ms (Fin.cons p.1.1 p.1.2 : Fin (k + 1) → α) + ms p.2) :=
        (h.add (k + 1) j).comp ((measurable_finCons.comp measurable_fst).prodMk measurable_snd)
      simp only [ms_cons, Multiset.cons_add] at h1
      exact h1.lintegral_prod_right'
    have key : ∀ (ν : Measure α), ∫⁻ v, G (ν₁ + ν₂) q (fun s => Φ (v ::ₘ s)) ∂ν =
        ∑ p ∈ Finset.antidiagonal q, (q.choose p.1 : ℝ≥0∞) *
          ∫⁻ v, G ν₁ p.1 (fun s => G ν₂ p.2 fun t => Φ (v ::ₘ (s + t))) ∂ν := fun ν => by
      rw [lintegral_congr fun v => ih (h.cons.mm v), lintegral_finsetSum _ fun p _ =>
        (hmeas p.1 p.2).const_mul _]
      exact Finset.sum_congr rfl fun p _ => lintegral_const_mul _ (hmeas p.1 p.2)
    rw [key, key]
    congr 1
    · refine Finset.sum_congr rfl fun p _ => ?_
      congr 1
      have h2 : Measurable fun z : α × (Fin p.1 → α) =>
          G ν₂ p.2 fun t => Φ (z.1 ::ₘ (ms z.2 + t)) := by
        have h1 : Measurable fun p' : (α × (Fin p.1 → α)) × (Fin p.2 → α) =>
            Φ (ms (Fin.cons p'.1.1 p'.1.2 : Fin (p.1 + 1) → α) + ms p'.2) :=
          (h.add (p.1 + 1) p.2).comp ((measurable_finCons.comp measurable_fst).prodMk measurable_snd)
        simp only [ms_cons, Multiset.cons_add] at h1
        exact h1.lintegral_prod_right'
      unfold G at h2 ⊢
      rw [lintegral_lintegral_swap h2.aemeasurable]
      refine lintegral_congr fun u => ?_
      have := G_succ ν₂ p.2 (Φ := fun t => Φ (ms u + t)) (fun q => (h.add p.1 q).comp
        measurable_prodMk_left)
      simp only [Multiset.add_cons] at this
      exact this.symm
    · refine Finset.sum_congr rfl fun p hp => ?_
      rw [G_succ ν₁ p.1 (hm p.2)]
      have : q.choose p.1 = q.choose p.2 := by
        rw [← Finset.mem_antidiagonal.1 hp]; exact Nat.choose_symm_add
      rw [this]
      simp only [Multiset.cons_add]

end ExcursionCoverage
