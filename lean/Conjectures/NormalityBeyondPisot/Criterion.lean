import Conjectures.NormalityBeyondPisot.Kernel
import Conjectures.NormalityBeyondPisot.Resample
import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous
import Mathlib.Probability.Kernel.CondDistrib

/-!
# The resampling criterion

A coordinate `X = Z + κ b ^ t Y` has full entropy dimension when `Y` can be redrawn given `Z`, the
slope and the random measure `λ`, and the slope carries a sublinear amount of information about the
observed cells.
-/

open MeasureTheory Filter Topology Set Real ProbabilityTheory Asymptotics
open scoped ENNReal

namespace NormalityBeyondPisot

/-- The dyadic cell `⌊2 ^ n x⌋` of a point `x` of the unit interval. -/
noncomputable def cell (n : ℕ) (x : ℝ) : Fin (2 ^ n + 1) :=
  ⟨min ⌊(2 : ℝ) ^ n * x⌋₊ (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩

lemma measurable_cell (n : ℕ) : Measurable (cell n) := by
  have h : Measurable fun x : ℝ => ⌊(2 : ℝ) ^ n * x⌋₊ :=
    Nat.measurable_floor.comp (measurable_const.mul measurable_id)
  exact (measurable_of_countable fun k : ℕ =>
    (⟨min k (2 ^ n), Nat.lt_succ_of_le (min_le_right _ _)⟩ : Fin (2 ^ n + 1))).comp h

lemma cell_val {n : ℕ} {x : ℝ} (h : x ∈ Icc (0 : ℝ) 1) :
    ((cell n x : ℕ) : ℤ) = ⌊(2 : ℝ) ^ n * x⌋ := by
  have h0 : 0 ≤ (2 : ℝ) ^ n * x := mul_nonneg (by positivity) h.1
  have h1 : ⌊(2 : ℝ) ^ n * x⌋₊ ≤ 2 ^ n := by
    refine Nat.floor_le_of_le ?_
    push_cast
    exact mul_le_of_le_one_right (by positivity) h.2
  simp only [cell, min_eq_left h1]
  exact Int.natCast_floor_eq_floor h0

/-- The conditional mutual information of the σ-algebra `𝓤` and the finite observable `W`
given `m`, in nats. -/
noncomputable def info {Ω : Type*} {mΩ : MeasurableSpace Ω} {ι : Type*} [Fintype ι] (P : Measure Ω)
    (𝓤 m : MeasurableSpace Ω) (W : Ω → ι) : ℝ := H P m W - H P (m ⊔ 𝓤) W

section

variable {Ω Λ : Type*} {m₁ m₂ mΩ : MeasurableSpace Ω} {𝓔₀ mΛ : MeasurableSpace Λ} {P : Measure Ω}
  [IsProbabilityMeasure P]

lemma measurableSet_rel {N : ℕ} {U V : Ω → Fin N} (hU : Measurable U)
    (hV : Measurable V) (p : Fin N → Fin N → Prop) : MeasurableSet {ω | p (U ω) (V ω)} :=
  (hU.prodMk hV) (Set.toFinite {w : Fin N × Fin N | p w.1 w.2}).measurableSet

omit [IsProbabilityMeasure P] in
lemma indep_comap {Ω' : Type*} {mΩ' : MeasurableSpace Ω'} {P' : Measure Ω'} {S : Ω' → Ω}
    (hS : MeasurePreserving S P' P) (h₁ : m₁ ≤ mΩ) (h₂ : m₂ ≤ mΩ) (h : Indep m₁ m₂ P) :
    Indep (m₁.comap S) (m₂.comap S) P' := by
  rw [Indep_iff] at h ⊢
  rintro _ _ ⟨s, hs, rfl⟩ ⟨u, hu, rfl⟩
  rw [← preimage_inter, hS.measure_preimage ((h₁ _ hs).inter (h₂ _ hu)).nullMeasurableSet,
    hS.measure_preimage (h₁ _ hs).nullMeasurableSet, hS.measure_preimage (h₂ _ hu).nullMeasurableSet]
  exact h s u hs hu

/-- Entropies given a label depend only on the joint law. -/
lemma H_same {Ω' Q ι : Type*} {mΩ' : MeasurableSpace Ω'} {mQ : MeasurableSpace Q} {P' : Measure Ω'}
    [IsProbabilityMeasure P'] {ρ : Measure Q} [IsProbabilityMeasure ρ] [Fintype ι]
    [MeasurableSpace ι] [MeasurableSingletonClass ι] {S : Ω → Q} {S' : Ω' → Q}
    (hS : MeasurePreserving S P ρ) (hS' : MeasurePreserving S' P' ρ) (h : 𝓔₀ ≤ mΛ) {ϖ : Q → Λ}
    (hϖ : Measurable ϖ) {g : Q → ι} (hg : Measurable g) :
    H P' (𝓔₀.comap fun x => ϖ (S' x)) (fun x => g (S' x))
      = H P (𝓔₀.comap fun ω => ϖ (S ω)) (fun ω => g (S ω)) := by
  have hle : 𝓔₀.comap ϖ ≤ mQ := (MeasurableSpace.comap_mono h).trans hϖ.comap_le
  have e1 := H_comap hS' hle hg
  have e2 := H_comap hS hle hg
  rw [MeasurableSpace.comap_comp] at e1 e2
  exact e1.trans e2.symm

/-- The cell of the projected point against the projection of the cells. -/
lemma proj_cell_le {n c : ℕ} {s x y y' : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (hy' : y' ∈ Icc (0 : ℝ) 1) (hx' : x + s * (y' - y) ∈ Icc (0 : ℝ) 1) (hc : |s| + 2 ≤ c) :
    |proj s (cell n x, cell n y, cell n y') - ((cell n (x + s * (y' - y)) : ℕ) : ℤ)| ≤ c := by
  have hcast : ∀ {z : ℝ}, z ∈ Icc (0 : ℝ) 1 → ((cell n z : ℕ) : ℝ) = (⌊(2 : ℝ) ^ n * z⌋ : ℤ) :=
    fun hz => by rw [← cell_val hz]; simp
  rw [cell_val hx', proj, hcast hx, hcast hy, hcast hy']
  have a1 := Int.floor_le ((2 : ℝ) ^ n * x); have a2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * x)
  have b1 := Int.floor_le ((2 : ℝ) ^ n * y); have b2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
  have c1 := Int.floor_le ((2 : ℝ) ^ n * y'); have c2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * y')
  set u := ((⌊(2 : ℝ) ^ n * x⌋ : ℤ) : ℝ)
  set v := ((⌊(2 : ℝ) ^ n * y⌋ : ℤ) : ℝ)
  set v' := ((⌊(2 : ℝ) ^ n * y'⌋ : ℤ) : ℝ)
  have h1 : |s * (v' - v) - s * (2 ^ n * y' - 2 ^ n * y)| ≤ |s| := by
    rw [← mul_sub, abs_mul]
    refine mul_le_of_le_one_right (abs_nonneg _) (abs_le.2 ⟨by linarith, by linarith⟩)
  have h2 := abs_le.1 h1
  have d1 := Int.floor_le (u + s * (v' - v)); have d2 := Int.lt_floor_add_one (u + s * (v' - v))
  have e1 := Int.floor_le ((2 : ℝ) ^ n * (x + s * (y' - y)))
  have e2 := Int.lt_floor_add_one ((2 : ℝ) ^ n * (x + s * (y' - y)))
  have h3 : (2 : ℝ) ^ n * (x + s * (y' - y)) = 2 ^ n * x + s * (2 ^ n * y' - 2 ^ n * y) := by ring
  rw [h3] at e1 e2 ⊢
  have : |((⌊u + s * (v' - v)⌋ : ℤ) : ℝ) - (⌊2 ^ n * x + s * (2 ^ n * y' - 2 ^ n * y)⌋ : ℤ)| ≤ c := by
    rw [abs_le]; constructor <;> linarith
  exact_mod_cast this

lemma log_two_pow_add_one_le (n : ℕ) : log (2 ^ n + 1) ≤ n * log 2 + log 2 := by
  have h : (2 : ℝ) ^ n + 1 ≤ 2 ^ (n + 1) := by
    rw [pow_succ]; linarith [one_le_pow₀ (one_le_two : (1 : ℝ) ≤ 2) (n := n)]
  refine (Real.log_le_log (by positivity) h).trans_eq ?_
  rw [Real.log_pow]; push_cast; ring

/-- The data of the resampling criterion. The random probability `λ` is `ℓ (lam ω)`, where `lam` is
a random label and `ℓ` a Markov kernel; the label may be the measure itself. -/
structure Resampling (P : Measure Ω) (t X Y : Ω → ℝ) (lam : Ω → Λ) (ℓ : Kernel Λ ℝ)
    (b κ l σ : ℝ) : Prop where
  measurable_t : Measurable t
  measurable_X : Measurable X
  measurable_Y : Measurable Y
  measurable_lam : Measurable lam
  one_lt : 1 < b
  slope : κ ≠ 0
  length : 0 < l
  exponent : 0 < σ
  /-- The phase is uniform on `[0, l]`. -/
  uniform : P.map t = unif l
  mem_X : ∀ᵐ ω ∂P, X ω ∈ Icc (0 : ℝ) 1
  mem_Y : ∀ᵐ ω ∂P, Y ω ∈ Icc (0 : ℝ) 1
  /-- Conditional absolute continuity of `Y` given `(t, λ, Z)`, with `Z = X - κ b ^ t Y`. -/
  ac : P.map (fun ω => ((t ω, lam ω, X ω - κ * b ^ t ω * Y ω), Y ω))
    ≪ P.map (fun ω => (t ω, lam ω, X ω - κ * b ^ t ω * Y ω))
      ⊗ₘ ℓ.comap (fun a : ℝ × Λ × ℝ => a.2.1) (measurable_fst.comp measurable_snd)
  /-- Hölder regularity on sets of pairs of high probability. -/
  regular : ∀ ε > 0, ∃ S : Set (Λ × ℝ), MeasurableSet S ∧ P.real {ω | (lam ω, Y ω) ∉ S} ≤ ε ∧
    ∃ C : ℝ, ∀ᵐ L ∂(P.map lam), ∀ u v : ℝ, u ≤ v →
      (ℓ L).real ({y | (L, y) ∈ S} ∩ Icc u v) ≤ C * (v - u) ^ σ

variable {t X Y : Ω → ℝ} {lam : Ω → Λ} {ℓ : Kernel Λ ℝ} [IsMarkovKernel ℓ] {b κ l σ : ℝ}

/-- The mass of the cells of `X` that are heavier than `2 ^ (-(1 - δ) n)`. -/
noncomputable def heavy {Ω : Type*} {mΩ : MeasurableSpace Ω} (P : Measure Ω) (m : MeasurableSpace Ω)
    (X : Ω → ℝ) (δ : ℝ) (n : ℕ) : ℝ :=
  ∫ ω, ∑ u, (if (2 : ℝ) ^ (-((1 - δ) * n)) ≤ cp P m ((fun ω => cell n (X ω)) ⁻¹' {u}) ω
    then cp P m ((fun ω => cell n (X ω)) ⁻¹' {u}) ω else 0) ∂P

set_option maxHeartbeats 600000 in
/-- The one-step inequality in terms of the data, with an arbitrarily small loss `η`. -/
theorem Resampling.heavy_le (h : Resampling P t X Y lam ℓ b κ l σ) (h𝓔 : 𝓔₀ ≤ mΛ)
    (hind : Indep (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam) P) {δ γ η : ℝ}
    (hγ0 : 0 ≤ γ) (hγ : γ ≤ δ / 2) (hγσ : γ ≤ σ * δ / 2) (hη : 0 < η) :
    ∃ C D : ℝ, 0 < C ∧ ∀ n : ℕ,
      γ * n * log 2 * (heavy P (𝓔₀.comap lam) X δ n - η) ≤ 3 * η * n * log 2
        + 2 * (info P (mΛ.comap lam) (𝓔₀.comap lam) (fun ω => cell n (Y ω))
          + info P (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam)
              (fun ω => (cell n (X ω), cell n (Y ω))))
        + log (C * (n + 2)) + D := by
  classical
  obtain ⟨ht, hX, hY, hlam, hb, hκ, hl, hσ, htl, hX01, hY01, hac, hreg⟩ := h
  have hb0 : 0 < b := by linarith
  have hbt : Measurable fun ω => b ^ t ω := measurable_const.pow ht
  set T : Ω → ℝ × Λ × ℝ := fun ω => (t ω, lam ω, X ω - κ * b ^ t ω * Y ω) with hTdef
  have hT : Measurable T := ht.prodMk (hlam.prodMk (hX.sub ((measurable_const.mul hbt).mul hY)))
  set K : Kernel (ℝ × Λ × ℝ) ℝ := condDistrib Y T P with hK
  set ℓ' : Kernel (ℝ × Λ × ℝ) ℝ :=
    ℓ.comap (fun a : ℝ × Λ × ℝ => a.2.1) (measurable_fst.comp measurable_snd) with hℓ'
  have hlaw : P.map T ⊗ₘ K = P.map fun ω => (T ω, Y ω) :=
    compProd_map_condDistrib hT.aemeasurable hY.aemeasurable
  have hKac : ∀ᵐ ω ∂P, K (T ω) ≪ ℓ' (T ω) := by
    have h1 : P.map T ⊗ₘ K ≪ P.map T ⊗ₘ ℓ' := by rw [hlaw]; exact hac
    exact ae_of_ae_map hT.aemeasurable (Measure.absolutelyContinuous_compProd_right_iff.1 h1)
  set P' := resample P hT K with hP'
  have hfst : MeasurePreserving Prod.fst P' P := measurePreserving_fst_resample hT K
  have hS' : MeasurePreserving (fun x : Ω × ℝ => (T x.1, x.2)) P' (P.map fun ω => (T ω, Y ω)) :=
    map_resample hT K hlaw
  have hS : MeasurePreserving (fun ω => (T ω, Y ω)) P (P.map fun ω => (T ω, Y ω)) :=
    ⟨hT.prodMk hY, rfl⟩
  have hQ : IsProbabilityMeasure (P.map fun ω => (T ω, Y ω)) :=
    (Measure.isProbabilityMeasure_map_iff (hT.prodMk hY).aemeasurable).2 inferInstance
  -- the new point has the same law, jointly with `λ`
  have hlamT : Measurable fun a : (ℝ × Λ × ℝ) × ℝ => a.1.2.1 :=
    (measurable_fst.comp measurable_snd).comp measurable_fst
  -- the event of good density and regularity
  obtain ⟨M, hM1, hM⟩ := exists_dens_le (P := P) hT K hKac (show 0 < η / 2 by positivity)
  obtain ⟨S, hSm, hSη, C₀, hC₀⟩ := hreg (η / 2) (by positivity)
  set A : Set (Ω × ℝ) := {x | (M : ℝ≥0∞) < dens K ℓ' (T x.1) x.2}ᶜ
    ∩ ({x | (lam x.1, x.2) ∈ S} ∩ {x | x.2 ∈ Icc (0 : ℝ) 1}) with hA
  have hDm := measurableSet_dens hT K ℓ' M
  have hSm' : MeasurableSet {x : Ω × ℝ | (lam x.1, x.2) ∈ S} :=
    ((hlam.comp measurable_fst).prodMk measurable_snd) hSm
  have hIm : MeasurableSet {x : Ω × ℝ | x.2 ∈ Icc (0 : ℝ) 1} := measurable_snd measurableSet_Icc
  have hAm : MeasurableSet A := hDm.compl.inter (hSm'.inter hIm)
  have htrans : ∀ E : Set ((ℝ × Λ × ℝ) × ℝ), MeasurableSet E →
      P' {x | (T x.1, x.2) ∈ E} = P {ω | (T ω, Y ω) ∈ E} := fun E hE => by
    exact (hS'.measure_preimage hE.nullMeasurableSet).trans
      (hS.measure_preimage hE.nullMeasurableSet).symm
  have hY'01 : ∀ᵐ x ∂P', x.2 ∈ Icc (0 : ℝ) 1 := by
    have h1 := htrans {a | a.2 ∈ Icc (0 : ℝ) 1}ᶜ (measurable_snd measurableSet_Icc).compl
    rw [ae_iff]; refine h1.trans (ae_iff.1 hY01)
  have hX'01 : ∀ᵐ x ∂P', X x.1 + κ * b ^ t x.1 * (x.2 - Y x.1) ∈ Icc (0 : ℝ) 1 := by
    have hg : Measurable fun a : (ℝ × Λ × ℝ) × ℝ => a.1.2.2 + κ * b ^ a.1.1 * a.2 := by
      have : Measurable fun a : (ℝ × Λ × ℝ) × ℝ => b ^ a.1.1 :=
        measurable_const.pow (measurable_fst.comp measurable_fst)
      fun_prop
    have h1 := htrans {a | a.1.2.2 + κ * b ^ a.1.1 * a.2 ∈ Icc (0 : ℝ) 1}ᶜ
      (hg measurableSet_Icc).compl
    have h2 : ∀ᵐ x ∂P', (X x.1 - κ * b ^ t x.1 * Y x.1) + κ * b ^ t x.1 * x.2 ∈ Icc (0 : ℝ) 1 := by
      rw [ae_iff]; refine h1.trans ?_
      refine measure_mono_null (fun ω hω => ?_) (ae_iff.1 hX01)
      simpa [hTdef] using hω
    filter_upwards [h2] with x hx
    convert hx using 1; ring
  have hAc : P'.real Aᶜ ≤ η := by
    have h1 : P'.real {x | (lam x.1, x.2) ∉ S} ≤ η / 2 := by
      have := htrans {a | (a.1.2.1, a.2) ∈ S}ᶜ
        ((hlamT.prodMk measurable_snd) hSm).compl
      have e : P'.real {x | (lam x.1, x.2) ∉ S} = P.real {ω | (lam ω, Y ω) ∉ S} :=
        congrArg ENNReal.toReal this
      rw [e]; exact hSη
    have h2 : P'.real {x : Ω × ℝ | x.2 ∈ Icc (0 : ℝ) 1}ᶜ = 0 := by
      have h0 : P' {x : Ω × ℝ | x.2 ∈ Icc (0 : ℝ) 1}ᶜ = 0 := ae_iff.1 hY'01
      rw [measureReal_def, h0]; rfl
    have h3 : Aᶜ ⊆ {x | (M : ℝ≥0∞) < dens K ℓ' (T x.1) x.2} ∪
        ({x | (lam x.1, x.2) ∉ S} ∪ {x : Ω × ℝ | x.2 ∈ Icc (0 : ℝ) 1}ᶜ) := by
      intro x hx
      by_contra hx'
      simp only [mem_union, not_or] at hx'
      exact hx ⟨hx'.1, not_not.1 hx'.2.1, not_not.1 hx'.2.2⟩
    have h4 := (measureReal_mono (μ := P') h3).trans (measureReal_union_le _ _)
    have h5 := measureReal_union_le (μ := P') {x : Ω × ℝ | (lam x.1, x.2) ∉ S}
      {x : Ω × ℝ | x.2 ∈ Icc (0 : ℝ) 1}ᶜ
    linarith
  -- the constants
  set c : ℕ := ⌈|κ| * b ^ l + 2⌉₊ with hc
  set KC : ℝ := M * |C₀| * (4 : ℝ) ^ σ with hKC
  have hKC0 : 0 ≤ KC := by positivity
  refine ⟨phaseC b κ l * (8 + 6 * (KC * (2 : ℝ) ^ σ) + 6 * KC),
    2 * log (4 * M) + 4 * η * log 2 + log (2 * c + 1) + 10,
    mul_pos (phaseC_pos hb hκ hl) (by positivity), fun n => ?_⟩
  have h𝓔lam : 𝓔₀.comap lam ≤ mΩ := (MeasurableSpace.comap_mono h𝓔).trans hlam.comap_le
  have hmf : ((𝓔₀.comap lam).comap Prod.fst) ≤ fstσ Ω := MeasurableSpace.comap_mono h𝓔lam
  have hmle : ((𝓔₀.comap lam).comap Prod.fst) ≤ (Prod.instMeasurableSpace : MeasurableSpace (Ω × ℝ)) := hmf.trans fstσ_le
  set t' : Ω × ℝ → ℝ := fun x => t x.1 with ht'
  have ht'm : Measurable t' := ht.comp measurable_fst
  set U : Ω × ℝ → Fin (2 ^ n + 1) := fun x => cell n (X x.1) with hU
  set V : Ω × ℝ → Fin (2 ^ n + 1) := fun x => cell n (Y x.1) with hV
  set V' : Ω × ℝ → Fin (2 ^ n + 1) := fun x => cell n x.2 with hV'
  set U' : Ω × ℝ → Fin (2 ^ n + 1) :=
    fun x => cell n (X x.1 + κ * b ^ t x.1 * (x.2 - Y x.1)) with hU'
  have hcell := measurable_cell n
  have hUm : Measurable U := hcell.comp (hX.comp measurable_fst)
  have hVm : Measurable V := hcell.comp (hY.comp measurable_fst)
  have hV'm : Measurable V' := hcell.comp measurable_snd
  have hU'm : Measurable U' := by
    refine hcell.comp ((hX.comp measurable_fst).add ((measurable_const.mul
      (hbt.comp measurable_fst)).mul (measurable_snd.sub (hY.comp measurable_fst))))
  have hcomapt : MeasurableSpace.comap t' inferInstance
      = (MeasurableSpace.comap t inferInstance).comap Prod.fst :=
    (MeasurableSpace.comap_comp (f := t) (g := Prod.fst)).symm
  have hind' : Indep (MeasurableSpace.comap t' inferInstance) ((𝓔₀.comap lam).comap Prod.fst) P' := by
    rw [hcomapt]; exact indep_comap hfst ht.comap_le h𝓔lam hind
  have hlawt : P'.map t' = unif l := by
    rw [← htl, ← hfst.map_eq, Measure.map_map ht measurable_fst]; rfl
  have hg : Measurable fun a : (ℝ × Λ × ℝ) × ℝ => a.1.2.2 + κ * b ^ a.1.1 * a.2 := by
    have : Measurable fun a : (ℝ × Λ × ℝ) × ℝ => b ^ a.1.1 :=
      measurable_const.pow (measurable_fst.comp measurable_fst)
    fun_prop
  have hUeq : H P (𝓔₀.comap lam) (fun ω => cell n (X ω)) = H P' ((𝓔₀.comap lam).comap Prod.fst) U := by
    have := H_comap (P' := P') hfst h𝓔lam (hcell.comp hX)
    exact this.symm
  have hUU : H P' ((𝓔₀.comap lam).comap Prod.fst) U' = H P' ((𝓔₀.comap lam).comap Prod.fst) U := by
    have e := H_same hS hS' h𝓔 hlamT (hcell.comp hg)
    have e1 : (fun ω => (cell n ∘ fun a : (ℝ × Λ × ℝ) × ℝ => a.1.2.2 + κ * b ^ a.1.1 * a.2)
        (T ω, Y ω)) = fun ω => cell n (X ω) := by
      ext ω; simp [hTdef]
    have e2 : (fun x : Ω × ℝ => (cell n ∘ fun a : (ℝ × Λ × ℝ) × ℝ =>
        a.1.2.2 + κ * b ^ a.1.1 * a.2) (T x.1, x.2)) = U' := by
      ext x; simp only [hTdef, hU', Function.comp]; congr 2; ring
    rw [e1, e2] at e
    rw [← hUeq, ← e, MeasurableSpace.comap_comp]; rfl
  have hproj : ∀ᵐ x ∂P', |proj (κ * b ^ t' x) (U x, V x, V' x) - ((U' x : ℕ) : ℤ)| ≤ c := by
    have htI := ae_mem_Icc_of_map ht'm hlawt
    filter_upwards [htI, hX'01, hY'01, hfst.quasiMeasurePreserving.ae hX01,
      hfst.quasiMeasurePreserving.ae hY01] with x h1 h2 h3 h4 h5
    refine proj_cell_le h4 h5 h3 h2 (le_trans ?_ (Nat.le_ceil _))
    gcongr
    rw [abs_mul, abs_of_pos (Real.rpow_pos_of_pos hb0 _)]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hb.le h1.2) (abs_nonneg _)
  have hreg' : ∀ (u : Fin (2 ^ n + 1)) (d : ℤ), ∀ k ≤ n + 1, ∀ᵐ x ∂P',
      cp P' ((𝓔₀.comap lam).comap Prod.fst) ({x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ) ∧
          |d - (((V' x : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ)} ∩ A) x
        ≤ KC * (2 : ℝ) ^ (σ * ((k : ℝ) - n))
          * cp P' ((𝓔₀.comap lam).comap Prod.fst) {x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} x := by
    intro u d k _
    have hF : MeasurableSet {x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} := by
      exact measurableSet_rel hUm hUm fun w _ => |((u : ℕ) : ℤ) - (w : ℕ)| ≤ (2 ^ k : ℕ)
    have hF2 : MeasurableSet {x | |d - (((V' x : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ)} := by
      exact measurableSet_rel hV'm hVm fun w w' =>
        |d - (((w : ℕ) : ℤ) - (w' : ℕ))| ≤ (2 ^ k : ℕ)
    refine cp_le_of_cp_le hmf fstσ_le hF ?_
    have hE := (hF.inter hF2).inter hAm
    filter_upwards [cp_resample hT K hE, hfst.quasiMeasurePreserving.ae hKac,
      hfst.quasiMeasurePreserving.ae (ae_of_ae_map hlam.aemeasurable hC₀)] with x h1 h2 h3
    refine h1.trans_le ?_
    by_cases hx : |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)
    swap
    · have : {y | (x.1, y) ∈ ({x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} ∩
          {x | |d - (((V' x : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ)}) ∩ A} = ∅ := by
        ext y
        simp only [mem_ofPred_eq, mem_empty_iff_false, iff_false]
        exact fun hy => hx hy.1.1
      rw [this, measureReal_empty]
      exact mul_nonneg (by positivity) (indicator_nonneg (fun _ _ => zero_le_one) _)
    rw [indicator_of_mem (show x ∈ {x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} from hx),
      mul_one]
    have h2n : (0 : ℝ) < 2 ^ n := by positivity
    have h2k : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ one_le_two
    set e : ℝ := ((V x : ℕ) : ℝ) + d with he
    have hsub : {y | (x.1, y) ∈ ({x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} ∩
          {x | |d - (((V' x : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ)}) ∩ A}
        ⊆ {y | (lam x.1, y) ∈ S} ∩ Icc ((e - 2 ^ k) / 2 ^ n) ((e + 2 ^ k + 1) / 2 ^ n) := by
      rintro y ⟨⟨-, hy⟩, -, hyS, hyI⟩
      refine ⟨hyS, ?_⟩
      have hyI : y ∈ Icc (0 : ℝ) 1 := hyI
      have hy : |d - (((cell n y : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ) := hy
      rw [cell_val hyI] at hy
      have hy' : |(d : ℝ) - ((⌊(2 : ℝ) ^ n * y⌋ : ℤ) - ((V x : ℕ) : ℝ))| ≤ 2 ^ k := by
        exact_mod_cast hy
      have h4 := abs_le.1 hy'
      have h5 := Int.floor_le ((2 : ℝ) ^ n * y)
      have h6 := Int.lt_floor_add_one ((2 : ℝ) ^ n * y)
      constructor
      · rw [div_le_iff₀ h2n]; linarith
      · rw [le_div_iff₀ h2n]; linarith
    have hdens : ∀ y ∈ {y | (x.1, y) ∈ ({x | |((u : ℕ) : ℤ) - (U x : ℕ)| ≤ (2 ^ k : ℕ)} ∩
          {x | |d - (((V' x : ℕ) : ℤ) - (V x : ℕ))| ≤ (2 ^ k : ℕ)}) ∩ A},
        dens K ℓ' (T x.1) y ≤ M := fun y hy => not_lt.1 hy.2.1
    have hle : (e - 2 ^ k) / 2 ^ n ≤ (e + 2 ^ k + 1) / 2 ^ n := by gcongr; linarith
    have hrp : ((e + 2 ^ k + 1) / 2 ^ n - (e - 2 ^ k) / 2 ^ n) ^ σ
        ≤ (4 : ℝ) ^ σ * (2 : ℝ) ^ (σ * ((k : ℝ) - n)) := by
      rw [mul_comm σ, Real.rpow_mul (by norm_num), ← Real.mul_rpow (by norm_num) (by positivity)]
      refine Real.rpow_le_rpow (sub_nonneg.2 hle) ?_ hσ.le
      rw [Real.rpow_sub (by norm_num), Real.rpow_natCast, Real.rpow_natCast, ← sub_div,
        ← mul_div_assoc]
      gcongr; linarith
    calc _ ≤ (M : ℝ) * (ℓ' (T x.1)).real _ := kernel_le K h2 hdens
      _ ≤ M * (ℓ (lam x.1)).real ({y | (lam x.1, y) ∈ S} ∩
            Icc ((e - 2 ^ k) / 2 ^ n) ((e + 2 ^ k + 1) / 2 ^ n)) := by
          refine mul_le_mul_of_nonneg_left (measureReal_mono hsub) (Nat.cast_nonneg _)
      _ ≤ M * (|C₀| * ((4 : ℝ) ^ σ * (2 : ℝ) ^ (σ * ((k : ℝ) - n)))) := by
          refine mul_le_mul_of_nonneg_left ((h3 _ _ hle).trans ?_) (Nat.cast_nonneg _)
          exact mul_le_mul (le_abs_self _) hrp (Real.rpow_nonneg (sub_nonneg.2 hle) _)
            (abs_nonneg _)
      _ = KC * (2 : ℝ) ^ (σ * ((k : ℝ) - n)) := by rw [hKC]; ring
  have hstep := resample_step (P := P') hb hκ hl hKC0 hσ hγ0 hγ hγσ hmle ht'm rfl hlawt hind'
    hUm hVm hV'm hU'm hAm hUU hproj hreg'
  have hH : heavy P (𝓔₀.comap lam) X δ n = ∫ x, ∑ u, (if (2 : ℝ) ^ (-((1 - δ) * n))
      ≤ cp P' ((𝓔₀.comap lam).comap Prod.fst) (U ⁻¹' {u}) x
        then cp P' ((𝓔₀.comap lam).comap Prod.fst) (U ⁻¹' {u}) x else 0) ∂P' := by
    have e1 : ∀ u, ∀ᵐ x ∂P', cp P' ((𝓔₀.comap lam).comap Prod.fst) (U ⁻¹' {u}) x
        = cp P (𝓔₀.comap lam) ((fun ω => cell n (X ω)) ⁻¹' {u}) x.1 := fun u =>
      cp_comap hfst h𝓔lam ((hcell.comp hX) (measurableSet_singleton u))
    have hm1 : Measurable fun ω => ∑ u, (if (2 : ℝ) ^ (-((1 - δ) * n))
        ≤ cp P (𝓔₀.comap lam) ((fun ω => cell n (X ω)) ⁻¹' {u}) ω
        then cp P (𝓔₀.comap lam) ((fun ω => cell n (X ω)) ⁻¹' {u}) ω else 0) :=
      Finset.measurable_sum _ fun u _ => Measurable.ite
        (measurableSet_le measurable_const (measurable_cp h𝓔lam)) (measurable_cp h𝓔lam)
        measurable_const
    have hint : ∀ f : Ω → ℝ, Measurable f → ∫ ω, f ω ∂P = ∫ x, f x.1 ∂P' := fun f hf => by
      rw [← integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable, hfst.map_eq]
    refine (hint _ hm1).trans (integral_congr_ae ?_)
    filter_upwards [ae_all_iff.2 e1] with x hx
    simp only [hx]
  rw [← hH] at hstep
  -- the information of the phase about the triple
  have hinfo : H P' ((𝓔₀.comap lam).comap Prod.fst) (fun x => (U x, V x, V' x))
      - H P' ((𝓔₀.comap lam).comap Prod.fst ⊔ MeasurableSpace.comap t' inferInstance)
          (fun x => (U x, V x, V' x))
      ≤ info P (mΛ.comap lam) (𝓔₀.comap lam) (fun ω => cell n (Y ω))
        + info P (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam)
              (fun ω => (cell n (X ω), cell n (Y ω)))
        + (log (4 * M) + η / 2 * (n * log 2 + 3 * log 2)) := by
    have hle1 : (𝓔₀.comap lam).comap Prod.fst ⊔ MeasurableSpace.comap t' inferInstance
        ≤ fstσ Ω := sup_le hmf (by rw [hcomapt]; exact MeasurableSpace.comap_mono ht.comap_le)
    have hUV : Measurable fun x => (U x, V x) := hUm.prodMk hVm
    have hUVf : MeasurableSpace.comap (fun x => (U x, V x)) inferInstance ≤ fstσ Ω := by
      have : MeasurableSpace.comap (fun x => (U x, V x)) inferInstance
          = (MeasurableSpace.comap (fun ω => (cell n (X ω), cell n (Y ω))) inferInstance).comap
            Prod.fst := by rw [MeasurableSpace.comap_comp]; rfl
      rw [this]
      exact MeasurableSpace.comap_mono ((hcell.comp hX).prodMk (hcell.comp hY)).comap_le
    have chain : ∀ m₂ : MeasurableSpace (Ω × ℝ), m₂ ≤ fstσ Ω →
        H P' m₂ (fun x => (U x, V x, V' x)) = H P' m₂ (fun x => (U x, V x))
          + H P' (m₂ ⊔ MeasurableSpace.comap (fun x => (U x, V x)) inferInstance) V' :=
      fun m₂ h₂ => by
        rw [← H_prod (h₂.trans fstσ_le) hUV hV'm]
        exact H_equiv (Equiv.prodAssoc _ _ _) fun x => ((U x, V x), V' x)
    rw [chain _ hmf, chain _ hle1]
    have a1 := H_anti (P := P') (W := V') (le_sup_left :
      (𝓔₀.comap lam).comap Prod.fst ≤ (𝓔₀.comap lam).comap Prod.fst
        ⊔ MeasurableSpace.comap (fun x => (U x, V x)) inferInstance)
      ((sup_le hmf hUVf).trans fstσ_le) hV'm
    have a2 := H_anti (P := P') (W := V') (sup_le hle1 hUVf) fstσ_le hV'm
    have a3 : H P' ((𝓔₀.comap lam).comap Prod.fst) V' = H P (𝓔₀.comap lam) (fun ω => cell n (Y ω)) := by
      have e := H_same hS hS' h𝓔 hlamT (hcell.comp measurable_snd)
      rw [MeasurableSpace.comap_comp]
      exact e
    have a4 : H P' ((mΛ.comap lam).comap Prod.fst) V'
        = H P (mΛ.comap lam) (fun ω => cell n (Y ω)) := by
      have e := H_same hS hS' le_rfl hlamT (hcell.comp measurable_snd)
      rw [MeasurableSpace.comap_comp]
      exact e
    have a5 := entropy_resample_le (𝓛 := mΛ.comap lam) hT K hKac hlam.comap_le
      (fun s hs => ((Kernel.measurable_coe ℓ hs).ennreal_toReal).comp (comap_measurable lam))
      hcell hM1
    have a6 : H P' ((𝓔₀.comap lam).comap Prod.fst) (fun x => (U x, V x))
        = H P (𝓔₀.comap lam) (fun ω => (cell n (X ω), cell n (Y ω))) :=
      H_comap hfst h𝓔lam ((hcell.comp hX).prodMk (hcell.comp hY))
    have a7 : H P' ((𝓔₀.comap lam).comap Prod.fst ⊔ MeasurableSpace.comap t' inferInstance)
          (fun x => (U x, V x))
        = H P (𝓔₀.comap lam ⊔ MeasurableSpace.comap t inferInstance)
          (fun ω => (cell n (X ω), cell n (Y ω))) := by
      rw [hcomapt, ← MeasurableSpace.comap_sup]
      exact H_comap hfst (sup_le h𝓔lam ht.comap_le) ((hcell.comp hX).prodMk (hcell.comp hY))
    have a8 : 𝓔₀.comap lam ⊔ mΛ.comap lam = mΛ.comap lam :=
      sup_eq_right.2 (MeasurableSpace.comap_mono h𝓔)
    have a9 : log (4 * (Fintype.card (Fin (2 ^ n + 1)) : ℝ)) ≤ n * log 2 + 3 * log 2 := by
      rw [Fintype.card_fin, Real.log_mul (by norm_num) (by positivity),
        show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
      have := log_two_pow_add_one_le n
      push_cast; linarith
    have a10 := mul_le_mul hM a9 (Real.log_nonneg (by
      rw [Fintype.card_fin]; push_cast; nlinarith [pow_pos (two_pos : (0 : ℝ) < 2) n]))
      (by positivity : 0 ≤ η / 2)
    simp only [info, a8]
    rw [a6, a7]
    have a11 : H P' (fstσ Ω) V' = H P' (fstσ Ω) fun x => cell n x.2 := rfl
    have a12 : H P' ((mΛ.comap lam).comap Prod.fst) V'
      = H P' ((mΛ.comap lam).comap Prod.fst) fun x => cell n x.2 := rfl
    linarith
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have b1 := log_two_pow_add_one_le n
  have b2 : P'.real Aᶜ * log (2 ^ n + 1) ≤ η * (n * log 2 + log 2) :=
    mul_le_mul hAc b1 (Real.log_nonneg (by linarith [pow_pos (two_pos : (0 : ℝ) < 2) n])) hη.le
  have b3 : γ * n * log 2 * (heavy P (𝓔₀.comap lam) X δ n - η)
      ≤ γ * n * log 2 * (heavy P (𝓔₀.comap lam) X δ n - P'.real Aᶜ) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have b4 : 0 ≤ η * n * log 2 := by positivity
  linarith

/-- The entropy of the cells of `X` is asymptotically maximal. -/
theorem Resampling.tendsto (h : Resampling P t X Y lam ℓ b κ l σ) (h𝓔 : 𝓔₀ ≤ mΛ)
    (hind : Indep (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam) P)
    (h1 : (fun n : ℕ => info P (mΛ.comap lam) (𝓔₀.comap lam) (fun ω => cell n (Y ω)))
      =o[atTop] fun n : ℕ => (n : ℝ))
    (h2 : (fun n : ℕ => info P (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam)
      (fun ω => (cell n (X ω), cell n (Y ω)))) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n : ℕ => H P (𝓔₀.comap lam) (fun ω => cell n (X ω)) / n) atTop (𝓝 (log 2)) := by
  have hl2 : 0 < log 2 := Real.log_pos one_lt_two
  have hσ := h.exponent
  have h𝓔lam : 𝓔₀.comap lam ≤ mΩ := (MeasurableSpace.comap_mono h𝓔).trans h.measurable_lam.comap_le
  have hUm : ∀ n, Measurable fun ω => cell n (X ω) := fun n => (measurable_cell n).comp h.measurable_X
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have hd1 := h1.tendsto_div_nhds_zero
  have hd2 := h2.tendsto_div_nhds_zero
  have hlog : ∀ C : ℝ, 0 < C → Tendsto (fun n : ℕ => log (C * (n + 2)) / n) atTop (𝓝 0) := by
    intro C hC
    have h3 : Tendsto (fun x : ℝ => log x / x) atTop (𝓝 0) :=
      Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
    have h4 : Tendsto (fun n : ℕ => C * ((n : ℝ) + 2)) atTop atTop :=
      (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop).const_mul_atTop hC
    have h5 : Tendsto (fun n : ℕ => C * (1 + 2 * (1 / (n : ℝ)))) atTop (𝓝 (C * (1 + 2 * 0))) :=
      ((hinv.const_mul 2).const_add 1).const_mul C
    have h6 := (h3.comp h4).mul h5
    rw [zero_mul] at h6
    refine h6.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (0 : ℝ) < n := by exact_mod_cast hn
    simp only [Function.comp]
    field_simp
  -- the fraction of heavy cells tends to zero
  have hheavy : ∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in atTop, heavy P (𝓔₀.comap lam) X δ n ≤ δ := by
    intro δ hδ
    set γ : ℝ := min (δ / 2) (σ * δ / 2) with hγ
    have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
    set η : ℝ := δ / 2 / (1 + 3 / γ) with hη
    have hη0 : 0 < η := by positivity
    have hηe : η + 3 * η / γ = δ / 2 := by rw [hη]; field_simp
    obtain ⟨C, D, hC, hb⟩ := h.heavy_le h𝓔 hind hγ0.le (min_le_left _ _) (min_le_right _ _) hη0
    have hlim : Tendsto (fun n : ℕ => 2 * (info P (mΛ.comap lam) (𝓔₀.comap lam) (fun ω => cell n (Y ω)) / n
        + info P (MeasurableSpace.comap t inferInstance) (𝓔₀.comap lam)
          (fun ω => (cell n (X ω), cell n (Y ω))) / n) + log (C * (n + 2)) / n + D * (1 / n))
        atTop (𝓝 (2 * (0 + 0) + 0 + D * 0)) :=
      (((hd1.add hd2).const_mul 2).add (hlog C hC)).add (hinv.const_mul D)
    have hpos : 2 * (0 + 0) + 0 + D * 0 < γ * log 2 * (δ / 2) := by
      have : 0 < γ * log 2 * (δ / 2) := by positivity
      linarith
    filter_upwards [hlim.eventually (Iio_mem_nhds hpos), eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 := hb n
    have h4 := mul_lt_mul_of_pos_right (show _ < _ from hn) hn0'
    have e1 : ∀ x : ℝ, x / n * n = x := fun x => div_mul_cancel₀ _ hn0'.ne'
    rw [add_mul, add_mul, mul_assoc 2, add_mul, e1, e1, e1, mul_assoc D, e1, mul_one] at h4
    have h5 : γ * n * log 2 * (heavy P (𝓔₀.comap lam) X δ n - η)
        < γ * n * log 2 * (3 * η / γ + δ / 2) := by
      refine lt_of_le_of_lt h3 ?_
      have : γ * n * log 2 * (3 * η / γ + δ / 2) = 3 * η * n * log 2 + γ * log 2 * (δ / 2) * n := by
        field_simp
      rw [this]; linarith
    have h6 := lt_of_mul_lt_mul_left h5 (by positivity)
    linarith
  rw [tendsto_order]
  constructor
  · intro a ha
    have hcont : Tendsto (fun δ : ℝ => (1 - δ) * (1 - δ) * log 2) (𝓝[>] 0) (𝓝 ((1 - 0) * (1 - 0) * log 2)) := by
      refine Tendsto.mono_left ?_ nhdsWithin_le_nhds
      exact (Continuous.tendsto (by fun_prop) 0)
    have hev := (hcont.eventually (Ioi_mem_nhds (by simpa using ha))).and
      (Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1))
    obtain ⟨δ, hδa, hδ0, hδ1⟩ := hev.exists
    filter_upwards [hheavy δ hδ0, eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have h3 := entropy_ge (P := P) (δ := δ) (n := n) h𝓔lam (hUm n)
    rw [lt_div_iff₀ hn0']
    have hδa : a < (1 - δ) * (1 - δ) * log 2 := hδa
    have h4 : (1 - δ) * n * log 2 * (1 - δ) ≤ (1 - δ) * n * log 2 * (1 - heavy P (𝓔₀.comap lam) X δ n) :=
      mul_le_mul_of_nonneg_left (by linarith) (by have : 0 < 1 - δ := by linarith
                                                  positivity)
    have h5 := mul_lt_mul_of_pos_right hδa hn0'
    refine h5.trans_le (le_trans (le_of_eq (by ring)) (h4.trans h3))
  · intro a ha
    have h3 : Tendsto (fun n : ℕ => log 2 + log 2 * (1 / n)) atTop (𝓝 (log 2 + log 2 * 0)) :=
      (hinv.const_mul _).const_add _
    rw [mul_zero, add_zero] at h3
    filter_upwards [h3.eventually (Iio_mem_nhds ha), eventually_gt_atTop 0] with n hn hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    have hn : log 2 + log 2 * (1 / n) < a := hn
    refine lt_of_le_of_lt ?_ hn
    rw [div_le_iff₀ hn0']
    have h4 := H_le_log (P := P) h𝓔lam (hUm n)
    rw [Fintype.card_fin] at h4
    push_cast at h4
    have h5 := log_two_pow_add_one_le n
    have h6 : (log 2 + log 2 * (1 / n)) * n = n * log 2 + log 2 := by field_simp
    linarith

/-- **Resampling criterion, `E` constant.** If the label `λ` and the phase `t` each carry a
sublinear amount of information about the cells then the entropy of the cells of `X` is
`n log 2 + o(n)` (in nats). -/
theorem resampling_criterion_const (h : Resampling P t X Y lam ℓ b κ l σ)
    (h1 : (fun n : ℕ => info P (mΛ.comap lam) ⊥ (fun ω => cell n (Y ω)))
      =o[atTop] fun n : ℕ => (n : ℝ))
    (h2 : (fun n : ℕ => info P (MeasurableSpace.comap t inferInstance) ⊥
      (fun ω => (cell n (X ω), cell n (Y ω)))) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n : ℕ => H P ⊥ (fun ω => cell n (X ω)) / n) atTop (𝓝 (log 2)) := by
  have := h.tendsto (𝓔₀ := ⊥) bot_le
  rw [MeasurableSpace.comap_bot] at this
  exact this (indep_bot_right _) h1 h2

/-- **Resampling criterion, `E = λ`.** Here the phase is independent of the label. -/
theorem resampling_criterion_cond (h : Resampling P t X Y lam ℓ b κ l σ)
    (hind : Indep (MeasurableSpace.comap t inferInstance) (mΛ.comap lam) P)
    (h2 : (fun n : ℕ => info P (MeasurableSpace.comap t inferInstance) (mΛ.comap lam)
      (fun ω => (cell n (X ω), cell n (Y ω)))) =o[atTop] fun n : ℕ => (n : ℝ)) :
    Tendsto (fun n : ℕ => H P (mΛ.comap lam) (fun ω => cell n (X ω)) / n) atTop (𝓝 (log 2)) ∧
      Tendsto (fun n : ℕ => H P ⊥ (fun ω => cell n (X ω)) / n) atTop (𝓝 (log 2)) := by
  have h1 := h.tendsto (𝓔₀ := mΛ) le_rfl hind (by simp [info]) h2
  refine ⟨h1, ?_⟩
  have hUm : ∀ n, Measurable fun ω => cell n (X ω) := fun n => (measurable_cell n).comp h.measurable_X
  have hinv : Tendsto (fun n : ℕ => (1 : ℝ) / n) atTop (𝓝 0) := tendsto_one_div_atTop_nhds_zero_nat
  have h3 : Tendsto (fun n : ℕ => log 2 + log 2 * (1 / n)) atTop (𝓝 (log 2 + log 2 * 0)) :=
    (hinv.const_mul _).const_add _
  rw [mul_zero, add_zero] at h3
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' h1 h3 ?_ ?_
  · filter_upwards with n
    exact div_le_div_of_nonneg_right (H_anti bot_le h.measurable_lam.comap_le (hUm n))
      (Nat.cast_nonneg _)
  · filter_upwards [eventually_gt_atTop 0] with n hn0
    have hn0' : (0 : ℝ) < n := by exact_mod_cast hn0
    rw [div_le_iff₀ hn0']
    have h4 := H_le_log (P := P) bot_le (hUm n)
    rw [Fintype.card_fin] at h4
    push_cast at h4
    have h5 := log_two_pow_add_one_le n
    have h6 : (log 2 + log 2 * (1 / n)) * n = n * log 2 + log 2 := by field_simp
    linarith

end

end NormalityBeyondPisot
