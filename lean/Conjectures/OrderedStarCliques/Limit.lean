import Conjectures.OrderedStarCliques.Typical
import Mathlib.Order.Filter.Ultrafilter.Basic
import Mathlib.Topology.ContinuousMap.Bounded.Basic

/-!
# Passing to the limit and selecting anchors

A sequence of pattern-free systems in which the average deficits tend to one in mean square has a
limit law. A few anchor vertices then classify almost all vertices and pairs of some member.
-/

namespace OrderedStarCliques

open Finset MeasureTheory Filter Topology

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

/-- The total deviation of the deficits at `r`. -/
noncomputable def devSum {V : Type*} [Fintype V] (G : κ → SimpleGraph V) (r : V) : ℝ :=
  ∑ x, ((dfc (pal G) x r : ℝ) - 1)

section limit
variable {N : ℕ → ℕ} [∀ n, NeZero (N n)] {G : ∀ n, κ → SimpleGraph (Fin (N n))}

omit [DecidableEq κ] in
theorem tendsto_law {l : Filter ℕ} {μ : ProbabilityMeasure (Om κ)}
    (hμ : Tendsto (fun n => law (G n)) l (𝓝 μ)) {f : Om κ → ℝ} (hf : Continuous f) :
    Tendsto (fun n => ∫ φ, f (smap (G n) φ) ∂(verts (N n))) l (𝓝 (∫ ω, f ω ∂(μ : Measure (Om κ)))) := by
  have := ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.1 hμ
    (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩)
  simp only [← integral_law _ hf]
  exact this

omit [DecidableEq κ] in
theorem ae_zero {l : Filter ℕ} [l.NeBot] {μ : ProbabilityMeasure (Om κ)}
    (hμ : Tendsto (fun n => law (G n)) l (𝓝 μ)) {f : Om κ → ℝ} (hf : Continuous f)
    (h0 : ∀ ω, 0 ≤ f ω) (hz : ∀ n φ, f (smap (G n) φ) = 0) :
    ∀ᵐ ω ∂(μ : Measure (Om κ)), f ω = 0 := by
  have h1 := tendsto_law hμ hf
  simp only [hz, integral_zero] at h1
  have h2 := tendsto_nhds_unique h1 tendsto_const_nhds
  have h3 : Integrable f (μ : Measure (Om κ)) := by
    have := (BoundedContinuousFunction.mkOfCompact ⟨f, hf⟩).integrable (μ : Measure (Om κ))
    exact this
  exact (integral_eq_zero_iff_of_nonneg h0 h3).1 h2

theorem sum_cons {V : Type*} [Fintype V] {k : ℕ} (F : (Fin (k + 1) → V) → ℝ) :
    ∑ θ, F θ = ∑ x, ∑ θ : Fin k → V, F (Fin.cons x θ) := by
  rw [← Fintype.sum_prod_type (f := fun p : V × (Fin k → V) => F (Fin.cons p.1 p.2))]
  exact (Fintype.sum_equiv (Fin.consEquiv fun _ => V) _ _ fun _ => rfl).symm

theorem dev_smap {V : Type*} (G : κ → SimpleGraph V) (φ : ℕ → V) (v x : ℕ) :
    dev (smap G φ) v x = (dfc (pal G) (φ x) (φ v) : ℝ) - 1 := by
  rw [dev, dfc, arr_smap]; rfl

omit [∀ n, NeZero (N n)] in
/-- The limit law. -/
theorem exists_limitLaw [hN : ∀ n, NeZero (N n)] {q : ℕ} (hκ : Fintype.card κ = q)
    (hfree : ∀ n, ¬ HasOrderedPattern q (G n))
    (hdev : Tendsto (fun n => ((N n : ℝ)⁻¹) ^ 3 * ∑ r, devSum (G n) r ^ 2) atTop (𝓝 0)) :
    ∃ μ : ProbabilityMeasure (Om κ), LimitLaw q (μ : Measure (Om κ)) ∧
      Tendsto (fun n => law (G n)) (hyperfilter ℕ : Filter ℕ) (𝓝 μ) := by
  classical
  obtain ⟨μ, -, hμ⟩ := (isCompact_univ (X := ProbabilityMeasure (Om κ))).ultrafilter_le_nhds
    ((hyperfilter ℕ).map fun n => law (G n)) (by simp)
  replace hμ : Tendsto (fun n => law (G n)) (hyperfilter ℕ : Filter ℕ) (𝓝 μ) := hμ
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  refine ⟨μ, ⟨inferInstance, hκ, fun σ hσ => ⟨(continuous_shift σ).measurable, ?_⟩, ?_, ?_, ?_, ?_⟩,
    hμ⟩
  · have h1 := ProbabilityMeasure.tendsto_map_of_tendsto_of_continuous _ _ hμ (continuous_shift σ)
    simp only [law_shift _ hσ] at h1
    have h2 : μ.map (shift σ) = μ := tendsto_nhds_unique h1 hμ
    exact congrArg Subtype.val h2
  · have key : ∀ x y c, ∀ᵐ ω ∂(μ : Measure (Om κ)),
        (if ω x y c = ω y x c then (0 : ℝ) else 1) = 0 := by
      intro x y c
      refine ae_zero hμ ?_ (fun ω => by split_ifs <;> norm_num) fun n φ => ?_
      · have h1 : Continuous fun ω : Om κ => (ω x y c, ω y x c) := by fun_prop
        exact (continuous_of_discreteTopology (f := fun p : Bool × Bool =>
          if p.1 = p.2 then (0 : ℝ) else 1)).comp h1
      · simp [smap, SimpleGraph.adj_comm]
    filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 fun y => ae_all_iff.2 (key x y)] with ω hω x y
    ext c
    have := hω x y c
    split_ifs at this with h
    · rw [mem_arr, mem_arr, h]
    · norm_num at this
  · have key : ∀ x c, ∀ᵐ ω ∂(μ : Measure (Om κ)), (if ω x x c then (1 : ℝ) else 0) = 0 := by
      intro x c
      refine ae_zero hμ ?_ (fun ω => by split_ifs <;> norm_num) fun n φ => ?_
      · have h1 : Continuous fun ω : Om κ => ω x x c := by fun_prop
        exact (continuous_of_discreteTopology (f := fun p : Bool =>
          if p then (1 : ℝ) else 0)).comp h1
      · simp [smap]
    filter_upwards [ae_all_iff.2 fun x => ae_all_iff.2 (key x)] with ω hω x
    ext c
    have := hω x c
    rw [mem_arr]
    split_ifs at this with h
    · norm_num at this
    · simp [h]
  · have key : ∀ (w : Fin (q + 1) → ℕ) (c : Fin q → κ), ∀ᵐ ω ∂(μ : Measure (Om κ)),
        Function.Injective c → (if ∀ (i : Fin q) (j : Fin (q + 1)), i.castSucc < j →
          ω (w i.castSucc) (w j) (c i) = true then (1 : ℝ) else 0) = 0 := by
      intro w c
      by_cases hc : Function.Injective c
      swap
      · exact .of_forall fun _ h => absurd h hc
      refine (ae_zero hμ ?_ (fun ω => by split_ifs <;> norm_num) fun n φ => ?_).mono fun _ h _ => h
      · have h1 : Continuous fun ω : Om κ => fun (i : Fin q) (j : Fin (q + 1)) =>
            ω (w i.castSucc) (w j) (c i) := by fun_prop
        exact (continuous_of_discreteTopology (f := fun p : Fin q → Fin (q + 1) → Bool =>
          if ∀ (i : Fin q) (j : Fin (q + 1)), i.castSucc < j → p i j = true
            then (1 : ℝ) else 0)).comp h1
      · refine ite_eq_right fun h => hfree n ⟨fun i => φ (w i), c, ?_, hc, ?_⟩
        · have hadj : ∀ i j : Fin (q + 1), i < j → φ (w i) ≠ φ (w j) := by
            intro i j hij
            have hiq : i.val < q := by have := j.2; have : i.val < j.val := hij; omega
            have := h ⟨i, hiq⟩ j hij
            simp only [smap, decide_eq_true_eq] at this
            exact this.ne
          intro i j hij
          rcases lt_trichotomy i j with h' | h' | h'
          · exact absurd hij (hadj _ _ h')
          · exact h'
          · exact absurd hij.symm (hadj _ _ h')
        · intro i j hij
          have := h i j hij
          simpa [smap] using this
    filter_upwards [ae_all_iff.2 fun w => ae_all_iff.2 (key w)] with ω hω S Γ hR hS
    obtain ⟨w, c, hw, hc, -, -, ha⟩ := hR.exists_fun q (by have := hR.card_eq; omega)
    have := hω w c hc
    rw [ite_eq_left (fun i j hij => mem_arr.1 (ha i j hij))] at this
    norm_num at this
  · intro v x y hvx hvy hxy
    have h1 := tendsto_law hμ ((continuous_dev v x).mul (continuous_dev v y))
    have h2 : ∀ n, ∫ φ, dev (smap (G n) φ) v x * dev (smap (G n) φ) v y ∂(verts (N n)) =
        ((N n : ℝ)⁻¹) ^ 3 * ∑ r, devSum (G n) r ^ 2 := by
      intro n
      have he : Function.Injective ![v, x, y] := by
        intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
      have h3 := integral_verts (N := N n) he fun θ =>
        ((dfc (pal (G n)) (θ 1) (θ 0) : ℝ) - 1) * ((dfc (pal (G n)) (θ 2) (θ 0) : ℝ) - 1)
      simp only [dev_smap]
      refine Eq.trans ?_ (h3.trans ?_)
      · rfl
      · congr 1
        rw [sum_cons]
        refine sum_congr rfl fun r _ => ?_
        rw [sum_cons, devSum, sq, sum_mul_sum]
        refine sum_congr rfl fun a _ => ?_
        rw [sum_cons]
        refine sum_congr rfl fun b _ => ?_
        rw [Fintype.sum_unique]; rfl
    refine tendsto_nhds_unique h1 ?_
    have h4 := hdev.mono_left hle
    rw [← funext h2] at h4
    exact h4

end limit

/-! ### Anchors -/

section anchors
variable {V : Type*} {h : ℕ}

/-- The anchors `ψ` are pairwise full and the first of them has palette `P` to `p`. -/
def Anch (C : V → V → Finset κ) (P : Finset κ) (ψ : Fin h → V) (p : V) : Prop :=
  (∀ i j, i ≠ j → C (ψ i) (ψ j) = univ) ∧ ∀ i : Fin h, i.val = 0 → C (ψ i) p = P

/-- The anchors `ψ` classify `x` into the class `i`. -/
def InCl (C : V → V → Finset κ) (P : Finset κ) (ψ : Fin h → V) (x : V) (i : Fin h) : Prop :=
  C x (ψ i) = P ∧ ∀ k, k ≠ i → C x (ψ k) = univ

/-- The anchors classify `x` and `y`, and the pair `x y` has the palette prescribed by them. -/
def Gd (C : V → V → Finset κ) (P : Finset κ) (ψ : Fin h → V) (x y : V) : Prop :=
  ∃ i j, InCl C P ψ x i ∧ InCl C P ψ y j ∧ C x y = if i = j then P else univ

omit [DecidableEq κ] in
/-- In a classified array all other pairs are good. -/
theorem Classified.gd {q : ℕ} {C : ℕ → ℕ → Finset κ} (hC : Classified q C)
    (hκ : Fintype.card κ = q) (hh : 1 ≤ h) {P : Finset κ} (hP : h + P.card = q) {ψ : Fin h → ℕ}
    {p : ℕ} (hψ : Function.Injective ψ) (hp : ∀ i, ψ i ≠ p) (hA : Anch C P ψ p) {x y : ℕ}
    (hx : ∀ i, x ≠ ψ i) (hy : ∀ i, y ≠ ψ i) (hxy : x ≠ y) : Gd C P ψ x y := by
  obtain ⟨Q, P', m, hQ, hQP, hm, hmQ, hCm⟩ := hC
  have hPu : P ≠ univ := by rintro rfl; rw [card_univ] at hP; omega
  let i₀ : Fin h := ⟨0, hh⟩
  have h0 := hA.2 i₀ rfl
  rw [hCm _ _ (hp i₀)] at h0
  have hPP : P' = P := by
    split_ifs at h0 with h1
    · exact h0
    · exact absurd h0.symm hPu
  subst hPP
  have hinj : Function.Injective fun i => m (ψ i) := by
    intro i j hij
    by_contra hne
    have h1 := hA.1 i j hne
    rw [hCm _ _ (fun h => hne (hψ h)), ite_eq_left hij] at h1
    exact hPu h1
  have hsurj : ∀ z, ∃ i, m (ψ i) = m z := by
    intro z
    have h1 : univ.image (fun i => m (ψ i)) = Q := by
      refine eq_of_subset_of_card_le (fun a ha => ?_) ?_
      · obtain ⟨i, -, rfl⟩ := mem_image.1 ha; exact hm _
      · rw [card_image_of_injective _ hinj, card_univ, Fintype.card_fin]; omega
    have h2 := hm z
    rw [← h1] at h2
    obtain ⟨i, -, hi⟩ := mem_image.1 h2
    exact ⟨i, hi⟩
  have hcl : ∀ z, (∀ i, z ≠ ψ i) → ∀ i, m (ψ i) = m z → InCl C P' ψ z i := by
    intro z hz i hi
    refine ⟨by rw [hCm _ _ (hz i), ite_eq_left hi.symm], fun k hk => ?_⟩
    rw [hCm _ _ (hz k), ite_eq_right]
    intro h1
    exact hk (hinj (h1.symm.trans hi.symm))
  obtain ⟨i, hi⟩ := hsurj x
  obtain ⟨j, hj⟩ := hsurj y
  refine ⟨i, j, hcl x hx i hi, hcl y hy j hj, ?_⟩
  rw [hCm _ _ hxy, ← hi, ← hj]
  simp only [hinj.eq_iff]

omit [DecidableEq κ] in
/-- A classified array contains anchors. -/
theorem Classified.exists_anch {q : ℕ} {C : ℕ → ℕ → Finset κ} (hC : Classified q C) :
    ∃ (h : ℕ) (P : Finset κ) (ψ : Fin h → ℕ) (p : ℕ), 1 ≤ h ∧ h + P.card = q ∧
      Function.Injective ψ ∧ (∀ i, ψ i ≠ p) ∧ Anch C P ψ p := by
  obtain ⟨Q, P, m, hQ, hQP, hm, hmQ, hCm⟩ := hC
  obtain ⟨p, -, x₀, -, hpx, hmpx⟩ := Set.infinite_univ.exists_ne_map_eq_of_mapsTo (f := m)
    (t := (Q : Set ℕ)) (fun x _ => hm x) Q.finite_toSet
  have h1 : 1 ≤ Q.card := card_pos.2 hQ
  let i₀ : Fin Q.card := ⟨0, h1⟩
  -- enumerate the classes, starting with that of `p`
  obtain ⟨e, he⟩ : ∃ e : Fin Q.card ≃ Q, e i₀ = ⟨m p, hm p⟩ := by
    let e₀ : Fin Q.card ≃ Q := Q.equivFin.symm
    exact ⟨(Equiv.swap i₀ (e₀.symm ⟨m p, hm p⟩)).trans e₀, by simp⟩
  let ψ : Fin Q.card → ℕ := fun i => if i = i₀ then x₀ else (e i : ℕ)
  have hmψ : ∀ i, m (ψ i) = e i := by
    intro i
    simp only [ψ]
    split_ifs with hi
    · rw [hi, he, ← hmpx]
    · exact hmQ _ (e i).2
  have hψ : Function.Injective ψ := by
    intro i j hij
    have := congrArg m hij
    rw [hmψ, hmψ] at this
    exact e.injective (Subtype.ext this)
  have hψp : ∀ i, ψ i ≠ p := by
    intro i hi
    have h2 := congrArg m hi
    rw [hmψ] at h2
    have h3 : i = i₀ := e.injective (by rw [he]; exact Subtype.ext h2)
    rw [h3] at hi
    simp only [ψ, ite_true] at hi
    exact hpx hi.symm
  refine ⟨Q.card, P, ψ, p, h1, hQP, hψ, hψp, fun i j hij => ?_, fun i hi => ?_⟩
  · rw [hCm _ _ (hψ.ne hij), ite_eq_right]
    rw [hmψ, hmψ]; intro h; exact hij (e.injective (Subtype.ext h))
  · have h3 : i = i₀ := Fin.ext hi
    rw [hCm _ _ (hψp i), ite_eq_left]
    rw [hmψ, h3, he]

end anchors

section select
variable {N : ℕ → ℕ} [∀ n, NeZero (N n)] {G : ∀ n, κ → SimpleGraph (Fin (N n))}

/-- Palettes of a finite piece of an array. -/
def arrF {k : ℕ} (β : Fin k → Fin k → κ → Bool) (x y : Fin k) : Finset κ :=
  univ.filter fun c => β x y c = true

omit [DecidableEq κ] in
theorem continuous_piece {k : ℕ} (g : (Fin k → Fin k → κ → Bool) → ℝ) :
    Continuous fun ω : Om κ => g fun x y => ω x y := by
  have h1 : Continuous fun ω : Om κ => fun x y : Fin k => ω x y := by fun_prop
  exact (continuous_of_discreteTopology (f := g)).comp h1

/-- The index of the `i`-th anchor. -/
def aix {h : ℕ} (i : Fin h) : Fin (h + 3) := i.succ.succ.succ

open scoped Classical in
/-- The indicator of the anchor event; indices `0`, `1` are the test pair, `2` is the partner. -/
noncomputable def ancInd {V : Type*} (h : ℕ) (P : Finset κ) (C : V → V → Finset κ)
    (θ : Fin (h + 3) → V) : ℝ := if Anch C P (fun i => θ (aix i)) (θ 2) then 1 else 0

open scoped Classical in
/-- The indicator of a bad test pair at the anchors. -/
noncomputable def badInd {V : Type*} (h : ℕ) (P : Finset κ) (C : V → V → Finset κ)
    (θ : Fin (h + 3) → V) : ℝ :=
  if Anch C P (fun i => θ (aix i)) (θ 2) ∧ ¬ Gd C P (fun i => θ (aix i)) (θ 0) (θ 1) then 1 else 0

open scoped Classical in
/-- **Anchors.** Some member of the sequence, arbitrarily far out, has vertices that classify
nearly all pairs and have nearly the average deficit. -/
theorem exists_anchors {q : ℕ} (hq : 2 ≤ q) (hκ : Fintype.card κ = q)
    (hfree : ∀ n, ¬ HasOrderedPattern q (G n))
    (hdev : Tendsto (fun n => ((N n : ℝ)⁻¹) ^ 3 * ∑ r, devSum (G n) r ^ 2) atTop (𝓝 0)) :
    ∃ (h : ℕ) (P : Finset κ), 1 ≤ h ∧ h + P.card = q ∧ ∀ ζ : ℝ, 0 < ζ → ∀ n₀ : ℕ, ∃ n ≥ n₀,
      ∃ ψ : Fin h → Fin (N n),
        ((univ.filter fun z : Fin (N n) × Fin (N n) => ¬ Gd (pal (G n)) P ψ z.1 z.2).card : ℝ)
          ≤ ζ * (N n : ℝ) ^ 2 ∧ ∀ i, devSum (G n) (ψ i) ^ 2 ≤ ζ * (N n : ℝ) ^ 2 := by
  obtain ⟨μ, hμL, hμ⟩ := exists_limitLaw hκ hfree hdev
  have hle : (hyperfilter ℕ : Filter ℕ) ≤ atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hyperfilter_le_cofinite
  have hcl : ∀ᵐ ω ∂(μ : Measure (Om κ)), Classified q (arr ω) :=
    hμL.ae_typical.mono fun ω h => h.classified hq
  let ix : ∀ h : ℕ, Fin (h + 3) → ℕ := fun h i => i
  have hcA : ∀ h P, Continuous fun ω : Om κ => ancInd h P (arr ω) (ix h) := fun h P =>
    continuous_piece fun β => ancInd h P (arrF β) id
  have hcB : ∀ h P, Continuous fun ω : Om κ => badInd h P (arr ω) (ix h) := fun h P =>
    continuous_piece fun β => badInd h P (arrF β) id
  have hA0 : ∀ {V : Type} (h P) (C : V → V → Finset κ) θ, 0 ≤ ancInd h P C θ := by
    intro V h P C θ; unfold ancInd; split_ifs <;> norm_num
  -- some anchor event has positive probability
  obtain ⟨h, P, hh, hP, hpos⟩ : ∃ (h : ℕ) (P : Finset κ), 1 ≤ h ∧ h + P.card = q ∧
      0 < ∫ ω, ancInd h P (arr ω) (ix h) ∂(μ : Measure (Om κ)) := by
    by_contra! hno
    have hz : ∀ (h : ℕ) (P : Finset κ), 1 ≤ h ∧ h + P.card = q →
        ∀ᵐ ω ∂(μ : Measure (Om κ)), ancInd h P (arr ω) (ix h) = 0 := by
      intro h P hhP
      have h1 := hno h P hhP.1 hhP.2
      have hint : Integrable (fun ω => ancInd h P (arr ω) (ix h)) (μ : Measure (Om κ)) :=
        hμL.integrable (hcA h P).measurable 1 fun ω => by
          unfold ancInd; split_ifs <;> norm_num
      exact (integral_eq_zero_iff_of_nonneg (fun ω => hA0 h P _ _) hint).1
        (le_antisymm h1 (integral_nonneg fun ω => hA0 h P _ _))
    let σ : ∀ h : ℕ, (Fin h → ℕ) → ℕ → ℕ → ℕ := fun h ψ p j =>
      if j = 2 then p else if hj : 3 ≤ j ∧ j - 3 < h then ψ ⟨j - 3, hj.2⟩
      else j + (univ.sup ψ + p + 1)
    have hσ : ∀ h ψ p, Function.Injective ψ → (∀ i, ψ i ≠ p) → Function.Injective (σ h ψ p) := by
      intro h ψ p hψ hp a b hab
      have hle' : ∀ i, ψ i ≤ univ.sup ψ := fun i => le_sup (mem_univ i)
      simp only [σ] at hab
      split_ifs at hab with h1 h2 h3 h4 h5 h6 h7 h8
      · omega
      · exact absurd hab.symm (hp _)
      · omega
      · exact absurd hab (hp _)
      · have := congrArg Fin.val (hψ hab)
        simp only at this; omega
      · have := hle' ⟨a - 3, h4.2⟩; omega
      · omega
      · have := hle' ⟨b - 3, h8.2⟩; omega
      · omega
    have hall : ∀ᵐ ω ∂(μ : Measure (Om κ)), ∀ (h : ℕ) (P : Finset κ) (ψ : Fin h → ℕ) (p : ℕ),
        1 ≤ h ∧ h + P.card = q → Function.Injective ψ → (∀ i, ψ i ≠ p) →
        ancInd h P (arr (shift (σ h ψ p) ω)) (ix h) = 0 := by
      refine ae_all_iff.2 fun h => ae_all_iff.2 fun P => ae_all_iff.2 fun ψ => ae_all_iff.2 fun p => ?_
      by_cases h1 : 1 ≤ h ∧ h + P.card = q
      swap
      · exact .of_forall fun _ h2 => absurd h2 h1
      by_cases h2 : Function.Injective ψ ∧ ∀ i, ψ i ≠ p
      swap
      · exact .of_forall fun _ _ h3 h4 => absurd ⟨h3, h4⟩ h2
      have h3 := (hμL.inv _ (hσ h ψ p h2.1 h2.2)).quasiMeasurePreserving.ae (hz h P h1)
      exact h3.mono fun _ h4 _ _ _ => h4
    have := hμL.prob
    obtain ⟨ω, hω, hω'⟩ := (hcl.and hall).exists
    obtain ⟨h, P, ψ, p, h1, h2, h3, h4, h5⟩ := hω.exists_anch
    have h6 := hω' h P ψ p ⟨h1, h2⟩ h3 h4
    have h7 : ∀ i : Fin h, σ h ψ p (ix h (aix i)) = ψ i := by
      intro i
      have : (ix h (aix i)) = i.val + 3 := rfl
      simp only [σ, this]
      rw [ite_eq_right (by omega), dite_eq_left ⟨by omega, by simp⟩]
      simp
    have h8 : σ h ψ p (ix h 2) = p := by
      have : ix h 2 = 2 := rfl
      simp [σ, this]
    rw [ancInd, ite_eq_left] at h6
    · norm_num at h6
    · have : ∀ x y, arr (shift (σ h ψ p) ω) x y = arr ω (σ h ψ p x) (σ h ψ p y) := fun _ _ => rfl
      refine ⟨fun i j hij => ?_, fun i hi => ?_⟩
      · rw [this, h7, h7]; exact h5.1 i j hij
      · rw [this, h7, h8]; exact h5.2 i hi
  refine ⟨h, P, hh, hP, fun ζ hζ n₀ => ?_⟩
  -- bad test pairs have probability zero
  have hbad : ∫ ω, badInd h P (arr ω) (ix h) ∂(μ : Measure (Om κ)) = 0 := by
    refine integral_eq_zero_of_ae (hcl.mono fun ω hω => ?_)
    refine ite_eq_right fun hb => hb.2 ?_
    refine hω.gd hκ hh hP ?_ ?_ hb.1 ?_ ?_ ?_
    · intro i j hij
      have : i.val + 3 = j.val + 3 := hij
      exact Fin.ext (by omega)
    · intro i hi
      have : i.val + 3 = 2 := hi
      omega
    · intro i hi
      have : 0 = i.val + 3 := hi
      omega
    · intro i hi
      have : 1 = i.val + 3 := hi
      omega
    · intro hi
      have : 0 = 1 := hi
      omega
  have t1 := tendsto_law hμ (hcA h P)
  have t2 := tendsto_law hμ (hcB h P)
  rw [hbad] at t2
  have t3 : Tendsto (fun n => ∑ i : Fin h, ∫ φ, dev (smap (G n) φ) (aix i) 0 *
      dev (smap (G n) φ) (aix i) 1 ∂(verts (N n))) (hyperfilter ℕ : Filter ℕ) (𝓝 0) := by
    rw [show (0 : ℝ) = ∑ _i : Fin h, (0 : ℝ) by simp]
    refine tendsto_finsetSum _ fun i _ => ?_
    have h1 := tendsto_law (f := fun ω => dev ω (aix i) 0 * dev ω (aix i) 1) hμ
      ((continuous_dev (aix i) 0).mul (continuous_dev (aix i) 1))
    have h2 := hμL.corr (aix i) 0 1 (by simp [aix]) (by simp [aix]) (by omega)
    rw [h2] at h1
    exact h1
  have t4 := (t2.add t3).sub (t1.const_mul ζ)
  have hneg : (0 : ℝ) + 0 - ζ * ∫ ω, ancInd h P (arr ω) (ix h) ∂(μ : Measure (Om κ)) < 0 := by
    have := mul_pos hζ hpos; linarith
  obtain ⟨n, hn, hn₀⟩ := ((t4.eventually (gt_mem_nhds hneg)).and
    (hle (eventually_ge_atTop n₀))).exists
  refine ⟨n, hn₀, ?_⟩
  have hix : Function.Injective (ix h) := Fin.val_injective
  set C := pal (G n) with hC
  have harr : ∀ φ : ℕ → Fin (N n), arr (smap (G n) φ) = fun x y => C (φ x) (φ y) := fun φ => by
    funext x y; exact arr_smap _ _ _ _
  have c1 : ∫ φ, ancInd h P (arr (smap (G n) φ)) (ix h) ∂(verts (N n)) =
      ((N n : ℝ)⁻¹) ^ (h + 3) * ∑ θ : Fin (h + 3) → Fin (N n), ancInd h P C θ := by
    rw [← integral_verts hix fun θ => ancInd h P C θ]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    simp only [harr φ]; rfl
  have c2 : ∫ φ, badInd h P (arr (smap (G n) φ)) (ix h) ∂(verts (N n)) =
      ((N n : ℝ)⁻¹) ^ (h + 3) * ∑ θ : Fin (h + 3) → Fin (N n), badInd h P C θ := by
    rw [← integral_verts hix fun θ => badInd h P C θ]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    simp only [harr φ]; rfl
  have c3 : ∑ i : Fin h, ∫ φ, dev (smap (G n) φ) (aix i) 0 * dev (smap (G n) φ) (aix i) 1
      ∂(verts (N n)) = ((N n : ℝ)⁻¹) ^ (h + 3) * ∑ θ : Fin (h + 3) → Fin (N n), ∑ i : Fin h,
        ((dfc C (θ 0) (θ (aix i)) : ℝ) - 1) * ((dfc C (θ 1) (θ (aix i)) : ℝ) - 1) := by
    rw [sum_comm, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    rw [← integral_verts hix fun θ =>
      ((dfc C (θ 0) (θ (aix i)) : ℝ) - 1) * ((dfc C (θ 1) (θ (aix i)) : ℝ) - 1)]
    refine integral_congr_ae (.of_forall fun φ => ?_)
    simp only [dev_smap]; rfl
  rw [c1, c2, c3] at hn
  have hNpos : (0 : ℝ) < N n := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (N n))
  have hn' : ∑ θ : Fin (h + 3) → Fin (N n), (badInd h P C θ + ∑ i : Fin h,
        ((dfc C (θ 0) (θ (aix i)) : ℝ) - 1) * ((dfc C (θ 1) (θ (aix i)) : ℝ) - 1) -
        ζ * ancInd h P C θ) < 0 := by
    rw [sum_sub_distrib, sum_add_distrib, ← mul_sum]
    have h1 : (0 : ℝ) < ((N n : ℝ)⁻¹) ^ (h + 3) := by positivity
    by_contra! h2
    have := mul_nonneg h1.le h2
    linarith
  rw [sum_cons] at hn'
  simp_rw [sum_cons (V := Fin (N n)) (k := h + 1)] at hn'
  have swap : ∀ f : Fin (N n) → Fin (N n) → (Fin (h + 1) → Fin (N n)) → ℝ,
      ∑ x, ∑ y, ∑ θ, f x y θ = ∑ θ, ∑ x, ∑ y, f x y θ := by
    intro f
    exact (sum_congr rfl fun x _ => sum_comm).trans sum_comm
  rw [swap] at hn'
  obtain ⟨θ, -, hθ⟩ := exists_lt_of_sum_lt (hn'.trans_eq (sum_const_zero (s := univ)).symm)
  refine ⟨fun i => θ i.succ, ?_⟩
  let ψ : Fin h → Fin (N n) := fun i => θ i.succ
  have e1 : ∀ x y, ancInd h P C (Fin.cons x (Fin.cons y θ)) = if Anch C P ψ (θ 0) then 1 else 0 :=
    fun x y => rfl
  have e2 : ∀ x y, badInd h P C (Fin.cons x (Fin.cons y θ)) =
    if Anch C P ψ (θ 0) ∧ ¬ Gd C P ψ x y then 1 else 0 := fun x y => rfl
  have e3 : ∀ x y, ∑ i : Fin h, ((dfc C ((Fin.cons x (Fin.cons y θ) : Fin (h + 3) → Fin (N n)) 0)
      ((Fin.cons x (Fin.cons y θ) : Fin (h + 3) → Fin (N n)) (aix i)) : ℝ) - 1) *
      ((dfc C ((Fin.cons x (Fin.cons y θ) : Fin (h + 3) → Fin (N n)) 1)
      ((Fin.cons x (Fin.cons y θ) : Fin (h + 3) → Fin (N n)) (aix i)) : ℝ) - 1) =
      ∑ i : Fin h, ((dfc C x (ψ i) : ℝ) - 1) * ((dfc C y (ψ i) : ℝ) - 1) := fun x y => rfl
  simp only [e1, e2, e3, sum_sub_distrib, sum_add_distrib] at hθ
  have e4 : ∑ x, ∑ y, ∑ i : Fin h, ((dfc C x (ψ i) : ℝ) - 1) * ((dfc C y (ψ i) : ℝ) - 1) =
      ∑ i : Fin h, devSum (G n) (ψ i) ^ 2 := by
    simp_rw [sum_comm (s := (univ : Finset (Fin (N n)))) (t := (univ : Finset (Fin h)))]
    refine sum_congr rfl fun i _ => ?_
    rw [devSum, sq, sum_mul_sum]
  rw [e4] at hθ
  have hsq : 0 ≤ ∑ i : Fin h, devSum (G n) (ψ i) ^ 2 := sum_nonneg fun i _ => sq_nonneg _
  by_cases hA : Anch C P ψ (θ 0)
  swap
  · simp only [hA, false_and, ite_false, sum_const_zero, mul_zero, sub_zero, zero_add] at hθ
    exact absurd hθ (not_lt.2 hsq)
  simp only [hA, true_and, ite_true, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one] at hθ
  have e5 : (∑ x, ∑ y, if ¬ Gd C P ψ x y then (1 : ℝ) else 0) =
      ((univ.filter fun z : Fin (N n) × Fin (N n) => ¬ Gd C P ψ z.1 z.2).card : ℝ) := by
    rw [card_filter, Nat.cast_sum, Fintype.sum_prod_type]
    simp
  rw [e5] at hθ
  have h9 : (0 : ℝ) ≤ ((univ.filter fun z : Fin (N n) × Fin (N n) =>
    ¬ Gd C P ψ z.1 z.2).card : ℝ) := Nat.cast_nonneg _
  have h10 : (N n : ℝ) * (N n * ζ) = ζ * (N n : ℝ) ^ 2 := by ring
  rw [h10] at hθ
  refine ⟨by linarith, fun i => ?_⟩
  have h11 := single_le_sum (f := fun i => devSum (G n) (ψ i) ^ 2) (fun i _ => sq_nonneg _)
    (mem_univ i)
  change devSum (G n) (ψ i) ^ 2 ≤ _
  linarith

end select
end OrderedStarCliques
