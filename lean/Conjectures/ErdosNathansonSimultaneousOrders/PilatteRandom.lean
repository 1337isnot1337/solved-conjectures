import Conjectures.ErdosNathansonSimultaneousOrders.PilatteCount
import Conjectures.ErdosNathansonSimultaneousOrders.Prob
import Mathlib.Analysis.PSeries
import Mathlib.Data.Finsupp.Encodable
import Conjectures.ErdosNathansonSimultaneousOrders.Basic

/-!
# The random version of Pilatte's set: the probability space, the Sidon property and the growth

Each monic irreducible polynomial of even degree gets one random value: one of its integers
`nval hq f r s`, with the digits `r` and the leading digit `s` uniform, kept with probability
`nval hq f r s ^ (γ - 7 / 20)`, and `0` otherwise. This merges the random choice of digits and the
random thinning of `pilatte.md`.
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial MeasureTheory
open scoped ENNReal

variable {q : ℕ} [Fact q.Prime] (hq : 4 ≤ q)

lemma Idx.f_injective : Function.Injective (Idx.f (q := q)) := fun a b h => by
  cases a; cases b; cases h; rfl

instance : Countable (Idx q) :=
  have : Countable (ZMod q)[X] :=
    Function.Injective.countable (f := fun f : (ZMod q)[X] => f.toFinsupp.coeff)
      (AddMonoidAlgebra.coeff_injective.comp Polynomial.toFinsupp_injective)
  Idx.f_injective.countable

/-- The random digits below the level of `f` and the leading digit minus one. -/
abbrev Par (f : Idx q) : Type :=
  (Fin (level f.f.natDegree) → {d // d ∈ digits}) × Fin (q ^ (3 * level f.f.natDegree))

instance : Nonempty {d // d ∈ digits} := ⟨⟨10, by decide⟩⟩

instance (f : Idx q) : Nonempty (Par f) := by
  have : NeZero (q ^ (3 * level f.f.natDegree)) :=
    ⟨pow_ne_zero _ (Nat.Prime.ne_zero Fact.out)⟩
  exact ⟨(fun _ => ⟨10, by decide⟩, 0)⟩

/-- The digits of a parameter, extended arbitrarily above the level. -/
def rdig {f : Idx q} (p : Par f) (i : ℕ) : ℕ :=
  if h : i < level f.f.natDegree then (p.1 ⟨i, h⟩).1 else 10

lemma rdig_mem {f : Idx q} (p : Par f) (i : ℕ) : rdig p i ∈ digits := by
  unfold rdig
  split
  · exact (p.1 _).2
  · decide

/-- The integer given by a parameter. -/
noncomputable def pval (f : Idx q) (p : Par f) : ℕ := nval hq f (rdig p) (p.2.1 + 1)

lemma val_pval (f : Idx q) (p : Par f) : Val hq f (pval hq f p) :=
  ⟨rdig p, p.2.1 + 1, rdig_mem p, Nat.succ_pos _, p.2.2, rfl⟩

lemma one_le_pval (hq103 : 103 ≤ q) (f : Idx q) (p : Par f) : 1 ≤ pval hq f p :=
  (Nat.one_le_pow _ _ (by omega)).trans ((val_pval hq f p).bounds hq hq103).1

/-- The probability that the value `n` is kept. -/
noncomputable def keep (γ : ℝ) (n : ℕ) : ℝ≥0∞ := min 1 (ENNReal.ofReal ((n : ℝ) ^ (γ - 7 / 20)))

/-- The law of the value of `f`. -/
noncomputable def law (γ : ℝ) (f : Idx q) : Measure ℕ :=
  ∑ p : Par f, ((keep γ (pval hq f p) / Fintype.card (Par f)) • Measure.dirac (pval hq f p) +
    ((1 - keep γ (pval hq f p)) / Fintype.card (Par f)) • Measure.dirac 0)

lemma law_apply (γ : ℝ) (f : Idx q) (s : Set ℕ) : law hq γ f s =
    ∑ p : Par f, (keep γ (pval hq f p) / Fintype.card (Par f) * s.indicator 1 (pval hq f p) +
      (1 - keep γ (pval hq f p)) / Fintype.card (Par f) * s.indicator 1 0) := by
  rw [law, Measure.finsetSum_apply]
  refine sum_congr rfl fun p _ => ?_
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul,
    Measure.dirac_apply' _ (MeasurableSet.of_discrete (s := s))]

instance (γ : ℝ) (f : Idx q) : IsProbabilityMeasure (law hq γ f) := by
  refine ⟨?_⟩
  rw [law_apply]
  simp only [Set.indicator_univ, Pi.one_apply, mul_one]
  have h : ∀ p : Par f, keep γ (pval hq f p) / Fintype.card (Par f) +
      (1 - keep γ (pval hq f p)) / Fintype.card (Par f) = (Fintype.card (Par f) : ℝ≥0∞)⁻¹ := by
    intro p
    rw [ENNReal.div_add_div_same,
      add_tsub_cancel_of_le (show keep γ (pval hq f p) ≤ 1 from min_le_left _ _), one_div]
  rw [sum_congr rfl fun p _ => h p, sum_const, card_univ, nsmul_eq_mul]
  exact ENNReal.mul_inv_cancel (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
    (ENNReal.natCast_ne_top _)

/-- The product of the laws. -/
noncomputable abbrev pμ (γ : ℝ) : Measure (Idx q → ℕ) := Measure.infinitePi (law hq γ)

/-- The random set. -/
def pset (ω : Idx q → ℕ) : Set ℕ := {x | x ≠ 0 ∧ ∃ f, ω f = x}

lemma ae_val (γ : ℝ) : ∀ᵐ ω ∂pμ hq γ, ∀ f, ω f = 0 ∨ Val hq f (ω f) := by
  rw [ae_all_iff]
  intro f
  have h0 : law hq γ f {n | ¬(n = 0 ∨ Val hq f n)} = 0 := by
    rw [law_apply]
    refine sum_eq_zero fun p _ => ?_
    rw [Set.indicator_of_notMem, Set.indicator_of_notMem, mul_zero, mul_zero, add_zero]
    · exact fun h => h (Or.inl rfl)
    · exact fun h => h (Or.inr (val_pval hq f p))
  have h1 : ∀ᵐ n ∂law hq γ f, n = 0 ∨ Val hq f n := ae_iff.2 h0
  exact (measurePreserving_eval_infinitePi (law hq γ) f).quasiMeasurePreserving.ae h1

/-- The set is Sidon for every outcome in the support. -/
lemma sidon_pset (hq103 : 103 ≤ q) {ω : Idx q → ℕ} (h : ∀ f, ω f = 0 ∨ Val hq f (ω f)) :
    Sidon (pset ω) := by
  intro a ha b hb c hc d hd hsum
  obtain ⟨ha0, f1, rfl⟩ := ha
  obtain ⟨hb0, f2, rfl⟩ := hb
  obtain ⟨hc0, f3, rfl⟩ := hc
  obtain ⟨hd0, f4, rfl⟩ := hd
  refine Val.sidon hq hq103 ((h f1).resolve_left ha0) ((h f2).resolve_left hb0)
    ((h f3).resolve_left hc0) ((h f4).resolve_left hd0) hsum fun f f' he v v' hv hv' => ?_
  have hf : f = f' := Idx.f_injective he
  have key : ∀ (u : ℕ) (g : Idx q),
      (u, g) ∈ [(ω f1, f1), (ω f2, f2), (ω f3, f3), (ω f4, f4)] → u = ω g := by
    intro u g hu
    simp only [List.mem_cons, Prod.mk.injEq, List.not_mem_nil, or_false] at hu
    rcases hu with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl
  rw [key v f hv, key v' f' hv', hf]

/-- The weight whose total sum bounds the counting function. -/
noncomputable def wt (α : ℝ) (n : ℕ) : ℝ≥0∞ := if n = 0 then 0 else ENNReal.ofReal ((n : ℝ) ^ (-α))

lemma lintegral_wt_le (hq103 : 103 ≤ q) {α γ : ℝ} (hγα : γ < α) (f : Idx q) :
    ∫⁻ n, wt α n ∂law hq γ f ≤
      ENNReal.ofReal ((q : ℝ) ^ (((level f.f.natDegree) ^ 2 : ℕ) * (γ - 7 / 20 - α))) := by
  set k := level f.f.natDegree with hk
  set M := ENNReal.ofReal ((q : ℝ) ^ (((k ^ 2 : ℕ) : ℝ) * (γ - 7 / 20 - α))) with hM
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hcard : (Fintype.card (Par f) : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hterm : ∀ p : Par f, keep γ (pval hq f p) * wt α (pval hq f p) ≤ M := by
    intro p
    have h1 := ((val_pval hq f p).bounds hq hq103).1
    have h2 := one_le_pval hq hq103 f p
    set v := pval hq f p with hv
    have hv0 : (0 : ℝ) < v := by exact_mod_cast h2
    rw [wt, ite_eq_right (by omega : v ≠ 0)]
    refine le_trans (mul_le_mul' (min_le_right _ _) le_rfl) ?_
    rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hv0.le _), ← Real.rpow_add hv0, hM]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [Real.rpow_mul hq0.le, Real.rpow_natCast, ← sub_eq_add_neg]
    refine Real.rpow_le_rpow_of_nonpos (pow_pos hq0 _) ?_ (by linarith)
    rw [← hk] at h1
    exact_mod_cast h1
  have h0 : wt α 0 = 0 := ite_eq_left rfl
  unfold law
  rw [lintegral_finsetSum_measure]
  have hle : ∀ p : Par f, ∫⁻ n, wt α n ∂((keep γ (pval hq f p) / Fintype.card (Par f)) •
      Measure.dirac (pval hq f p) + ((1 - keep γ (pval hq f p)) / Fintype.card (Par f)) •
      Measure.dirac 0) ≤ (Fintype.card (Par f) : ℝ≥0∞)⁻¹ * M := by
    intro p
    rw [lintegral_add_measure, lintegral_smul_measure, lintegral_smul_measure, lintegral_dirac,
      lintegral_dirac, h0, smul_zero, add_zero, smul_eq_mul, ENNReal.div_eq_inv_mul, mul_assoc]
    exact mul_le_mul' le_rfl (hterm p)
  refine (sum_le_sum fun p _ => hle p).trans ?_
  rw [sum_const, card_univ, nsmul_eq_mul, ← mul_assoc,
    ENNReal.mul_inv_cancel hcard (ENNReal.natCast_ne_top _), one_mul]

/-- There are at most `q ^ N` monic polynomials with degree below `N`. -/
lemma card_idx_le (k : ℕ) (s : Finset (Idx q))
    (hs : ∀ f ∈ s, level f.f.natDegree = k) : s.card ≤ q ^ (7 * (k + 1) ^ 2 / 20 + 1) := by
  classical
  set N := 7 * (k + 1) ^ 2 / 20 + 1 with hN
  have hdeg : ∀ f ∈ s, f.f.natDegree < N := by
    intro f hf
    have := natDegree_le f
    rw [hs f hf] at this
    omega
  have hmem : ∀ f ∈ s, f.f ∈ degreeLT (ZMod q) N := by
    intro f hf
    rw [mem_degreeLT]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast hdeg f hf)
  let φ : s → (Fin N → ZMod q) := fun f => degreeLTEquiv (ZMod q) N ⟨f.1.f, hmem f.1 f.2⟩
  have hφ : Function.Injective φ := by
    intro a b h
    have h' := congrArg Subtype.val ((degreeLTEquiv (ZMod q) N).injective h)
    dsimp only at h'
    refine Subtype.ext ?_
    exact Idx.f_injective h'
  have := Fintype.card_le_of_injective φ hφ
  rwa [Fintype.card_coe, Fintype.card_fun, ZMod.card, Fintype.card_fin] at this

/-- The weights of all polynomials have a finite sum. -/
lemma tsum_wt_ne_top (hq103 : 103 ≤ q) {α γ : ℝ} (hγα : γ < α) :
    ∑' f : Idx q, ENNReal.ofReal ((q : ℝ) ^
      (((level f.f.natDegree) ^ 2 : ℕ) * (γ - 7 / 20 - α))) ≠ ∞ := by
  classical
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  -- a bound for the total weight at one level
  set t : ℕ → ℝ := fun k => (q : ℝ) ^ (7 * (k + 1) ^ 2 / 20 + 1) *
    (q : ℝ) ^ (((k ^ 2 : ℕ) : ℝ) * (γ - 7 / 20 - α)) with ht
  have ht0 : ∀ k, 0 ≤ t k := fun k => mul_nonneg (by positivity) (Real.rpow_nonneg hq0.le _)
  have htsum : Summable t := by
    have hgeo : Summable fun k : ℕ => ((q : ℝ)⁻¹) ^ k :=
      summable_geometric_of_lt_one (by positivity) (inv_lt_one_of_one_lt₀
        (by exact_mod_cast (by omega : 1 < q)))
    refine Summable.of_norm_bounded_eventually_nat hgeo ?_
    have hbig : ∀ᶠ k : ℕ in Filter.atTop, 3 / (α - γ) ≤ (k : ℝ) :=
      tendsto_natCast_atTop_atTop.eventually_ge_atTop _
    filter_upwards [hbig, Filter.eventually_ge_atTop 3] with k hk hk3
    rw [Real.norm_of_nonneg (ht0 k), ht]
    dsimp only
    rw [← Real.rpow_natCast, ← Real.rpow_add hq0, inv_pow, ← Real.rpow_natCast,
      ← Real.rpow_neg hq0.le]
    refine Real.rpow_le_rpow_of_exponent_le hq1 ?_
    have h1 : 20 * (7 * (k + 1) ^ 2 / 20) ≤ 7 * (k + 1) ^ 2 := Nat.mul_div_le _ _
    have h2 : (20 : ℝ) * ((7 * (k + 1) ^ 2 / 20 : ℕ) : ℝ) ≤ 7 * ((k : ℝ) + 1) ^ 2 := by
      exact_mod_cast h1
    have h3 : 3 ≤ (k : ℝ) * (α - γ) := (div_le_iff₀ (by linarith)).1 hk
    have h4 : (3 : ℝ) ≤ k := by exact_mod_cast hk3
    have h5 := mul_le_mul_of_nonneg_left h3 (show (0 : ℝ) ≤ k by positivity)
    generalize 7 * (k + 1) ^ 2 / 20 = A at h2 ⊢
    push_cast
    nlinarith
  refine ne_top_of_le_ne_top (b := ∑' k, ENNReal.ofReal (t k)) ?_ ?_
  · rw [← ENNReal.ofReal_tsum_of_nonneg ht0 htsum]
    exact ENNReal.ofReal_ne_top
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  rw [← sum_fiberwise_of_maps_to (s := s) (t := s.image fun f => level f.f.natDegree)
    (g := fun f => level f.f.natDegree) fun f hf => mem_image_of_mem _ hf]
  refine le_trans (sum_le_sum fun k _ => ?_) (ENNReal.sum_le_tsum _)
  rw [sum_congr rfl (g := fun _ => ENNReal.ofReal ((q : ℝ) ^ (((k ^ 2 : ℕ) : ℝ) *
    (γ - 7 / 20 - α)))) fun f hf => by rw [(mem_filter.1 hf).2], sum_const, nsmul_eq_mul, ht]
  dsimp only
  rw [ENNReal.ofReal_mul (by positivity)]
  refine mul_le_mul' ?_ le_rfl
  rw [← Nat.cast_pow, ENNReal.ofReal_natCast]
  exact_mod_cast card_idx_le k _ fun f hf => (mem_filter.1 hf).2

/-- Almost surely the counting function of the set is `O(X ^ α)`. -/
lemma ae_pset_growth (hq103 : 103 ≤ q) {α γ : ℝ} (hα : 0 < α) (hγα : γ < α) :
    ∀ᵐ ω ∂pμ hq γ, ∃ C : ℝ, ∀ X : ℕ, ((pset ω ∩ Set.Iic X).ncard : ℝ) ≤ C * (X : ℝ) ^ α := by
  have hm : ∀ f : Idx q, Measurable fun ω : Idx q → ℕ => wt α (ω f) := fun f =>
    (Measurable.of_discrete (f := wt α)).comp (measurable_pi_apply f)
  have hint : ∫⁻ ω, ∑' f, wt α (ω f) ∂pμ hq γ ≠ ∞ := by
    rw [lintegral_tsum fun f => (hm f).aemeasurable]
    refine ne_top_of_le_ne_top (tsum_wt_ne_top hq103 hγα) (ENNReal.tsum_le_tsum fun f => ?_)
    rw [(measurePreserving_eval_infinitePi (law hq γ) f).lintegral_comp
      (Measurable.of_discrete (f := wt α))]
    exact lintegral_wt_le hq hq103 hγα f
  filter_upwards [ae_lt_top (Measurable.tsum hm) hint] with ω hω
  refine ⟨(∑' f, wt α (ω f)).toReal, fun X => ?_⟩
  set S := ∑' f, wt α (ω f) with hS
  have hfin : (pset ω ∩ Set.Iic X).Finite := (Set.finite_Iic X).inter_of_right _
  set F := hfin.toFinset with hF
  have hmem : ∀ x ∈ F, x ≠ 0 ∧ (∃ f, ω f = x) ∧ x ≤ X := by
    intro x hx
    obtain ⟨⟨h1, h2⟩, h3⟩ := hfin.mem_toFinset.1 hx
    exact ⟨h1, h2, h3⟩
  rw [Set.ncard_eq_toFinset_card _ hfin, ← hF]
  rcases F.eq_empty_or_nonempty with h0 | ⟨x0, hx0⟩
  · rw [h0]
    simpa using mul_nonneg ENNReal.toReal_nonneg (Real.rpow_nonneg (Nat.cast_nonneg X) α)
  have hX : (0 : ℝ) < X := by
    have := hmem x0 hx0
    exact_mod_cast (by omega : 0 < X)
  have hsum : ∑ x ∈ F, wt α x ≤ S := by
    have hex : ∀ x ∈ F, ∃ f, ω f = x := fun x hx => (hmem x hx).2.1
    have : Nonempty (Idx q) := ⟨(hex x0 hx0).choose⟩
    choose! φ hφ using hex
    have hinj : Set.InjOn φ F := fun x hx y hy h => by rw [← hφ x hx, ← hφ y hy, h]
    classical
    calc ∑ x ∈ F, wt α x = ∑ f ∈ F.image φ, wt α (ω f) := by
          rw [sum_image hinj]
          exact sum_congr rfl fun x hx => by rw [hφ x hx]
      _ ≤ S := ENNReal.sum_le_tsum _
  have hlow : (F.card : ℝ≥0∞) * ENNReal.ofReal ((X : ℝ) ^ (-α)) ≤ ∑ x ∈ F, wt α x := by
    rw [← nsmul_eq_mul]
    refine card_nsmul_le_sum _ _ _ fun x hx => ?_
    obtain ⟨h1, -, h3⟩ := hmem x hx
    rw [wt, ite_eq_right h1]
    refine ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow_of_nonpos ?_ (by exact_mod_cast h3)
      (by linarith))
    exact_mod_cast Nat.pos_of_ne_zero h1
  have h := ENNReal.toReal_mono hω.ne (hlow.trans hsum)
  rw [ENNReal.toReal_mul, ENNReal.toReal_natCast,
    ENNReal.toReal_ofReal (Real.rpow_nonneg hX.le _), Real.rpow_neg hX.le] at h
  have hp := Real.rpow_pos_of_pos hX α
  rwa [← div_eq_mul_inv, div_le_iff₀ hp] at h

end ErdosNathansonSimultaneousOrders
