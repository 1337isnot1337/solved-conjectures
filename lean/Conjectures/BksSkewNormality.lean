import Conjectures.BksSkewNormality.Law
import Conjectures.BksSkewNormality.Schur

/-!
# A Gaussian criterion for the major index of skew tableaux

For a sequence of skew Young diagrams, in any position and with any number of components, the
standardized major index of a uniform standard tableau converges in distribution to the standard
normal law exactly when the number of cells outside a longest row or column tends to infinity.
This is Conjecture 8.6 of Billey, Konvalinka and Swanson.  If this number is a fixed positive `m`
while the number of cells tends to infinity, the limit law is that of the standardized sum of `m`
independent uniform variables.
-/

open scoped Classical
open Finset Filter Topology MeasureTheory

namespace BksSkewNormality

open Straight

/-- If all cells lie in one line the major index is constant. -/
theorem sd_eq_zero {s : Diagram} (hs : skew s) (ha : aft s = 0) : sd s = 0 := by
  rcases Nat.eq_zero_or_pos s.card with h0 | h0
  · obtain rfl := card_eq_zero.1 h0
    have h1 : ∀ f : Filling (∅ : Diagram), (major f : ℝ) = 0 := fun f => by
      rw [major, sum_eq_zero fun x _ => absurd x.2 (by simp), Nat.cast_zero]
    simp [sd, avg, h1]
  have hv : Ex s (fun f => sd (V f) ^ 2) = 0 := by
    rw [Ex, sum_eq_zero fun f hf => ?_, zero_div]
    have h1 := (V_straight f).small (by rwa [V_card])
    have h2 : aft (V f) = 0 := Nat.le_zero.1 (ha ▸ aft_V_le hs h0 hf)
    have h3 := h1.2.2.2.1
    rw [h2, ← h1.2.1] at h3
    norm_num at h3
    exact le_antisymm (by linarith) (sq_nonneg _)
  have hle := longest_cases h0
  have hc : ∃ c : ℝ, ∀ f ∈ tabs s, content (V f) = c := by
    have hall : longest s = s.card ∨ longest s < s.card ∨ s.card < longest s := by omega
    have hge : s.card ≤ longest s := by rw [aft] at ha; omega
    have key : ∀ ν : Diagram, straight ν → ν.card = s.card → s.card ≤ rowSize ν 0 →
        content ν = s.card * (s.card - 1) / 2 := fun ν hν h1 h2 => by
      have h3 : rowSize ν 0 ≤ ν.card := card_le_card (filter_subset _ _)
      have h4 := hν.content_row (b := 0) (by omega)
      rw [show rowSize ν 0 = s.card by omega] at h4
      norm_num at h4
      linarith
    rcases hle with ⟨i, hi⟩ | ⟨i, hi⟩
    · refine ⟨s.card * (s.card - 1) / 2, fun f _ => key _ (V_straight f) (V_card f) ?_⟩
      have := (rowSize_le_rowTop s i).trans (rowTop_le f 1)
      rw [topSum_one] at this; omega
    · refine ⟨-(s.card * (s.card - 1) / 2), fun f hf => ?_⟩
      have h1 := (rowSize_le_rowTop _ i).trans (colTop_le hs 1 hf)
      rw [topSum_one] at h1
      have h2 := key _ (V_straight f).tr (by rw [card_tr, V_card]) (by omega)
      rw [content_tr] at h2; linarith
  obtain ⟨c, hc⟩ := hc
  have hm : (Ex s fun f => (avg (V f) - avg s) ^ 2) ≤ 0 := by
    rw [var_mean_eq hs h0]
    have h1 := Ex_sq_sub s (fun f => content (V f)) c
    have h2 : (Ex s fun f => (content (V f) - c) ^ 2) = 0 := by
      rw [Ex, sum_eq_zero fun f hf => by rw [hc f hf]; ring, zero_div]
    linarith
  have h1 := sd_mix hs
  rw [hv, zero_add] at h1
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm (h1 ▸ hm) (sq_nonneg _))

/-- **Boundary laws.**  If the number of cells tends to infinity and exactly `m ≥ 1` cells lie
outside a longest row or column, the standardized major index converges in distribution to the
standardized sum of `m` independent uniform `[0, 1]` variables. -/
theorem boundary {m : ℕ} (hm : 0 < m) (s : ℕ → Diagram) (hs : ∀ n, skew (s n))
    (hc : Tendsto (fun n => (s n).card) atTop atTop) (ha : ∀ᶠ n in atTop, aft (s n) = m) (x : ℝ) :
    Tendsto (fun n => cdf (s n) x) atTop (𝓝 ((unif m).real (Set.Iic x))) := by
  have := unif_null hm
  refine cdf_tendsto (fun t => ?_) x
  rw [charFun_unif]
  exact Ph_tendsto_sinc hm hs ha hc t

/-- The sufficiency half of the criterion. -/
theorem normal_of_aft (s : ℕ → Diagram) (hs : ∀ n, skew (s n))
    (ha : Tendsto (fun n => aft (s n)) atTop atTop) (x : ℝ) :
    Tendsto (fun n => cdf (s n) x) atTop
      (𝓝 ((ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x))) := by
  have := ProbabilityTheory.nullSingletonClass_gaussianReal (μ := 0) one_ne_zero
  refine cdf_tendsto (fun t => ?_) x
  rw [charFun_gauss, Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨A, hA⟩ := Ph_near_gauss t (half_pos hε)
  filter_upwards [ha.eventually_ge_atTop A] with n hn
  rw [dist_eq_norm]
  exact (hA (s n) (hs n) hn).trans_lt (half_lt_self hε)

/-- The distribution functions of diagrams of bounded size do not take small positive values. -/
theorem cdf_gap {s : Diagram} {N : ℕ} (hN : s.card ≤ N) (x : ℝ) :
    cdf s x = 0 ∨ 1 / (N.factorial : ℝ) ≤ cdf s x := by
  have h0 : (0 : ℝ) < (tabs s).card := by exact_mod_cast card_tabs_pos s
  have h1 : ((tabs s).card : ℝ) ≤ N.factorial := by
    have : (tabs s).card ≤ s.card.factorial := by
      refine (card_le_univ _).trans (le_of_eq ?_)
      rw [Fintype.card_equiv (Fintype.equivOfCardEq (by simp)), Fintype.card_fin]
    exact_mod_cast this.trans (Nat.factorial_le hN)
  rw [cdf]
  rcases Nat.eq_zero_or_pos
    ((tabs s).filter fun f => ((major f : ℝ) - avg s) / sd s ≤ x).card with h | h
  · left; rw [h]; simp
  · right
    have : (1 : ℝ) ≤ ((tabs s).filter fun f => ((major f : ℝ) - avg s) / sd s ≤ x).card := by
      exact_mod_cast h
    exact div_le_div₀ (Nat.cast_nonneg _) this h0 h1

/-- **The Gaussian criterion** (Billey, Konvalinka and Swanson, Conjecture 8.6).  Along any sequence
of skew diagrams with eventually positive variance, the standardized major index of a uniform
standard tableau converges in distribution to the standard normal law if and only if the number of
cells outside a longest row or column tends to infinity. -/
theorem normal_iff (s : ℕ → Diagram) (hs : ∀ n, skew (s n)) (hv : ∀ᶠ n in atTop, 0 < sd (s n)) :
    (∀ x : ℝ, Tendsto (fun n => cdf (s n) x) atTop
      (𝓝 (∫ t in Set.Iic x, Real.exp (-(t ^ 2) / 2) / Real.sqrt (2 * Real.pi)))) ↔
        Tendsto (fun n => (s n).card - longest (s n)) atTop atTop := by
  simp only [← gauss_Iic]
  refine ⟨fun h => ?_, fun h => normal_of_aft s hs h⟩
  by_contra hcon
  -- a constant number of cells outside a longest line along a subsequence
  obtain ⟨m, hm⟩ : ∃ m, ∃ᶠ n in atTop, aft (s n) = m := by
    rw [tendsto_atTop] at hcon
    push Not at hcon
    obtain ⟨M, hM⟩ := hcon
    by_contra hc
    push Not at hc
    have h1 : ∀ᶠ n in atTop, ∀ m ∈ range M, aft (s n) ≠ m :=
      (eventually_all_finset _).2 fun m _ => hc m
    obtain ⟨n, h2, h3⟩ := (hM.and_eventually h1).exists
    exact h3 _ (mem_range.2 h2) rfl
  have hm0 : 0 < m := by
    refine Nat.pos_of_ne_zero fun h0 => ?_
    obtain ⟨n, h1, h2⟩ := (hm.and_eventually hv).exists
    rw [sd_eq_zero (hs n) (h1.trans h0)] at h2
    exact lt_irrefl _ h2
  obtain ⟨φ, hφ, hφm⟩ := extraction_of_frequently_atTop hm
  have hφt := hφ.tendsto_atTop
  by_cases hc : Tendsto (fun k => (s (φ k)).card) atTop atTop
  · -- the limit has bounded support
    have h1 := boundary hm0 (fun k => s (φ k)) (fun k => hs _) hc (Eventually.of_forall hφm)
      (-(m / 2 / √(m / 12)) - 1)
    have h2 := tendsto_nhds_unique h1 ((h _).comp hφt)
    rw [unif_Iic] at h2
    exact (gauss_pos _).ne h2
  · -- bounded sizes: the distribution functions have a gap
    rw [tendsto_atTop] at hc
    push Not at hc
    obtain ⟨N, hN⟩ := hc
    have key : ∀ x : ℝ, 1 / (N.factorial : ℝ) ≤
        (ProbabilityTheory.gaussianReal 0 1).real (Set.Iic x) := fun x => by
      have hcl : IsClosed ({0} ∪ Set.Ici (1 / (N.factorial : ℝ))) :=
        isClosed_singleton.union isClosed_Ici
      have h1 := hcl.mem_of_frequently_of_tendsto (hN.mono fun k hk =>
        cdf_gap hk.le x) ((h x).comp hφt)
      rcases h1 with h1 | h1
      · exact absurd h1 (gauss_pos x).ne'
      · exact h1
    have h1 := ProbabilityTheory.tendsto_cdf_atBot (ProbabilityTheory.gaussianReal 0 1)
    have h2 := ge_of_tendsto' h1 fun x => by
      rw [ProbabilityTheory.cdf_eq_real]; exact key x
    have : (0 : ℝ) < 1 / (N.factorial : ℝ) := by positivity
    linarith

/-! ## Checks of the definitions against the source -/

/-- The order convex diagrams are exactly the differences `λ / μ` of two straight diagrams. -/
theorem skew_iff_sdiff {s : Diagram} :
    skew s ↔ ∃ l m : Diagram, straight l ∧ straight m ∧ m ⊆ l ∧ s = l \ m := by
  constructor
  · intro hs
    let l : Diagram := s.biUnion Finset.Iic
    have hl : ∀ q, q ∈ l ↔ ∃ p ∈ s, q ≤ p := fun q => by simp [l]
    refine ⟨l, l \ s, fun p hp q hq => ?_, fun p hp q hq => ?_, sdiff_subset, ?_⟩
    · obtain ⟨r, hr, h⟩ := (hl p).1 hp
      exact (hl q).2 ⟨r, hr, hq.trans h⟩
    · obtain ⟨h1, h2⟩ := mem_sdiff.1 hp
      obtain ⟨r, hr, h⟩ := (hl p).1 h1
      exact mem_sdiff.2 ⟨(hl q).2 ⟨r, hr, hq.trans h⟩, fun h3 => h2 (hs q h3 r hr p hq h)⟩
    · exact (sdiff_sdiff_eq_self fun p hp => (hl p).2 ⟨p, hp, le_rfl⟩).symm
  · rintro ⟨l, m, hl, hm, -, rfl⟩ p hp r hr q h1 h2
    exact mem_sdiff.2 ⟨hl r (mem_sdiff.1 hr).1 q h2,
      fun h => (mem_sdiff.1 hp).2 (hm q h p h1)⟩

/-- The sharp form of the bound for the variance of the conditional mean, (2) of `PROOF.md`. -/
theorem var_mean_le_sharp {s : Diagram} (hs : skew s) (h0 : 0 < s.card) :
    (Ex s fun f => (avg (V f) - avg s) ^ 2) ≤ s.card * (s.card - 1) / 4 := by
  rw [var_mean_eq hs h0]
  have h := variance_content hs
  linarith [h.1, h.2]

/-- `longest` is the largest arm or leg, counted with the cell itself as in Definition 5.4 of
Billey, Konvalinka and Swanson. -/
theorem longest_eq_arm_leg (s : Diagram) :
    longest s = s.sup fun p => max (s.filter fun q => q.1 = p.1 ∧ p.2 ≤ q.2).card
      (s.filter fun q => q.2 = p.2 ∧ p.1 ≤ q.1).card := by
  apply le_antisymm
  · refine Finset.sup_le fun p hp => max_le ?_ ?_
    · obtain ⟨c, hc, hm⟩ := exists_min_image (s.filter fun q => q.1 = p.1) Prod.snd
        ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
      obtain ⟨hc, h1⟩ := mem_filter.1 hc
      refine Finset.le_sup_of_le hc (le_max_of_le_left (card_le_card fun q hq => ?_))
      exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.trans h1.symm, hm q hq⟩
    · obtain ⟨c, hc, hm⟩ := exists_min_image (s.filter fun q => q.2 = p.2) Prod.fst
        ⟨p, mem_filter.2 ⟨hp, rfl⟩⟩
      obtain ⟨hc, h1⟩ := mem_filter.1 hc
      refine Finset.le_sup_of_le hc (le_max_of_le_right (card_le_card fun q hq => ?_))
      exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.trans h1.symm, hm q hq⟩
  · refine Finset.sup_le fun p hp => Finset.le_sup_of_le hp (max_le_max ?_ ?_)
    · refine card_le_card fun q hq => ?_
      exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.1⟩
    · refine card_le_card fun q hq => ?_
      exact mem_filter.2 ⟨(mem_filter.1 hq).1, (mem_filter.1 hq).2.1⟩

end BksSkewNormality
