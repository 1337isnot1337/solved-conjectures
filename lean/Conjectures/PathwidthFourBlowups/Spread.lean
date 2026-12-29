import Conjectures.PathwidthFourBlowups.Separator
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Spreading weights

`exists_spreading` replaces the theorem of Kelner, Lee, Price and Teng: a graph without a `K_h` minor
has a weight `p` on its vertices with bounded `∑ p²` such that no set with a fixed positive proportion
of the vertices has small diameter.  By the separator theorem every weight `ω` with `∑ ω² ≤ 1` has a
light separator.  The shortest vector in the convex hull of the separators gives a random separator
that contains the vertex `v` with probability `p v`, where `∑ p²` is bounded (`exists_fractional`).
-/

namespace PathwidthFourBlowups

open Finset
open scoped Classical

universe u

variable {V : Type u} [Fintype V] {G : SimpleGraph V} {ω : V → ℝ}

/-- For every `J`, a set of bounded weight leaves only components with at most `|U| / 2 ^ J`
vertices. -/
lemma exists_separator_pow {h : ℕ} (hG : NoMinor h G) (hω : ∀ v, 0 ≤ ω v) (U : Finset V)
    (hU : ∑ v ∈ U, ω v ^ 2 ≤ 1) (J : ℕ) :
    ∃ S ⊆ U, ∑ v ∈ S, ω v ≤ 4 ^ J * ((h : ℝ) + 1) ^ 2 ∧
      ∀ K ⊆ U \ S, Conn G (K : Set V) → 2 ^ J * K.card ≤ U.card := by
  induction J with
  | zero =>
    refine ⟨∅, empty_subset _, by simp; positivity, fun K hK _ => ?_⟩
    simpa using card_le_card (hK.trans sdiff_subset)
  | succ J ih =>
    obtain ⟨S, hSU, hS, hcomp⟩ := ih
    let 𝓓 := ((U \ S).image (compF G (U \ S))).filter fun D => U.card < 2 ^ (J + 1) * D.card
    have h𝓓 : ∀ D ∈ 𝓓, D ⊆ U \ S ∧ Conn G (D : Set V) := by
      intro D hD
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hD).1
      exact ⟨compF_subset, by rw [coe_compF]; exact conn_comp (mem_coe.2 hx)⟩
    have hdis : ∀ D ∈ 𝓓, ∀ D' ∈ 𝓓, D ≠ D' → Disjoint D D' := by
      intro D hD D' hD' hne
      obtain ⟨x, hx, rfl⟩ := mem_image.1 (mem_filter.1 hD).1
      obtain ⟨y, hy, rfl⟩ := mem_image.1 (mem_filter.1 hD').1
      rw [disjoint_left]
      intro z hz hz'
      refine hne (coe_injective ?_)
      rw [coe_compF, coe_compF, ← comp_eq (mem_compF.1 hz), comp_eq (mem_compF.1 hz')]
    have hnum : 𝓓.card ≤ 2 ^ (J + 1) := by
      rcases 𝓓.eq_empty_or_nonempty with h | ⟨D, hD⟩
      · simp [h]
      have hpos : 0 < U.card := by
        obtain ⟨x, hx⟩ := (h𝓓 D hD).2.nonempty
        exact card_pos.2 ⟨x, (mem_sdiff.1 ((h𝓓 D hD).1 hx)).1⟩
      refine Nat.le_of_mul_le_mul_right ?_ hpos
      calc 𝓓.card * U.card = ∑ _D ∈ 𝓓, U.card := by simp
        _ ≤ ∑ D ∈ 𝓓, 2 ^ (J + 1) * D.card := sum_le_sum fun D hD => (mem_filter.1 hD).2.le
        _ = 2 ^ (J + 1) * (𝓓.biUnion fun D => D).card := by
          rw [← mul_sum, card_biUnion hdis]
        _ ≤ _ := Nat.mul_le_mul_left _ (card_le_card (biUnion_subset.2 fun D hD =>
          (h𝓓 D hD).1.trans sdiff_subset))
    choose S' hS'U hS'ω hS' using fun D => exists_separator_half hG hω U D hU
    refine ⟨S ∪ 𝓓.biUnion S', union_subset hSU (biUnion_subset.2 fun D _ => hS'U D), ?_, ?_⟩
    · refine (sum_union_le' hω _ _).trans ?_
      have h1 : ∑ v ∈ 𝓓.biUnion S', ω v ≤ 2 ^ (J + 1) * ((h : ℝ) + 1) ^ 2 := by
        refine (sum_biUnion_le' hω _ _).trans ((sum_le_card_nsmul _ _ _ fun D _ => hS'ω D).trans ?_)
        rw [nsmul_eq_mul]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hnum) (by positivity)
      have h2 : (2 : ℝ) ^ J ≤ 4 ^ J := pow_le_pow_left₀ (by norm_num) (by norm_num) _
      have h3 : (0 : ℝ) ≤ ((h : ℝ) + 1) ^ 2 := by positivity
      calc _ ≤ 4 ^ J * ((h : ℝ) + 1) ^ 2 + 2 ^ (J + 1) * ((h : ℝ) + 1) ^ 2 := add_le_add hS h1
        _ ≤ _ := by rw [pow_succ (4 : ℝ) J, pow_succ (2 : ℝ) J]; nlinarith [mul_le_mul_of_nonneg_right h2 h3,
                      mul_nonneg (pow_nonneg (by norm_num : (0 : ℝ) ≤ 4) J) h3]
    · intro K hK hKc
      have hKS : K ⊆ U \ S := hK.trans (sdiff_subset_sdiff subset_rfl subset_union_left)
      obtain ⟨x, hx⟩ := hKc.nonempty
      have hKD : K ⊆ compF G (U \ S) x := fun y hy =>
        mem_compF.2 (hKc.subset_comp (coe_subset.2 hKS) hx hy)
      by_cases hD : U.card < 2 ^ (J + 1) * (compF G (U \ S) x).card
      · have hD' : compF G (U \ S) x ∈ 𝓓 :=
          mem_filter.2 ⟨mem_image_of_mem _ (hKS hx), hD⟩
        have h1 := hS' _ K (hK.trans (sdiff_subset_sdiff subset_rfl
          ((subset_biUnion_of_mem S' hD').trans subset_union_right))) hKc
        rw [inter_eq_left.2 hKD] at h1
        have h2 := hcomp _ (h𝓓 _ hD').1 (h𝓓 _ hD').2
        calc 2 ^ (J + 1) * K.card = 2 ^ J * (2 * K.card) := by ring
          _ ≤ _ := (Nat.mul_le_mul_left _ h1).trans h2
      · exact (Nat.mul_le_mul_left _ (card_le_card hKD)).trans (not_lt.1 hD)

/-- **Duality.** If every weight `ω` with `∑ ω² ≤ 1` has a member of `𝓢` of weight at most `C`, then
there is a random member of `𝓢` that contains `v` with probability `p v`, where `∑ p² ≤ C²`. -/
lemma exists_fractional (𝓢 : Finset (Finset V)) {C : ℝ} (hC : 0 ≤ C)
    (H : ∀ ω : V → ℝ, (∀ v, 0 ≤ ω v) → ∑ v, ω v ^ 2 ≤ 1 → ∃ S ∈ 𝓢, ∑ v ∈ S, ω v ≤ C) :
    ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S ∈ 𝓢, μ S = 1 ∧
      ∑ v, (∑ S ∈ 𝓢 with v ∈ S, μ S) ^ 2 ≤ C ^ 2 := by
  let χ : Finset V → EuclideanSpace ℝ V := fun S => WithLp.toLp 2 fun v => if v ∈ S then 1 else 0
  let K : Set (EuclideanSpace ℝ V) := convexHull ℝ (𝓢.image χ : Set _)
  have hne : K.Nonempty := by
    obtain ⟨S, hS, -⟩ := H 0 (fun _ => le_rfl) (by simp)
    exact ⟨χ S, subset_convexHull _ _ (mem_coe.2 (mem_image_of_mem _ hS))⟩
  have hK : IsCompact K := (𝓢.image χ).finite_toSet.isCompact_convexHull ℝ
  obtain ⟨p, hpK, hp⟩ := exists_norm_eq_iInf_of_complete_convex hne hK.isComplete
    (convex_convexHull ℝ _) 0
  have hin := (norm_eq_iInf_iff_real_inner_le_zero (convex_convexHull ℝ _) hpK).1 hp
  obtain ⟨μ, hμ0, hμ1, hμp⟩ : ∃ μ : Finset V → ℝ, (∀ S, 0 ≤ μ S) ∧ ∑ S ∈ 𝓢, μ S = 1 ∧
      ∑ S ∈ 𝓢, μ S • χ S = p := by
    obtain ⟨ι, _, w, z, hw0, hw1, hz, hp⟩ := mem_convexHull_iff_exists_fintype.1 hpK
    choose S hS hSz using fun i => mem_image.1 (mem_coe.1 (hz i))
    refine ⟨fun T => ∑ i with S i = T, w i, fun T => sum_nonneg fun i _ => hw0 i, ?_, ?_⟩
    · rw [sum_fiberwise_of_maps_to (fun i _ => hS i), hw1]
    · rw [← hp, ← sum_fiberwise_of_maps_to (fun i _ => hS i)]
      refine sum_congr rfl fun T _ => ?_
      rw [sum_smul]
      refine sum_congr rfl fun i hi => ?_
      rw [← hSz i, (mem_filter.1 hi).2]
  have hpv : ∀ v, p v = ∑ S ∈ 𝓢 with v ∈ S, μ S := by
    intro v
    rw [← hμp, sum_filter]
    simp [χ]
  have hp0 : ∀ v, 0 ≤ p v := fun v => by rw [hpv]; exact sum_nonneg fun S _ => hμ0 S
  refine ⟨μ, hμ0, hμ1, ?_⟩
  simp only [← hpv]
  have hnorm : ‖p‖ ^ 2 = ∑ v, p v ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]; simp
  rw [← hnorm]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ 2
  rcases (norm_nonneg p).eq_or_lt with h0 | hpos
  · rw [← h0]; exact hC
  obtain ⟨S, hS, hSC⟩ := H (fun v => p v / ‖p‖) (fun v => div_nonneg (hp0 v) hpos.le) (by
    simp only [div_pow]
    rw [← sum_div, ← hnorm, div_self (by positivity)])
  have h1 := hin (χ S) (subset_convexHull _ _ (mem_coe.2 (mem_image_of_mem _ hS)))
  rw [zero_sub, inner_neg_left, inner_sub_right, real_inner_self_eq_norm_sq] at h1
  have h2 : inner ℝ p (χ S) = ∑ v ∈ S, p v := by
    simp [χ, PiLp.inner_apply]
  rw [← sum_div, div_le_iff₀ hpos, ← h2] at hSC
  nlinarith

/-- **Spreading weights.** A set of vertices that is close to one vertex `x` is small.  Vertices of
weight at least `1 / 4` are excluded; there are only boundedly many. -/
theorem exists_spreading {h : ℕ} (hG : NoMinor h G) (J : ℕ) (U : Finset V) :
    ∃ p : V → ℝ, (∀ v, 0 ≤ p v) ∧ ∑ v, p v ^ 2 ≤ (4 ^ J * ((h : ℝ) + 1) ^ 2) ^ 2 ∧
      ∀ (x : V) (E : Finset V), p x < 1 / 4 → (∀ y ∈ E, p y < 1 / 4) →
        (∀ y ∈ E, ∃ r ≤ 1 / 8, WPath G p (U : Set V) x y r) → 2 ^ J * E.card ≤ 2 * U.card := by
  let 𝓢 := U.powerset.filter fun S => ∀ K ⊆ U \ S, Conn G (K : Set V) → 2 ^ J * K.card ≤ U.card
  obtain ⟨μ, hμ0, hμ1, hμp⟩ := exists_fractional 𝓢 (C := 4 ^ J * ((h : ℝ) + 1) ^ 2) (by positivity)
    fun ω hω h1 => by
      obtain ⟨S, hS, hSω, hSK⟩ := exists_separator_pow hG hω U
        ((sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _).trans h1) J
      exact ⟨S, mem_filter.2 ⟨mem_powerset.2 hS, hSK⟩, hSω⟩
  refine ⟨fun v => ∑ S ∈ 𝓢 with v ∈ S, μ S, fun v => sum_nonneg fun S _ => hμ0 S, hμp, ?_⟩
  set p : V → ℝ := fun v => ∑ S ∈ 𝓢 with v ∈ S, μ S with hp
  intro x E hx hE hEx
  -- the probability that a walk from `x` to `y` is hit
  have hpath : ∀ y r, WPath G p (U : Set V) x y r →
      ∑ S ∈ 𝓢 with y ∉ comp G (↑(U \ S) : Set V) x, μ S ≤ r + p x / 2 + p y / 2 := by
    intro y r hr
    induction hr with
    | refl hxU =>
      have : p x = ∑ S ∈ 𝓢 with x ∉ comp G (↑(U \ S) : Set V) x, μ S := by
        refine sum_congr (filter_congr fun S _ => ⟨fun h1 h2 => ?_, fun h1 => ?_⟩) fun _ _ => rfl
        · exact (mem_sdiff.1 (mem_coe.1 (comp_subset h2))).2 h1
        · by_contra h2
          exact h1 (self_mem_comp (mem_coe.2 (mem_sdiff.2 ⟨hxU, h2⟩)))
      linarith
    | @step u v r _ huv hv ih =>
      have h1 : ∑ S ∈ 𝓢 with v ∉ comp G (↑(U \ S) : Set V) x, μ S ≤
          ∑ S ∈ 𝓢 with u ∉ comp G (↑(U \ S) : Set V) x, μ S + p v := by
        rw [hp]
        dsimp only
        rw [← sum_union_inter]
        refine le_add_of_le_of_nonneg (sum_le_sum_of_subset_of_nonneg (fun S hS => ?_)
          fun S _ _ => hμ0 S) (sum_nonneg fun S _ => hμ0 S)
        obtain ⟨hS, hvS⟩ := mem_filter.1 hS
        by_cases h : v ∈ S
        · exact mem_union_right _ (mem_filter.2 ⟨hS, h⟩)
        · exact mem_union_left _ (mem_filter.2 ⟨hS, fun hu =>
            hvS (comp_closed hu huv (mem_coe.2 (mem_sdiff.2 ⟨hv, h⟩)))⟩)
      linarith
  have hhalf : ∀ y ∈ E, 1 / 2 ≤ ∑ S ∈ 𝓢 with y ∈ comp G (↑(U \ S) : Set V) x, μ S := by
    intro y hy
    obtain ⟨r, hr, hr'⟩ := hEx y hy
    have h1 := hpath y r hr'
    have h2 := hE y hy
    have h3 := sum_filter_add_sum_filter_not 𝓢 (fun S => y ∈ comp G (↑(U \ S) : Set V) x) μ
    linarith
  have h1 : (E.card : ℝ) * (1 / 2) ≤
      ∑ S ∈ 𝓢, μ S * (E.filter fun y => y ∈ comp G (↑(U \ S) : Set V) x).card := by
    calc (E.card : ℝ) * (1 / 2) = ∑ _y ∈ E, (1 / 2 : ℝ) := by simp
      _ ≤ ∑ y ∈ E, ∑ S ∈ 𝓢 with y ∈ comp G (↑(U \ S) : Set V) x, μ S := sum_le_sum hhalf
      _ = _ := by
        simp only [sum_filter]
        rw [sum_comm]
        refine sum_congr rfl fun S _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  have h2 : ∀ S ∈ 𝓢, (2 : ℝ) ^ J * (E.filter fun y => y ∈ comp G (↑(U \ S) : Set V) x).card ≤
      U.card := by
    intro S hS
    have hS' := (mem_filter.1 hS).2
    by_cases hxS : x ∈ U \ S
    · have h3 := hS' (compF G (U \ S) x) compF_subset (by
        rw [coe_compF]; exact conn_comp (mem_coe.2 hxS))
      have h4 : (E.filter fun y => y ∈ comp G (↑(U \ S) : Set V) x).card ≤
          (compF G (U \ S) x).card := card_le_card fun y hy => mem_compF.2 (mem_filter.1 hy).2
      exact_mod_cast (Nat.mul_le_mul_left _ h4).trans h3
    · rw [filter_eq_empty_iff.2]
      · simp
      · rintro y - ⟨r, hr⟩
        exact hxS (mem_coe.1 hr.left_mem)
  have h3 : (2 : ℝ) ^ J * (E.card * (1 / 2)) ≤ U.card := by
    calc _ ≤ 2 ^ J * ∑ S ∈ 𝓢, μ S * (E.filter fun y => y ∈ comp G (↑(U \ S) : Set V) x).card :=
          mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = ∑ S ∈ 𝓢, μ S * (2 ^ J * (E.filter fun y => y ∈ comp G (↑(U \ S) : Set V) x).card) := by
          rw [mul_sum]; exact sum_congr rfl fun S _ => by ring
      _ ≤ ∑ S ∈ 𝓢, μ S * U.card :=
          sum_le_sum fun S hS => mul_le_mul_of_nonneg_left (h2 S hS) (hμ0 S)
      _ = _ := by rw [← sum_mul, hμ1, one_mul]
  have h4 : (2 : ℝ) ^ J * E.card ≤ 2 * U.card := by linarith
  exact_mod_cast h4

end PathwidthFourBlowups
