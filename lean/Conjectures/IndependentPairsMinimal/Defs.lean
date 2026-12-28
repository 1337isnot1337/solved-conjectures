import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Order.Filter.Finite
import Mathlib.Topology.Algebra.ConstMulAction
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Independence sets and IE-, IT- and IN-tuples

The definitions of García-Ramos and Li, *Local entropy theory and applications*
(arXiv:2401.10012, Section 3.1 and Definitions 3.2, 4.10 and 4.21), for an additive group `G` that
acts on a topological space `X`. The tuples are indexed by an arbitrary type `ι`.

The file also proves the elementary relations between these notions, the passage to tuples whose
entries are among those of a given tuple, and Lemma 1 of the written proof
(`hasPositiveIndependenceDensity_of_intervals`).
-/

namespace IndependentPairsMinimal

open Filter Topology

section Definitions

variable {G X ι : Type*} [AddGroup G] [AddAction G X]

/-- `J` is an independence set for the tuple `U` of subsets of `X`: for every nonempty finite
`I ⊆ J` and every `φ : I → ι` there is a point `x` with `s +ᵥ x ∈ U (φ s)` for all `s ∈ I`. -/
def IsIndependenceSet (U : ι → Set X) (J : Set G) : Prop :=
  ∀ I : Finset G, I.Nonempty → (I : Set G) ⊆ J → ∀ φ : I → ι,
    ∃ x : X, ∀ s : I, (s : G) +ᵥ x ∈ U (φ s)

variable (G) in
/-- There is `q > 0` such that every nonempty finite `F ⊆ G` has a subset with at least `q * |F|`
elements that is an independence set for `U`. -/
def HasPositiveIndependenceDensity (U : ι → Set X) : Prop :=
  ∃ q : ℝ, 0 < q ∧ ∀ F : Finset G, F.Nonempty →
    ∃ J : Finset G, J ⊆ F ∧ IsIndependenceSet U (J : Set G) ∧ q * F.card ≤ J.card

variable [TopologicalSpace X]

variable (G) in
/-- `x` is an IE-tuple: all tuples of neighbourhoods have positive independence density. -/
def IsIETuple (x : ι → X) : Prop :=
  ∀ U : ι → Set X, (∀ i, U i ∈ 𝓝 (x i)) → HasPositiveIndependenceDensity G U

variable (G) in
/-- `x` is an IT-tuple: all tuples of neighbourhoods have an infinite independence set. -/
def IsITTuple (x : ι → X) : Prop :=
  ∀ U : ι → Set X, (∀ i, U i ∈ 𝓝 (x i)) → ∃ J : Set G, J.Infinite ∧ IsIndependenceSet U J

variable (G) in
/-- `x` is an IN-tuple: all tuples of neighbourhoods have arbitrarily large finite independence
sets. -/
def IsINTuple (x : ι → X) : Prop :=
  ∀ U : ι → Set X, (∀ i, U i ∈ 𝓝 (x i)) →
    ∀ m : ℕ, ∃ J : Finset G, m ≤ J.card ∧ IsIndependenceSet U (J : Set G)

end Definitions

section Basic

variable {G X ι κ : Type*} [AddGroup G] [AddAction G X]

lemma IsIndependenceSet.mono {U : ι → Set X} {J J' : Set G} (h : IsIndependenceSet U J)
    (hJ : J' ⊆ J) : IsIndependenceSet U J' :=
  fun I hI hIJ φ => h I hI (hIJ.trans hJ) φ

lemma isIndependenceSet_empty (U : ι → Set X) : IsIndependenceSet U (∅ : Set G) := by
  intro I hI hIJ
  obtain ⟨s, hs⟩ := hI
  exact absurd (hIJ hs) (Set.notMem_empty s)

/-- An independence set for `U` is one for every tuple whose entries contain entries of `U`. -/
lemma IsIndependenceSet.reindex {U : ι → Set X} {U' : κ → Set X} {J : Set G}
    (h : IsIndependenceSet U J) (e : κ → ι) (he : ∀ i, U (e i) ⊆ U' i) :
    IsIndependenceSet U' J := by
  intro I hI hIJ φ
  obtain ⟨x, hx⟩ := h I hI hIJ (fun s => e (φ s))
  exact ⟨x, fun s => he _ (hx s)⟩

/-- Translates of independence sets are independence sets. -/
lemma IsIndependenceSet.translate {U : ι → Set X} {J J' : Set G} (h : IsIndependenceSet U J)
    (g : G) (hJ : ∀ s ∈ J', s + g ∈ J) : IsIndependenceSet U J' := by
  classical
  intro I hI hIJ φ
  have hback : ∀ t : (I.image (· + g)), (t : G) - g ∈ I := by
    rintro ⟨t, ht⟩
    obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 ht
    simpa using hs
  obtain ⟨x, hx⟩ := h (I.image (· + g)) (hI.image _)
    (by
      intro t ht
      obtain ⟨s, hs, rfl⟩ := Finset.mem_image.1 (Finset.mem_coe.1 ht)
      exact hJ s (hIJ hs))
    (fun t => φ ⟨(t : G) - g, hback t⟩)
  refine ⟨g +ᵥ x, fun s => ?_⟩
  have := hx ⟨(s : G) + g, Finset.mem_image_of_mem _ s.2⟩
  simpa [add_vadd] using this

variable [TopologicalSpace X]

private lemma exists_nhds_reindex [Finite κ] {x : ι → X} (e : κ → ι) {U : κ → Set X}
    (hU : ∀ i, U i ∈ 𝓝 (x (e i))) :
    ∃ V : ι → Set X, (∀ i, V i ∈ 𝓝 (x i)) ∧ ∀ i, V (e i) ⊆ U i := by
  refine ⟨fun j => ⋂ i, ⋂ _ : e i = j, U i, fun j => ?_, fun i => ?_⟩
  · refine iInter_mem.2 fun i => iInter_mem.2 fun h => ?_
    rw [← h]; exact hU i
  · intro y hy
    exact Set.mem_iInter₂.1 hy i rfl

/-- A tuple whose entries are among those of an IE-tuple is an IE-tuple. -/
lemma IsIETuple.comp [Finite κ] {x : ι → X} (h : IsIETuple G x) (e : κ → ι) :
    IsIETuple G (fun i => x (e i)) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := exists_nhds_reindex e hU
  obtain ⟨q, hq, hF⟩ := h V hV
  refine ⟨q, hq, fun F hF' => ?_⟩
  obtain ⟨J, hJ, hJ', hc⟩ := hF F hF'
  exact ⟨J, hJ, hJ'.reindex e hVU, hc⟩

/-- A tuple whose entries are among those of an IT-tuple is an IT-tuple. -/
lemma IsITTuple.comp [Finite κ] {x : ι → X} (h : IsITTuple G x) (e : κ → ι) :
    IsITTuple G (fun i => x (e i)) := by
  intro U hU
  obtain ⟨V, hV, hVU⟩ := exists_nhds_reindex e hU
  obtain ⟨J, hJ, hJ'⟩ := h V hV
  exact ⟨J, hJ, hJ'.reindex e hVU⟩

/-- A tuple whose entries are among those of an IN-tuple is an IN-tuple. -/
lemma IsINTuple.comp [Finite κ] {x : ι → X} (h : IsINTuple G x) (e : κ → ι) :
    IsINTuple G (fun i => x (e i)) := by
  intro U hU m
  obtain ⟨V, hV, hVU⟩ := exists_nhds_reindex e hU
  obtain ⟨J, hJ, hJ'⟩ := h V hV m
  exact ⟨J, hJ, hJ'.reindex e hVU⟩

/-- IT-tuples are IN-tuples. -/
lemma IsITTuple.isINTuple {x : ι → X} (h : IsITTuple G x) : IsINTuple G x := by
  intro U hU m
  obtain ⟨J, hJ, hJ'⟩ := h U hU
  obtain ⟨S, hS, hc⟩ := hJ.exists_subset_card_eq m
  exact ⟨S, hc.ge, hJ'.mono hS⟩

/-- IE-tuples of actions of infinite groups are IN-tuples. -/
lemma IsIETuple.isINTuple [Infinite G] {x : ι → X} (h : IsIETuple G x) : IsINTuple G x := by
  intro U hU m
  obtain ⟨q, hq, hF⟩ := h U hU
  obtain ⟨N, hN⟩ := exists_nat_gt ((m : ℝ) / q)
  obtain ⟨F, hFc⟩ := Infinite.exists_subset_card_eq G (N + 1)
  obtain ⟨J, -, hJ, hc⟩ := hF F (Finset.card_pos.1 (by omega))
  refine ⟨J, ?_, hJ⟩
  rw [div_lt_iff₀ hq] at hN
  rw [hFc] at hc
  push_cast at hc
  have : (m : ℝ) ≤ J.card := by nlinarith
  exact_mod_cast this

end Basic

/-- **Lemma 1 of the written proof.** If arbitrarily long intervals of `K` integers contain
independence sets with at least `d * K` elements, then every nonempty finite set `F` of integers
contains an independence set with at least `d * |F|` elements. -/
theorem hasPositiveIndependenceDensity_of_intervals {X ι : Type*} [AddAction ℤ X] {U : ι → Set X}
    {d : ℝ} (hd : 0 < d)
    (h : ∀ K₀ : ℕ, ∃ K : ℕ, K₀ ≤ K ∧ ∃ a : ℤ, ∃ J : Finset ℤ, J ⊆ Finset.Ico a (a + K) ∧
      IsIndependenceSet U (J : Set ℤ) ∧ d * K ≤ J.card) :
    HasPositiveIndependenceDensity ℤ U := by
  classical
  refine ⟨d, hd, fun F hF => ?_⟩
  by_contra hcon
  push Not at hcon
  -- the largest size of an independence set in `F`
  let S : Finset (Finset ℤ) := F.powerset.filter fun J : Finset ℤ => IsIndependenceSet U (J : Set ℤ)
  have hS : S.Nonempty := ⟨∅, by simp [S, isIndependenceSet_empty]⟩
  obtain ⟨J₀, hJ₀, hmax⟩ := S.exists_max_image Finset.card hS
  simp only [S, Finset.mem_filter, Finset.mem_powerset, and_imp] at hJ₀ hmax
  have h0 := hcon J₀ hJ₀.1 hJ₀.2
  set m₀ : ℝ := ((J₀.card : ℕ) : ℝ) with hm₀
  set R : ℕ := F.sup Int.natAbs with hR
  obtain ⟨K₀, hK₀⟩ := exists_nat_gt (2 * R * m₀ / (d * F.card - m₀))
  obtain ⟨K, hK, a, J, hJa, hJ, hc⟩ := h K₀
  have hpos : 0 < d * F.card - m₀ := by linarith
  -- double counting
  set I : Finset ℤ := Finset.Ico (a - R) (a + K + R) with hI
  have hcount : ∑ g ∈ I, (F.filter fun f => f + g ∈ J).card = F.card * J.card := by
    calc ∑ g ∈ I, (F.filter fun f => f + g ∈ J).card
        = ∑ f ∈ F, (I.filter fun g => f + g ∈ J).card := by
          simp only [Finset.card_filter]
          exact Finset.sum_comm
      _ = ∑ _f ∈ F, J.card := by
          refine Finset.sum_congr rfl fun f hf => ?_
          have hfR : f.natAbs ≤ R := Finset.le_sup (f := Int.natAbs) hf
          refine Finset.card_bij (fun g _ => f + g) (fun g hg => (Finset.mem_filter.1 hg).2)
            (fun g _ g' _ hgg => by simpa using hgg) fun j hj => ?_
          have := Finset.mem_Ico.1 (hJa hj)
          refine ⟨j - f, Finset.mem_filter.2 ⟨Finset.mem_Ico.2 ⟨by omega, by omega⟩, by simpa⟩,
            by simp⟩
      _ = F.card * J.card := by simp
  have hle : ∀ g ∈ I, (F.filter fun f => f + g ∈ J).card ≤ J₀.card := by
    intro g _
    refine hmax _ (Finset.filter_subset _ _) (hJ.translate g fun s hs => ?_)
    exact (Finset.mem_filter.1 (Finset.mem_coe.1 hs)).2
  have hsum := Finset.sum_le_card_nsmul I _ _ hle
  have hIc : I.card = K + 2 * R := by rw [hI, Int.card_Ico]; omega
  rw [hcount, hIc, smul_eq_mul] at hsum
  have hsum' : (F.card : ℝ) * J.card ≤ (K + 2 * R) * m₀ := by
    rw [hm₀]; exact_mod_cast hsum
  rw [div_lt_iff₀ hpos] at hK₀
  have hKK : (K₀ : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : (F.card : ℝ) * (d * K) ≤ F.card * J.card :=
    mul_le_mul_of_nonneg_left hc (by positivity)
  have h2 : (K₀ : ℝ) * (d * F.card - m₀) ≤ K * (d * F.card - m₀) :=
    mul_le_mul_of_nonneg_right hKK hpos.le
  nlinarith

end IndependentPairsMinimal
