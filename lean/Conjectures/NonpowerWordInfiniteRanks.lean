import Conjectures.NonpowerWordJoinLaw

/-! Positive thresholds of a summable sequence are attained by only
finitely many entries. This lets us use the posted supremum definition
of ranks without assuming any distinctness of the pieces. -/

namespace FerayNonpower

open Equiv Equiv.Perm Finset Filter Topology MeasureTheory FerayConjugatePowerWord.Mixture
open scoped Classical
noncomputable section

variable {x : RankSpace} {t : ℝ} {s : Finset ℕ}

def levelProfile (x : RankSpace) (t : ℝ) := ∑' i, reaches t (x i)

theorem finite_level (hx : Summable x) (ht : 0 < t) :
    ∃ s : Finset ℕ, ∀ i, i ∈ s ↔ t ≤ x i := by
  obtain ⟨m,hm⟩ := eventually_atTop.mp (hx.tendsto_atTop_zero.eventually (gt_mem_nhds ht))
  refine ⟨(range m).filter fun i => t ≤ x i,fun i => ?_⟩
  rw [mem_filter,mem_range]
  exact and_iff_right_of_imp fun hi => lt_of_not_ge fun h => (hm i h).not_ge hi

theorem level_sum (hs : ∀ i, i ∈ s ↔ t ≤ x i) :
    HasSum (fun i => reaches t (x i)) (s.card : ℝ) := by
  have he : ∀ i ∉ s, reaches t (x i) = 0 :=
    fun i hi => ite_eq_right (mt (hs i).mpr hi)
  have hm : Summable (fun i => reaches t (x i)) := summable_of_ne_finset_zero he
  have h := hm.hasSum
  rw [tsum_eq_sum he,sum_congr rfl (g := fun _ => (1 : ℝ))
    (fun i hi => show reaches t (x i) = 1 from ite_eq_left ((hs i).mp hi)),
    sum_const,nsmul_eq_mul,mul_one] at h
  exact h

def rankWitness (x : RankSpace) (k : ℕ) : Set ℝ :=
  {a : ℝ | 0 ≤ a ∧ ∃ I : Finset ℕ, I.card = k+1 ∧ ∀ i ∈ I, a ≤ x i}

theorem rankWitness_zero (hn : ∀ i, 0 ≤ x i) (k : ℕ) :
    (0 : ℝ) ∈ rankWitness x k :=
  ⟨le_rfl,range (k+1),card_range _,fun i _ => hn i⟩

theorem rankWitness_bound (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (k : ℕ) :
    BddAbove (rankWitness x k) := by
  refine ⟨∑' i, x i,?_⟩
  rintro a ⟨_,I,hI,hi⟩
  obtain ⟨i,h⟩ := card_pos.mp (show 0 < I.card by omega)
  exact (hi i h).trans (hx.le_tsum i (fun j _ => hn j))

theorem rankAt_nonneg (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (k : ℕ) :
    0 ≤ rankAt x k :=
  le_csSup (rankWitness_bound hx hn k) (rankWitness_zero hn k)

theorem level_gap (hx : Summable x) (ht : 0 < t) :
    ∃ a < t, ∀ i, a < x i → t ≤ x i := by
  obtain ⟨s,hs⟩ := finite_level hx (half_pos ht)
  let z := s.filter fun i => x i < t
  by_cases hz : z.Nonempty
  · obtain ⟨j,hj,hmax⟩ := exists_max_image z x hz
    refine ⟨max (t/2) (x j),max_lt (half_lt_self ht) (mem_filter.mp hj).2,?_⟩
    intro i hi
    obtain ⟨hl,hu⟩ := max_lt_iff.mp hi
    exact le_of_not_gt fun h => hu.not_ge (hmax i (mem_filter.mpr ⟨(hs i).mpr hl.le,h⟩))
  refine ⟨t/2,half_lt_self ht,fun i hi => le_of_not_gt fun h =>
    hz ⟨i,mem_filter.mpr ⟨(hs i).mpr hi.le,h⟩⟩⟩

theorem rankAt_level (hx : Summable x) (hn : ∀ i, 0 ≤ x i) (ht : 0 < t)
    (hs : ∀ i, i ∈ s ↔ t ≤ x i) (k : ℕ) : t ≤ rankAt x k ↔ k < s.card := by
  constructor
  · intro h
    obtain ⟨a,ha,he⟩ := level_gap hx ht
    obtain ⟨b,⟨_,I,hI,hi⟩,hb⟩ := exists_lt_of_lt_csSup
      (show (rankWitness x k).Nonempty from ⟨0,rankWitness_zero hn k⟩) (ha.trans_le h)
    have hsub : I ⊆ s := fun i hh => (hs i).mpr (he i (hb.trans_le (hi i hh)))
    have := card_le_card hsub
    omega
  intro h
  obtain ⟨I,hI,hc⟩ := le_card_iff_exists_subset_card.mp (show k+1 ≤ s.card from h)
  exact le_csSup (rankWitness_bound hx hn k) ⟨ht.le,I,hc,fun i hi => (hs i).mp (hI hi)⟩

theorem rankAt_view (hx : Summable x) (hn : ∀ i, 0 ≤ x i) :
    RankView (rankAt x) (levelProfile x) := by
  intro t ht
  obtain ⟨s,hs⟩ := finite_level hx ht
  exact ⟨s.card,(level_sum hs).tsum_eq,rankAt_level hx hn ht hs⟩

end
end FerayNonpower
