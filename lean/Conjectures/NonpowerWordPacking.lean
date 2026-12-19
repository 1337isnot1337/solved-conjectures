import Conjectures.NonpowerWordBlocks

/-! Build the color classes for arbitrary permutations. Group small orbits whole,
and tile every large orbit by consecutive arcs. Only one small bin may remain. -/

namespace FerayNonpower

open Finset Equiv Equiv.Perm
open scoped Classical
noncomputable section

variable {V : Type*} [DecidableEq V] [Finite V] {W : Perm V} {s t : Finset V} {k : ℕ}

omit [DecidableEq V] [Finite V] in
theorem closed_pow (h : ClosedBlock W s) {x : V} (hx : x ∈ s) (i : ℕ) : (W ^ i) x ∈ s := by
  induction i with
  | zero => simpa using hx
  | succ i ih => rw [pow_succ', mul_apply]; exact h _ ih

theorem closed_difference (hs : ClosedBlock W s) (ht : ClosedBlock W t) :
    ClosedBlock W (s \ t) := by
  intro x hx
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hx
  refine mem_sdiff.mpr ⟨hs _ h1,fun he => h2 ?_⟩
  obtain ⟨j,hj⟩ := (sameCycle_apply_left.mpr (SameCycle.refl W x)).exists_nat_pow_eq
  simpa only [hj] using closed_pow ht he j

theorem orbit_block (hs : ClosedBlock W s) {x : V} (hx : x ∈ s) :
    ∃ d : ℕ, 0 < d ∧ (arc W x d).card = d ∧ arc W x d ⊆ s ∧ ClosedBlock W (arc W x d) := by
  let d := Function.minimalPeriod W x
  obtain ⟨j,hj⟩ := (sameCycle_apply_left.mpr (SameCycle.refl W x)).exists_nat_pow_eq
  have hp : Function.IsPeriodicPt W (j+1) x := by
    change (W : V → V)^[j+1] x = x
    rw [← Perm.coe_pow, pow_succ, mul_apply, hj]
  have hd : 0 < d := hp.minimalPeriod_pos (Nat.succ_pos _)
  have he : (W ^ d) x = x := by rw [Perm.coe_pow]; exact Function.iterate_minimalPeriod
  refine ⟨d,hd,?_,?_,?_⟩
  · unfold arc
    rw [card_image_of_injOn, card_range]
    intro i hi l hl hil
    simp only [Perm.coe_pow] at hil
    exact Function.iterate_injOn_Iio_minimalPeriod (f := W) (x := x)
      (show i < d from mem_range.mp hi) (show l < d from mem_range.mp hl) hil
  · intro y hy
    obtain ⟨i,_,rfl⟩ := mem_arc.mp hy
    exact closed_pow hs hx i
  · intro y hy
    obtain ⟨i,hi,rfl⟩ := mem_arc.mp hy
    rw [← mul_apply, ← pow_succ']
    rcases Nat.lt_or_eq_of_le hi with hl|hl
    · exact mem_arc.mpr ⟨i+1,hl,rfl⟩
    · rw [show i + 1 = d from hl,he]
      exact mem_arc.mpr ⟨0,hd,by simp⟩

/-- Select a closed set of minimum size at least k. If larger than 2k it
contains a long cycle, since deleting a shorter one would contradict minimality. -/
theorem extract_blocks (hk : 0 < k) (hs : ClosedBlock W s) (hsize : k ≤ s.card) :
    ∃ t L, t ⊆ s ∧ ClosedBlock W t ∧ k ≤ t.card ∧
      BlockPartition W k t L ∧ L.card * k ≤ t.card := by
  let A := s.powerset.filter fun t => ClosedBlock W t ∧ k ≤ t.card
  have hne : A.Nonempty := ⟨s,mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl s),hs,hsize⟩⟩
  obtain ⟨u,hu,hmin⟩ := exists_min_image A card hne
  obtain ⟨hsu,hc,hu'⟩ := mem_filter.mp hu
  have hus := mem_powerset.mp hsu
  by_cases h : u.card ≤ 2*k
  · refine ⟨u,{u},hus,hc,hu',single_block ⟨h,Or.inl hc⟩,?_⟩
    simpa using hu'
  obtain ⟨x,hx⟩ := card_pos.mp (hk.trans_le hu')
  obtain ⟨d,hd,he,ha,hc'⟩ := orbit_block hc hx
  have hlong : k ≤ d := by
    by_contra! hlt
    have had := card_sdiff_add_card_eq_card ha
    have hmem : u \ arc W x d ∈ A := mem_filter.mpr
      ⟨mem_powerset.mpr (Subset.trans sdiff_subset hus),closed_difference hc hc',by omega⟩
    have h' := hmin _ hmem
    omega
  obtain ⟨L,hL,hcost⟩ := partition_arc hk W x d hlong he
  exact ⟨_,L,ha.trans hus,hc',hlong.trans_eq he.symm,hL,hcost.trans_eq he.symm⟩

/-- At most one bin of size below k, with each other bin paid for by k vertices. -/
theorem partition_closed (hk : 0 < k) (hs : ClosedBlock W s) :
    ∃ L, BlockPartition W k s L ∧ L.card * k ≤ s.card + k := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    by_cases h : k ≤ s.card
    · obtain ⟨t,L,ht,hct,hsize,hL,hcost⟩ := extract_blocks hk hs h
      have he := card_sdiff_add_card_eq_card ht
      have hlt : s \ t ⊂ s := ⟨sdiff_subset,fun h' => by have hcard := card_le_card h'; omega⟩
      obtain ⟨K,hK,hcost'⟩ := ih _ hlt (closed_difference hs hct)
      have hd : Disjoint (s \ t) t := disjoint_left.mpr (fun _ h' => (mem_sdiff.mp h').2)
      have hj := join_blocks hK hL hd
      rw [sdiff_union_of_subset ht] at hj
      refine ⟨_,hj,(Nat.mul_le_mul_right k (card_union_le K L)).trans ?_⟩
      rw [Nat.add_mul]
      omega
    · refine ⟨{s},single_block ⟨by omega,Or.inl hs⟩,?_⟩
      rw [card_singleton,one_mul]
      omega

end
end FerayNonpower
