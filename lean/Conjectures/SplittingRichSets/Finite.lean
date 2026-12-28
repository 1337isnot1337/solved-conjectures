import Conjectures.SplittingRichSets.Optimum
import Mathlib.Data.Set.Card

/-!
# Semigroups with a finite thick set

When `μ` is finite the semigroup has a finite ideal `K` that is a group, and the CR sets are exactly
the sets that meet `K` (Section 5).
-/

open Cardinal Set

universe u

namespace SplittingRichSets

variable {S : Type u} [AddCommSemigroup S]

/-- `K` is an ideal of the semigroup and a group under its addition. -/
structure IsGroupIdeal (K : Set S) : Prop where
  add_mem : ∀ s, ∀ x ∈ K, s + x ∈ K
  exists_zero : ∃ e ∈ K, (∀ x ∈ K, e + x = x) ∧ ∀ x ∈ K, ∃ y ∈ K, x + y = e

theorem IsGroupIdeal.exists_add_eq {K : Set S} (hK : IsGroupIdeal K) {x z : S} (hx : x ∈ K)
    (hz : z ∈ K) : ∃ y, x + y = z := by
  obtain ⟨e, -, h1, h2⟩ := hK.exists_zero
  obtain ⟨y, -, hy⟩ := h2 x hx
  exact ⟨y + z, by rw [← add_assoc, hy, h1 z hz]⟩

/-- If `μ` is finite, there is a finite ideal that is a group. -/
theorem exists_finite_groupIdeal [Nonempty S] (hμ : thickNumber S < ℵ₀) :
    ∃ K : Set S, K.Finite ∧ IsGroupIdeal K := by
  obtain ⟨T, hT, hc⟩ := SplittingRichSets.exists_thick S
  have hTf : T.Finite := lt_aleph0_iff_set_finite.1 (hc ▸ hμ)
  obtain ⟨w, hw⟩ := hT.covers.exists_finite_range (hTf.prod hTf)
  let p : Set S → Prop := fun K : Set S => K.Finite ∧ K.Nonempty ∧ ∀ s, ∀ x ∈ K, s + x ∈ K
  have hex : ∃ n, ∃ K, p K ∧ K.ncard = n := ⟨_, range (w + ·), ⟨hw, range_nonempty _, by
    rintro s _ ⟨x, rfl⟩; exact ⟨s + x, add_left_comm w s x⟩⟩, rfl⟩
  classical
  obtain ⟨K, ⟨hKf, hKn, hK⟩, hcard⟩ := Nat.find_spec hex
  have hmin : ∀ x ∈ K, (x + ·) '' K = K := fun x hx => by
    refine Set.eq_of_subset_of_ncard_le ?_ ?_ hKf
    · rintro _ ⟨y, hy, rfl⟩
      exact hK x y hy
    · rw [hcard]
      refine Nat.find_min' hex ⟨_, ⟨hKf.image _, hKn.image _, ?_⟩, rfl⟩
      rintro s _ ⟨y, hy, rfl⟩
      exact ⟨s + y, hK s y hy, add_left_comm x s y⟩
  refine ⟨K, hKf, hK, ?_⟩
  obtain ⟨x, hx⟩ := hKn
  obtain ⟨e, he, hxe⟩ : x ∈ (x + ·) '' K := (hmin x hx).symm ▸ hx
  have hxe : x + e = x := hxe
  refine ⟨e, he, fun y hy => ?_, fun y hy => ?_⟩
  · obtain ⟨z, -, rfl⟩ : y ∈ (x + ·) '' K := (hmin x hx).symm ▸ hy
    beta_reduce
    rw [← add_assoc, add_comm e x, hxe]
  · have : e ∈ (y + ·) '' K := (hmin y hy).symm ▸ he
    exact this

theorem exists_pair_eq {G : Type*} [Fintype G] {R : ℕ} (hR : Fintype.card G ≤ R)
    (p : ℕ → G) : ∃ i j, i < j ∧ j ≤ R ∧ p i = p j := by
  obtain ⟨i, j, hij, h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun i : Fin (R + 1) => p i)
    (by simpa using hR)
  rcases lt_or_gt_of_ne hij with h1 | h1
  · exact ⟨i, j, h1, by omega, h⟩
  · exact ⟨j, i, h1, by omega, h.symm⟩

/-- The rows with indices in `[i, j)`. -/
def interval {R : ℕ} (i j : ℕ) : Finset (Fin R) :=
  Finset.univ.filter fun t => i ≤ t.val ∧ t.val < j

theorem interval_nonempty {R i j : ℕ} (hij : i < j) (hj : j ≤ R) :
    (interval i j : Finset (Fin R)).Nonempty :=
  ⟨⟨i, by omega⟩, by simp [interval, hij]⟩

theorem interval_split {R i j : ℕ} (hij : i ≤ j) :
    (interval 0 j : Finset (Fin R)) = interval 0 i ∪ interval i j ∧
      Disjoint (interval 0 i : Finset (Fin R)) (interval i j) := by
  constructor
  · ext t
    simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    omega
  · rw [Finset.disjoint_left]
    intro t
    simp only [interval, Finset.mem_filter, Finset.mem_univ, true_and]
    omega

theorem shiftSum_interval {R : ℕ} (a : S) (f : Fin R → S) {i j : ℕ} (hij : i ≤ j) :
    shiftSum a f (interval 0 j) = shiftSum (shiftSum a f (interval 0 i)) f (interval i j) := by
  rw [(interval_split hij).1, shiftSum_union _ _ (interval_split hij).2]

theorem shiftSum_mem {K : Set S} (hK : ∀ s, ∀ x ∈ K, s + x ∈ K) {ρ : Type*} {a : S} (ha : a ∈ K)
    (f : ρ → S) (H : Finset ρ) : shiftSum a f H ∈ K := by
  classical
  induction H using Finset.induction_on with
  | empty => simpa [shiftSum] using ha
  | insert t H ht ih =>
    rw [shiftSum_insert _ _ ht]
    exact hK _ _ ih

theorem IsGroupIdeal.isCR_singleton {K : Set S} (hK : IsGroupIdeal K) (hf : K.Finite) {z : S}
    (hz : z ∈ K) : IsCR ({z} : Set S) := fun k hk => by
  classical
  have := hf.fintype
  have : Nonempty (Fin k → K) := ⟨fun _ => ⟨z, hz⟩⟩
  refine ⟨Fintype.card (Fin k → K), Fintype.card_pos, fun x => ?_⟩
  obtain ⟨i, j, hij, hj, h⟩ := exists_pair_eq le_rfl fun n => fun c : Fin k =>
    (⟨shiftSum z (fun t : Fin (Fintype.card (Fin k → K)) => x t c) (interval 0 n),
      shiftSum_mem hK.add_mem hz _ _⟩ : K)
  refine ⟨z, interval i j, interval_nonempty hij hj, fun c => ?_⟩
  have h1 : shiftSum z (fun t => x t c) (interval 0 i) =
      shiftSum z (fun t => x t c) (interval 0 j) := congrArg Subtype.val (congrFun h c)
  rw [shiftSum_interval z _ hij.le] at h1
  obtain ⟨y, hy⟩ := hK.exists_add_eq (shiftSum_mem hK.add_mem hz (fun t => x t c) (interval 0 i)) hz
  rw [mem_singleton_iff]
  conv_lhs => rw [← hy, add_comm, shiftSum_shift, ← h1, add_comm, hy]

/-- For finite `μ` the CR sets are the sets that meet the finite group ideal. -/
theorem IsGroupIdeal.isCR_iff {K : Set S} (hK : IsGroupIdeal K) (hf : K.Finite) {A : Set S} :
    IsCR A ↔ (A ∩ K).Nonempty := by
  constructor
  · intro h
    obtain ⟨e, he, -⟩ := hK.exists_zero
    obtain ⟨R, -, h1⟩ := h 1 le_rfl
    obtain ⟨a, H, ⟨t, ht⟩, h2⟩ := h1 fun _ _ => e
    refine ⟨_, h2 0, ?_⟩
    classical
    rw [← Finset.insert_erase ht, shiftSum_insert _ _ (Finset.notMem_erase t H), add_comm]
    exact hK.add_mem _ _ he
  · rintro ⟨z, hz, hzK⟩
    exact (hK.isCR_singleton hf hzK).mono (singleton_subset_iff.2 hz)

theorem IsGroupIdeal.destructionNumber_eq {K : Set S} (hK : IsGroupIdeal K) (hf : K.Finite)
    (A : Set S) : destructionNumber A = #(A ∩ K : Set S) := by
  have key : ∀ B : Set S, ¬ IsCR (A \ B) ↔ A ∩ K ⊆ B := fun B => by
    rw [hK.isCR_iff hf, not_nonempty_iff_eq_empty, eq_empty_iff_forall_notMem]
    exact ⟨fun h x hx => by_contra fun hB => h x ⟨⟨hx.1, hB⟩, hx.2⟩,
      fun h x hx => hx.1.2 (h ⟨hx.1.1, hx.2⟩)⟩
  refine le_antisymm (destructionNumber_le inter_subset_left ((key _).2 subset_rfl)) ?_
  refine le_csInf ⟨_, A, subset_rfl, (key A).2 inter_subset_left, rfl⟩ ?_
  rintro _ ⟨B, -, hB, rfl⟩
  exact mk_le_mk_of_subset ((key B).1 hB)

theorem IsGroupIdeal.exists_family {K : Set S} (hK : IsGroupIdeal K) (hf : K.Finite) (A : Set S) :
    ∃ 𝒟, DisjointFamily IsCR A 𝒟 ∧ #𝒟 = destructionNumber A := by
  rw [hK.destructionNumber_eq hf]
  have := DisjointFamily.of_index (I := (A ∩ K : Set S)) (P := IsCR) (A := A)
    (fun z => {z.1}) (fun z => ⟨singleton_subset_iff.2 z.2.1, hK.isCR_singleton hf z.2.2⟩)
    (fun z => singleton_nonempty _)
    (fun z w h => disjoint_singleton.2 fun h' => h (Subtype.ext h'))
  exact ⟨_, this⟩

theorem exists_adFamily_of_finite [Nonempty S] (hμ : thickNumber S < ℵ₀) {A : Set S}
    (hA : IsCR A) (hi : A.Infinite) {𝒴 : Set (Set S)} (h𝒴 : AlmostDisjointFamily A 𝒴) :
    ∃ 𝒜, AlmostDisjointFamily A 𝒜 ∧ (∀ D ∈ 𝒜, IsCR D) ∧ #𝒜 = #𝒴 := by
  obtain ⟨K, hf, hK⟩ := exists_finite_groupIdeal hμ
  obtain ⟨z, hz, hzK⟩ := (hK.isCR_iff hf).1 hA
  have hA' : ℵ₀ ≤ #A := aleph0_le_mk_iff.2 hi.to_subtype
  obtain ⟨𝒜, a, b, c⟩ := h𝒴.adjoin hA' (singleton_subset_iff.2 hz)
    ((lt_aleph0_iff_set_finite.2 (finite_singleton z)).trans_le hA')
  exact ⟨𝒜, a, fun D hD => (hK.isCR_singleton hf hzK).mono (b D hD), c⟩

end SplittingRichSets
