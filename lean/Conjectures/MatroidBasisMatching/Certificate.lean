import Conjectures.MatroidBasisMatching.Basic
import Conjectures.MatroidBasisMatching.Union
import Mathlib.Combinatorics.Matroid.IndepAxioms

/-!
# The matroid union certificate and threshold matroids

`rainbow_certificate` and `ordinary_certificate` put basis families without a (rainbow) matching
inside threshold families.  `exists_threshold_matroid` realizes each feasible threshold family as
the full basis family of a matroid, which gives the exact optimum of monotone objectives.
-/

namespace MatroidBasisMatching

open Finset

section Matroids

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Matroids given by an independence predicate on finsets whose largest independent sets have
`r` elements. -/
lemma exists_matroid_of_indep (P : Finset V → Prop) (r : ℕ) (h0 : P ∅)
    (hsub : ∀ ⦃I J⦄, P J → I ⊆ J → P I)
    (haug : ∀ ⦃I J⦄, P I → P J → #I < #J → ∃ e ∈ J, e ∉ I ∧ P (insert e I))
    (hle : ∀ I, P I → #I ≤ r) (hex : ∃ I, P I ∧ #I = r) :
    ∃ M : Matroid V, M.E = Set.univ ∧ M.eRank = r ∧
      ∀ B : Finset V, B ∈ basisFamily M ↔ P B ∧ #B = r := by
  classical
  let N := IndepMatroid.ofFinset (Set.univ : Set V) P h0 hsub haug (fun _ _ => Set.subset_univ _)
  have hN : ∀ I : Finset V, N.matroid.Indep (I : Set V) ↔ P I := fun I =>
    IndepMatroid.ofFinset_indep (Set.univ : Set V) P h0 hsub haug (fun _ _ => Set.subset_univ _)
  have hrank : N.matroid.eRank = r := by
    apply le_antisymm
    · obtain ⟨B, hB⟩ := N.matroid.exists_isBase
      have h := hB.indep
      rw [← hB.encard_eq_eRank, ← Set.coe_toFinset B, Set.encard_coe_eq_coe_finsetCard]
      rw [← Set.coe_toFinset B, hN] at h
      exact_mod_cast hle _ h
    · obtain ⟨I, hI, hr⟩ := hex
      have := ((hN I).2 hI).encard_le_eRank
      rwa [Set.encard_coe_eq_coe_finsetCard, hr] at this
  refine ⟨N.matroid, rfl, hrank, fun B => ⟨fun hB => ⟨?_, basis_card hrank hB⟩, ?_⟩⟩
  · exact (hN B).1 (mem_basisFamily.1 hB).indep
  · rintro ⟨hB, hr⟩
    rw [mem_basisFamily]
    apply ((hN B).2 hB).isBase_of_eRk_ge (Set.toFinite _)
    rw [((hN B).2 hB).eRk_eq_encard, hrank, Set.encard_coe_eq_coe_finsetCard, hr]

omit [DecidableEq V] in
lemma basisFamily_nonempty (M : Matroid V) : (basisFamily M).Nonempty := by
  classical
  obtain ⟨B, hB⟩ := M.exists_isBase
  exact ⟨B.toFinset, by rw [mem_basisFamily, Set.coe_toFinset]; exact hB⟩

/-- Every feasible threshold family is the full basis family of a matroid on `V`. -/
theorem exists_threshold_matroid (U : Finset V) (r t : ℕ) (htr : t ≤ r) (htU : t ≤ #U)
    (hn : r - t + #U ≤ Fintype.card V) :
    ∃ M : Matroid V, M.E = Set.univ ∧ M.eRank = r ∧ basisFamily M = Thr r t U := by
  have key := fun I : Finset V => card_inter_add_card_sdiff I U
  obtain ⟨M, h1, h2, h3⟩ := exists_matroid_of_indep (V := V)
    (fun I => #I ≤ r ∧ #(I \ U) ≤ r - t) r (by simp)
    (fun I J hJ hIJ => ⟨(card_le_card hIJ).trans hJ.1,
      (card_le_card (sdiff_subset_sdiff hIJ subset_rfl)).trans hJ.2⟩)
    (by
      rintro I J ⟨hI, hI'⟩ ⟨hJ, hJ'⟩ hlt
      by_cases hc : #(I \ U) < r - t
      · obtain ⟨e, he, heI⟩ := exists_mem_notMem_of_card_lt_card hlt
        refine ⟨e, he, heI, by rw [card_insert_of_notMem heI]; omega, ?_⟩
        refine (card_le_card (show insert e I \ U ⊆ insert e (I \ U) by
          intro x; simp only [mem_sdiff, mem_insert]; tauto)).trans ?_
        exact (card_insert_le _ _).trans hc
      · have a := key I
        have b := key J
        obtain ⟨e, he, heI⟩ := exists_mem_notMem_of_card_lt_card
          (show #(I ∩ U) < #(J ∩ U) by omega)
        rw [mem_inter] at he heI
        have heI' : e ∉ I := fun h => heI ⟨h, he.2⟩
        refine ⟨e, he.1, heI', by rw [card_insert_of_notMem heI']; omega, ?_⟩
        rw [insert_sdiff_of_mem _ he.2]; exact hI')
    (fun I h => h.1)
    (by
      obtain ⟨P, hP, hPc⟩ := exists_subset_card_eq htU
      obtain ⟨Q, hQ, hQc⟩ := exists_subset_card_eq (s := Uᶜ) (n := r - t)
        (by rw [card_compl]; omega)
      have hd : Disjoint P Q := disjoint_compl_right.mono hP hQ
      have hc : #(P ∪ Q) = r := by rw [card_union_of_disjoint hd]; omega
      refine ⟨P ∪ Q, ⟨hc.le, ?_⟩, hc⟩
      rw [← hQc]
      refine card_le_card fun x hx => ?_
      rw [mem_sdiff, mem_union] at hx
      exact hx.1.resolve_left fun h => hx.2 (hP h))
  refine ⟨M, h1, h2, ?_⟩
  ext B
  rw [h3, mem_Thr]
  have := key B
  constructor
  · rintro ⟨⟨_, _⟩, _⟩; constructor <;> omega
  · rintro ⟨_, _⟩; refine ⟨⟨?_, ?_⟩, ?_⟩ <;> omega

omit [DecidableEq V] in
/-- The deficient set supplied by the matroid union theorem, with natural-number ranks. -/
lemma exists_deficient {ι : Type*} [Fintype ι] (M : ι → Matroid V) (r : ι → ℕ)
    (hr : ∀ i, (M i).eRank = r i) (hno : ¬ HasRainbow fun i => basisFamily (M i)) :
    ∃ (X : Finset V) (ρ : ι → ℕ), (∀ i, (M i).eRk ((X : Set V)ᶜ) = ρ i) ∧
      #X + ∑ i, ρ i < ∑ i, r i := by
  classical
  rcases exists_disjoint_bases_or_deficient M r hr with ⟨B, hB, hd⟩ | ⟨X, hX⟩
  · refine absurd ⟨fun i => (B i).toFinset, fun i => ?_, fun i j hij => ?_⟩ hno
    · rw [mem_basisFamily, Set.coe_toFinset]; exact hB i
    · beta_reduce
      rw [Set.disjoint_toFinset]; exact hd hij
  · choose ρ hρ using fun i => exists_rk (M i) X
    refine ⟨Xᶜ.toFinset, ρ, fun i => by rw [Set.coe_toFinset, compl_compl, hρ], ?_⟩
    rw [Finset.sum_congr rfl fun i _ => hρ i, Set.ncard_eq_toFinset_card'] at hX
    exact_mod_cast hX

lemma basis_inter_card {M : Matroid V} {r ρ : ℕ} {X B : Finset V} (hM : M.eRank = r)
    (hρ : M.eRk ((X : Set V)ᶜ) = ρ) (hB : B ∈ basisFamily M) : r - ρ ≤ #(B ∩ X) := by
  have h1 := card_inter_add_card_sdiff B X
  rw [basis_card hM hB] at h1
  have h2 := ((mem_basisFamily.1 hB).indep.subset (coe_subset.2 (sdiff_subset (s := B) (t := X)))
    ).encard_le_eRk_of_subset (X := (X : Set V)ᶜ) (by intro x hx; simp at hx ⊢; exact hx.2)
  rw [hρ, Set.encard_coe_eq_coe_finsetCard] at h2
  have h3 : #(B \ X) ≤ ρ := by exact_mod_cast h2
  omega

/-- **Rainbow certificate.**  Basis families of matroids of ranks `r i` on `n ≥ ∑ r i - 1` elements
without pairwise disjoint representatives lie in threshold families with a common core of
size `∑ t i - 1`. -/
theorem rainbow_certificate {ι : Type*} [Fintype ι] (M : ι → Matroid V) (r : ι → ℕ)
    (hr : ∀ i, (M i).eRank = r i) (hn : ∑ i, r i ≤ Fintype.card V + 1)
    (hno : ¬ HasRainbow fun i => basisFamily (M i)) :
    ∃ (U : Finset V) (t : ι → ℕ), (∀ i, t i ≤ r i) ∧ (∀ i, t i ≤ #U) ∧ #U + 1 = ∑ i, t i ∧
      ∀ i, basisFamily (M i) ⊆ Thr (r i) (t i) U := by
  obtain ⟨X, ρ, hρ, hX⟩ := exists_deficient M r hr hno
  have hρr : ∀ i, ρ i ≤ r i := fun i => by
    have := (M i).eRk_le_eRank ((X : Set V)ᶜ)
    rw [hρ, hr] at this; exact_mod_cast this
  have hs : ∑ i, (r i - ρ i) + ∑ i, ρ i = ∑ i, r i := by
    rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (hρr i)
  obtain ⟨U, hXU, -, hU⟩ := exists_subsuperset_card_eq (subset_univ X)
    (show #X ≤ ∑ i, (r i - ρ i) - 1 by omega)
    (by rw [card_univ]; omega)
  have hb : ∀ i, basisFamily (M i) ⊆ Thr (r i) (r i - ρ i) X := fun i B hB =>
    mem_Thr.2 ⟨basis_card (hr i) hB, basis_inter_card (hr i) (hρ i) hB⟩
  refine ⟨U, fun i => r i - ρ i, fun i => Nat.sub_le _ _, fun i => ?_, by beta_reduce; omega,
    fun i => (hb i).trans (Thr_mono_core hXU)⟩
  obtain ⟨B, hB⟩ := basisFamily_nonempty (M i)
  exact ((mem_Thr.1 (hb i hB)).2.trans (card_le_card inter_subset_right)).trans
    (card_le_card hXU)

/-- **Ordinary certificate.**  The bases of a rank-`r` matroid without `p` disjoint bases lie in
a threshold family with core size `p * t - 1`, `1 ≤ t ≤ r`. -/
theorem ordinary_certificate (M : Matroid V) {p r : ℕ} (hr : M.eRank = r)
    (hn : p * r ≤ Fintype.card V + 1) (hno : ¬ HasMatching (basisFamily M) p) :
    ∃ (U : Finset V) (t : ℕ), 1 ≤ t ∧ t ≤ r ∧ #U = p * t - 1 ∧ 1 ≤ p ∧
      basisFamily M ⊆ Thr r t U := by
  obtain ⟨X, ρ, hρ, hX⟩ := exists_deficient (fun _ : Fin p => M) (fun _ => r) (fun _ => hr) hno
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hX
  have hp : 1 ≤ p := by
    rcases Nat.eq_zero_or_pos p with rfl | h
    · simp at hX
    · exact h
  have hρ0 := hρ ⟨0, hp⟩
  have hρc : ∀ i, ρ i = ρ ⟨0, hp⟩ := fun i => by
    have := (hρ i).symm.trans hρ0; exact_mod_cast this
  generalize ρ ⟨0, hp⟩ = ρ₀ at *
  rw [sum_congr rfl fun i _ => hρc i] at hX
  simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul] at hX
  have hlt : ρ₀ < r := by
    by_contra h
    have := Nat.mul_le_mul_left p (not_lt.1 h)
    omega
  have hsub : p * (r - ρ₀) + p * ρ₀ = p * r := by rw [← Nat.mul_add]; congr 1; omega
  obtain ⟨U, hXU, -, hU⟩ := exists_subsuperset_card_eq (subset_univ X)
    (show #X ≤ p * (r - ρ₀) - 1 by omega) (by rw [card_univ]; omega)
  exact ⟨U, r - ρ₀, by omega, by omega, hU, hp, fun B hB => Thr_mono_core hXU
    (mem_Thr.2 ⟨basis_card hr hB, basis_inter_card hr hρ0 hB⟩)⟩

/-- **Converse.**  Every feasible tuple is realized by matroids whose basis families are the
displayed threshold families, and these have no pairwise disjoint representatives. -/
theorem feasible_realized {ι : Type*} [Fintype ι] (r t : ι → ℕ) (U : Finset V)
    (hn : ∑ i, r i ≤ Fintype.card V + 1) (htr : ∀ i, t i ≤ r i) (htU : ∀ i, t i ≤ #U)
    (hU : #U + 1 = ∑ i, t i) :
    ∃ M : ι → Matroid V, (∀ i, (M i).E = Set.univ ∧ (M i).eRank = r i ∧
      basisFamily (M i) = Thr (r i) (t i) U) ∧ ¬ HasRainbow fun i => basisFamily (M i) := by
  have hi : ∀ i, r i - t i + #U ≤ Fintype.card V := fun i => by
    have h1 : ∑ i, (r i - t i) + ∑ i, t i = ∑ i, r i := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun i _ => Nat.sub_add_cancel (htr i)
    have h2 := single_le_sum (fun i _ => Nat.zero_le (r i - t i)) (mem_univ i)
    omega
  choose M hE hR hB using fun i => exists_threshold_matroid U (r i) (t i) (htr i) (htU i) (hi i)
  refine ⟨M, fun i => ⟨hE i, hR i, hB i⟩, fun h => ?_⟩
  have : HasRainbow fun i => Thr (r i) (t i) U := by
    simpa only [hB] using h
  have := this.sum_le
  omega

end Matroids

/-- Feasible threshold tuples for ranks `r`: `m = ∑ t i - 1 ≥ 0`, `t i ≤ r i` and `t i ≤ m`. -/
def Feasible {ι : Type*} [Fintype ι] (r t : ι → ℕ) : Prop :=
  1 ≤ ∑ i, t i ∧ (∀ i, t i ≤ r i) ∧ ∀ i, t i ≤ ∑ i, t i - 1

/-- The size vectors of tuples of basis families of matroids of ranks `r i` on `V` that have no
pairwise disjoint representatives. -/
def rainbowFreeCounts (V : Type*) [Fintype V] {ι : Type*} (r : ι → ℕ) : Set (ι → ℕ) :=
  {x | ∃ M : ι → Matroid V, (∀ i, (M i).E = Set.univ ∧ (M i).eRank = r i) ∧
    (¬ HasRainbow fun i => basisFamily (M i)) ∧ ∀ i, x i = #(basisFamily (M i))}

/-- The size vectors `B_i(t)` of the feasible threshold tuples. -/
def feasibleCounts (n : ℕ) {ι : Type*} [Fintype ι] (r : ι → ℕ) : Set (ι → ℕ) :=
  {x | ∃ t, Feasible r t ∧ ∀ i, x i = thrCount n (∑ i, t i - 1) (r i) (t i)}

section Optimum

variable {V : Type*} [Fintype V] {ι : Type*} [Fintype ι]

theorem feasibleCounts_subset (r : ι → ℕ) (hn : ∑ i, r i ≤ Fintype.card V + 1) :
    feasibleCounts (Fintype.card V) r ⊆ rainbowFreeCounts V r := by
  classical
  rintro x ⟨t, ⟨h1, h2, h3⟩, hx⟩
  have hs : ∑ i, t i ≤ ∑ i, r i := sum_le_sum fun i _ => h2 i
  obtain ⟨U, -, hU⟩ := exists_subset_card_eq (s := (univ : Finset V)) (n := ∑ i, t i - 1)
    (by rw [card_univ]; omega)
  obtain ⟨M, hM, hno⟩ := feasible_realized r t U hn h2 (by rwa [hU]) (by omega)
  refine ⟨M, fun i => ⟨(hM i).1, (hM i).2.1⟩, hno, fun i => ?_⟩
  rw [(hM i).2.2, card_Thr, hU, hx]

theorem rainbowFree_dominated (r : ι → ℕ) (hn : ∑ i, r i ≤ Fintype.card V + 1)
    {x : ι → ℕ} (hx : x ∈ rainbowFreeCounts V r) :
    ∃ y ∈ feasibleCounts (Fintype.card V) r, x ≤ y := by
  classical
  obtain ⟨M, hM, hno, hx⟩ := hx
  obtain ⟨U, t, h1, h2, h3, h4⟩ := rainbow_certificate M r (fun i => (hM i).2) hn hno
  have hU : ∑ i, t i - 1 = #U := by omega
  refine ⟨_, ⟨t, ⟨by omega, h1, by rwa [hU]⟩, fun i => rfl⟩, fun i => ?_⟩
  rw [hx, hU, ← card_Thr]
  exact card_le_card (h4 i)

/-- **Exact optimum of every coordinatewise nondecreasing objective** of the basis counts:
the matroid problem and the finite list of feasible threshold tuples have the same maximum. -/
theorem monotone_objective_optimum {α : Type*} [Preorder α] (Φ : (ι → ℕ) → α) (hΦ : Monotone Φ)
    (r : ι → ℕ) (hn : ∑ i, r i ≤ Fintype.card V + 1) (a : α) :
    IsLUB (Φ '' rainbowFreeCounts V r) a ↔ IsLUB (Φ '' feasibleCounts (Fintype.card V) r) a := by
  have : upperBounds (Φ '' rainbowFreeCounts V r) =
      upperBounds (Φ '' feasibleCounts (Fintype.card V) r) := by
    ext b
    constructor
    · rintro h _ ⟨x, hx, rfl⟩; exact h ⟨x, feasibleCounts_subset r hn hx, rfl⟩
    · rintro h _ ⟨x, hx, rfl⟩
      obtain ⟨y, hy, hxy⟩ := rainbowFree_dominated r hn hx
      exact (hΦ hxy).trans (h ⟨y, hy, rfl⟩)
  rw [IsLUB, IsLUB, this]

/-- For a linearly ordered objective the maximum is attained at a feasible threshold tuple. -/
theorem monotone_objective_attained {α : Type*} [LinearOrder α] (Φ : (ι → ℕ) → α)
    (hΦ : Monotone Φ) (r : ι → ℕ) (hn : ∑ i, r i ≤ Fintype.card V + 1)
    (hne : (rainbowFreeCounts V r).Nonempty) :
    ∃ y ∈ feasibleCounts (Fintype.card V) r, IsGreatest (Φ '' rainbowFreeCounts V r) (Φ y) := by
  classical
  have hfin : (feasibleCounts (Fintype.card V) r).Finite := by
    refine ((Fintype.piFinset fun i => range (r i + 1)).finite_toSet.image
      fun t i => thrCount (Fintype.card V) (∑ i, t i - 1) (r i) (t i)).subset ?_
    rintro x ⟨t, ht, hx⟩
    exact ⟨t, by simpa [Nat.lt_succ_iff] using ht.2.1, by ext i; rw [hx]⟩
  obtain ⟨x₀, hx₀⟩ := hne
  obtain ⟨y₀, hy₀, -⟩ := rainbowFree_dominated r hn hx₀
  obtain ⟨y, hy, hmax⟩ := Finset.exists_max_image hfin.toFinset Φ
    ⟨y₀, hfin.mem_toFinset.2 hy₀⟩
  simp only [Set.Finite.mem_toFinset] at hy hmax
  refine ⟨y, hy, ⟨y, feasibleCounts_subset r hn hy, rfl⟩, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨z, hz, hxz⟩ := rainbowFree_dominated r hn hx
  exact (hΦ hxz).trans (hmax z hz)

end Optimum

end MatroidBasisMatching
