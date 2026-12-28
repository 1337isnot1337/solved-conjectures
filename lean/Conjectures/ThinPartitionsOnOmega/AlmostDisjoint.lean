import Mathlib.Data.List.OfFn
import Mathlib.Logic.Equiv.List
import Mathlib.Order.Interval.Set.Nat
import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.SetTheory.Cardinal.Pigeonhole

/-!
# Almost disjoint refinements

Every infinite set of natural numbers contains continuum many infinite, pairwise almost disjoint
subsets (`exists_branches`). Every family of fewer than continuum many infinite sets `R i` has an
almost disjoint refinement: there are infinite sets `A i ⊆ R i` with `A i ∩ A j` finite for `i ≠ j`
(`exists_refinement`). This is Lemma 6.5 of Banakh and Protasov, *Set-Theoretical Problems in
Asymptology*, where it is quoted from the literature.
-/

open Set
open Cardinal hiding univ

namespace ThinPartitionsOnOmega

/-- An almost disjoint family: infinite sets with pairwise finite intersections. -/
def IsAlmostDisjoint (L : Set (Set ℕ)) : Prop :=
  (∀ A ∈ L, A.Infinite) ∧ ∀ A ∈ L, ∀ B ∈ L, A ≠ B → (A ∩ B).Finite

/-- Every infinite set contains infinite, pairwise almost disjoint sets `C x`, one for each
`x : ℕ → Bool`. -/
theorem exists_branches {R : Set ℕ} (hR : R.Infinite) : ∃ C : (ℕ → Bool) → Set ℕ,
    (∀ x, (C x).Infinite ∧ C x ⊆ R) ∧ ∀ x y, x ≠ y → (C x ∩ C y).Finite := by
  let e := hR.natEmbedding
  let p (x : ℕ → Bool) (n : ℕ) : ℕ := e (Encodable.encode (List.ofFn fun i : Fin n => x i))
  have hp : ∀ x y n k, p x n = p y k → n = k ∧ ∀ i < n, x i = y i := by
    intro x y n k h
    have h1 := Encodable.encode_injective (e.injective (Subtype.val_injective h))
    have h2 : n = k := by simpa using congrArg List.length h1
    subst h2
    exact ⟨rfl, fun i hi => congrFun (List.ofFn_injective h1) ⟨i, hi⟩⟩
  refine ⟨fun x => range (p x), fun x => ⟨infinite_range_of_injective fun n k h =>
    (hp x x n k h).1, ?_⟩, fun x y hxy => ?_⟩
  · rintro _ ⟨n, rfl⟩
    exact (e _).2
  · obtain ⟨k, hk⟩ := Function.ne_iff.mp hxy
    refine ((finite_Iic k).image (p x)).subset ?_
    rintro _ ⟨⟨n, rfl⟩, l, h⟩
    obtain ⟨rfl, h'⟩ := hp y x l n h
    exact ⟨l, not_lt.mp fun hkl => hk (h' k hkl).symm, rfl⟩

theorem mk_cantor : #(ℕ → Bool) = 𝔠 := by simp

/-- One step of the construction. Let `L` be an almost disjoint family and `R` an infinite set.
After removing at most one member of `L` one can add a family `N` of more than `κ` sets that all
meet `R` in an infinite set, such that the result is almost disjoint. -/
theorem exists_step {κ : Cardinal.{0}} (hκ : ℵ₀ ≤ κ) (hκc : κ < 𝔠) {L : Set (Set ℕ)}
    (hL : IsAlmostDisjoint L) {R : Set ℕ} (hR : R.Infinite) : ∃ N D : Set (Set ℕ),
      D.Subsingleton ∧ κ < #N ∧ (∀ A ∈ N, (A ∩ R).Infinite) ∧ IsAlmostDisjoint (N ∪ L \ D) := by
  let K := {A | A ∈ L ∧ (A ∩ R).Infinite}
  by_cases hK : κ < #K
  · refine ⟨K, ∅, subsingleton_empty, hK, fun A hA => hA.2, ?_⟩
    rwa [sdiff_empty, union_eq_right.mpr fun A hA => hA.1]
  -- families of subsets of `R`
  have key : ∀ (ι : Type) (C : ι → Set ℕ) (D : Set (Set ℕ)), κ < #ι → (∀ x, (C x).Infinite) →
      (∀ x, C x ⊆ R) → (∀ x y, x ≠ y → (C x ∩ C y).Finite) → D.Subsingleton →
      (∀ x, ∀ A ∈ L, A ∉ D → (C x ∩ A).Finite) → ∃ N D : Set (Set ℕ), D.Subsingleton ∧ κ < #N ∧
        (∀ A ∈ N, (A ∩ R).Infinite) ∧ IsAlmostDisjoint (N ∪ L \ D) := by
    intro ι C D hι h1 h2 h3 hD h4
    have hinj : Function.Injective C := fun x y h => by
      by_contra hne
      have := h3 x y hne
      rw [h, inter_self] at this
      exact h1 y this
    refine ⟨range C, D, hD, by rwa [mk_range_eq C hinj], ?_, ?_, ?_⟩
    · rintro _ ⟨x, rfl⟩
      rw [inter_eq_left.mpr (h2 x)]
      exact h1 x
    · rintro _ (⟨x, rfl⟩ | h)
      · exact h1 x
      · exact hL.1 _ h.1
    · rintro _ (⟨x, rfl⟩ | h) _ (⟨y, rfl⟩ | h') hne
      · exact h3 x y fun h => hne (h ▸ rfl)
      · exact h4 x _ h'.1 h'.2
      · rw [inter_comm]; exact h4 y _ h.1 h.2
      · exact hL.2 _ h.1 _ h'.1 hne
  obtain ⟨C, hC, hCd⟩ := exists_branches hR
  by_cases h : ∃ x, ∀ A ∈ K, (C x ∩ A).Finite
  · obtain ⟨x, hx⟩ := h
    obtain ⟨C', hC', hCd'⟩ := exists_branches (hC x).1
    refine key _ C' ∅ (mk_cantor.symm ▸ hκc) (fun y => (hC' y).1)
      (fun y => (hC' y).2.trans (hC x).2) hCd' subsingleton_empty fun y A hA _ => ?_
    by_cases hAR : (A ∩ R).Infinite
    · exact (hx A ⟨hA, hAR⟩).subset (inter_subset_inter_left _ (hC' y).2)
    · exact (not_infinite.mp hAR).subset fun z hz => ⟨hz.2, (hC x).2 ((hC' y).2 hz.1)⟩
  · push Not at h
    choose A hA hCA using h
    obtain ⟨B, hB⟩ := infinite_pigeonhole_card (fun x => (⟨A x, hA x⟩ : K)) (Order.succ κ)
      (by rw [mk_cantor]; exact Order.succ_le_of_lt hκc) (hκ.trans (Order.le_succ κ))
      (by rw [(isRegular_succ hκ).cof_ord]; exact (not_lt.mp hK).trans_lt (Order.lt_succ κ))
    refine key _ (fun x : (fun x => (⟨A x, hA x⟩ : K)) ⁻¹' {B} => C x.1 ∩ B.1) {B.1}
      ((Order.lt_succ κ).trans_le hB) (fun x => ?_) (fun x => inter_subset_left.trans (hC _).2)
      (fun x y hxy => (hCd x.1 y.1 fun h => hxy (Subtype.ext h)).subset
        (inter_subset_inter inter_subset_left inter_subset_left))
      subsingleton_singleton fun x A' hA' hne => ?_
    · have : A x.1 = B.1 := congrArg Subtype.val x.2
      exact this ▸ hCA x.1
    · exact (hL.2 _ B.2.1 _ hA' fun h => hne h.symm).subset
        (inter_subset_inter_left _ inter_subset_right)

/-- Definition by well-founded recursion with a choice at every step. -/
theorem exists_recursion {I X : Type*} [LT I] [WellFoundedLT I]
    (P : ∀ i : I, (∀ j, j < i → X) → X → Prop) (h : ∀ i f, ∃ x, P i f x) :
    ∃ g : I → X, ∀ i, P i (fun j _ => g j) (g i) := by
  choose c hc using h
  refine ⟨wellFounded_lt.fix c, fun i => ?_⟩
  rw [WellFounded.fix_eq]
  exact hc i _

/-- **Almost disjoint refinement.** For fewer than continuum many infinite sets `R i` there are
infinite sets `A i ⊆ R i` with pairwise finite intersections. -/
theorem exists_refinement {I : Type} (hI : #I < 𝔠) (R : I → Set ℕ) (hR : ∀ i, (R i).Infinite) :
    ∃ A : I → Set ℕ, (∀ i, (A i).Infinite ∧ A i ⊆ R i) ∧ ∀ i j, i ≠ j → (A i ∩ A j).Finite := by
  let κ := max #I ℵ₀
  have hκ : ℵ₀ ≤ κ := le_max_right _ _
  have hIκ : #I ≤ κ := le_max_left _ _
  have hκc : κ < 𝔠 := max_lt hI aleph0_lt_continuum
  obtain ⟨_, _⟩ := exists_wellFoundedLT I
  -- the families `N i` of new sets and `D i` of removed sets
  let L (i : I) (f : ∀ j, j < i → Set (Set ℕ) × Set (Set ℕ)) : Set (Set ℕ) :=
    {A | (∃ j, ∃ h : j < i, A ∈ (f j h).1) ∧ ∀ j, ∀ h : j < i, A ∉ (f j h).2}
  obtain ⟨g, hg⟩ := exists_recursion (I := I) (fun i f x => x.2.Subsingleton ∧
    (IsAlmostDisjoint (L i f) → κ < #x.1 ∧ (∀ A ∈ x.1, (A ∩ R i).Infinite) ∧
      IsAlmostDisjoint (x.1 ∪ L i f \ x.2))) (fun i f => by
        by_cases h : IsAlmostDisjoint (L i f)
        · obtain ⟨N, D, h1, h2⟩ := exists_step hκ hκc h (hR i)
          exact ⟨(N, D), h1, fun _ => h2⟩
        · exact ⟨(∅, ∅), subsingleton_empty, fun h' => (h h').elim⟩)
  have hAD : ∀ i, IsAlmostDisjoint (L i fun j _ => g j) := by
    refine fun i => wellFounded_lt.induction
      (C := fun i => IsAlmostDisjoint (L i fun j _ => g j)) i fun i ih => ?_
    have hs := fun j hj => ((hg j).2 (ih j hj)).2.2
    have hlt : ∀ A B j k, j < i → A ∈ (g j).1 → B ∈ (g k).1 → k ≤ j →
        (∀ l < i, B ∉ (g l).2) → A ≠ B → (A ∩ B).Finite := by
      intro A B j k hj hA hB hk hB' hne
      refine (hs j hj).2 A (.inl hA) B ?_ hne
      rcases hk.eq_or_lt with rfl | hk
      · exact .inl hB
      · exact .inr ⟨⟨⟨k, hk, hB⟩, fun l hl => hB' l (hl.trans hj)⟩, hB' j hj⟩
    refine ⟨?_, ?_⟩
    · rintro A ⟨⟨j, hj, hA⟩, -⟩
      exact (hs j hj).1 A (.inl hA)
    · rintro A ⟨⟨j, hj, hA⟩, hA'⟩ B ⟨⟨k, hk, hB⟩, hB'⟩ hne
      rcases le_total k j with h | h
      · exact hlt A B j k hj hA hB h hB' hne
      · rw [inter_comm]
        exact hlt B A k j hk hB hA h hA' hne.symm
  have hs := fun i => (hg i).2 (hAD i)
  -- distinct members that are never removed
  obtain ⟨B, hB⟩ := exists_recursion (I := I) (fun i f B => B ∈ (g i).1 ∧ (∀ j, B ∉ (g j).2) ∧
    ∀ j, ∀ h : j < i, B ≠ f j h) (fun i f => by
      by_contra! h
      have hsub : (g i).1 ⊆ (⋃ j, (g j).2) ∪ range fun j : Iio i => f j.1 j.2 := by
        intro B hB
        by_cases h' : ∀ j, B ∉ (g j).2
        · obtain ⟨j, hj, h⟩ := h B hB h'
          exact .inr ⟨⟨j, hj⟩, h.symm⟩
        · push Not at h'
          exact .inl (mem_iUnion.mpr h')
      refine (hs i).1.not_ge ((mk_le_mk_of_subset hsub).trans ((mk_union_le _ _).trans
        (add_le_of_le hκ ?_ ?_)))
      · refine (mk_iUnion_le_sum_mk.trans (sum_le_sum _ (fun _ => 1) fun j => ?_)).trans ?_
        · exact mk_le_one_iff_set_subsingleton.mpr (hg j).1
        · simpa using hIκ
      · exact mk_range_le.trans ((mk_set_le _).trans hIκ))
  have hlt : ∀ i j, j < i → (B i ∩ B j).Finite := fun i j hj =>
    (hs i).2.2.2 _ (.inl (hB i).1) _
      (.inr ⟨⟨⟨j, hj, (hB j).1⟩, fun l _ => (hB j).2.1 l⟩, (hB j).2.1 i⟩) ((hB i).2.2 j hj)
  refine ⟨fun i => B i ∩ R i, fun i => ⟨(hs i).2.1 _ (hB i).1, inter_subset_right⟩,
    fun i j hij => ?_⟩
  refine Finite.subset ?_ (inter_subset_inter inter_subset_left inter_subset_left)
  rcases lt_or_gt_of_ne hij with h | h
  · rw [inter_comm]; exact hlt j i h
  · exact hlt i j h

end ThinPartitionsOnOmega
