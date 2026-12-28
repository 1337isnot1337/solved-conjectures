import Conjectures.WreathCycleIndex.Counting
import Mathlib.Order.Antichain
import Mathlib.SetTheory.Cardinal.Embedding

/-!
# The two known cases of Theorem 1

* If every factor is `n`-transitive, the number of orbits on `n`-tuples is the number of
  order-preserving maps from `I` to the partitions of an `n`-set (Praeger, Rowley and Speed).
* If every factor is transitive, the number of orbits on pairs is a sum over the antichains of `I`
  (Bailey, Praeger, Rowley and Speed).
-/

open Equiv Function Cardinal

noncomputable section

namespace WreathCycleIndex

attribute [local instance] Fintype.ofFinite

universe u v w

/-- `G` is `n`-transitive on `X`: there are `n` distinct points, and any `n`-tuple of distinct points can
be moved to any other by an element of `G`. -/
def IsTransitiveOn {X : Type*} (G : Subgroup (Perm X)) (n : ℕ) : Prop :=
  Nonempty (Fin n ↪ X) ∧ ∀ u v : Fin n ↪ X, ∃ g ∈ G, ∀ a, g (u a) = v a

/-- An `n`-transitive group has one orbit on `k`-tuples of distinct points for every `k ≤ n`. -/
theorem IsTransitiveOn.tupleOrbits_eq_one {X : Type*} {G : Subgroup (Perm X)} {n : ℕ}
    (h : IsTransitiveOn G n) {k : ℕ} (hk : k ≤ n) : tupleOrbits G k = 1 := by
  obtain ⟨⟨w⟩, h⟩ := h
  have hext : ∀ u : Fin k ↪ X, ∃ u' : Fin n ↪ X, ∀ a, u' (Fin.castLE hk a) = u a := by
    intro u
    obtain ⟨u', hu⟩ := Fin.Embedding.restrictSurjective_of_le_ENatCard hk
      (by simpa using ENat.card_le_card_of_injective w.injective) u
    exact ⟨u', fun a => DFunLike.congr_fun hu a⟩
  have h1 : ∀ ω ω' : Orb G (Fin k ↪ X), ω = ω' := fun ω ω' => by
    induction ω using Quotient.inductionOn with | _ u => ?_
    induction ω' using Quotient.inductionOn with | _ v => ?_
    obtain ⟨u', hu⟩ := hext u
    obtain ⟨v', hv⟩ := hext v
    obtain ⟨g, hg, hgu⟩ := h u' v'
    exact orb_eq.2 ⟨⟨g, hg⟩, Embedding.ext fun a => by
      change g (u a) = v a
      rw [← hu, ← hv]; exact hgu _⟩
  refine Cardinal.eq_one_iff_unique.2 ⟨⟨h1⟩, ⟨orb G ((Fin.castLEEmb hk).trans w)⟩⟩

section Cases

variable {I : Type u} [PartialOrder I] [Finite I] {X : I → Type w} [∀ i, Nonempty (X i)]
  (G : ∀ i, Subgroup (Perm (X i)))

/-- **The theorem of Praeger, Rowley and Speed.** If every factor is `n`-transitive, the number of orbits
of the generalised wreath product on `n`-tuples is the number of order-preserving maps from `I` to the
partitions of an `n`-set. -/
theorem card_orbits_of_transitive {N : Type v} [Finite N]
    (h : ∀ i, IsTransitiveOn (G i) (Nat.card N)) :
    #(Orb (genWreath G) (N → ∀ i, X i)) = Nat.card (I →o Setoid N) := by
  rw [card_orbits_tuples]
  have : ∀ φ : I →o Setoid N, (∏ i, ∏ B : Quotient (above φ i),
      tupleOrbits (G i) (Nat.card (Blocks φ i B))) = 1 := fun φ =>
    Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun B _ => (h i).tupleOrbits_eq_one
      ((Nat.card_le_card_of_injective _ Subtype.val_injective).trans
        (Nat.card_le_card_of_surjective _ Quotient.mk_surjective))
  rw [Finset.sum_congr rfl fun φ _ => this φ, Finset.sum_const, nsmul_one,
    lift_natCast, Finset.card_univ, Nat.card_eq_fintype_card]

/-! ### Pairs -/

omit [Finite I] in
theorem card_blocks_eq_one {N : Type v} [Finite N] (φ : I →o Setoid N) (i : I)
    (h : above φ i ≤ φ i) (B : Quotient (above φ i)) : Nat.card (Blocks φ i B) = 1 := by
  rw [Nat.card_eq_one_iff_unique]
  constructor
  · constructor
    rintro ⟨b, hb⟩ ⟨b', hb'⟩
    induction b using Quotient.inductionOn with | _ a => ?_
    induction b' using Quotient.inductionOn with | _ a' => ?_
    exact Subtype.ext (Quotient.sound (h (Quotient.exact (hb.trans hb'.symm))))
  · induction B using Quotient.inductionOn with | _ a => ?_
    exact ⟨⟨Quotient.mk _ a, rfl⟩⟩

theorem setoid_fin_two {r s : Setoid (Fin 2)} (h : r 0 1 → s 0 1) : r ≤ s := by
  intro a b hab
  fin_cases a <;> fin_cases b
  · exact s.refl _
  · exact h hab
  · exact s.symm (h (r.symm hab))
  · exact s.refl _

/-- The antichains of `I`. -/
abbrev Antichains (I : Type u) [PartialOrder I] := {S : Finset I // IsAntichain (· ≤ ·) (S : Set I)}

open scoped Classical in
/-- The set of maximal elements of `{i | π_i ≠ 1̂}`. -/
def maxSet (φ : I →o Setoid (Fin 2)) : Finset I :=
  Finset.univ.filter fun i => ¬ φ i 0 1 ∧ ∀ j, i < j → φ j 0 1

theorem mem_maxSet {φ : I →o Setoid (Fin 2)} {i : I} :
    i ∈ maxSet φ ↔ ¬ φ i 0 1 ∧ ∀ j, i < j → φ j 0 1 := by simp [maxSet]

theorem rel_iff_maxSet (φ : I →o Setoid (Fin 2)) (i : I) :
    ¬ φ i 0 1 ↔ ∃ s ∈ maxSet φ, i ≤ s := by
  constructor
  · intro h
    obtain ⟨s, his, hs⟩ := (Set.toFinite {j | ¬ φ j 0 1}).exists_le_maximal h
    refine ⟨s, mem_maxSet.2 ⟨hs.1, fun j hj => ?_⟩, his⟩
    by_contra hc
    exact (hs.2 hc hj.le).not_gt hj
  · rintro ⟨s, hs, his⟩ h
    exact (mem_maxSet.1 hs).1 (φ.monotone his h)

open scoped Classical in
/-- For pairs, the order-preserving maps correspond to the antichains of `I`. -/
def mapsEquiv : (I →o Setoid (Fin 2)) ≃ Antichains I where
  toFun φ := ⟨maxSet φ, fun i hi j hj hne hij =>
    (mem_maxSet.1 (Finset.mem_coe.1 hj)).1 ((mem_maxSet.1 (Finset.mem_coe.1 hi)).2 j
      (lt_of_le_of_ne hij hne))⟩
  invFun S :=
    { toFun := fun i => if ∃ s ∈ S.1, i ≤ s then ⊥ else ⊤
      monotone' := fun i j hij => by
        by_cases hj : ∃ s ∈ S.1, j ≤ s
        · obtain ⟨s, hs, hjs⟩ := hj
          have hi : ∃ s ∈ S.1, i ≤ s := ⟨s, hs, hij.trans hjs⟩
          simp only [ite_eq_left hi, bot_le]
        · simp only [ite_eq_right hj, le_top] }
  left_inv φ := by
    ext i : 2
    change (if ∃ s ∈ maxSet φ, i ≤ s then ⊥ else ⊤) = φ i
    by_cases h : ∃ s ∈ maxSet φ, i ≤ s
    · rw [ite_eq_left h]
      exact le_antisymm bot_le (setoid_fin_two fun h' => absurd h' ((rel_iff_maxSet φ i).2 h))
    · rw [ite_eq_right h]
      exact le_antisymm (setoid_fin_two fun _ => not_not.1 (mt (rel_iff_maxSet φ i).1 h)) le_top
  right_inv S := by
    have key : ∀ i, (if ∃ s ∈ S.1, i ≤ s then (⊥ : Setoid (Fin 2)) else ⊤) 0 1 ↔
        ¬ ∃ s ∈ S.1, i ≤ s := by
      intro i
      by_cases h : ∃ s ∈ S.1, i ≤ s
      · rw [ite_eq_left h]
        exact iff_of_false (fun h' : (0 : Fin 2) = 1 => absurd h' (by decide)) (not_not.2 h)
      · rw [ite_eq_right h]
        exact iff_of_true trivial h
    refine Subtype.ext (Finset.ext fun i => ?_)
    rw [mem_maxSet]
    change ¬ (if ∃ s ∈ S.1, i ≤ s then (⊥ : Setoid (Fin 2)) else ⊤) 0 1 ∧
      (∀ j, i < j → (if ∃ s ∈ S.1, j ≤ s then (⊥ : Setoid (Fin 2)) else ⊤) 0 1) ↔ _
    simp only [key, not_not]
    constructor
    · rintro ⟨⟨s, hs, his⟩, h⟩
      rcases his.eq_or_lt with rfl | hlt
      · exact hs
      · exact absurd ⟨s, hs, le_rfl⟩ (h s hlt)
    · intro hi
      refine ⟨⟨i, hi, le_rfl⟩, ?_⟩
      rintro j hj ⟨s, hs, hjs⟩
      exact S.2 (Finset.mem_coe.2 hi) (Finset.mem_coe.2 hs) (hj.trans_le hjs).ne (hj.le.trans hjs)

/-- **The theorem of Bailey, Praeger, Rowley and Speed.** If every factor is transitive, the number of
orbits of the generalised wreath product on pairs is the sum of `∏ i ∈ S, F_2(G i)` over all antichains
`S` of `I`. -/
theorem card_orbits_pairs (h : ∀ i, ∀ x y : X i, ∃ g ∈ G i, g x = y) :
    #(Orb (genWreath G) (Fin 2 → ∀ i, X i)) =
      lift.{u} (∑ S : Antichains I, ∏ i ∈ S.1, tupleOrbits (G i) 2) := by
  have h1 : ∀ i, tupleOrbits (G i) 1 = 1 := fun i =>
    IsTransitiveOn.tupleOrbits_eq_one (n := 1) ⟨⟨⟨fun _ => Classical.arbitrary _,
      fun _ _ _ => Subsingleton.elim _ _⟩⟩, fun u v => by
        obtain ⟨g, hg, hgu⟩ := h i (u 0) (v 0)
        exact ⟨g, hg, fun a => by rw [Subsingleton.elim a 0, hgu]⟩⟩ le_rfl
  rw [card_orbits_tuples]
  congr 1
  refine Fintype.sum_equiv mapsEquiv _ _ fun φ => ?_
  change _ = ∏ i ∈ maxSet φ, tupleOrbits (G i) 2
  rw [← Finset.prod_subset (Finset.subset_univ (maxSet φ))]
  · refine Finset.prod_congr rfl fun i hi => ?_
    rw [mem_maxSet] at hi
    have hab : ∀ a b, above φ i a b := fun a b =>
      setoid_fin_two (r := ⊤) (fun _ => (above_rel φ i 0 1).2 hi.2) (trivial : (⊤ : Setoid _) a b)
    have hB : ∀ B B' : Quotient (above φ i), B = B' := fun B B' => by
      induction B using Quotient.inductionOn with | _ a => ?_
      induction B' using Quotient.inductionOn with | _ b => ?_
      exact Quotient.sound (hab a b)
    have hc : Nat.card (Blocks φ i (Quotient.mk _ 0)) = 2 := by
      refine Eq.trans ?_ (Nat.card_fin 2)
      refine (Nat.card_congr (Equiv.ofBijective
        (fun a : Fin 2 => (⟨Quotient.mk _ a, hB _ _⟩ : Blocks φ i (Quotient.mk _ 0))) ⟨?_, ?_⟩)).symm
      · intro a b hab
        have h2 : φ i a b := Quotient.exact (congrArg Subtype.val hab)
        by_contra hne
        refine hi.1 ?_
        fin_cases a <;> fin_cases b
        · exact absurd rfl hne
        · exact h2
        · exact (φ i).symm h2
        · exact absurd rfl hne
      · rintro ⟨b, hb⟩
        induction b using Quotient.inductionOn with | _ a => ?_
        exact ⟨a, rfl⟩
    refine (Finset.prod_eq_single (Quotient.mk _ 0) (fun B _ hne => absurd (hB _ _) hne)
      (fun hn => absurd (Finset.mem_univ _) hn)).trans ?_
    rw [hc]
  · intro i _ hi
    refine Finset.prod_eq_one fun B _ => ?_
    rw [card_blocks_eq_one φ i (setoid_fin_two fun hr => ?_) B, h1]
    by_contra hc
    exact hi (mem_maxSet.2 ⟨hc, (above_rel φ i 0 1).1 hr⟩)

end Cases

end WreathCycleIndex
