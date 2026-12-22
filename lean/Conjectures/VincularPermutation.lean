-- NSXSHINOBI with Codex, solved-conjectures #1268 (MIT).
-- https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af8fd609e0eba57bddfec4482f4bd5/research/babson-steingrimsson-integrality/Permutation.lean
-- Lean 4.35 port. Finite tests use only kernel reduction.

import Conjectures.VincularExpression
import Conjectures.VincularObstruction
import Mathlib.Data.Finset.Sort

open Finset BigOperators

namespace VincularIntegrality

/-- Replace an injective word by its unique order-preserving rank permutation. -/
theorem standardization {n : Nat} (word : Fin n → Nat) (hw : Function.Injective word) :
    ∃ rank : Equiv.Perm (Fin n), ∀ i j, (rank i).val < (rank j).val ↔ word i < word j := by
  classical
  let values := univ.image word
  have hc : values.card = n := by
    simp [values, Finset.card_image_of_injective _ hw]
  let toValues (i : Fin n) : values := ⟨word i, mem_image.mpr ⟨i, mem_univ _, rfl⟩⟩
  have hbij : Function.Bijective toValues := by
    constructor
    · intro i j he
      exact hw (congrArg Subtype.val he)
    · intro v
      obtain ⟨i, _, hi⟩ := mem_image.mp v.property
      exact ⟨i, Subtype.ext hi⟩
  let ranks := (values.orderIsoOfFin hc).symm
  refine ⟨(Equiv.ofBijective toValues hbij).trans ranks.toEquiv, ?_⟩
  intro i j
  change ranks (toValues i) < ranks (toValues j) ↔ word i < word j
  exact ranks.lt_iff_lt

theorem count_order_invariant {n k : Nat} (x y : Fin n → Nat) (p : OpenPattern k)
    (h : ∀ i j, x i < x j ↔ y i < y j) : count x p = count y p := by
  classical
  have hs (a : Placement n k) : orderType x a = orderType y a := by
    funext i j
    simp only [orderType, decide_eq_decide]
    exact h _ _
  unfold count
  congr 1
  ext a
  simp [occurs, hs a]

theorem statistic_order_invariant {n : Nat} (x y : Fin n → Nat)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (h : ∀ i j, x i < x j ↔ y i < y j) : statistic n x = statistic n y := by
  have a := twice_statistic x hx
  have b := twice_statistic y hy
  have hsum : (halfTerms.map (count x)).sum = (halfTerms.map (count y)).sum := by
    congr 1
    exact List.map_congr_left (fun p _ => count_order_invariant x y p h)
  omega

def permutationWord {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) : Nat := (p i).val

theorem permutationWord_injective {n : Nat} (p : Equiv.Perm (Fin n)) :
    Function.Injective (permutationWord p) :=
  (Fin.val_injective).comp p.injective

theorem permutation_counterexample :
    ∃ F : ∀ n, Equiv.Perm (Fin n) → Nat,
      (∀ n p, F n p ≤ 2 * (n+1)^4) ∧
      (∃ terms : List (OpenPattern 26),
        (∀ p ∈ terms, p.mask.card = 22 ∧ realized p.order) ∧
        ∀ n (word : Equiv.Perm (Fin n)),
          2 * F n word = (terms.map (count (permutationWord word))).sum) ∧
      (¬ ∃ terms : List (Σ k, OpenPattern k), (∀ t ∈ terms, t.1 ≤ 26) ∧
        ∀ n (word : Equiv.Perm (Fin n)),
          F n word = (terms.map (fun t => count (permutationWord word) t.2)).sum) := by
  refine ⟨fun _ p => statistic _ (permutationWord p), (fun n p => statistic_quartic_bound n _),
    ⟨halfTerms, ?_, ?_⟩, ?_⟩
  · intro pat hp
    refine ⟨halfTerms_four_runs pat hp, ?_⟩
    obtain ⟨col, _, hcol⟩ := List.mem_flatMap.mp hp
    obtain ⟨sig, hs, rfl⟩ := List.mem_map.mp hcol
    exact ((mem_matrices_iff _ _).mp (Finset.mem_toList.mp hs)).1
  · intro n word
    exact twice_statistic _ (permutationWord_injective word)
  · rintro ⟨terms, hlen, h⟩
    apply statistic_has_no_integer_expression
    refine ⟨terms, hlen, ?_⟩
    intro n word hw
    obtain ⟨rank, hr⟩ := standardization word hw
    have hi := permutationWord_injective rank
    calc
      statistic n word = statistic n (permutationWord rank) :=
        (statistic_order_invariant (permutationWord rank) word hi hw hr).symm
      _ = (terms.map (fun t => count (permutationWord rank) t.2)).sum := h n rank
      _ = (terms.map (fun t => count word t.2)).sum := by
        congr 1
        exact List.map_congr_left (fun t _ => count_order_invariant _ _ t.2 hr)


end VincularIntegrality
