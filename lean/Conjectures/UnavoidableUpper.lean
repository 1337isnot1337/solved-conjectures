import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! An exact counting bound for unavoidable hypergraphs. We count
hosts of size e containing a fixed copy by deleting its edges. -/

namespace UnavoidableUpper
open Finset
open scoped Classical

variable {r n e h N : ℕ} {A : Type} [Fintype A] {H : Finset (Finset A)}

theorem choose_ratio (he : e ≤ N) (hh : h ≤ e) :
    N^h * e.choose h ≤ e^h * N.choose h := by
  induction h with
  | zero => simp
  | succ h ih =>
    have hr : N * (e - h) ≤ e * (N - h) := by
      rw [Nat.mul_sub, Nat.mul_sub, Nat.mul_comm e N]
      exact Nat.sub_le_sub_left (Nat.mul_le_mul_right h he) _
    apply Nat.le_of_mul_le_mul_right _ (Nat.succ_pos h)
    calc
      _ = (N^h * e.choose h) * (N * (e-h)) := by
        rw [mul_assoc, Nat.choose_succ_right_eq, pow_succ]; ring
      _ ≤ (e^h * N.choose h) * (e * (N-h)) := Nat.mul_le_mul (ih (by omega)) hr
      _ = _ := by rw [mul_assoc (e^h.succ), Nat.choose_succ_right_eq, pow_succ]; ring

theorem containing {α : Type} (S R : Finset α) (hR : R ⊆ S) (e : ℕ) :
    ((S.powersetCard e).filter fun T => R ⊆ T).card ≤
      (S.card - R.card).choose (e - R.card) := by
  classical
  rw [← card_sdiff_of_subset hR, ← card_powersetCard]
  refine card_le_card_of_injOn (fun T => T \ R) ?_ ?_
  · intro T hT
    obtain ⟨ht,hr⟩ := mem_filter.mp hT
    obtain ⟨hsub,hcard⟩ := mem_powersetCard.mp ht
    exact mem_powersetCard.mpr ⟨sdiff_subset_sdiff hsub (Subset.refl _),
      by rw [card_sdiff_of_subset hr,hcard]⟩
  · intro T hT U hU heq
    exact (sdiff_union_of_subset (mem_filter.mp hT).2).symm.trans
      ((congrArg (· ∪ R) heq).trans (sdiff_union_of_subset (mem_filter.mp hU).2))

theorem count (uniform : ∀ E ∈ H, E.card = r) (he : e ≤ n.choose r)
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S) :
    H.card ≤ e ∧ (n.choose r).choose e ≤
      n^(Fintype.card A) * (n.choose r - H.card).choose (e - H.card) := by
  classical
  let U := (univ : Finset (Fin n)).powersetCard r
  have hu : U.card = n.choose r := by simp [U]
  let R := fun f : A ↪ Fin n => H.map ⟨map f, map_injective f⟩
  have hR (f : A ↪ Fin n) : R f ⊆ U := by
    intro F hF
    obtain ⟨E,hE,rfl⟩ := mem_map.mp hF
    exact mem_powersetCard.mpr ⟨subset_univ _,(card_map _).trans (uniform E hE)⟩
  have hosts : ∀ T ∈ U.powersetCard e, ∃ f, R f ⊆ T := by
    intro T hT
    obtain ⟨ht,ht'⟩ := mem_powersetCard.mp hT
    obtain ⟨f,hf⟩ := unavoid T (fun _ h => (mem_powersetCard.mp (ht h)).2) ht'
    refine ⟨f,?_⟩
    intro F hF
    obtain ⟨E,hE,rfl⟩ := mem_map.mp hF
    exact hf E hE
  constructor
  · obtain ⟨T,hT⟩ := card_pos.mp (show 0 < (U.powersetCard e).card by
      rw [card_powersetCard,hu]; exact Nat.choose_pos he)
    obtain ⟨f,hf⟩ := hosts T hT
    simpa [R,(mem_powersetCard.mp hT).2] using card_le_card hf
  let _ := Fintype.ofInjective (fun f : A ↪ Fin n => (f : A → Fin n))
    (fun _ _ h => Function.Embedding.ext (congrFun h))
  have hem : Fintype.card (A ↪ Fin n) ≤ n ^ (Fintype.card A) := by
    simpa [Fintype.card_fun] using Fintype.card_le_of_injective
      (fun f : A ↪ Fin n => (f : A → Fin n)) (fun _ _ h => Function.Embedding.ext (congrFun h))
  let sets := fun f : A ↪ Fin n => (U.powersetCard e).filter fun T => R f ⊆ T
  calc
    _ = (U.powersetCard e).card := by rw [card_powersetCard,hu]
    _ ≤ (univ.biUnion sets).card := by
      refine card_le_card fun T hT => ?_
      obtain ⟨f,hf⟩ := hosts T hT
      exact mem_biUnion.mpr ⟨f,mem_univ _,mem_filter.mpr ⟨hT,hf⟩⟩
    _ ≤ ∑ f, (sets f).card := card_biUnion_le
    _ ≤ ∑ _f : A ↪ Fin n, (n.choose r - H.card).choose (e - H.card) := by
      refine sum_le_sum fun f _ => ?_
      simpa only [sets,hu,R,card_map] using containing U (R f) (hR f) e
    _ ≤ _ := by rw [sum_const, card_univ, smul_eq_mul]; exact Nat.mul_le_mul_right _ hem

/-- The union bound for sampling without replacement, with denominators
cleared. A copy has exactly H.card distinct edges under every injection. -/
theorem union_bound (uniform : ∀ E ∈ H, E.card = r) (he : e ≤ n.choose r)
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S) :
    (n.choose r)^H.card ≤ n^(Fintype.card A) * e^H.card := by
  obtain ⟨hh,hc⟩ := count uniform he unavoid
  have a := Nat.mul_le_mul_right ((n.choose r).choose H.card) hc
  rw [mul_assoc, mul_comm ((n.choose r - H.card).choose _), ← Nat.choose_mul hh,
    mul_left_comm] at a
  have b : (n.choose r).choose H.card ≤ n^(Fintype.card A) * e.choose H.card :=
    Nat.le_of_mul_le_mul_left a (Nat.choose_pos he)
  refine Nat.le_of_mul_le_mul_right ?_ (Nat.choose_pos hh)
  calc
    _ ≤ e^H.card * (n.choose r).choose H.card := choose_ratio he hh
    _ ≤ e^H.card * (n^(Fintype.card A) * e.choose H.card) := Nat.mul_le_mul_left _ b
    _ = _ := by ring

/-- Any exponent gap between the sample size and all possible edges
bounds the edge-to-vertex ratio of an unavoidable hypergraph. -/
theorem edge_bound (uniform : ∀ E ∈ H, E.card = r) (he : e ≤ n.choose r)
    (unavoid : ∀ S : Finset (Finset (Fin n)), (∀ E ∈ S, E.card = r) → S.card = e →
      ∃ f : A ↪ Fin n, ∀ E ∈ H, E.map f ∈ S)
    {δ : ℝ} (hn : 1 < n) (he' : 0 < e) (gap : (n:ℝ)^δ * e ≤ n.choose r) :
    δ * (H.card:ℝ) ≤ Fintype.card A := by
  apply (Real.rpow_le_rpow_left_iff (show 1 < (n:ℝ) by exact_mod_cast hn)).mp
  rw [Real.rpow_mul_natCast (by positivity), Real.rpow_natCast]
  apply le_of_mul_le_mul_right _ (show 0 < (e:ℝ)^H.card by positivity)
  rw [← mul_pow]
  exact (pow_le_pow_left₀ (by positivity) gap _).trans (by exact_mod_cast union_bound uniform he unavoid)

end UnavoidableUpper
