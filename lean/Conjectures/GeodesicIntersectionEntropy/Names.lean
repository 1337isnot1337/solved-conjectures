import Mathlib.Analysis.SpecialFunctions.BinaryEntropy
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Set.Card.Arithmetic

/-!
# Counting partition names

The combinatorial step of Section 1 of `CURRENTS.md`. A name of length `T` over `r` symbols has at
most `exp (T (H(p) + p log r))` neighbours that differ from it in at most `pT` places. Hence a set
whose names cover `M` names up to such errors has about `M e ^ (-T (H(p) + p log r))` points.
-/

open Finset

namespace GeodesicIntersectionEntropy

/-- Names that differ from `w` in at most `pT` places. -/
noncomputable def nearNames {T r : ℕ} (p : ℝ) (w : Fin T → Fin r) : Finset (Fin T → Fin r) :=
  {v | (#{i | v i ≠ w i} : ℝ) ≤ p * T}

/-- The Hamming ball bound, for `p ≤ 1/2`. -/
theorem card_nearNames_le {T r : ℕ} {p : ℝ} (hp0 : 0 < p) (hp : p ≤ 1 / 2) (w : Fin T → Fin r) :
    ((nearNames p w).card : ℝ) ≤ Real.exp (T * (Real.binEntropy p + p * Real.log r)) := by
  rcases Nat.eq_zero_or_pos T with rfl | hT
  · have h1 : (nearNames p w).card ≤ 1 := (card_le_univ _).trans (by simp)
    simpa using h1
  have hr : 0 < r := Nat.pos_of_ne_zero fun h => by subst h; exact (w ⟨0, hT⟩).elim0
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  have hr0 : (0 : ℝ) < r := by linarith
  have hq : 0 < 1 - p := by linarith
  -- a product weight of total mass at most one
  set f : Fin T → Fin r → ℝ := fun i x => if x = w i then 1 - p else p / r
  have hf0 : ∀ i x, 0 ≤ f i x := fun i x => by simp only [f]; split_ifs <;> positivity
  have hmass : ∑ v : Fin T → Fin r, ∏ i, f i (v i) ≤ 1 := by
    rw [← Fintype.piFinset_univ, sum_prod_piFinset]
    refine prod_le_one₀ (fun i _ => sum_nonneg fun x _ => hf0 i x) fun i _ => ?_
    rw [← add_sum_erase _ _ (mem_univ (w i))]
    have h1 : ∑ x ∈ univ.erase (w i), f i x ≤ r * (p / r) := by
      refine (sum_le_card_nsmul _ _ (p / r) fun x hx => ?_).trans ?_
      · simp [f, (mem_erase.1 hx).1]
      · rw [nsmul_eq_mul]
        gcongr
        exact (card_erase_le).trans (by simp)
    have h2 : f i (w i) = 1 - p := by simp [f]
    rw [h2]
    have h3 : (r : ℝ) * (p / r) = p := by field_simp
    linarith
  set W := Real.exp (-(T * (Real.binEntropy p + p * Real.log r)))
  have hweight : ∀ v ∈ nearNames p w, W ≤ ∏ i, f i (v i) := by
    intro v hv
    have hs : (#{i | v i ≠ w i} : ℝ) ≤ p * T := (mem_filter.1 hv).2
    set s := #{i | v i ≠ w i}
    have hcard : #{i | v i = w i} + s = T := by
      have := card_filter_add_card_filter_not (s := (univ : Finset (Fin T))) fun i => v i = w i
      simpa using this
    have e : ∏ i, f i (v i) = (1 - p) ^ #{i | v i = w i} * (p / r) ^ s := by
      simp only [f]
      rw [prod_ite, prod_const, prod_const]
    have e2 : ∏ i, f i (v i) =
        Real.exp (#{i | v i = w i} * Real.log (1 - p) + s * (Real.log p - Real.log r)) := by
      rw [e, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul, Real.exp_log hq, Real.exp_sub,
        Real.exp_log hp0, Real.exp_log hr0]
    rw [e2]
    apply Real.exp_le_exp.2
    have h1 : (#{i | v i = w i} : ℝ) = T - s := by
      have : ((#{i | v i = w i} + s : ℕ) : ℝ) = T := by rw [hcard]
      push_cast at this; linarith
    rw [h1, Real.binEntropy, Real.log_inv, Real.log_inv]
    have h2 : Real.log p ≤ Real.log (1 - p) := Real.log_le_log hp0 (by linarith)
    have h3 := Real.log_nonneg hr1
    have h4 := mul_nonneg (sub_nonneg.2 hs) (add_nonneg (sub_nonneg.2 h2) h3)
    nlinarith
  have h1 : (nearNames p w).card * W ≤ 1 := by
    rw [← nsmul_eq_mul]
    refine (card_nsmul_le_sum _ _ _ hweight).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (subset_univ _) fun v _ _ =>
      prod_nonneg fun i _ => hf0 i (v i)).trans hmass
  have hW : 0 < W := Real.exp_pos _
  rw [← le_div_iff₀ hW] at h1
  refine h1.trans (le_of_eq ?_)
  rw [one_div, ← Real.exp_neg, neg_neg]

/-- Inequality (2) of `CURRENTS.md`. Suppose that every point of `E` has a name differing in at
most `2aT` places from the name of a point of the finite set `F`, and that the entropy estimate
`T h ≤ log 2 + log M + 2aT log r` holds for the number `M` of names of points of `E`. Then
`log |F| / T ≥ h - H(2a) - 4a log r - log 2 / T`. -/
theorem separated_set_lower_bound {X : Type*} {T r : ℕ} (hT : 0 < T) {a h : ℝ} (ha0 : 0 < a)
    (ha : a < 1 / 8) (name : X → Fin T → Fin r) (E : Set X) (F : Finset X)
    (hE : E.Nonempty)
    (hcover : ∀ x ∈ E, ∃ y ∈ F, name x ∈ nearNames (2 * a) (name y))
    (hentropy : T * h ≤ Real.log 2 + Real.log (name '' E).ncard + 2 * a * T * Real.log r) :
    h - Real.binEntropy (2 * a) - 4 * a * Real.log r - Real.log 2 / T ≤ Real.log F.card / T := by
  classical
  have hT' : (0 : ℝ) < T := by exact_mod_cast hT
  have hsub : name '' E ⊆ F.biUnion fun y => nearNames (2 * a) (name y) := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨y, hy, h1⟩ := hcover x hx
    exact mem_coe.2 (mem_biUnion.2 ⟨y, hy, h1⟩)
  set X0 := Real.exp (T * (Real.binEntropy (2 * a) + 2 * a * Real.log r))
  have h1 : ((name '' E).ncard : ℝ) ≤ F.card * X0 := by
    have h2 := Set.ncard_le_ncard hsub (finite_toSet _)
    rw [Set.ncard_coe_finset] at h2
    calc ((name '' E).ncard : ℝ) ≤ (#(F.biUnion fun y => nearNames (2 * a) (name y)) : ℝ) := by
          exact_mod_cast h2
      _ ≤ ∑ y ∈ F, ((nearNames (2 * a) (name y)).card : ℝ) := by exact_mod_cast card_biUnion_le
      _ ≤ _ := by
        rw [← nsmul_eq_mul]
        exact sum_le_card_nsmul _ _ _ fun y _ =>
          card_nearNames_le (by linarith) (by linarith) _
  have hM : 0 < ((name '' E).ncard : ℝ) := by
    exact_mod_cast (Set.ncard_pos (Set.toFinite _)).2 (hE.image _)
  have hF : 0 < (F.card : ℝ) := by
    obtain ⟨x, hx⟩ := hE
    obtain ⟨y, hy, -⟩ := hcover x hx
    exact_mod_cast card_pos.2 ⟨y, hy⟩
  have h3 := Real.log_le_log hM h1
  rw [Real.log_mul hF.ne' (Real.exp_pos _).ne', Real.log_exp] at h3
  rw [le_div_iff₀ hT', sub_mul, div_mul_cancel₀ _ hT'.ne']
  nlinarith

end GeodesicIntersectionEntropy
