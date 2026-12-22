import Conjectures.TutteGrowth.Root

/-!
# Decay of the correction to the root recursion

At most `M` vertices have an extra factor of magnitude at most `K`. A class containing at
least `L` vertices contributes at most `K ^ M * z ^ L`. If the two endpoints are disconnected
after removing the edge, the correction vanishes exactly.
-/

namespace TutteGrowth

open Finset

variable {V : Type*} {K z w c : ℝ} {M L : ℕ} {ζ : V → ℝ}

/-- The exceptional vertices can include pinned vertices and vertices with signed weights. -/
def Budget (ζ : V → ℝ) (z K : ℝ) (M : ℕ) : Prop :=
  ∃ S : Finset V, S.card ≤ M ∧ (∀ x, |ζ x| ≤ K * z) ∧ ∀ x ∉ S, |ζ x| ≤ z

theorem Budget.mono_le (hb : Budget ζ z K M) (hK : 1 ≤ K) (hz : 0 ≤ z) (hz' : z ≤ 1)
    {X : Finset V} (hX : L ≤ X.card) : |mono ζ X| ≤ K ^ M * z ^ L := by
  classical
  obtain ⟨S, hs, ha, h⟩ := hb
  calc
    |mono ζ X| = ∏ x ∈ X, |ζ x| := by rw [mono, Finset.abs_prod]
    _ ≤ ∏ x ∈ X, (if x ∈ S then K else 1) * z := by
      refine prod_le_prod₀ (fun _ _ => abs_nonneg _) fun x _ => ?_
      split
      · exact ha x
      · rw [one_mul]
        exact h x ‹_›
    _ = K ^ (X.filter (· ∈ S)).card * z ^ X.card := by
      rw [prod_mul_distrib, ← prod_filter, prod_const, prod_const]
    _ ≤ K ^ M * z ^ L := by
      have hc : (X.filter (· ∈ S)).card ≤ M := le_trans
        (card_le_card (fun _ hx => (mem_filter.mp hx).2)) hs
      exact mul_le_mul (pow_le_pow_right₀ hK hc) (pow_le_pow_of_le_one hz hz' hX)
        (pow_nonneg hz _) (pow_nonneg (zero_le_one.trans hK) _)

theorem Budget.pin (hb : Budget ζ z K M) (hK : 1 ≤ K) (hz : 0 ≤ z)
    [DecidableEq V] {v : V} : Budget (Function.update ζ v 0) z K M := by
  obtain ⟨S, hs, ha, h⟩ := hb
  refine ⟨S, hs, fun x => ?_, fun x hx => ?_⟩
  · by_cases hx : x = v
    · subst x
      rw [Function.update_self, abs_zero]
      exact mul_nonneg (zero_le_one.trans hK) hz
    · rw [Function.update_of_ne hx]
      exact ha x
  · by_cases he : x = v
    · subst x
      rwa [Function.update_self, abs_zero]
    · rw [Function.update_of_ne he]
      exact h x hx

theorem Budget.mark (hb : Budget ζ z K M) [DecidableEq V] {u : V}
    (hK : |(c + w) / c| ≤ K) (hu : |ζ u| ≤ z) :
    Budget (TutteGrowth.mark w c ζ u) z K (M + 1) := by
  obtain ⟨S, hs, ha, h⟩ := hb
  refine ⟨insert u S, (card_insert_le ..).trans (Nat.add_le_add_right hs 1), fun x => ?_,
    fun x hx => ?_⟩
  · by_cases he : x = u
    · subst x
      rw [TutteGrowth.mark, Function.update_self, abs_mul]
      exact mul_le_mul hK hu (abs_nonneg _) ((abs_nonneg _).trans hK)
    · rw [TutteGrowth.mark, Function.update_of_ne he]
      exact ha x
  · rw [TutteGrowth.mark, Function.update_of_ne (show x ≠ u from fun h => hx (by simp [h]))]
    exact h x fun h' => hx (mem_insert_of_mem h')

variable [Fintype V] [DecidableEq V] {s : Setoid V} {E : Finset (Sym2 V)} {v u : V}

/-- A lower bound on the size of every class that connects the endpoints. -/
def Separated (s : Setoid V) (E : Finset (Sym2 V)) (v u : V) (L : ℕ) : Prop :=
  ∀ F ⊆ E, join s F v u → L ≤ (cls (join s F) v).card

theorem root_step_decay (he : s(v, u) ∉ E) (hw : 0 < w) (hc : -1 - w < c)
    (hS : Star c s E ζ) (hC : Covered c s E ζ v u)
    (hM : W₀ w c s E (mark w c ζ u) v ≠ 0)
    (hb : Budget ζ z K M) (hK : 1 ≤ K) (hz : 0 ≤ z) (hz' : z ≤ 1)
    (hL : Separated s E v u L) :
    |rho w c s (insert s(v, u) E) ζ v -
        rho w c s E (mark w c ζ u) v * rootMap w c (rho w c s E (Function.update ζ v 0) u)| ≤
      |w * (1 - 1 / c)| * (K ^ M * z ^ L) / rootFloor w c :=
  root_step_error he hw hc hS hC hM
    (mul_nonneg (pow_nonneg (zero_le_one.trans hK) _) (pow_nonneg hz _))
    (fun F hf h => hb.mono_le hK hz hz' (hL F hf h))

theorem root_step_bridge (he : s(v, u) ∉ E) (hw : 0 < w) (hc : -1 - w < c)
    (hS : Star c s E ζ) (hC : Covered c s E ζ v u)
    (hM : W₀ w c s E (mark w c ζ u) v ≠ 0) (hu : ¬ join s E v u) :
    rho w c s (insert s(v, u) E) ζ v =
      rho w c s E (mark w c ζ u) v * rootMap w c (rho w c s E (Function.update ζ v 0) u) := by
  have h := root_step_error he hw hc hS hC hM (m := 0) le_rfl fun _ hf h =>
    False.elim (hu (join_mono_right hf h))
  rwa [mul_zero, zero_div, abs_nonpos_iff, sub_eq_zero] at h

end TutteGrowth
