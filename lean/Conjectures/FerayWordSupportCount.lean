import Conjectures.FerayWordSupportRestriction

/-! Count distinct irreducible characters by minimal support for the
restricted reciprocal-dimension sum. The alphabet of size r gives at
most r^r coordinates for each of the two orientations. -/

namespace FerayConjugatePowerWord.Mixture

open Equiv Equiv.Perm Filter FerayConjugatePowerWord.Cycles
open scoped Classical
noncomputable section

local notation "S" n:arg => Equiv.Perm (Fin n)
variable {n : ℕ}


variable {ι : Type} [Fintype ι]

private theorem independent_character_rows (j : ι → IrredChar (S n))
    (hj : Function.Injective j) (w : ι → ℂ)
    (h : ∀ g : S n, (∑ i, w i * (j i).val g) = 0) :
    ∀ k, w k = 0 := by
  intro k
  calc
    _ = (Nat.card (S n) : ℂ)⁻¹ * ∑ g : S n, (∑ i, w i * (j i).val g) * (j k).val g⁻¹ := by
      simp only [Finset.sum_mul, mul_assoc]
      rw [Finset.sum_comm, Finset.mul_sum]
      have he (i : ι) :
          (Nat.card (S n) : ℂ)⁻¹ * (∑ g : S n, w i * ((j i).val g * (j k).val g⁻¹)) =
            if i = k then w i else 0 := by
        rw [← Finset.mul_sum, mul_left_comm, char_pairing]
        by_cases hi : i = k <;> simp [hi, hj.eq_iff]
      simp_rw [he]
      simp
    _ = 0 := by simp [h]

private theorem independent_marked_tests (j : ι → IrredChar (S n))
    (hj : Function.Injective j) (b : Bool) (A : Finset (Fin n)) (f : ι → S n → ℂ)
    (hf : ∀ i, MarkedRelations A (f i))
    (ht : ∀ i, ∀ g : S n, (∑ t : S n, f i (t*g*t⁻¹)) =
      (Fintype.card (S n) : ℂ) * ((signFactor b g : ℂ) * (j i).val g) /
        Module.finrank ℂ (j i).rep) :
    LinearIndependent ℂ (fun i => markRestriction A (f i)) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc
  let M := (Fintype.card (S n) : ℂ)
  have hm : M ≠ 0 := by unfold M; exact_mod_cast Fintype.card_ne_zero
  let d := fun i => (Module.finrank ℂ (j i).rep : ℂ)
  let w := fun i => c i * M / d i
  have h (g : S n) : (∑ i, w i * (j i).val g) = 0 := by
    have hs : (signFactor b g : ℂ) ≠ 0 := by
      have e := signFactor_sq b g
      exact_mod_cast (show signFactor b g ≠ 0 by intro hz; simp [hz] at e)
    apply mul_left_cancel₀ hs
    rw [mul_zero, Finset.mul_sum]
    calc
      _ = ∑ i, c i * (∑ t : S n, f i (t*g*t⁻¹)) := by
        apply Finset.sum_congr rfl
        intro i _
        rw [ht]
        unfold w M d
        ring
      _ = _ := by
        simp only [Finset.mul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_eq_zero fun _ _ => restriction_sum_zero f hf c hc _
  intro i
  have hc₀ := independent_character_rows j hj w h i
  let _ : Nontrivial (j i).rep := IsSimpleModule.nontrivial (MonoidAlgebra ℂ (S n))
    (Representation.asModule (j i).rep.ρ)
  have hd : d i ≠ 0 := by unfold d; exact_mod_cast Module.finrank_pos.ne'
  exact (mul_eq_zero.mp ((div_eq_zero_iff.mp hc₀).resolve_right hd)).resolve_right hm

theorem marked_orientation_count (A : Finset (Fin n)) (b : Bool)
    (s : Finset (IrredChar (S n))) (hs : ∀ i ∈ s,
      A.card = supportSize i ∧ hasMarkedVector (twistRep b i.rep) A) :
    s.card ≤ A.card ^ A.card := by
  have ht (i : s) := marked_test i.val b A (hs _ i.property).1 (hs _ i.property).2
  choose f hf using ht
  have h := independent_marked_tests (fun i : s => i.val) Subtype.val_injective b A f
    (fun i => (hf i).1) (fun i => (hf i).2.2.2)
  have he := h.fintype_card_le_finrank
  rw [Module.finrank_pi, Fintype.card_fun, Fintype.card_coe, Fintype.card_coe] at he
  exact he

theorem support_count_bound (n r : ℕ) (hr : r ≤ n) :
    (Finset.univ.filter (fun i : IrredChar (S n) => supportSize i = r)).card ≤ 2 * r^r := by
  obtain ⟨A,_,_,hA⟩ := Finset.exists_subsuperset_card_eq
    (Finset.empty_subset (Finset.univ : Finset (Fin n))) (by simp : (∅ : Finset (Fin n)).card ≤ r)
    (show r ≤ Finset.univ.card by simpa using hr)
  let s := fun b => Finset.univ.filter (fun i : IrredChar (S n) =>
    A.card = supportSize i ∧ hasMarkedVector (twistRep b i.rep) A)
  have h (b : Bool) : (s b).card ≤ r ^ r := by
    rw [← hA]
    exact marked_orientation_count A b (s b) fun _ hi => (Finset.mem_filter.mp hi).2
  rw [two_mul]
  apply le_trans _ ((Finset.card_union_le (s false) (s true)).trans (Nat.add_le_add (h _) (h _)))
  apply Finset.card_le_card
  intro i hi
  have he := hA.trans (Finset.mem_filter.mp hi).2.symm
  obtain ⟨b,B,hB,hv⟩ := supportSize_spec i
  have hmem : i ∈ s b := Finset.mem_filter.mpr ⟨Finset.mem_univ _,he,
    move_marked_vector _ hv (hB.trans he.symm)⟩
  cases b
  · exact Finset.mem_union_left _ hmem
  · exact Finset.mem_union_right _ hmem


end
end FerayConjugatePowerWord.Mixture
