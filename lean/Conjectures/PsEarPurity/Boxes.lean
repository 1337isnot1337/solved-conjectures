import Conjectures.PsEarPurity.Faces
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi

/-!
# Boxes of monomials

The box with side lengths `b` consists of the monomials whose exponent of the variable `i` is less
than `b i`. A union of boxes with the same total side length is a pure multicomplex.
-/

namespace PsEarPurity

open Finset Polynomial

variable {ι : Type*} [Fintype ι]

/-- The generating polynomial of a finite set of monomials by degree. -/
noncomputable def gf (M : Finset (ι → ℕ)) : ℤ[X] := ∑ v ∈ M, X ^ deg v

theorem coeff_gf (M : Finset (ι → ℕ)) (j : ℕ) : (gf M).coeff j = degreeCount M j := by
  simp only [gf, finsetSum_coeff, coeff_X_pow, degreeCount, card_filter, Nat.cast_sum]
  exact sum_congr rfl fun v _ => by simp [eq_comm]

variable [DecidableEq ι]

/-- The monomials whose exponent of `i` is less than `b i`. -/
def box (b : ι → ℕ) : Finset (ι → ℕ) := Fintype.piFinset fun i => range (b i)

theorem mem_box {b v : ι → ℕ} : v ∈ box b ↔ ∀ i, v i < b i := by simp [box]

theorem gf_piFinset (S : ι → Finset ℕ) :
    gf (Fintype.piFinset S) = ∏ i, ∑ e ∈ S i, (X : ℤ[X]) ^ e := by
  rw [prod_univ_sum, gf]
  exact sum_congr rfl fun v _ => by rw [deg, prod_pow_eq_pow_sum]

theorem gf_box (b : ι → ℕ) : gf (box b) = ∏ i, br (b i) := gf_piFinset _

theorem sum_Ico_pow (u c : ℕ) : ∑ e ∈ Ico u (u + c), (X : ℤ[X]) ^ e = X ^ u * br c := by
  rw [sum_Ico_eq_sum_range, br, mul_sum, add_tsub_cancel_left]
  exact sum_congr rfl fun k _ => pow_add _ _ _

/-- The part of a box with exponent at least `u` in the direction `i`, where the box has length
`u + c`. -/
theorem gf_box_ge {b : ι → ℕ} {i : ι} {u c : ℕ} (h : b i = u + c) :
    gf {v ∈ box b | u ≤ v i} = X ^ u * (br c * ∏ j ∈ univ.erase i, br (b j)) := by
  have h1 : {v ∈ box b | u ≤ v i} =
      Fintype.piFinset fun j => if j = i then Ico u (u + c) else range (b j) := by
    ext v
    simp only [mem_filter, mem_box, Fintype.mem_piFinset]
    constructor
    · rintro ⟨h1, h2⟩ j
      split_ifs with hj
      · subst hj
        exact mem_Ico.2 ⟨h2, h ▸ h1 j⟩
      · exact mem_range.2 (h1 j)
    · intro h1
      have h2 := h1 i
      simp only [ite_true, mem_Ico] at h2
      refine ⟨fun j => ?_, h2.1⟩
      by_cases hj : j = i
      · subst hj
        rw [h]
        exact h2.2
      · simpa [hj] using h1 j
  rw [h1, gf_piFinset, ← mul_prod_erase univ _ (mem_univ i), ite_eq_left rfl, ← mul_assoc]
  congr 1
  · exact sum_Ico_pow u c
  · exact prod_congr rfl fun j hj => by rw [ite_eq_right (ne_of_mem_erase hj), br]

omit [DecidableEq ι] in
theorem gf_union {A B : Finset (ι → ℕ)} [DecidableEq (ι → ℕ)] (h : Disjoint A B) :
    gf (A ∪ B) = gf A + gf B := sum_union h

/-- A nonempty union of boxes with positive sides of the same total length is pure. -/
theorem isPure_of_boxes {M : Finset (ι → ℕ)} {d : ℕ} (Bs : Set (ι → ℕ)) (hne : Bs.Nonempty)
    (hM : ∀ v, v ∈ M ↔ ∃ b ∈ Bs, v ∈ box b)
    (hB : ∀ b ∈ Bs, (∀ i, 0 < b i) ∧ ∑ i, b i = d + Fintype.card ι) :
    IsPureMulticomplex d M := by
  refine ⟨?_, fun v hv w hw => ?_, fun v hv => ?_⟩
  · obtain ⟨b, hb⟩ := hne
    exact ⟨0, (hM _).2 ⟨b, hb, mem_box.2 (hB b hb).1⟩⟩
  · obtain ⟨b, hb, hvb⟩ := (hM v).1 hv
    exact (hM w).2 ⟨b, hb, mem_box.2 fun i => (hw i).trans_lt (mem_box.1 hvb i)⟩
  · obtain ⟨b, hb, hvb⟩ := (hM v).1 hv.prop
    have h1 : (fun i => b i - 1) ∈ M :=
      (hM _).2 ⟨b, hb, mem_box.2 fun i => Nat.sub_lt ((hB b hb).1 i) one_pos⟩
    have h2 : v = fun i => b i - 1 :=
      le_antisymm (fun i => Nat.le_sub_one_of_lt (mem_box.1 hvb i))
        (hv.le_of_ge h1 fun i => Nat.le_sub_one_of_lt (mem_box.1 hvb i))
    have h3 : deg v + Fintype.card ι = ∑ i, b i := by
      rw [h2, deg, ← card_univ, card_eq_sum_ones, ← sum_add_distrib]
      exact sum_congr rfl fun i _ => Nat.sub_add_cancel ((hB b hb).1 i)
    have := (hB b hb).2
    omega

omit [DecidableEq ι] in
/-- A pure multicomplex in any finite set of variables gives a pure O-sequence. -/
theorem IsPureMulticomplex.isPureOSequence {M : Finset (ι → ℕ)} {d : ℕ} {h : ℕ → ℤ}
    (hM : IsPureMulticomplex d M) (hh : ∀ j ≤ d, h j = (gf M).coeff j) : IsPureOSequence d h := by
  classical
  let e := (Fintype.equivFin ι).arrowCongr (Equiv.refl ℕ)
  have hle : ∀ v w, e v ≤ e w ↔ v ≤ w := fun v w =>
    ⟨fun h i => by simpa [e] using h (Fintype.equivFin ι i), fun h i => h _⟩
  have hdeg : ∀ v, deg (e v) = deg v := fun v =>
    Equiv.sum_comp (Fintype.equivFin ι).symm fun i => v i
  have hmem : ∀ v, e v ∈ M.map e.toEmbedding ↔ v ∈ M := fun v => by simp
  refine ⟨_, M.map e.toEmbedding, ⟨by simpa using hM.nonempty, ?_, ?_⟩, fun j hj => ?_⟩
  · intro v hv w hw
    obtain ⟨v, rfl⟩ := e.surjective v
    obtain ⟨w, rfl⟩ := e.surjective w
    exact (hmem _).2 (hM.lower v ((hmem _).1 hv) w ((hle _ _).1 hw))
  · intro v hv
    obtain ⟨v, rfl⟩ := e.surjective v
    rw [hdeg]
    exact hM.deg_eq v ⟨(hmem _).1 hv.prop, fun w hw hvw =>
      (hle _ _).1 (hv.le_of_ge ((hmem _).2 hw) ((hle _ _).2 hvw))⟩
  · rw [hh j hj, coeff_gf, degreeCount, degreeCount, filter_map, card_map]
    congr 2
    exact filter_congr fun v _ => by simp [hdeg]

end PsEarPurity
