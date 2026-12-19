import Conjectures.BukhIndependentDistances.Scale
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition

/-!
# Bukh independent distances: integer matrices from a number field

Given finitely many algebraic complex numbers `z`, the number field they generate has a
rational basis `b`; writing `[x] = ∑ x_k b_k`, there are a common denominator `C` and integer
matrices `A_z` with `[A_z x] = C z [x]` (Section 2 of `finite.md`). An integer matrix that
realizes multiplication by a nonzero number is nonsingular.
-/

namespace BukhIndependentDistances

open Finset

variable {d : ℕ}

/-- The field element with coordinate column `x`. -/
noncomputable def emb (bv : Fin d → ℂ) (x : Fin d → ℤ) : ℂ := ∑ k, (x k : ℂ) * bv k

/-- `A` realizes multiplication by `w` in the coordinates `bv`. -/
def Realizes (bv : Fin d → ℂ) (A : Mat d) (w : ℂ) : Prop :=
  ∀ x : Fin d → ℤ, emb bv (A.mulVec x) = w * emb bv x

lemma emb_add (bv : Fin d → ℂ) (x y : Fin d → ℤ) : emb bv (x + y) = emb bv x + emb bv y := by
  unfold emb; rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun k _ => by push_cast [Pi.add_apply]; ring)

lemma emb_zero (bv : Fin d → ℂ) : emb bv 0 = 0 := by simp [emb]

lemma emb_smul (bv : Fin d → ℂ) (c : ℤ) (x : Fin d → ℤ) : emb bv (c • x) = c * emb bv x := by
  unfold emb; rw [Finset.mul_sum]
  exact Finset.sum_congr rfl (fun k _ => by push_cast [Pi.smul_apply, smul_eq_mul]; ring)

lemma Realizes.sub {bv : Fin d → ℂ} {A A' : Mat d} {w w' : ℂ} (h : Realizes bv A w)
    (h' : Realizes bv A' w') : Realizes bv (A - A') (w - w') := by
  intro x
  rw [Matrix.sub_mulVec]
  have : A.mulVec x - A'.mulVec x = A.mulVec x + (-1 : ℤ) • A'.mulVec x := by
    rw [neg_one_smul]; ring
  rw [this, emb_add, emb_smul, h x, h' x]; push_cast; ring

lemma Realizes.add {bv : Fin d → ℂ} {A A' : Mat d} {w w' : ℂ} (h : Realizes bv A w)
    (h' : Realizes bv A' w') : Realizes bv (A + A') (w + w') := by
  intro x
  rw [Matrix.add_mulVec, emb_add, h x, h' x]; ring

lemma det_ne_zero_of_realizes {bv : Fin d → ℂ} (hinj : ∀ x, emb bv x = 0 → x = 0) {A : Mat d}
    {w : ℂ} (h : Realizes bv A w) (hw : w ≠ 0) : A.det ≠ 0 := by
  classical
  intro hdet
  obtain ⟨v, hv, hAv⟩ := Matrix.exists_mulVec_eq_zero_iff.2 hdet
  have h1 := h v
  rw [hAv, emb_zero] at h1
  have : emb bv v = 0 := by
    rcases mul_eq_zero.1 h1.symm with h2 | h2
    · exact absurd h2 hw
    · exact h2
  exact hv (hinj v this)

lemma exists_common_den {α : Type*} (s : Finset α) (f : α → ℚ) :
    ∃ C : ℕ, 0 < C ∧ ∀ a ∈ s, ∃ n : ℤ, (C : ℚ) * f a = n := by
  classical
  refine ⟨∏ a ∈ s, (f a).den, Finset.prod_pos (fun a _ => (f a).den_pos), fun a ha => ?_⟩
  refine ⟨(∏ b ∈ s.erase a, (f b).den : ℕ) * (f a).num, ?_⟩
  rw [← Finset.mul_prod_erase s _ ha]
  push_cast
  have := Rat.mul_den_eq_num (f a)
  rw [← this]; ring

/-- **Number field lattice.** -/
theorem field_lattice (Z : Finset ℂ) (hZ : ∀ z ∈ Z, IsIntegral ℚ z) :
    ∃ (d : ℕ) (bv : Fin d → ℂ) (C : ℕ) (A : ℂ → Mat d), 0 < d ∧ 0 < C ∧
      (∀ x, emb bv x = 0 → x = 0) ∧ ∀ z ∈ Z, Realizes bv (A z) ((C : ℂ) * z) := by
  classical
  set F := IntermediateField.adjoin ℚ (Z : Set ℂ) with hF
  have : FiniteDimensional ℚ F :=
    IntermediateField.finiteDimensional_adjoin (fun x hx => hZ x (by exact_mod_cast hx))
  set d := Module.finrank ℚ F
  set bas : Module.Basis (Fin d) ℚ F := Module.finBasis ℚ F
  set bv : Fin d → ℂ := fun k => ((bas k : F) : ℂ)
  have hmem : ∀ z ∈ Z, z ∈ F := fun z hz => IntermediateField.subset_adjoin ℚ _ (by simpa using hz)
  let zF : ℂ → F := fun z => if hz : z ∈ Z then ⟨z, hmem z hz⟩ else 0
  have hzF : ∀ z ∈ Z, ((zF z : F) : ℂ) = z := fun z hz => by simp [zF, hz]
  let M : ℂ → Fin d → Fin d → ℚ := fun z k l => bas.repr (zF z * bas l) k
  obtain ⟨C, hC, hCint⟩ := exists_common_den (Z ×ˢ (Finset.univ ×ˢ Finset.univ))
    (fun w : ℂ × Fin d × Fin d => M w.1 w.2.1 w.2.2)
  let A : ℂ → Mat d := fun z k l => ⌊(C : ℚ) * M z k l⌋
  have hA : ∀ z ∈ Z, ∀ k l, ((A z k l : ℤ) : ℚ) = (C : ℚ) * M z k l := by
    intro z hz k l
    obtain ⟨n, hn⟩ := hCint (z, k, l) (by simp [hz])
    simp only [A]
    simp only at hn
    rw [hn, Int.floor_intCast]
  have hdpos : 0 < d := Module.finrank_pos
  refine ⟨d, bv, C, A, hdpos, hC, ?_, ?_⟩
  · intro x hx
    have h1 : ((∑ k, ((x k : ℚ) • bas k) : F) : ℂ) = 0 := by
      rw [IntermediateField.coe_sum]
      simp only [IntermediateField.coe_smul]
      rw [← hx]; unfold emb
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Rat.smul_def]; push_cast; rfl
    have h2 : (∑ k, ((x k : ℚ) • bas k) : F) = 0 := by exact_mod_cast h1
    have h3 := (Fintype.linearIndependent_iff.1 bas.linearIndependent) (fun k => (x k : ℚ)) h2
    funext k; exact_mod_cast h3 k
  · intro z hz x
    have hmul : ∀ l, z * bv l = ∑ k, (M z k l : ℂ) * bv k := by
      intro l
      have := bas.sum_repr (zF z * bas l)
      have h2 : ((zF z * bas l : F) : ℂ) = ((∑ k, bas.repr (zF z * bas l) k • bas k : F) : ℂ) := by
        rw [this]
      rw [IntermediateField.coe_mul, hzF z hz, IntermediateField.coe_sum] at h2
      rw [h2]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [IntermediateField.coe_smul, Rat.smul_def]
    have hAc : ∀ k l, ((A z k l : ℤ) : ℂ) = (C : ℂ) * (M z k l : ℂ) := by
      intro k l
      have h2 : (((A z k l : ℤ) : ℚ) : ℂ) = (((C : ℚ) * M z k l : ℚ) : ℂ) := by
        rw [hA z hz k l]
      push_cast at h2; exact h2
    unfold emb Matrix.mulVec dotProduct
    push_cast
    simp_rw [hAc]
    rw [Finset.mul_sum]
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun l _ => ?_)
    rw [show (C : ℂ) * z * ((x l : ℂ) * bv l) = (C : ℂ) * (x l : ℂ) * (z * bv l) by ring,
      hmul l, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    ring

end BukhIndependentDistances
