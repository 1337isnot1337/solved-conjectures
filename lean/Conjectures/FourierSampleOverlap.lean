import Conjectures.FourierSampleJoint

namespace FourierDim.Sample
open Finset ABSS Circuits
open scoped Classical

variable {V : Type} [DecidableEq V] {R : Finset (V × V)} {M p : ℝ}

theorem same_count (R : Finset (V × V)) (e : V × V) :
    ((R.filter (same e)).card:ℝ) ≤ 2 := by
  have sub : R.filter (same e) ⊆ {e,e.swap} := by
    intro f m
    simpa only [mem_insert,mem_singleton,same] using (mem_filter.mp m).2
  have h := (card_le_card sub).trans (card_insert_le _ _)
  rw [card_singleton] at h
  exact_mod_cast h

theorem incident_count (symm : ∀ e ∈ R, e.swap ∈ R)
    (cap : ∀ x, ((R.filter fun e => e.1 = x).card:ℝ) ≤ M) (e : V × V) :
    ((R.filter (incident e)).card:ℝ) ≤ 4*M := by
  let row := fun x => R.filter fun f => f.1 = x
  let W := row e.1 ∪ row e.2
  have contains (f : V × V) (m : f ∈ R) (h : f.1 ∈ ends e) : f ∈ W := by
    rcases mem_insert.mp h with a|b
    · exact mem_union_left _ (mem_filter.mpr ⟨m,a⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨m,mem_singleton.mp b⟩)
  have sub : R.filter (incident e) ⊆ W ∪ W.image Prod.swap := by
    intro f t
    obtain ⟨m,h|h⟩ := mem_filter.mp t
    · exact mem_union_left _ (contains f m h)
    exact mem_union_right _ (mem_image.mpr ⟨f.swap,contains f.swap (symm f m) h,rfl⟩)
  have h : (W.card:ℝ) ≤ M + M := by
    have a : W.card ≤ (row e.1).card + (row e.2).card := card_union_le _ _
    exact le_trans (by exact_mod_cast a : (W.card:ℝ) ≤ (row e.1).card + ((row e.2).card:ℝ))
      (add_le_add (cap e.1) (cap e.2))
  have bound := (card_le_card sub).trans
    ((card_union_le _ _).trans (Nat.add_le_add_left card_image_le _))
  exact (Nat.cast_le (α:=ℝ) |>.mpr bound).trans (by rw [Nat.cast_add]; linarith only [h])

theorem joint_sum [Fintype V] (lp : 0 ≤ p) (up : p ≤ 1)
    (loop : ∀ e ∈ R, e.1 ≠ e.2) (symm : ∀ e ∈ R, e.swap ∈ R)
    (cap : ∀ x, ((R.filter fun e => e.1 = x).card:ℝ) ≤ M)
    (e : V × V) (m : e ∈ R) :
    (∑ f ∈ R, avg (draw p) (fun ω => seen e ω * seen f ω)) ≤
      R.card*p^4 + 2*p^2 + 4*M*p^3 := by
  apply (sum_le_sum (fun f t => joint_bound lp up (loop e m) (loop f t))).trans
  rw [sum_add_distrib,sum_add_distrib,← sum_filter,← sum_filter]
  simp only [sum_const,nsmul_eq_mul]
  exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_right (same_count R e) (sq_nonneg p)))
    (mul_le_mul_of_nonneg_right (incident_count symm cap e) (by positivity))

end FourierDim.Sample
