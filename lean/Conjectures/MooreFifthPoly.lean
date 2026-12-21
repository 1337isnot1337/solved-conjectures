import Conjectures.MooreFifthEntry

namespace MooreGap.Fifth
open Finset Matrix Spectrum EvenWalk
open scoped Classical
noncomputable section

open Polynomial

theorem drop {q : ℤ[X]} (hm : q.Monic) (sp : (q.map (Int.castRingHom ℝ)).Splits)
    {t : ℤ} {R : Multiset ℝ}
    (eq : (q.map (Int.castRingHom ℝ)).roots = {(t:ℝ)} + R) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = R := by
  let φ := Int.castRingHom ℝ
  have hd : q.IsRoot t := by
    have root : φ t ∈ (q.map φ).roots := by
      change (t:ℝ) ∈ (q.map (Int.castRingHom ℝ)).roots
      rw [eq]
      simp
    exact (isRoot_of_mem_roots root).of_map (Int.cast_injective (α := ℝ))
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hd
  have monic : p.Monic := (monic_X_sub_C _).of_mul_monic_left (hp ▸ hm)
  have prod : q.map φ = (X - C (t:ℝ)) * p.map φ := by
    rw [hp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C]
    rfl
  rw [prod] at sp eq
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (monic.map φ).ne_zero),roots_X_sub_C] at eq
  exact ⟨p,monic,splits_X_sub_C_mul_iff.mp sp,add_left_cancel eq⟩

variable {V : Type} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {d : ℕ} {c : G.Coloring (Fin 2)} {σ : ℝ}

theorem peel (U : Joint.Data G d 4 c σ) {l : V} {S : Finset V}
    (hl : l ∈ S) (out : l ∉ other U) {q : ℤ[X]} (hm : q.Monic)
    (sp : (q.map (Int.castRingHom ℝ)).Splits)
    (eq : (q.map (Int.castRingHom ℝ)).roots = S.val.map (y U)) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = (S.erase l).val.map (y U) := by
  refine drop (t:=2*(d:ℤ)^2-3*((d:ℤ)-1)) hm sp ?_
  rw [← principal U l out,eq,erase_val S l,← Multiset.map_singleton,← Multiset.map_add,
    Multiset.singleton_add,Multiset.cons_erase hl]

theorem poly (h : Data G d 4 c σ) (U : Joint.Data G d 4 c σ) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = (other U).val.map (y U) := by
  obtain ⟨q,mq,sq,rq⟩ := Joint.charpoly U.herm (y_eig U) (integral h)
  obtain ⟨p,mp,sp,rp⟩ := peel U (mem_univ U.i) (by simp [mem_other]) mq sq rq
  exact peel U (mem_erase.mpr ⟨U.ne,mem_univ _⟩) (by simp [mem_other]) mp sp rp

end
end MooreGap.Fifth
