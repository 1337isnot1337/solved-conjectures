import Conjectures.MooreSpectrumRoots

namespace MooreGap.Bi
open Polynomial Matrix Spectrum Finset
noncomputable section

theorem drop {q : ℤ[X]} (hm : q.Monic) (sp : (q.map (Int.castRingHom ℝ)).Splits)
    {d : ℕ} {R : Multiset ℝ}
    (eq : (q.map (Int.castRingHom ℝ)).roots = {-(d:ℝ)} + R) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = R := by
  let φ := Int.castRingHom ℝ
  have mapped : φ (-(d:ℤ)) = -(d:ℝ) := by rw [map_neg,map_natCast]
  have hd : q.IsRoot (-(d:ℤ)) := by
    have root : φ (-(d:ℤ)) ∈ (q.map φ).roots := by rw [mapped,eq]; simp
    exact (isRoot_of_mem_roots root).of_map (Int.cast_injective (α := ℝ))
  obtain ⟨p,hp⟩ := dvd_iff_isRoot.mpr hd
  have monic : p.Monic := (monic_X_sub_C _).of_mul_monic_left (hp ▸ hm)
  have prod : q.map φ = (X - C (-(d:ℝ))) * p.map φ := by
    rw [hp,Polynomial.map_mul,Polynomial.map_sub,Polynomial.map_X,Polynomial.map_C,mapped]
  rw [prod] at sp eq
  rw [roots_mul (mul_ne_zero (X_sub_C_ne_zero _) (monic.map φ).ne_zero),roots_X_sub_C] at eq
  exact ⟨p,monic,splits_X_sub_C_mul_iff.mp sp,add_left_cancel eq⟩

variable {V : Type} [Fintype V] [DecidableEq V] {A : Matrix V V ℝ}

theorem remove_two (h : A.IsHermitian)
    {q : ℤ[X]} (monic : q.Monic) (lift : q.map (Int.castRingHom ℝ) = A.charpoly)
    {d : ℕ} {i j : V} (hi : h.eigenvalues i = d)
    (hj : h.eigenvalues j = -(d:ℝ)) (ne : j ≠ i) :
    ∃ p : ℤ[X], p.Monic ∧ (p.map (Int.castRingHom ℝ)).Splits ∧
      (p.map (Int.castRingHom ℝ)).roots = (((univ.erase i).erase j).val.map h.eigenvalues) ∧
      A.charpoly.roots = {(d:ℝ)} + ({-(d:ℝ)} + (p.map (Int.castRingHom ℝ)).roots) := by
  obtain ⟨b,mb,sb,rb⟩ := remove_principal h monic lift i hi
  let R := ((univ.erase i).erase j).val.map h.eigenvalues
  have cancel : ((univ.erase i).val.map h.eigenvalues) = {-(d:ℝ)} + R := by
    have mem : j ∈ (univ.erase i).val := mem_erase.mpr ⟨ne,mem_univ _⟩
    unfold R
    rw [← hj,erase_val (univ.erase i) j,← Multiset.map_singleton,← Multiset.map_add,Multiset.singleton_add,
      Multiset.cons_erase mem]
  obtain ⟨p,mp,sp,roots⟩ := drop mb sb (rb.trans cancel)
  exact ⟨p,mp,sp,roots,by rw [root_list h i,hi,cancel,roots]⟩

end
end MooreGap.Bi
