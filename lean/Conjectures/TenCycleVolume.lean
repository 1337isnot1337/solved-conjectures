import Conjectures.TenCyclePad

/-! Meeting a prescribed vertex count. Dropping at most c lines fixes
the residue modulo c. Isolated points fill the remainder. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

theorem adjust {m p c n : ℕ} (hc : 0 < c) (h : c ≤ m) (fit : m + p*c ≤ n) :
    ∃ l t : ℕ, l ≤ m ∧ m ≤ l+c ∧ l + (p+t)*c = n := by
  let d := n - (m+p*c)
  have divi := Nat.mod_add_div d c
  have sm := Nat.mod_lt d hc
  refine ⟨m + d%c - c,d/c+1,by omega,by omega,?_⟩
  rw [add_mul,add_mul,one_mul,mul_comm (d/c)]
  have : d + (m+p*c) = n := Nat.sub_add_cancel fit
  omega

theorem exact_size {Λ P : Type} [Fintype Λ] [Fintype P] [DecidableEq P]
    {pts : Λ → Finset P} {r D C n c Q : ℕ} (s : Sparse pts r D C)
    (hr : 4 ≤ r) (hq : 1 ≤ Q) (hc : 0 < c) (hd : D = r*c)
    (lo : Q*D ≤ 2*Fintype.card Λ) (fit : Fintype.card Λ + Fintype.card P*c ≤ n) :
    ∃ (I U : Type) (_ : Fintype I) (_ : Fintype U) (_ : DecidableEq U) (f : I → Finset U),
      Sparse f r D C ∧ Fintype.card I + Fintype.card U*c = n ∧
      Q*D ≤ 4*Fintype.card I := by
  have cap : 4*c ≤ Q*D := calc
    _ ≤ r*c := Nat.mul_le_mul_right _ hr
    _ = D := hd.symm
    _ ≤ _ := Nat.le_mul_of_pos_left D hq
  obtain ⟨l,t,hl,keep,num⟩ := adjust hc (by omega) fit
  let e : Fin l ↪ Λ := (Fin.castLEEmb hl).trans (Fintype.equivFin Λ).symm.toEmbedding
  let j : P ↪ P ⊕ Fin t := ⟨Sum.inl,Sum.inl_injective⟩
  have hd' : 0 < D := hd.symm ▸ Nat.mul_pos (by omega) hc
  refine ⟨Fin l,P ⊕ Fin t,inferInstance,inferInstance,inferInstance,_,
    (s.restrict e).pad j hd' (by omega),?_,?_⟩
  · simpa only [Fintype.card_fin,Fintype.card_sum] using num
  rw [Fintype.card_fin]
  omega

end
end DukeErdosRodlTenCycles.Sample
