import Conjectures.TenCycleUnion
import Conjectures.TenCycleSize
import Conjectures.TenCycleVolume
import Conjectures.TenCycleSupply

/-! Fit a sparse incidence graph to any sufficiently large order n.
The auxiliary point set is enlarged only after the lines are sampled. -/

namespace DukeErdosRodlTenCycles.Sample
open Finset
open scoped Classical
noncomputable section

variable {r D C k n T c : ℕ}

theorem witness (hk : 16 ≤ k) (hr : 2*k ≤ r) (hc : 21 ≤ C)
    (hd : D = r^(k*(k-2)-21)) (large : cutoff C ≤ r) (limit : n ≤ r^(C-20))
    (ht : r*r^k ≤ T) (fit : 2^(k+2) * T^k * D ≤ n) :
    ∃ (I U : Type) (_ : Fintype I) (_ : Fintype U) (_ : DecidableEq U)
      (f : I → Finset U) (c : ℕ),
      0 < c ∧ D = r*c ∧ Sparse f r D C ∧ Fintype.card I + Fintype.card U*c = n ∧
      T^k*D ≤ 4*Fintype.card I := by
  let s := r^(k*(k-2)-1)
  have hr' : 0 < r := by omega
  have tp : 0 < T := (by positivity : 0 < r*r^k).trans_le ht
  obtain ⟨hd',hs,c,cp,dc⟩ := degrees (s:=s) hk hr' hd rfl
  obtain ⟨P,Λ,p,l,pts,lh,hp,hl,deg⟩ := supply k r T s hk hr ht rfl
  have b := budget dc fit
  rw [← hp] at b
  have x : Fintype.card P ≤ r^C := calc
    _ ≤ Fintype.card P*c := Nat.le_mul_of_pos_right _ cp
    _ ≤ n := by omega
    _ ≤ _ := limit.trans (Nat.pow_le_pow_right hr' (by omega))
  have y : Fintype.card Λ ≤ r^C := calc
    _ = T^k*D*r^20 := by rw [hl,hs,mul_assoc]
    _ ≤ r^(C-20)*r^20 := Nat.mul_le_mul_right _ ((show T^k*D ≤ n by omega).trans limit)
    _ = _ := by rw [← pow_add,Nat.sub_add_cancel (by omega)]
  obtain ⟨F,lo,up,a⟩ := keep lh hl deg large (by positivity : 0 < T^k) hd' hs
    (by omega) x y
  rw [← Fintype.card_coe] at lo up
  obtain ⟨I,U,i,u,e,f,g,num,low⟩ := exact_size a (by omega) (by positivity : 0 < T^k)
    cp dc lo ((Nat.add_le_add_right up _).trans b)
  exact ⟨I,U,i,u,e,f,c,cp,dc,g,num,low⟩

end
end DukeErdosRodlTenCycles.Sample
