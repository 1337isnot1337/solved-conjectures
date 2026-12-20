import Conjectures.GrekosGrowthForce
import Conjectures.GrekosGrowthSplit

/-! A tail supplying all row representations while forcing a complete
row in any representation of the chosen multiple of the period. The
tail may remain restricted past that multiple. -/

namespace GrekosOrderGrowth
open Finset RowDevice
noncomputable section

theorem device {I : Type} [Fintype I] [Nonempty I] {P : Set ℕ} {h m : ℕ}
    (a : Scheme I) (hh : 3 ≤ h) (op : Ordinary P h m) (R r : ℕ)
    (hr : 1 ≤ r) (_hr' : r ≤ 2*h)
    (lengths : ∀ i, 2 ≤ a.len i ∧ a.len i ≤ 2*h-2)
    (allowed : ∀ i j, a.value i j ∈ P) :
    ∃ T H N, Device a P T m R r H N := by
  classical
  let K := level h m R
  let H := 4*K
  let F := r+2
  have hF : 2 ≤ F := by unfold F; omega
  have hu : 2*h*((R+2)*m)+R < K := level_large op.pos
  have hi : R < H := by unfold H; omega
  have hm : m ∣ H := dvd_mul_of_dvd_right (period_level h m R) _
  have hp (i) : 0 < a.len i := lt_of_lt_of_le (by decide) (lengths i).1
  obtain ⟨L,hl,all⟩ := choices a hp
  refine ⟨RowDevice.tail a P F L m H R,H,target H F L.length,hi,target_high hF hl,
    dvd_mul_of_dvd_left hm _,fun _ ht => ⟨ht.1,ht.2.1⟩,?_,force le_rfl (by omega) all⟩
  intro i n hn c hc eq
  have len := lengths i
  obtain ⟨Q,b,hb,e⟩ := RowDevice.split op.pos (period_level h m R) hu len.1
    (by omega) (a.value i) hn hc eq
  obtain ⟨q,hq,t⟩ := distribute (by omega : 0 < F) L i (hp i) Q
  refine ⟨fun j => b j + H*q j,?_,?_⟩
  · intro j
    obtain ⟨lo,up,res⟩ := hb j
    have same : b j + H*q j ≡ a.value i j [MOD m] :=
      (Nat.add_modEq_left_iff.mpr (dvd_mul_of_dvd_left hm _)).trans res
    exact ⟨lt_of_lt_of_le lo (Nat.le_add_right _ _),
      (op.periodic _ _ same).mpr (allowed i j),
      Or.inr ⟨i,j,same,b j,q j,up,rfl,hq j⟩⟩
  rw [sum_add_distrib,← mul_sum,t,← e,Nat.add_sub_cancel]

end
end GrekosOrderGrowth
