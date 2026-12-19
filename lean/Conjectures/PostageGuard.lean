import Conjectures.PostageUnique
import Conjectures.PostageGrid

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

variable {n H : ℕ} {A : Type} [Fintype A] {F : A → I → J → ℤ}

def Safe (F : A → I → J → ℤ) (D H : ℕ) :=
  0 < D ∧ 2 ∣ D ∧ (Fintype.card I).factorial ∣ D ∧
  ∀ a, ∃ U d, Inverts (F a) U d ∧ d ∣ D ∧ loss (F a) U (Fintype.card I*D) ≤ H

theorem guard (hr : ∀ a, Regular (F a)) : ∃ D H, Safe F D H := by
  classical
  unfold Regular at hr
  choose U d hi using hr
  let D := 2 * ((Fintype.card I).factorial * ∏ a, d a)
  let b (a : A) := loss (F a) (U a) (Fintype.card I*D)
  refine ⟨D,∑ a, b a,?_,dvd_mul_right _ _,dvd_mul_of_dvd_right (dvd_mul_right _ _) _,?_⟩
  · exact mul_pos (by decide) (mul_pos (Nat.factorial_pos _) (prod_pos fun a _ => (hi a).pos))
  intro a
  exact ⟨U a,d a,hi a,dvd_mul_of_dvd_right (dvd_mul_of_dvd_right
    (dvd_prod_of_mem d (mem_univ a)) _ ) _,single_le_sum (f:=b) (fun _ _ => Nat.zero_le _)
    (mem_univ a)⟩

def Cluster (M : Moduli I) (p D : ℕ) :=
  ∀ i, p ≤ M.m i ∧ M.m i ≤ p+Fintype.card I*D ∧ (D:ℤ) ∣ (M.m i:ℤ)-1

omit [Fintype A] in
theorem Safe.solve (hs : Safe F D H) (hm : Cluster M p D) (hn : n+H ≤ p)
    (a : A) {x y : J → ℤ} (hx : ∀ j, tight n (x j) (y j))
    (hw : ∀ i, (M.m i:ℤ) ∣ act (F a) x i - act (F a) y i) : x = y := by
  obtain ⟨U,d,hi,hd,hb⟩ := hs.2.2.2 a
  exact hi.separate (M:=M) (D:=Fintype.card I*D) (p:=p)
    (fun i => ⟨(hm i).1,(hm i).2.1⟩)
    (fun i => dvd_trans (by exact_mod_cast hd : (d:ℤ) ∣ D) (hm i).2.2)
    ((Nat.add_le_add_left hb _).trans hn) hx hw

theorem clustered (hp : 0 < p) (hd : D ∣ p-1)
    {f : I → ℕ} (hf : ∀ i, f i ≤ Fintype.card I)
    (he : ∀ i, M.m i = p+f i*D) : Cluster M p D := by
  intro i
  rw [he]
  refine ⟨Nat.le_add_right _ _,Nat.add_le_add_left (Nat.mul_le_mul_right _ (hf i)) _,?_⟩
  rw [Nat.cast_add,Nat.cast_mul,add_sub_right_comm,← Int.ofNat_one,← Int.ofNat_sub hp]
  exact dvd_add (by exact_mod_cast hd) (dvd_mul_left _ _)

end
end Postage
