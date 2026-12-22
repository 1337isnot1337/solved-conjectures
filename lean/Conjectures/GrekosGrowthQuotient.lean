import Conjectures.GrekosGrowthChoices

/-! Missing one base place gives a small representative modulo the
next place for every summand. Adding H to their sum then contradicts
divisibility, including all carries from the small remainders. -/

namespace GrekosOrderGrowth.RowDevice
open Finset
noncomputable section

def target (H F p : ℕ) := H*(F^p-1)

variable {r F H p d : ℕ}

theorem target_high (hF : 2 ≤ F) (hp : 0 < p) : H ≤ target H F p := by
  have e : 2 ≤ F^p := hF.trans (le_self_pow₀ (by omega) hp.ne')
  exact Nat.le_mul_of_pos_right H (by omega : 0 < F^p-1)

theorem target_add (hF : 0 < F) : target H F p + H = H*F^p := by
  have h : 0 < F^p := by positivity
  rw [target,← Nat.mul_succ,Nat.succ_eq_add_one,Nat.sub_add_cancel h]

theorem obstruction (hf : r+2 ≤ F) (hh : 0 < H) (hd : d < p)
    (x : Fin r → ℕ) (hx : ∑ j, x j = target H F p)
    (low : ∀ j, ∃ z < H*F^d, x j ≡ z [MOD H*(F^d * F)]) : False := by
  have hp : 0 < F := by omega
  let D := H*F^d
  have hD : H ≤ D := Nat.le_mul_of_pos_right _ (by positivity)
  choose z hz he using low
  have e := (total univ he).add_right H
  rw [hx,target_add hp] at e
  have dv : H*(F^d * F) ∣ H*F^p := by
    rw [← pow_succ]
    exact Nat.mul_dvd_mul_left H (pow_dvd_pow F hd)
  have dz : H*(F^d * F) ∣ (∑ j, z j) + H :=
    Nat.modEq_zero_iff_dvd.mp (e.symm.trans dv.modEq_zero_nat)
  have le : ∑ j, z j ≤ r*D := by
    simpa using sum_le_sum (s:=univ) (g:=fun _ => D) (fun j _ => (hz j).le)
  have hit := Nat.le_of_dvd (by omega) dz
  rw [← mul_assoc,mul_comm] at hit
  have too := Nat.mul_le_mul_right D hf
  rw [add_mul,two_mul] at too
  change F*D ≤ _ at hit
  omega

variable {I : Type} {a : Scheme I} {L : List (Choice a)} {m : ℕ}

def Matches (a : Scheme I) (F : ℕ) (L : List (Choice a)) (m H x : ℕ) (i : I)
    (j : Fin (a.len i)) : Prop :=
  x ≡ a.value i j [MOD m] ∧
    ∃ b q, b < H ∧ x = b + H*q ∧ Permit a F L i j q

def tail (a : Scheme I) (P : Set ℕ) (F : ℕ) (L : List (Choice a)) (m H R : ℕ) : Set ℕ :=
  {x | R < x ∧ x ∈ P ∧ (x < H ∨ ∃ i j, Matches a F L m H x i j)}

theorem Matches.low {x : ℕ} {i : I} {j : Fin (a.len i)}
    (h : Matches a F L m H x i j) {A B : List (Choice a)} {u : Choice a}
    (e : L = A ++ u :: B) (ne : u i ≠ j) :
    ∃ y < H*F^A.length, x ≡ y [MOD H*(F^A.length * F)] := by
  obtain ⟨_,b,q,hb,rfl,hq⟩ := h
  obtain ⟨z,hz,eq⟩ := hq A u B e ne
  exact ⟨b+H*z,small hb hz,(eq.mul_left' H).add_left b⟩

end
end GrekosOrderGrowth.RowDevice
