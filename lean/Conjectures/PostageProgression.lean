import Conjectures.PostageGuard

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

variable {M : Moduli I} {D c : ℕ}

def Dirichlet :=
  ∀ n q a : ℕ, q ≠ 0 → a.Coprime q → ∃ p > n, p.Prime ∧ p ≡ a [MOD q]

theorem shifted_prime (hd : Dirichlet) (hD : 0 < D) (h₂ : 2 ∣ D)
    (f : I → ℕ) (n : ℕ) :
    ∃ p > n, p.Prime ∧ D ∣ p-1 ∧ ∀ i, Nat.Coprime (p-1) (p+f i*D) := by
  let C := ∏ i, (1 + f i*D)
  have hc : 0 < C := prod_pos (fun _ _ => by omega)
  have he : Nat.Coprime D C :=
    Nat.coprime_prod_right_iff.mpr fun i _ =>
      (Nat.coprime_add_mul_right_right _ _ _).mpr (Nat.coprime_one_right _)
  obtain ⟨a,ha,hb⟩ := Nat.chineseRemainder he 1 2
  have ht : Nat.Coprime a (D*C) := by
    rw [Nat.coprime_mul_iff_right,Nat.coprime_iff_gcd_eq_one,ha.gcd_eq,
      Nat.coprime_iff_gcd_eq_one,hb.gcd_eq]
    exact ⟨Nat.coprime_one_left _,he.of_dvd_left h₂⟩
  obtain ⟨p,hp,hq,hr⟩ := hd n (D*C) a (mul_pos hD hc).ne' ht
  have hu := (hr.of_dvd (dvd_mul_right D C)).trans ha
  have hv := (hr.of_dvd (dvd_mul_left C D)).trans hb
  have h₁ := hq.pos
  have hw : p-1 ≡ 1 [MOD C] := Nat.ModEq.sub_right h₁ (by decide : 1 ≤ 2) hv
  have hx : Nat.Coprime (p-1) C := by
    rw [Nat.coprime_iff_gcd_eq_one,hw.gcd_eq]
    exact Nat.coprime_one_left _
  refine ⟨p,hp,hq,hu.symm.dvd',fun i => ?_⟩
  rw [show p + f i * D = (p-1) + (1 + f i * D) by omega,Nat.coprime_self_add_right]
  exact (Nat.coprime_prod_right_iff.mp hx) i (mem_univ i)

def numbering (o : I) [DecidableEq I] (i : I) := if i = o then 0 else idx I i + 1

theorem numbering_inj [DecidableEq I] (o : I) : Function.Injective (numbering o) := by
  intro i j he
  unfold numbering at he
  split at he <;> split at he <;> first | grind | exact idx_inj _ (Nat.succ.inj he)

theorem numbering_le [DecidableEq I] (o i : I) : numbering o i ≤ Fintype.card I := by
  unfold numbering
  split
  · exact Nat.zero_le _
  exact idx_lt _ _

end
end Postage
