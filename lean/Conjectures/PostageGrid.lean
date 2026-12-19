import Conjectures.PostageModuli

namespace Postage
open Finset
noncomputable section

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J]
  {i j : I} {x y : ℤ} {u v p k D : ℕ}

theorem stride_coprime (hu : u < v) (hv : v ≤ k) (hk : k.factorial ∣ D)
    (hp : D ∣ p-1) (hp' : 0 < p) :
    Nat.Coprime (p+u*D) (p+v*D) := by
  apply Nat.coprime_of_dvd'
  intro q hq h₁ h₂
  have hs : q ∣ (v-u)*D := by
    rw [Nat.sub_mul]
    simpa only [Nat.add_sub_add_left] using Nat.dvd_sub h₂ h₁
  have hd : q ∣ D := by
    rcases hq.dvd_mul.mp hs with h|h
    · exact h.trans ((Nat.dvd_factorial (by omega) (by omega : v-u ≤ k)).trans hk)
    exact h
  have ht : q ∣ p := (Nat.dvd_add_iff_left (dvd_mul_of_dvd_right hd u)).mpr h₁
  have hf := Nat.dvd_sub ht (hd.trans hp)
  rwa [show p-(p-1) = 1 by omega] at hf

def idx (I : Type) [Fintype I] (i : I) := (Fintype.equivFin I i).val

theorem idx_inj (I : Type) [Fintype I] : Function.Injective (idx I) :=
  fun _ _ he => (Fintype.equivFin I).injective (Fin.ext he)

theorem idx_lt (I : Type) [Fintype I] (i : I) : idx I i < Fintype.card I :=
  (Fintype.equivFin I i).isLt

def grid (I : Type) [Fintype I] (p D : ℕ) (hp : 0 < p) (hd : D ∣ p-1)
    (hf : (Fintype.card I).factorial ∣ D) : Moduli I where
  m i := p + idx I i * D
  pos _ := by omega
  cop := by
    intro i j h
    rcases lt_or_gt_of_ne ((idx_inj I).ne h) with hl|hl
    · exact stride_coprime hl (idx_lt I j).le hf hd hp
    · exact (stride_coprime hl (idx_lt I i).le hf hd hp).symm

theorem grid_size (I : Type) [Fintype I] (hp : 0 < p) (hd : D ∣ p-1)
    (hf : (Fintype.card I).factorial ∣ D) :
    p^Fintype.card I ≤ (grid I p D hp hd hf).volume ∧
    (grid I p D hp hd hf).volume ≤ (p+Fintype.card I*D)^Fintype.card I := by
  have h₁ (x : ℕ) : (∏ _ : I, x) = x ^ Fintype.card I := by simp
  rw [← h₁,← h₁,Moduli.volume]
  exact ⟨prod_le_prod (fun i _ => Nat.le_add_right _ _),
    prod_le_prod (fun i _ => Nat.add_le_add_left (Nat.mul_le_mul_right _ (idx_lt I i).le) _)⟩

end
end Postage
