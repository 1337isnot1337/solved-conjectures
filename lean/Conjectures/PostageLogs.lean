import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace Postage.Signed
open Finset
noncomputable section

variable {n p : ℕ}

/-- Taking a discrete logarithm in the first coordinate gives a unique
ordered pair at every nonzero difference of the two coordinates. -/
def Distinguish (p : ℕ) (ℓ : Fin n → ℤ) :=
  ∀ x y u v : Fin n, x ≠ y →
    ((p-1:ℕ):ℤ) ∣ (ℓ x - ℓ y) - (ℓ u - ℓ v) →
    (p:ℤ) ∣ ((x.val:ℤ) - y.val) - ((u.val:ℤ) - v.val) → x = u ∧ y = v

theorem exponents (hp : p.Prime) (hn : n < p) : ∃ ℓ : Fin n → ℤ, Distinguish p ℓ := by
  let _ : Fact p.Prime := ⟨hp⟩
  let a : Fin n → ZMod p := fun x => ↑(x.val+1:ℕ)
  have ht (x : Fin n) : (a x).val = x.val+1 := ZMod.val_natCast_of_lt (by omega)
  have ha (x : Fin n) : a x ≠ 0 := by
    intro h
    have hx := ht x
    rw [h,ZMod.val_zero] at hx
    omega
  have hi : Function.Injective a := by
    intro x y h
    exact Fin.ext (Nat.add_right_cancel ((ht x).symm.trans ((congrArg ZMod.val h).trans (ht y))))
  let f (x : Fin n) : (ZMod p)ˣ := Units.mk0 (a x) (ha x)
  obtain ⟨g,hg⟩ := IsCyclic.exists_zpow_surjective (G:=(ZMod p)ˣ)
  choose ℓ he using fun i => hg (f i)
  refine ⟨ℓ,?_⟩
  intro x y u v hxy hlow hprime
  have hu : g ^ (ℓ x + ℓ v) = g ^ (ℓ u + ℓ y) := by
    obtain ⟨b,hb⟩ := hlow
    rw [show ℓ x + ℓ v = ℓ u + ℓ y + ((p-1:ℕ):ℤ)*b by omega,zpow_add,zpow_mul,
      zpow_natCast,← ZMod.card_units p,pow_card_eq_one,one_zpow,mul_one]
  dsimp only at he
  rw [zpow_add,zpow_add,he,he,he,he] at hu
  have hx : a x * a v = a u * a y := congrArg Units.val hu
  have hy : a x - a y = a u - a v := by
    have hd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hprime
    simp only [Int.cast_sub,Int.cast_natCast] at hd
    simp only [a,Nat.cast_add,Nat.cast_one]
    linear_combination hd
  have hv : a v = a y := by
    apply mul_left_cancel₀ (sub_ne_zero.mpr (hi.ne hxy))
    linear_combination hx - a y * hy
  have hu' : a x = a u := by rw [hv] at hy;exact sub_left_inj.mp hy
  exact ⟨hi hu',hi hv.symm⟩

end
end Postage.Signed
