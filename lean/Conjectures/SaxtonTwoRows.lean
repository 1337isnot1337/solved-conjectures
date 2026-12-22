import Conjectures.SaxtonStrip
import Conjectures.SaxtonInduction

namespace Saxton
open Finset
noncomputable section

open MvPolynomial
variable {I J K : Type} [DecidableEq I] [DecidableEq J] [Field K]
  {R S : Finset I} {B D : Finset J} {a : I → ℕ} {c : I → J → K}

variable [CharZero K] {i k : I} {u v : ℕ}

theorem arbitrary_pair (hik : i ≠ k) (hd : u + v < D.card)
    (hu : u ≤ (hits c D {i}).card) (hv : v ≤ (hits c D {k}).card)
    (hall : ∀ j ∈ D, c i j ≠ 0 ∨ c k j ≠ 0) :
    ¬ Vanishes c {i,k} D (u+v) (pairExp i k u v) := by
  induction D using Finset.strongInductionOn generalizing u v with
  | _ D ih =>
    intro hz
    cases u with
    | zero => exact zero_y hv (pair_symm hz)
    | succ u =>
      cases v with
      | zero => exact zero_y hu hz
      | succ v =>
        by_cases hi : ∀ j ∈ D, c i j ≠ 0
        · by_cases hk : ∀ j ∈ D, c k j ≠ 0
          · exact dense_pair hik hd hi hk hz
          push Not at hk
          obtain ⟨j,hj,hk⟩ := hk
          have h' := strip hik hj (hi _ hj) hk hz
          exact ih _ (erase_ssubset hj) (by rw [card_erase_of_mem hj];omega)
            (hit_le hu j) (by rwa [hit_const hk]) (fun l hl => hall l (mem_erase.mp hl).2) h'
        push Not at hi
        obtain ⟨j,hj,hi⟩ := hi
        have hk := (hall j hj).resolve_left (not_not.mpr hi)
        have h' := strip hik.symm hj hk hi (pair_symm hz)
        exact ih _ (erase_ssubset hj) (by rw [card_erase_of_mem hj];omega)
          (by rwa [hit_const hi]) (hit_le hv j) (fun l hl => hall l (mem_erase.mp hl).2) (pair_symm h')

theorem two_rows (h : Expands c a {i,k} D) (hik : i ≠ k) :
    Survives c a {i,k} D := by
  let Y := hits c D {i,k}
  have he := restrict h subset_rfl
  have hx (l : I) (hl : l ∈ ({i,k} : Finset I)) : a l ≤ (hits c Y {l}).card := by
    simpa [budget,Y] using he {l} (singleton_subset_iff.mpr hl) (singleton_nonempty _)
  have hs : a i + a k < Y.card := by
    have ht := h {i,k} subset_rfl (by simp)
    simp [budget,hik] at ht
    unfold Y;omega
  have hu : ∀ j ∈ Y, c i j ≠ 0 ∨ c k j ≠ 0 := by
    intro j hj
    simpa using (in_hits.mp hj).2
  have hw := arbitrary_pair hik hs (hx i (by simp)) (hx k (by simp)) hu
  unfold Vanishes at hw
  push Not at hw
  obtain ⟨B,hB,hc,hv⟩ := hw
  exact ⟨B,hB.trans (hits_sub _ _ _),by simpa [budget,hik] using hc,
    by simpa [weight,target,hik,pairExp] using hv⟩

end
end Saxton
