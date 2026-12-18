import Conjectures.PostageInverse
import Mathlib.Algebra.MvPolynomial.Funext

namespace Postage
open Finset
noncomputable section

variable {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
  {W : I → J → ℤ} {U : J → I → ℤ} {d p : ℕ}

open MvPolynomial

variable {L A : Type} {f g : (L → ℤ) → ℤ}

def Poly (f : (L → ℤ) → ℤ) := ∃ P : MvPolynomial L ℤ, ∀ x, eval x P = f x

theorem Poly.const (c : ℤ) : Poly (fun _ : L → ℤ => c) := ⟨C c,fun _ => eval_C _⟩

theorem Poly.var (i : L) : Poly (fun x : L → ℤ => x i) := ⟨X i,fun _ => eval_X _⟩

theorem Poly.add (h : Poly f) (k : Poly g) : Poly (fun x => f x + g x) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := k
  exact ⟨P+Q,fun x => by rw [map_add,hP,hQ]⟩

theorem Poly.sub (h : Poly f) (k : Poly g) : Poly (fun x => f x - g x) := by
  obtain ⟨P,hP⟩ := h
  obtain ⟨Q,hQ⟩ := k
  exact ⟨P-Q,fun x => by rw [map_sub,hP,hQ]⟩

theorem Poly.sum (S : Finset A) (f : A → (L → ℤ) → ℤ) (h : ∀ i, Poly (f i)) :
    Poly (fun x => ∑ i ∈ S, f i x) := by
  unfold Poly at h
  choose P hP using h
  exact ⟨∑ i ∈ S, P i,fun x => by simp only [map_sum,hP]⟩

theorem specialize [Fintype A] {F : A → (L → ℤ) → I → J → ℤ}
    (hc : Fintype.card J = Fintype.card I)
    (hp : ∀ a i j, Poly (fun x => F a x i j))
    (hw : ∀ a, ∃ x, Function.Injective (ran (F a x))) :
    ∃ x, ∀ a, Regular (F a x) := by
  classical
  let e := Fintype.equivOfCardEq hc
  unfold Poly at hp
  choose P hP using hp
  let M (a : A) : Matrix J J (MvPolynomial L ℤ) := Matrix.of (fun i j => P a (e i) j)
  have he (a : A) (x : L → ℤ) : eval x (M a).det = (square e (F a x)).det := by
    rw [RingHom.map_det]
    congr 1
    ext i j
    exact hP _ _ _ _
  have hn : (∏ a, (M a).det) ≠ 0 := by
    apply prod_ne_zero_iff.mpr
    intro a _ hz
    obtain ⟨x,hx⟩ := hw a
    exact det_test e hx (by rw [← he a x,hz,map_zero])
  by_contra! h
  apply hn
  apply MvPolynomial.funext
  intro x
  obtain ⟨a,ha⟩ := h x
  rw [map_prod,map_zero]
  exact prod_eq_zero (mem_univ a) (by rw [he];exact of_not_not (mt (unsquare e) ha))

end
end Postage
