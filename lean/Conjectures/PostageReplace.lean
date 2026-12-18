import Conjectures.PostageWeight

namespace Postage.Low
open Finset
noncomputable section

open Joint

variable {h n B H D p : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {W : Cols h T} {M : Moduli (Fin h)} {a : Fin h ↪ T} {i j : Fin h}

def replace (W : Cols h T) (a : Fin h ↪ T) (j : Fin h) : Fin h → Fin h → ℤ :=
  fun i k => if k = j then 1 else W i (a k)

def family (h : ℕ) (T : Type) (u : (Fin h ↪ T) × Option (Fin h)) (f : Fin h × T → ℤ) :=
  match u.2 with
  | none => minor (Function.curry f) u.1
  | some j => replace (Function.curry f) u.1 j

omit [Fintype T] [DecidableEq T] in
theorem polynomial (u : (Fin h ↪ T) × Option (Fin h)) (i k : Fin h) :
    Poly (fun f => family h T u f i k) := by
  rcases u with ⟨a,_|j⟩
  · exact Poly.var (i,a k)
  by_cases hk : k = j
  · simp only [family,replace,hk,ite_true]
    exact Poly.const _
  simp only [family,replace,hk,ite_false]
  exact Poly.var (i,a k)

def identity (a : Fin h ↪ T) (x : Fin h × T) : ℤ := if x.2 = a x.1 then 1 else 0

omit [Fintype T] in
theorem read_id (a : Fin h ↪ T) (x : Fin h → ℝ) :
    ran (family h T (a,none) (identity a)) x = x := by
  funext j
  simp [ran,family,minor,Function.curry,identity,a.injective.eq_iff]

omit [Fintype T] in
theorem read_one (a : Fin h ↪ T) (j : Fin h) (x : Fin h → ℝ) (i : Fin h) :
    ran (family h T (a,some j) (identity a)) x i =
      x j + (if i = j then 0 else x i) := by
  have he (k : Fin h) :
      (family h T (a,some j) (identity a) i k:ℝ) * x k =
      (if k = j then x k else 0) + (if k = i then (if i = j then 0 else x k) else 0) := by
    by_cases h₁ : k = j <;> by_cases h₂ : k = i <;>
      simp [family,replace,Function.curry,identity,a.injective.eq_iff,h₁,h₂] <;> grind
  rw [ran,sum_congr rfl (fun k _ => he k)]
  simp [sum_add_distrib]

omit [Fintype T] in
theorem witness (u : (Fin h ↪ T) × Option (Fin h)) :
    ∃ f, Function.Injective (ran (family h T u f)) := by
  refine ⟨identity u.1,?_⟩
  rcases u with ⟨a,_|j⟩
  · intro x y h
    simpa only [read_id] using h
  intro x y h
  have hj : x j = y j := by simpa [read_one] using congrFun h j
  funext i
  by_cases he : i = j
  · exact he.symm ▸ hj
  simpa [read_one,he,hj] using congrFun h i

theorem prepared (h : ℕ) (T : Type) [Fintype T] [DecidableEq T] :
    ∃ (W : Cols h T) (D H : ℕ), Safe (minor W) D H ∧ ∀ a j, Regular (replace W a j) := by
  obtain ⟨f,hf⟩ := specialize (F:=family h T) rfl polynomial witness
  obtain ⟨D,H,hs⟩ := guard (F:=minor (Function.curry f)) (fun a => hf (a,none))
  exact ⟨_,D,H,hs,fun a j => hf (a,some j)⟩

end
end Postage.Low
