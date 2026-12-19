import Conjectures.BinomialSidonBlocks
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat

/-! From an encoding to a subset of the positive interval, and the counting upper bound. -/
namespace BinomialSidon

open Finset

variable {h N M s : ℕ} {A : Finset ℕ} {c : Fin h → ℕ}

def UniqueOn (c : Fin h → ℕ) (A : Finset ℕ) :=
  ∀ x y, (∀ i, x i ∈ A) → (∀ i, y i ∈ A) → form c x = form c y → x = y

theorem from_code (g : Code c s M) (hh : 0 < h) (le : M ≤ N) :
    ∃ A ⊆ Icc 1 N, A.card = s ∧ UniqueOn c A := by
  obtain ⟨e,b,inj⟩ := g
  let f := fun i => e i + 1
  have fi : Function.Injective f := by
    intro i j eq
    have a : e i = e j := Nat.add_right_cancel eq
    have same := inj (fun _ => i) (fun _ => j) (by simp [Function.comp_def,a])
    exact congrFun same ⟨0,hh⟩
  refine ⟨univ.image f,?_,?_,?_⟩
  · intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    exact mem_Icc.mpr ⟨Nat.succ_pos _,(b i).trans_le le⟩
  · rw [card_image_of_injective _ fi,card_univ,Fintype.card_fin]
  · intro x y bx by' eq
    choose u _ hu using fun i => mem_image.mp (bx i)
    choose v _ hv using fun i => mem_image.mp (by' i)
    rw [← funext hu,← funext hv] at eq
    simp only [f,form,mul_add,sum_add_distrib] at eq
    have same := inj u v (Nat.add_right_cancel eq)
    subst v
    exact (funext hu).symm.trans (funext hv)

theorem count (b : A ⊆ Icc 1 N) (g : UniqueOn c A) (np : 0 < N) :
    A.card^h ≤ pad c * N := by
  let F (x : Fin h → A) := form c (fun i => (x i).val)
  have bound (x : Fin h → A) : F x < pad c * N := by
    have hle : F x ≤ (∑ i, c i) * N := by
      unfold F form
      rw [sum_mul]
      exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (mem_Icc.mp (b (x i).property)).2
    rw [pad,add_mul,one_mul]
    omega
  let f (x : Fin h → A) := (⟨F x,bound x⟩ : Fin (pad c * N))
  have hf : Function.Injective f := by
    intro x y eq
    have same := g (fun i => (x i).val) (fun i => (y i).val) (fun i => (x i).property)
      (fun i => (y i).property) (congrArg Fin.val eq)
    exact funext fun i => Subtype.ext (congrFun same i)
  simpa using Fintype.card_le_of_injective f hf

end BinomialSidon
