import Conjectures.PostageWeight

namespace Postage.Joint
open Finset
noncomputable section

variable {h n m k q Q R : ℕ} {T X Y Z : Type} [Fintype T] [DecidableEq T]
  [Fintype X] [Fintype Y] [Fintype Z] {s : Finset (Finset T)} {a b : Finset T}
  {A : Code h T X} {B : Code h T Y}

omit [Fintype T]

def zeroes (s : Finset (Finset T)) (n : ℕ) :=
  univ.filter (fun x : Words s (Fin n) => ∃ i, (x i).val = 0)

theorem zeroes_bound :
    (zeroes s n).card * n ≤ Fintype.card (Place s) * Fintype.card (Words s (Fin n)) := by
  let L := zeroes s n
  have hh (x : ↥L) : ∃ i, (x.val i).val = 0 := (mem_filter.mp x.property).2
  choose a ha using hh
  let f (z : ↥L × Fin n) : Place s × Words s (Fin n) :=
    (a z.1, Function.update z.1.val (a z.1) z.2)
  have hi : Function.Injective f := by
    rintro ⟨x,i⟩ ⟨y,j⟩ he
    obtain ⟨hp,hu⟩ := Prod.mk.inj he
    change a x = a y at hp
    change Function.update x.val (a x) i = Function.update y.val (a y) j at hu
    rw [← hp] at hu
    apply Prod.ext
    · apply Subtype.ext
      funext k
      by_cases h : k = a x
      · subst k
        exact Fin.ext ((ha x).trans (by rw [hp,ha]))
      simpa [Function.update_of_ne h] using congrFun hu k
    simpa using congrFun hu (a x)
  simpa using Fintype.card_le_of_injective f hi

theorem reduced (hp : Pattern h s) (x : Words s (Fin n)) :
    ∃ y ∈ zeroes s n, ∃ d : ℤ, ∀ i, ((x i).val:ℤ) - (y i).val = d := by
  have he : Nonempty (Place s) := hp.some.to_subtype
  obtain ⟨k,_,hk⟩ := exists_min_image univ (fun i => (x i).val) univ_nonempty
  let y : Words s (Fin n) := fun i => ⟨(x i).val-(x k).val,
    (Nat.sub_le _ _).trans_lt (x i).isLt⟩
  refine ⟨y,mem_filter.mpr ⟨mem_univ _,k,Nat.sub_self _⟩,(x k).val,?_⟩
  intro i
  have := hk i (mem_univ i)
  dsimp [y]
  omega

theorem zeroes_rep (hp : Pattern h s) {A : Code h T (Fin n)} {w : T → ℤ} {c : ℤ}
    (hh : ∀ a ∈ s, ∑ v ∈ a, w v = c) (he : ∀ v i, A.mark v i = w v*i.val) :
    Represents s A (zeroes s n) := by
  intro x
  obtain ⟨y,hy,d,hd⟩ := reduced hp x
  refine ⟨y,hy,d*c,fun a ha => ?_⟩
  rw [score,score,← sum_sub_distrib,← hh _ ha,mul_sum]
  apply sum_congr rfl
  intro v hv
  have h := member ha hv
  simp only [term,h,dite_true,he,← mul_sub,hd]
  ring

end
end Postage.Joint
