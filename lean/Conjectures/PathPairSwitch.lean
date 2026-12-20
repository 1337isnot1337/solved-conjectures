import Conjectures.PathPairWord
import Conjectures.PathPairColor

namespace PathPair
open Finset Function
open scoped Classical
noncomputable section

variable {I X Y Z : Type} [Fintype I] {b d n : ℕ} {f : I → X} {g : I → Y}

variable {q : Fin d → ℕ}

def omitAt (k : Fin d) (x : Word q) : ∀ z : {j // j ≠ k}, Fin (q z) :=
  fun z => x z

omit [Fintype I] in
theorem omitAt_eq {k : Fin d} {x y : Word q} :
    omitAt k x = omitAt k y ↔ ∀ j, j ≠ k → x j = y j := by
  exact ⟨fun h j hj => congrFun h ⟨j,hj⟩,fun h => funext fun z => h z z.property⟩

omit [Fintype I] in
theorem update_inj {k : Fin d} {x : I → Word q} {a : I → Fin (q k)}
    (h : Injective (fun i => (omitAt k (x i),a i))) :
    Injective (fun i => update (x i) k (a i)) := by
  intro i j e
  apply h
  refine Prod.ext (omitAt_eq.mpr fun l hl => ?_) ?_
  · simpa only [update_of_ne hl] using congrFun e l
  · simpa only [update_self] using congrFun e k

theorem omitAt_cap {x : I → Word q} (h : Injective x) (k : Fin d) :
    Cap (fun i => omitAt k (x i)) (q k) := by
  refine Cap.of_fin (u := fun i => x i k) ?_
  intro i j e
  apply h
  funext l
  by_cases hl : l = k
  · subst l
    exact (Prod.mk.inj e).2
  exact omitAt_eq.mp (Prod.mk.inj e).1 l hl

theorem switch {x y : I → Word q} (hx : Injective x) (hy : Injective y)
    (k : Fin d) (agree : ∀ i j, j.val < k.val → x i j = y i j) :
    ∃ u v : I → Word q, Injective u ∧ Injective v ∧
      (∀ i j, j.val ≤ k.val → u i j = v i j) ∧
      (∀ i j, j ≠ k → x i j = u i j) ∧ (∀ i j, j ≠ k → y i j = v i j) := by
  obtain ⟨a,u,v⟩ := color (omitAt_cap hx k) (omitAt_cap hy k)
  refine ⟨_,_,update_inj u,update_inj v,?_,?_,?_⟩
  · intro i j h
    by_cases e : j = k
    · subst j
      simp
    rw [update_of_ne e,update_of_ne e]
    exact agree i j (lt_of_le_of_ne h (fun h => e (Fin.ext h)))
  · intro i j h
    exact (update_of_ne h _ _).symm
  · intro i j h
    exact (update_of_ne h _ _).symm
end
end PathPair
