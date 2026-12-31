import WildSectorCatalogue
import WildSectorRows

/-!
# Recentring the second row

We may reindex both rows by the same affine map on the first
team. Reading the other two coordinates in their new systems
preserves injectivity of every row and every difference.
-/

namespace WildExchange.Sectors.Rows
open Finset WildFour Cyclic Pairs
open Fin.CommRing

def reindex (r : Fin 10) (a : Block) (b : Row) : Row :=
  fun t => (row (r,b a,0)).symm (b (row (r,a,0) t))

private theorem formula (r : Fin 10) (a : Block) (b : Row) (t : Block) :
    r.succ * reindex r a b t + b a = b (row (r,a,0) t) :=
  (row (r,b a,0)).apply_symm_apply _

private theorem centre_zero (r : Fin 10) (a : Block) (b : Row) :
    reindex r a b 0 = 0 := by
  unfold reindex
  apply (row (r,b a,0)).symm_apply_eq.mpr
  have at_zero (x : Block) : row (r,x,0) 0 = x := by
    change r.succ*0+x = x
    ring
  rw [at_zero,at_zero]

private theorem injective (r : Fin 10) (a : Block) {b : Row} (h : Function.Injective b) :
    Function.Injective (reindex r a b) := by
  intro i j e
  exact (row (r,a,0)).injective (h ((row (r,b a,0)).symm.injective e))

private theorem difference (r : Fin 10) (a : Block) (b c : Row)
    (h : Function.Injective (fun i => c i-b i)) :
    Function.Injective (fun i => reindex r a c i-reindex r a b i) := by
  intro i j e
  apply (row (r,a,0)).injective
  apply h
  have scale (x : Block) : c (row (r,a,0) x) - b (row (r,a,0) x) =
      r.succ * (reindex r a c x - reindex r a b x) + (c a - b a) := by
    rw [← formula r a c x,← formula r a b x]
    ring
  change reindex r a c i - reindex r a b i = reindex r a c j - reindex r a b j at e
  exact (scale i).trans (by rw [e]; exact (scale j).symm)

theorem stable {b c : Row} (h : Compatible b c) (r : Fin 10) (a : Block) :
    Compatible (reindex r a b) (reindex r a c) := by
  have unit : reindex r a id = id := funext (fun _ => (row (r,a,0)).symm_apply_apply _)
  refine ⟨injective r a h.first,injective r a h.next,?_,?_,difference r a b c h.cross⟩
  · simpa only [unit,id_eq] using difference r a id b h.diff
  simpa only [unit,id_eq] using difference r a id c h.last

private theorem lift {C : Type*} [Fintype C] {b c : Row} (r : Fin 10) (a : Block)
    (h : Good C (origins (reindex r a b) (reindex r a c))) : Good C (origins b c) := by
  apply inherit_good (false,0,r,point b c a) h
  rintro _ ⟨x,rfl⟩
  refine ⟨(row (r,a,0)).symm x,?_⟩
  simp only [point,reindex,Equiv.apply_symm_apply]
  rfl

theorem sufficient {C : Type*} [Fintype C] (all : ∀ j, Covered j)
    {b c : Row} (h : Compatible b c) : Good C (origins b c) := by
  -- The first change makes both values at zero equal to zero.
  apply lift 0 0
  have g := stable h 0 0
  have earlier : Legal empty (reindex 0 0 b) :=
    ⟨centre_zero _ _ _,g.first,g.diff,by simpa [empty] using g.first⟩
  obtain ⟨j,r,a,z⟩ := reduce earlier
  have eq : reindex r a (reindex 0 0 b) = rep j :=
    funext fun i => (row (r,reindex 0 0 b a,0)).symm_apply_eq.mpr (z i)
  apply lift r a
  rw [eq]
  apply last (all j)
  have later := stable g r a
  rw [eq] at later
  exact ⟨centre_zero _ _ _,later.next,later.last,later.cross⟩

end WildExchange.Sectors.Rows
