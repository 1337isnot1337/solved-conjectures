import Mathlib.Data.Fintype.BigOperators
import WildDensityFinish
import Mathlib.Logic.Equiv.Option

/-!
# The denominator when the root is fixed

Each layout with prescribed root is obtained by permuting the 33
ordinary positions. Reordering blocks and permuting the three positions
within each block gives precisely the fibre of a vertex partition.
-/

noncomputable section
namespace WildExchange.Double.Density
open Finset
open scoped Classical

private theorem fix_none {e : Equiv.Perm (Option Port)} (h : e none = none) :
    e.removeNone.optionCongr = e := by
  apply Equiv.ext
  rintro (_|p)
  · exact h.symm
  apply Equiv.removeNone_some
  cases eq : e (some p) with
  | none => exact (Option.some_ne_none _ (e.injective (eq.trans h.symm))).elim
  | some q => exact ⟨_,rfl⟩

private abbrev Names := Equiv.Perm Block × (Block → Equiv.Perm (Fin 3))

private def arrange (s : Names) : Equiv.Perm Port where
  toFun p := (s.1 p.1,s.2 p.1 p.2)
  invFun p := (s.1.symm p.1,(s.2 (s.1.symm p.1)).symm p.2)
  left_inv p := by simp
  right_inv p := by simp

private theorem arranged : Function.Injective arrange := by
  intro s t e
  apply Prod.ext
  · exact Equiv.ext fun i => congrArg Prod.fst (DFunLike.congr_fun e (i,0))
  · exact funext fun i => Equiv.ext fun j => congrArg Prod.snd (DFunLike.congr_fun e (i,j))

private theorem names : permutations = univ.image (fun s => (arrange s).optionCongr) := by
  ext e
  rw [permutations,mem_filter,mem_image]
  simp only [mem_univ,true_and]
  constructor
  · rintro ⟨fix,rows⟩
    rw [← fix_none fix] at rows ⊢
    let q := e.removeNone
    have same (p r : Port) : (q p).1 = (q r).1 ↔ p.1 = r.1 := by
      simpa only [row,Equiv.optionCongr_apply,Option.map_some,Option.some.injEq]
        using rows (some p) (some r)
    let a := fun i : Block => (q (i,0)).1
    let b := fun (i : Block) (j : Fin 3) => (q (i,j)).2
    have ha : Function.Injective a := fun i j h => (same (i,0) (j,0)).mp h
    have hb (i : Block) : Function.Injective (b i) := by
      intro j k h
      exact congrArg Prod.snd (q.injective (Prod.ext ((same (i,j) (i,k)).mpr rfl) h))
    let s : Names := (Equiv.ofBijective a
      ((Fintype.bijective_iff_injective_and_card a).mpr ⟨ha,rfl⟩),
      fun i => Equiv.ofBijective (b i)
        ((Fintype.bijective_iff_injective_and_card (b i)).mpr ⟨hb i,rfl⟩))
    have eq : arrange s = q := by
      apply Equiv.ext
      intro p
      exact Prod.ext ((same (p.1,0) p).mpr rfl) rfl
    exact ⟨s,congrArg Equiv.optionCongr eq⟩
  · rintro ⟨s,rfl⟩
    refine ⟨rfl,?_⟩
    rintro (_|p) (_|q) <;> simp [row,arrange]

theorem naming_count : permutations.card = (11).factorial * 6^11 := by
  have inj : Function.Injective (fun s => (arrange s).optionCongr) :=
    Equiv.optionCongr_injective.comp arranged
  rw [names,card_image_of_injective _ inj,card_univ]
  simp only [Names,Block,Fintype.card_prod,Fintype.card_fun,Fintype.card_perm,Fintype.card_fin]
  decide

variable {V : Type*} [Fintype V] (P : Layout V)

def atRoot := univ.filter fun Q : Layout V => Q none = P none

theorem layout_count : (atRoot P).card = (33).factorial := by
  let f := fun s : Equiv.Perm Port => s.optionCongr.trans P
  have inj : Function.Injective f := by
    intro s t e
    exact Equiv.optionCongr_injective (Equiv.ext fun i => P.injective (DFunLike.congr_fun e i))
  have eq : atRoot P = univ.image f := by
    ext Q
    rw [atRoot,mem_filter,mem_image]
    constructor
    · rintro ⟨_,h⟩
      have fix : (Q.trans P.symm) none = none := by simp [h]
      refine ⟨(Q.trans P.symm).removeNone,mem_univ _,?_⟩
      simp only [f,fix_none fix]
      exact Equiv.ext fun x => P.apply_symm_apply (Q x)
    · rintro ⟨s,_,rfl⟩
      exact ⟨mem_univ _,rfl⟩
  rw [eq,card_image_of_injective _ inj,card_univ,Fintype.card_perm]
  simp [Port,Block]

theorem partition_count : partitionCount (atRoot P) = 599606337852121600000 := by
  have eq := le_antisymm
    (count_upper (atRoot P) (r := P none) fun _ h => (mem_filter.mp h).2)
    (count_lower (atRoot P) fun _ m _ h =>
      mem_filter.mpr ⟨mem_univ _,(reindex.mp h).1.trans (mem_filter.mp m).2⟩)
  apply Nat.eq_of_mul_eq_mul_right positive
  rw [← eq,layout_count,naming_count]
  decide +kernel

end WildExchange.Double.Density
