import WildDensityRoot

/-! # A pairwise condition that rules out repeated witnesses -/

noncomputable section
namespace WildExchange.Double.Density
open Finset WildFour
open scoped Classical

variable {V C : Type*} [Fintype C] (F : Factorization V C)

theorem no_square (x : V)
    (test : ∀ c d, F.mate c (F.mate d x) = F.mate d (F.mate c x) → c = d)
    (U : Finset V) (m : x ∈ U) (size : U.card = 4) :
    (F.doubles U).card ≤ 1 := by
  have stay (c) (h : c ∈ F.doubles U) (v) (hv : v ∈ U) : F.mate c v ∈ U := by
    have eq : F.ends U c = U :=
      eq_of_subset_of_card_le (filter_subset _ _) (size.trans (mem_filter.mp h).2.symm).le
    exact (mem_filter.mp (show v ∈ F.ends U c by rw [eq]; exact hv)).2
  apply card_le_one.mpr
  intro c hc d hd
  by_contra n
  let a := F.mate c x
  let b := F.mate d x
  have ha : a ∈ U.erase x := mem_erase.mpr ⟨F.ne c x,stay _ hc _ m⟩
  have sep : b ≠ a := fun e => n ((F.mate_colour c x).symm.trans
      ((congrArg (F.colour x) e.symm).trans (F.mate_colour d x)))
  have hb : b ∈ (U.erase x).erase a :=
    mem_erase.mpr ⟨sep,mem_erase.mpr ⟨F.ne d x,stay _ hd _ m⟩⟩
  let S := ((U.erase x).erase a).erase b
  have bound : S.card ≤ 1 := by
    rw [show S = ((U.erase x).erase a).erase b from rfl,card_erase_of_mem hb,
      card_erase_of_mem ha,card_erase_of_mem m,size]
  have u : F.mate c b ∈ S := by
    apply mem_erase.mpr
    refine ⟨F.ne _ _,mem_erase.mpr ⟨?_,mem_erase.mpr ⟨?_,stay _ hc _ (stay _ hd _ m)⟩⟩⟩
    · exact (F.mate_inj c).ne (F.ne d x)
    intro h
    exact sep ((F.invol c b).symm.trans (congrArg (F.mate c) h))
  have v : F.mate d a ∈ S := by
    apply mem_erase.mpr
    refine ⟨(F.mate_inj d).ne (F.ne c x),mem_erase.mpr ⟨F.ne _ _,mem_erase.mpr
      ⟨?_,stay _ hd _ (stay _ hc _ m)⟩⟩⟩
    intro h
    exact sep.symm ((F.invol d a).symm.trans (congrArg (F.mate d) h))
  exact n (test c d (card_le_one.mp bound _ u _ v))

end WildExchange.Double.Density
