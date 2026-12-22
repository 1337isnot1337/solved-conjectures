import Conjectures.CompoundTraceCore

namespace CompoundTrace
open Finset
noncomputable section

open scoped Classical

variable {I J K : Type} [DecidableEq I] [DecidableEq J] [DecidableEq K]
  {R C S T : Finset I} {M N : Finset (I × I)} {i j k l : I}
  {E F : I → I → ℝ} {r c u v : I → ℝ}


theorem Fits.skip (hm : Fits R C M) (h : i ∉ rows M) : Fits (R.erase i) C M := by
  refine ⟨?_,hm.row,hm.col⟩
  rintro ⟨l,j⟩ hl
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,(hm.cell hl).1⟩,(hm.cell hl).2⟩
  rintro rfl
  exact h (mem_rows.mpr ⟨j,hl⟩)

theorem Fits.keep (hm : Fits (R.erase i) C M) : Fits R C M := by
  refine ⟨?_,hm.row,hm.col⟩
  rintro ⟨l,j⟩ hl
  exact mem_product.mpr ⟨(mem_erase.mp (hm.cell hl).1).2,(hm.cell hl).2⟩

theorem Fits.no_row (hm : Fits (R.erase i) C M) : i ∉ rows M :=
  fun hi => notMem_erase _ _ (hm.rows_sub hi)

theorem Fits.no_col (hm : Fits R (C.erase j) M) : j ∉ cols M :=
  fun hj => notMem_erase _ _ (hm.cols_sub hj)

theorem Fits.new_cell (hm : Fits (R.erase i) (C.erase j) M) (hi : i ∈ R) (hj : j ∈ C) :
    Fits R C (insert (i,j) M) := by
  constructor
  · rintro ⟨k,l⟩ h
    rcases mem_insert.mp h with he | hp
    · rw [he]
      exact mem_product.mpr ⟨hi,hj⟩
    exact mem_product.mpr
      ⟨(mem_erase.mp (hm.cell hp).1).2,(mem_erase.mp (hm.cell hp).2).2⟩
  · intro a b d hb hd
    rcases mem_insert.mp hb with he|hb <;> rcases mem_insert.mp hd with hf|hd
    · exact (Prod.mk.inj he).2.trans (Prod.mk.inj hf).2.symm
    · exact ((mem_erase.mp (hm.cell hd).1).1 (Prod.mk.inj he).1).elim
    · exact ((mem_erase.mp (hm.cell hb).1).1 (Prod.mk.inj hf).1).elim
    exact hm.row hb hd
  intro a b d ha hd
  rcases mem_insert.mp ha with he|ha <;> rcases mem_insert.mp hd with hf|hd
  · exact (Prod.mk.inj he).1.trans (Prod.mk.inj hf).1.symm
  · exact ((mem_erase.mp (hm.cell hd).2).1 (Prod.mk.inj he).2).elim
  · exact ((mem_erase.mp (hm.cell ha).2).1 (Prod.mk.inj hf).2).elim
  exact hm.col ha hd

theorem Fits.remove (hm : Fits R C M) (he : (i,j) ∈ M) :
    Fits (R.erase i) (C.erase j) (M.erase (i,j)) := by
  refine ⟨?_,fun hb hd => hm.row (mem_erase.mp hb).2 (mem_erase.mp hd).2,
    fun hb hd => hm.col (mem_erase.mp hb).2 (mem_erase.mp hd).2⟩
  rintro ⟨l,k⟩ hh
  obtain ⟨hne,hl⟩ := mem_erase.mp hh
  refine mem_product.mpr ⟨mem_erase.mpr ⟨?_,(hm.cell hl).1⟩,
    mem_erase.mpr ⟨?_,(hm.cell hl).2⟩⟩
  · rintro rfl
    exact hne (Prod.ext rfl (hm.row hl he))
  rintro rfl
  exact hne (Prod.ext (hm.col hl he) rfl)

end
end CompoundTrace
