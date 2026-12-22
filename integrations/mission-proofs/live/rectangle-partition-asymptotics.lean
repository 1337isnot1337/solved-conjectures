import Mathlib
import Definitions.Def_Prove2MeGrowingRectanglePartitions

/-
Ported from 1337isnot1337/solved-conjectures, commit 63769c6281f5d47c3a71d7af4c062648b277f25b,
files lean/Conjectures/Rectangle*.lean (the 45-module closure of RectangleAsymptotic), curated by
OpenAI Codex and Cinna Davis. Used under the MIT License:

MIT License

Copyright (c) 2026 Repository contributors

Permission is hereby granted, free of charge, to any person obtaining a copy
of this software and associated documentation files (the "Software"), to deal
in the Software without restriction, including without limitation the rights
to use, copy, modify, merge, publish, distribute, sublicense, and/or sell
copies of the Software, and to permit persons to whom the Software is
furnished to do so, subject to the following conditions:

The above copyright notice and this permission notice shall be included in all
copies or substantial portions of the Software.

THE SOFTWARE IS PROVIDED "AS IS", WITHOUT WARRANTY OF ANY KIND, EXPRESS OR
IMPLIED, INCLUDING BUT NOT LIMITED TO THE WARRANTIES OF MERCHANTABILITY,
FITNESS FOR A PARTICULAR PURPOSE AND NONINFRINGEMENT. IN NO EVENT SHALL THE
AUTHORS OR COPYRIGHT HOLDERS BE LIABLE FOR ANY CLAIM, DAMAGES OR OTHER
LIABILITY, WHETHER IN AN ACTION OF CONTRACT, TORT OR OTHERWISE, ARISING FROM,
OUT OF OR IN CONNECTION WITH THE SOFTWARE OR THE USE OR OTHER DEALINGS IN THE
SOFTWARE.

Changes for Prove2Me: the modules merged into one file in dependency order (imports removed, each
module wrapped in its own `section`), with the version backports listed in the explanation; a new
bridge namespace `RectangleBridge` (tilings with a closed union equal to the board correspond to the
repository's `RealTiling`s for positive sides, so the platform's count equals
`realRectangleCount`; the two `scale` definitions agree); and the final theorem `solution`, which
applies `RectangleAsymptotics.uniform_log_asymptotic`.
-/

-- ===== from sc/lean/Conjectures/RectangleEncoding.lean =====
section
/-! Recovery of the width partitions from the multiset of rectangular block
types, after unit squares fill the unused area. Block types use their smaller
side first, so rotations represent the same type. -/

namespace RectanglePartitions

abbrev BlockType := ℕ × ℕ

def canonicalBlock (a b : ℕ) : BlockType := (min a b,max a b)

theorem canonicalBlock_of_le {a b : ℕ} (hab : a ≤ b) : canonicalBlock a b = (a,b) := by
  simp only [canonicalBlock,min_eq_left hab,max_eq_right hab]

def tagWidths (a : ℕ) (parts : Multiset ℕ) : Multiset BlockType := parts.map (fun b => (a,b))

def recoverWidths (a : ℕ) : Multiset BlockType →+ Multiset ℕ where
  toFun s := (s.filter (fun p => p.1=a)).map Prod.snd
  map_zero' := by simp
  map_add' s t := by simp only [Multiset.filter_add,Multiset.map_add]

theorem recover_tagWidths (a b : ℕ) (parts : Multiset ℕ) :
    recoverWidths a (tagWidths b parts) = if b=a then parts else 0 := by
  change ((parts.map (fun c => (b,c))).filter (fun p => p.1=a)).map Prod.snd = _
  by_cases h : b=a
  · subst b
    simp [Multiset.filter_map]
  · simp [Multiset.filter_map,h]

theorem recover_units (a n : ℕ) (ha : 1 < a) :
    recoverWidths a (Multiset.replicate n (1,1)) = 0 := by
  have hh := recover_tagWidths a 1 (Multiset.replicate n 1)
  simpa only [tagWidths,Multiset.map_replicate,if_neg (ne_of_lt ha)] using hh

def familyBlocks (I : Finset ℕ) (parts : I → Multiset ℕ) : Multiset BlockType :=
  ∑ a : I, tagWidths a.val (parts a)

def filledFamily (I : Finset ℕ) (parts : I → Multiset ℕ) (units : ℕ) : Multiset BlockType :=
  familyBlocks I parts + Multiset.replicate units (1,1)

theorem recover_familyBlocks (I : Finset ℕ) (parts : I → Multiset ℕ) (a : I) :
    recoverWidths a.val (familyBlocks I parts) = parts a := by
  unfold familyBlocks
  rw [map_sum]
  simp only [recover_tagWidths,Subtype.val_inj]
  simp

theorem recover_filledFamily (I : Finset ℕ) (parts : I → Multiset ℕ) (units : ℕ)
    (ha : ∀ a ∈ I, 1 < a) (a : I) :
    recoverWidths a.val (filledFamily I parts units) = parts a := by
  rw [filledFamily,map_add,recover_familyBlocks,recover_units _ _ (ha a.val a.property),add_zero]

/-- The number of unit squares may depend on the input family. It cannot
hide or merge any of the width partitions whose heights are at least two. -/
theorem filledFamily_injective (I : Finset ℕ) (ha : ∀ a ∈ I, 1 < a)
    (units : (I → Multiset ℕ) → ℕ) :
    Function.Injective (fun parts => filledFamily I parts (units parts)) := by
  intro parts μ he
  funext a
  have hh := congrArg (recoverWidths a.val) he
  simpa only [recover_filledFamily I _ _ ha] using hh

theorem tagWidths_canonical (a : ℕ) (parts : Multiset ℕ) (hparts : ∀ b ∈ parts, a ≤ b) :
    parts.map (fun b => canonicalBlock a b) = tagWidths a parts := by
  apply Multiset.map_congr rfl
  intro b hb
  exact canonicalBlock_of_le (hparts b hb)

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleShelfPacking.lean =====
section
/-! Finite next-fit shelf packing with integral widths. The theorem produces
the shelves themselves and preserves the entire input list in order. -/

namespace RectanglePartitions

theorem exists_full_prefix (widths : List ℕ) (B C : ℕ) (hC : C ≤ B)
    (hwidth : ∀ b ∈ widths, b ≤ C) (hbad : B < widths.sum) :
    ∃ k : ℕ, k < widths.length ∧ (widths.take k).sum ≤ B ∧
      B-C < (widths.take k).sum := by
  have hex : ∃ n : ℕ, B < (widths.take n).sum :=
    ⟨widths.length,by simpa using hbad⟩
  let n := Nat.find hex
  have hn : B < (widths.take n).sum := Nat.find_spec hex
  have hnlen : n ≤ widths.length := Nat.find_min' hex (by simpa using hbad)
  have hnpos : 0 < n := by
    by_contra hh
    have he : n=0 := by omega
    simp only [he,List.take_zero,List.sum_nil] at hn
    omega
  let k := n-1
  have hk : k+1=n := by dsimp [k]; omega
  have hklen : k < widths.length := by omega
  have hkn : k < n := by omega
  have hfit : (widths.take k).sum ≤ B := le_of_not_gt (Nat.find_min hex hkn)
  have hnext : widths[k] ≤ C := hwidth _ (List.getElem_mem hklen)
  have hsum : (widths.take n).sum = (widths.take k).sum+widths[k] := by
    rw [←hk,List.take_succ_eq_append_getElem hklen,List.sum_append]
    simp
  refine ⟨k,hklen,hfit,?_⟩
  omega

/-- If every width is at most `C`, total width at most `Q*(B-C)` fits
within `Q` shelves of width `B`. All coordinates remain integral. -/
theorem shelf_packing (Q B C : ℕ) (widths : List ℕ)
    (hwidth : ∀ b ∈ widths, 0 < b ∧ b ≤ C) (hC : C ≤ B)
    (hbudget : widths.sum ≤ Q*(B-C)) :
    ∃ shelves : List (List ℕ), shelves.flatten=widths ∧ shelves.length ≤ Q ∧
      ∀ shelf ∈ shelves, shelf.sum ≤ B := by
  induction Q generalizing widths with
  | zero =>
    cases widths with
    | nil => exact ⟨[],by simp,by simp,by simp⟩
    | cons b bs =>
      have hb := (hwidth b (by simp)).1
      simp only [List.sum_cons,Nat.zero_mul] at hbudget
      omega
  | succ Q ih =>
    by_cases hfit : widths.sum ≤ B
    · exact ⟨[widths],by simp,by simp,by simpa using hfit⟩
    · obtain ⟨k,hklen,hfirst,hfull⟩ := exists_full_prefix widths B C hC
        (fun b hb => (hwidth b hb).2) (lt_of_not_ge hfit)
      have hsplit : (widths.take k).sum+(widths.drop k).sum=widths.sum := by
        rw [←List.sum_append,List.take_append_drop]
      have hrest : (widths.drop k).sum ≤ Q*(B-C) := by
        nlinarith only [hbudget,hfull,hsplit]
      have hrestwidth : ∀ b ∈ widths.drop k, 0 < b ∧ b ≤ C := by
        intro b hb
        exact hwidth b (List.mem_of_mem_drop hb)
      obtain ⟨shelves,hflatten,hlen,hshelves⟩ := ih (widths.drop k) hrestwidth hrest
      refine ⟨widths.take k :: shelves,?_,?_,?_⟩
      · rw [List.flatten_cons,hflatten,List.take_append_drop]
      · simpa only [List.length_cons] using Nat.succ_le_succ hlen
      · intro shelf hshelf
        rcases List.mem_cons.mp hshelf with rfl | hshelf
        · exact hfirst
        · exact hshelves shelf hshelf

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleGuillotine.lean =====
section
/-! Explicit rectangular tilings obtained by successive horizontal and
vertical cuts. These certificates will be mapped to arbitrary cell tilings;
the constructor restriction is used only for the counting lower bound. -/

namespace RectanglePartitions

inductive GuillotineTiles : ℕ → ℕ → Multiset BlockType → Prop
  | emptyHeight (w : ℕ) : GuillotineTiles 0 w 0
  | emptyWidth (h : ℕ) : GuillotineTiles h 0 0
  | block (h w : ℕ) (hh : 0 < h) (hw : 0 < w) :
      GuillotineTiles h w {canonicalBlock h w}
  | beside {h w₁ w₂ : ℕ} {s₁ s₂ : Multiset BlockType} :
      GuillotineTiles h w₁ s₁ → GuillotineTiles h w₂ s₂ →
      GuillotineTiles h (w₁+w₂) (s₁+s₂)
  | atop {h₁ h₂ w : ℕ} {s₁ s₂ : Multiset BlockType} :
      GuillotineTiles h₁ w s₁ → GuillotineTiles h₂ w s₂ →
      GuillotineTiles (h₁+h₂) w (s₁+s₂)

def unitBlocks (n : ℕ) : Multiset BlockType := Multiset.replicate n (1,1)

@[simp] theorem unitBlocks_zero : unitBlocks 0 = 0 := rfl

theorem unitBlocks_add (m n : ℕ) : unitBlocks (m+n)=unitBlocks m+unitBlocks n := by
  exact Multiset.replicate_add _ _ _

theorem guillotine_unit_grid (h w : ℕ) : GuillotineTiles h w (unitBlocks (h*w)) := by
  have row : ∀ w, GuillotineTiles 1 w (unitBlocks w) := by
    intro w
    induction w with
    | zero => exact GuillotineTiles.emptyWidth 1
    | succ w ih =>
      have hb := GuillotineTiles.block 1 1 (by omega) (by omega)
      have hh := GuillotineTiles.beside ih hb
      simpa only [unitBlocks,Multiset.replicate_succ,canonicalBlock,
        min_self,max_self,← Multiset.singleton_add,add_comm] using hh
  induction h with
  | zero => simpa using GuillotineTiles.emptyHeight w
  | succ h ih =>
    have hh := GuillotineTiles.atop ih (row w)
    simpa only [Nat.succ_mul,unitBlocks_add] using hh

def TilesWithUnits (h w : ℕ) (payload : Multiset BlockType) : Prop :=
  ∃ n, GuillotineTiles h w (payload+unitBlocks n)

theorem TilesWithUnits.of_guillotine {h w : ℕ} {payload : Multiset BlockType}
    (hh : GuillotineTiles h w payload) : TilesWithUnits h w payload := by
  exact ⟨0,by simpa using hh⟩

theorem TilesWithUnits.empty (h w : ℕ) : TilesWithUnits h w 0 := by
  exact ⟨h*w,by simpa using guillotine_unit_grid h w⟩

theorem TilesWithUnits.beside {h w₁ w₂ : ℕ} {s₁ s₂ : Multiset BlockType}
    (h₁ : TilesWithUnits h w₁ s₁) (h₂ : TilesWithUnits h w₂ s₂) :
    TilesWithUnits h (w₁+w₂) (s₁+s₂) := by
  obtain ⟨n₁,h₁⟩ := h₁
  obtain ⟨n₂,h₂⟩ := h₂
  refine ⟨n₁+n₂,?_⟩
  simpa only [unitBlocks_add,add_assoc,add_left_comm,add_comm] using
    GuillotineTiles.beside h₁ h₂

theorem TilesWithUnits.atop {h₁ h₂ w : ℕ} {s₁ s₂ : Multiset BlockType}
    (t₁ : TilesWithUnits h₁ w s₁) (t₂ : TilesWithUnits h₂ w s₂) :
    TilesWithUnits (h₁+h₂) w (s₁+s₂) := by
  obtain ⟨n₁,t₁⟩ := t₁
  obtain ⟨n₂,t₂⟩ := t₂
  refine ⟨n₁+n₂,?_⟩
  simpa only [unitBlocks_add,add_assoc,add_left_comm,add_comm] using
    GuillotineTiles.atop t₁ t₂

theorem TilesWithUnits.pad {h w H W : ℕ} {s : Multiset BlockType}
    (ht : TilesWithUnits h w s) (hh : h ≤ H) (hw : w ≤ W) : TilesWithUnits H W s := by
  have ht' := ht.atop (TilesWithUnits.empty (H-h) w)
  simp only [Nat.add_sub_of_le hh,add_zero] at ht'
  have ht'' := ht'.beside (TilesWithUnits.empty H (W-w))
  simpa only [Nat.add_sub_of_le hh,Nat.add_sub_of_le hw,add_zero] using ht''

theorem guillotine_row (a : ℕ) (widths : List ℕ) (ha : 0 < a)
    (hw : ∀ b ∈ widths, a ≤ b) :
    GuillotineTiles a widths.sum (tagWidths a (widths : Multiset ℕ)) := by
  induction widths with
  | nil => simpa [tagWidths] using GuillotineTiles.emptyWidth a
  | cons b widths ih =>
    have hab := hw b (by simp)
    have ht := GuillotineTiles.block a b ha (lt_of_lt_of_le ha hab)
    have hrest := ih (fun c hc => hw c (by simp [hc]))
    simpa [tagWidths,canonicalBlock_of_le hab] using GuillotineTiles.beside ht hrest

theorem shelves_tiling (a B : ℕ) (shelves : List (List ℕ)) (ha : 0 < a)
    (hparts : ∀ shelf ∈ shelves, ∀ b ∈ shelf, a ≤ b)
    (hwidth : ∀ shelf ∈ shelves, shelf.sum ≤ B) :
    TilesWithUnits (a*shelves.length) B (tagWidths a (shelves.flatten : Multiset ℕ)) := by
  induction shelves with
  | nil => simpa [tagWidths] using TilesWithUnits.empty 0 B
  | cons shelf shelves ih =>
    have hr := (TilesWithUnits.of_guillotine
      (guillotine_row a shelf ha (hparts shelf (by simp)))).pad le_rfl
        (hwidth shelf (by simp))
    have ht := ih (fun s hs => hparts s (by simp [hs]))
      (fun s hs => hwidth s (by simp [hs]))
    have hh := hr.atop ht
    simpa only [List.length_cons,List.flatten_cons,← Multiset.coe_add,tagWidths,
      Multiset.map_add,Nat.mul_add,Nat.mul_one,Nat.add_comm] using hh

/-- Every width multiset satisfying the next-fit budget is realized by
actual successive cuts inside `Q` shelves, with unit squares as filler. -/
theorem shelf_tiling (a Q B C : ℕ) (parts : Multiset ℕ) (ha : 0 < a)
    (hparts : ∀ b ∈ parts, a ≤ b ∧ b ≤ C) (hC : C ≤ B)
    (hbudget : parts.sum ≤ Q*(B-C)) :
    TilesWithUnits (a*Q) B (tagWidths a parts) := by
  obtain ⟨shelves,hflatten,hlen,hsum⟩ := shelf_packing Q B C parts.toList
    (fun b hb => ⟨lt_of_lt_of_le ha (hparts b (by simpa using hb)).1,
      (hparts b (by simpa using hb)).2⟩) hC (by simpa using hbudget)
  have hh := shelves_tiling a B shelves ha (by
    intro shelf hs b hb
    have hmem : b ∈ shelves.flatten := List.mem_flatten.mpr ⟨shelf,hs,hb⟩
    rw [hflatten] at hmem
    exact (hparts b (by simpa using hmem)).1) hsum
  have hh' := hh.pad (Nat.mul_le_mul_left a hlen) le_rfl
  simpa only [hflatten,Multiset.coe_toList] using hh'

theorem stack_tilings {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (height : ι → ℕ) (w : ℕ) (payload : ι → Multiset BlockType)
    (ht : ∀ i ∈ I, TilesWithUnits (height i) w (payload i)) :
    TilesWithUnits (∑ i ∈ I,height i) w (∑ i ∈ I,payload i) := by
  induction I using Finset.induction_on with
  | empty => simpa using TilesWithUnits.empty 0 w
  | @insert i I hi ih =>
    have hh := (ht i (by simp)).atop (ih (fun j hj => ht j (by simp [hj])))
    simpa only [Finset.sum_insert hi] using hh

theorem column_tilings {ι : Type*} [DecidableEq ι] (I : Finset ι)
    (h : ℕ) (width : ι → ℕ) (payload : ι → Multiset BlockType)
    (ht : ∀ i ∈ I, TilesWithUnits h (width i) (payload i)) :
    TilesWithUnits h (∑ i ∈ I,width i) (∑ i ∈ I,payload i) := by
  induction I using Finset.induction_on with
  | empty => simpa using TilesWithUnits.empty h 0
  | @insert i I hi ih =>
    have hh := (ht i (by simp)).beside (ih (fun j hj => ht j (by simp [hj])))
    simpa only [Finset.sum_insert hi] using hh

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleCells.lean =====
section
/-! General finite grid tilings. The multiset of covered cells equals the
board exactly, so each cell is covered once, including for arrangements
that cannot be obtained by successive full cuts. -/

namespace RectanglePartitions

abbrev Cell := ℕ × ℕ

def boxCells (x y h w : ℕ) : Multiset Cell :=
  (Multiset.range h).bind (fun i => (Multiset.range w).map (fun j => (x+i,y+j)))

def translateCell (x y : ℕ) (p : Cell) : Cell := (x+p.1,y+p.2)

theorem boxCells_zero_height (x y w : ℕ) : boxCells x y 0 w=0 := by
  simp [boxCells]

theorem boxCells_zero_width (x y h : ℕ) : boxCells x y h 0=0 := by
  simp [boxCells]

theorem mem_boxCells (x y h w : ℕ) (p : Cell) :
    p ∈ boxCells x y h w ↔ x ≤ p.1 ∧ p.1 < x+h ∧ y ≤ p.2 ∧ p.2 < y+w := by
  rcases p with ⟨u,v⟩
  simp only [boxCells,Multiset.mem_bind,Multiset.mem_range,Multiset.mem_map,Prod.mk.injEq]
  constructor
  · rintro ⟨i,hi,j,hj,hx,hy⟩
    omega
  · rintro ⟨hx,hxh,hy,hyw⟩
    exact ⟨u-x,by omega,v-y,by omega,by omega,by omega⟩

theorem card_boxCells (x y h w : ℕ) : (boxCells x y h w).card=h*w := by
  simp [boxCells,Function.comp_def,nsmul_eq_mul]

theorem boxCells_translate (x y h w X Y : ℕ) :
    boxCells (X+x) (Y+y) h w = (boxCells x y h w).map (translateCell X Y) := by
  simp only [boxCells,Multiset.map_bind,Multiset.map_map]
  apply Multiset.bind_congr
  intro i hi
  apply Multiset.map_congr rfl
  intro j hj
  simp only [Function.comp_def,translateCell,Nat.add_assoc]

theorem boxCells_height_add (h₁ h₂ w : ℕ) :
    boxCells 0 0 (h₁+h₂) w = boxCells 0 0 h₁ w +
      (boxCells 0 0 h₂ w).map (translateCell h₁ 0) := by
  simp only [boxCells,Multiset.range_add,Multiset.add_bind,Multiset.bind_map,
    Multiset.map_bind,Multiset.map_map]
  congr 1
  apply Multiset.bind_congr
  intro i hi
  apply Multiset.map_congr rfl
  intro j hj
  simp only [Function.comp_def,translateCell,Nat.zero_add]

theorem boxCells_width_add (h w₁ w₂ : ℕ) :
    boxCells 0 0 h (w₁+w₂) = boxCells 0 0 h w₁ +
      (boxCells 0 0 h w₂).map (translateCell 0 w₁) := by
  simp only [boxCells,Multiset.range_add,Multiset.map_add,Multiset.map_map,
    Multiset.bind_add,Multiset.map_bind]
  congr 1
  apply Multiset.bind_congr
  intro i hi
  apply Multiset.map_congr rfl
  intro j hj
  simp only [Function.comp_def,translateCell,Nat.zero_add]

structure PlacedRectangle where
  row : ℕ
  column : ℕ
  height : ℕ
  width : ℕ
  deriving DecidableEq

def PlacedRectangle.cells (r : PlacedRectangle) : Multiset Cell :=
  boxCells r.row r.column r.height r.width

def PlacedRectangle.blockType (r : PlacedRectangle) : BlockType :=
  canonicalBlock r.height r.width

def PlacedRectangle.shift (x y : ℕ) (r : PlacedRectangle) : PlacedRectangle :=
  ⟨x+r.row,y+r.column,r.height,r.width⟩

theorem PlacedRectangle.shift_cells (x y : ℕ) (r : PlacedRectangle) :
    (r.shift x y).cells = r.cells.map (translateCell x y) :=
  boxCells_translate _ _ _ _ _ _

@[simp] theorem PlacedRectangle.shift_type (x y : ℕ) (r : PlacedRectangle) :
    (r.shift x y).blockType=r.blockType := rfl

/-- Arbitrary positive rectangular blocks covering the board exactly once.
Rotations are identified only in the resulting multiset of block types. -/
def GridTiles (h w : ℕ) (blocks : Multiset BlockType) : Prop :=
  ∃ placed : Multiset PlacedRectangle,
    (∀ r ∈ placed, 0 < r.height ∧ 0 < r.width) ∧
    placed.bind PlacedRectangle.cells = boxCells 0 0 h w ∧
    placed.map PlacedRectangle.blockType=blocks

theorem shifted_placed_cells (x y : ℕ) (placed : Multiset PlacedRectangle) :
    (placed.map (PlacedRectangle.shift x y)).bind PlacedRectangle.cells =
      (placed.bind PlacedRectangle.cells).map (translateCell x y) := by
  rw [Multiset.bind_map,Multiset.map_bind]
  apply Multiset.bind_congr
  intro r hr
  exact r.shift_cells x y

theorem shifted_placed_types (x y : ℕ) (placed : Multiset PlacedRectangle) :
    (placed.map (PlacedRectangle.shift x y)).map PlacedRectangle.blockType =
      placed.map PlacedRectangle.blockType := by
  rw [Multiset.map_map]
  rfl

theorem GridTiles.emptyHeight (w : ℕ) : GridTiles 0 w 0 := by
  refine ⟨0,?_,?_,?_⟩ <;> simp [boxCells]

theorem GridTiles.emptyWidth (h : ℕ) : GridTiles h 0 0 := by
  refine ⟨0,?_,?_,?_⟩ <;> simp [boxCells]

theorem GridTiles.block (h w : ℕ) (hh : 0 < h) (hw : 0 < w) :
    GridTiles h w {canonicalBlock h w} := by
  refine ⟨{⟨0,0,h,w⟩},?_,?_,?_⟩
  · simpa using And.intro hh hw
  · simp [PlacedRectangle.cells]
  · simp [PlacedRectangle.blockType]

theorem GridTiles.beside {h w₁ w₂ : ℕ} {s₁ s₂ : Multiset BlockType}
    (t₁ : GridTiles h w₁ s₁) (t₂ : GridTiles h w₂ s₂) :
    GridTiles h (w₁+w₂) (s₁+s₂) := by
  obtain ⟨p₁,hp₁,hc₁,ht₁⟩ := t₁
  obtain ⟨p₂,hp₂,hc₂,ht₂⟩ := t₂
  refine ⟨p₁+p₂.map (PlacedRectangle.shift 0 w₁),?_,?_,?_⟩
  · intro r hr
    rcases Multiset.mem_add.mp hr with hr|hr
    · exact hp₁ r hr
    · obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hr
      exact hp₂ q hq
  · rw [Multiset.add_bind,shifted_placed_cells,hc₁,hc₂,boxCells_width_add]
  · rw [Multiset.map_add,shifted_placed_types,ht₁,ht₂]

theorem GridTiles.atop {h₁ h₂ w : ℕ} {s₁ s₂ : Multiset BlockType}
    (t₁ : GridTiles h₁ w s₁) (t₂ : GridTiles h₂ w s₂) :
    GridTiles (h₁+h₂) w (s₁+s₂) := by
  obtain ⟨p₁,hp₁,hc₁,ht₁⟩ := t₁
  obtain ⟨p₂,hp₂,hc₂,ht₂⟩ := t₂
  refine ⟨p₁+p₂.map (PlacedRectangle.shift h₁ 0),?_,?_,?_⟩
  · intro r hr
    rcases Multiset.mem_add.mp hr with hr|hr
    · exact hp₁ r hr
    · obtain ⟨q,hq,rfl⟩ := Multiset.mem_map.mp hr
      exact hp₂ q hq
  · rw [Multiset.add_bind,shifted_placed_cells,hc₁,hc₂,boxCells_height_add]
  · rw [Multiset.map_add,shifted_placed_types,ht₁,ht₂]

theorem GuillotineTiles.gridTiles {h w : ℕ} {blocks : Multiset BlockType}
    (ht : GuillotineTiles h w blocks) : GridTiles h w blocks := by
  induction ht with
  | emptyHeight w => exact GridTiles.emptyHeight w
  | emptyWidth h => exact GridTiles.emptyWidth h
  | block h w hh hw => exact GridTiles.block h w hh hw
  | beside _ _ ih₁ ih₂ => exact ih₁.beside ih₂
  | atop _ _ ih₁ ih₂ => exact ih₁.atop ih₂

def blockArea (b : BlockType) : ℕ := b.1*b.2

def totalArea (blocks : Multiset BlockType) : ℕ := (blocks.map blockArea).sum

theorem canonicalBlock_area (h w : ℕ) : blockArea (canonicalBlock h w)=h*w := by
  rcases le_total h w with hh|hh
  · simp [blockArea,canonicalBlock,min_eq_left hh,max_eq_right hh]
  · simp [blockArea,canonicalBlock,min_eq_right hh,max_eq_left hh,Nat.mul_comm]

theorem GridTiles.area {h w : ℕ} {blocks : Multiset BlockType}
    (ht : GridTiles h w blocks) : totalArea blocks=h*w := by
  obtain ⟨placed,hpos,hcover,rfl⟩ := ht
  have hc := congrArg Multiset.card hcover
  simp only [Multiset.card_bind,card_boxCells,Function.comp_def,
    PlacedRectangle.cells] at hc
  simpa only [totalArea,Multiset.map_map,Function.comp_def,
    PlacedRectangle.blockType,canonicalBlock_area] using hc

theorem GridTiles.blocks_positive {h w : ℕ} {blocks : Multiset BlockType}
    (ht : GridTiles h w blocks) : ∀ b ∈ blocks, 0 < b.1 ∧ b.1 ≤ b.2 := by
  obtain ⟨placed,hpos,hcover,rfl⟩ := ht
  intro b hb
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨hh,hw⟩ := hpos r hr
  change 0 < min r.height r.width ∧ min r.height r.width ≤ max r.height r.width
  exact ⟨lt_min hh hw,min_le_max⟩

theorem GridTiles.small_side_le_height {h w : ℕ} {blocks : Multiset BlockType}
    (ht : GridTiles h w blocks) : ∀ b ∈ blocks, b.1 ≤ h := by
  obtain ⟨placed,hpos,hcover,rfl⟩ := ht
  intro b hb
  obtain ⟨r,hr,rfl⟩ := Multiset.mem_map.mp hb
  obtain ⟨hh,hw⟩ := hpos r hr
  have hm : (r.row+r.height-1,r.column) ∈ r.cells := by
    apply (mem_boxCells _ _ _ _ _).mpr
    dsimp
    omega
  have hm' := Multiset.mem_bind.mpr ⟨r,hr,hm⟩
  rw [hcover,mem_boxCells] at hm'
  have hrh : r.height ≤ h := by dsimp at hm'; omega
  exact (min_le_left r.height r.width).trans hrh

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectanglePartitionBounds.lean =====
section
/-! Finite cumulative partition choices and the exact multiplicity loss
when all parts below a prescribed minimum are deleted. -/

namespace RectanglePartitions

noncomputable def boundedParts (a B T : ℕ) : Finset (Multiset ℕ) := by
  classical
  exact ((Finset.univ : Finset (Σ n : Fin (T+1), Nat.Partition n.val)).image
    (fun p => p.2.parts)).filter (fun parts => ∀ b ∈ parts, a ≤ b ∧ b ≤ B)

theorem mem_boundedParts_iff (a B T : ℕ) (ha : 0 < a) (parts : Multiset ℕ) :
    parts ∈ boundedParts a B T ↔ parts.sum ≤ T ∧ ∀ b ∈ parts, a ≤ b ∧ b ≤ B := by
  classical
  constructor
  · intro h
    obtain ⟨hmem,hparts⟩ := Finset.mem_filter.mp h
    obtain ⟨p,_,hp⟩ := Finset.mem_image.mp hmem
    refine ⟨?_,hparts⟩
    have hh := p.2.parts_sum
    rw [hp] at hh
    have ht := p.1.isLt
    omega
  · rintro ⟨hsum,hparts⟩
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_image.mpr ?_,hparts⟩
    let p : Nat.Partition parts.sum := ⟨parts,fun hb => lt_of_lt_of_le ha (hparts _ hb).1,rfl⟩
    exact ⟨⟨⟨parts.sum,by omega⟩,p⟩,Finset.mem_univ _,rfl⟩

theorem empty_mem_boundedParts (a B T : ℕ) (ha : 0 < a) :
    (0 : Multiset ℕ) ∈ boundedParts a B T := by
  rw [mem_boundedParts_iff a B T ha]
  simp

theorem boundedParts_card_pos (a B T : ℕ) (ha : 0 < a) :
    0 < (boundedParts a B T).card :=
  Finset.card_pos.mpr ⟨0,empty_mem_boundedParts a B T ha⟩

def deleteSmall (a : ℕ) (parts : Multiset ℕ) : Multiset ℕ := parts.filter (fun b => a ≤ b)

theorem deleteSmall_sum_le (a : ℕ) (parts : Multiset ℕ) :
    (deleteSmall a parts).sum ≤ parts.sum := by
  have hh := congrArg Multiset.sum (Multiset.filter_add_not (fun b => a ≤ b) parts)
  simp only [Multiset.sum_add] at hh
  dsimp [deleteSmall]
  omega

theorem count_le_budget (parts : Multiset ℕ) (T : ℕ)
    (hpos : ∀ b ∈ parts, 0 < b) (hsum : parts.sum ≤ T) (b : ℕ) :
    parts.count b ≤ T := by
  have hc : parts.card ≤ parts.sum := by
    have hh := Multiset.card_nsmul_le_sum (s:=parts) (a:=1)
      (fun b hb => hpos b hb)
    simpa only [nsmul_eq_mul,Nat.cast_id,mul_one] using hh
  exact (Multiset.count_le_card b parts).trans (hc.trans hsum)

def smallCounts (a T : ℕ) (parts : Multiset ℕ) : Fin (a-1) → Fin (T+1) :=
  fun j => ⟨min (parts.count (j.val+1)) T,by have := min_le_right (parts.count (j.val+1)) T; omega⟩

theorem deleteSmall_injective_with_counts (a T : ℕ) (ha : 0 < a)
    {parts other : Multiset ℕ}
    (hpos : ∀ b ∈ parts, 0 < b) (hpos' : ∀ b ∈ other, 0 < b)
    (hsum : parts.sum ≤ T) (hsum' : other.sum ≤ T)
    (hdelete : deleteSmall a parts=deleteSmall a other)
    (hcounts : smallCounts a T parts=smallCounts a T other) : parts=other := by
  apply Multiset.ext.mpr
  intro b
  by_cases hb0 : b=0
  · subst b
    have hp : 0 ∉ parts := fun hh => Nat.lt_irrefl 0 (hpos 0 hh)
    have hq : 0 ∉ other := fun hh => Nat.lt_irrefl 0 (hpos' 0 hh)
    rw [Multiset.count_eq_zero_of_notMem hp,Multiset.count_eq_zero_of_notMem hq]
  · by_cases hba : a ≤ b
    · have hh := congrArg (Multiset.count b) hdelete
      simpa only [deleteSmall,Multiset.count_filter_of_pos hba] using hh
    · let j : Fin (a-1) := ⟨b-1,by omega⟩
      have hh := congrArg (fun f : Fin (a-1) → Fin (T+1) => (f j).val) hcounts
      have hj : j.val+1=b := by dsimp [j]; omega
      simpa only [smallCounts,hj,min_eq_left (count_le_budget parts T hpos hsum b),
        min_eq_left (count_le_budget other T hpos' hsum' b)] using hh

/-- Deleting the small parts loses at most `(T+1)^(a-1)` choices. This is
an unconditional finite counting bound; it assumes no partition asymptotic. -/
theorem boundedParts_deletion_bound (a B T : ℕ) (ha : 0 < a) :
    (boundedParts 1 B T).card ≤ (boundedParts a B T).card*(T+1)^(a-1) := by
  classical
  let f := fun parts : Multiset ℕ => (deleteSmall a parts,smallCounts a T parts)
  have hmap : Set.MapsTo f (boundedParts 1 B T)
      ((boundedParts a B T).product (Finset.univ : Finset (Fin (a-1) → Fin (T+1)))) := by
    intro parts hp
    obtain ⟨hsum,hparts⟩ := (mem_boundedParts_iff 1 B T (by omega) parts).mp hp
    apply Finset.mem_product.mpr
    refine ⟨?_,Finset.mem_univ _⟩
    apply (mem_boundedParts_iff a B T ha _).mpr
    refine ⟨(deleteSmall_sum_le a parts).trans hsum,?_⟩
    intro b hb
    obtain ⟨hb,hba⟩ := Multiset.mem_filter.mp hb
    exact ⟨hba,(hparts b hb).2⟩
  have hinj : (↑(boundedParts 1 B T) : Set (Multiset ℕ)).InjOn f := by
    intro parts hp other hq he
    obtain ⟨hsum,hparts⟩ := (mem_boundedParts_iff 1 B T (by omega) parts).mp hp
    obtain ⟨hsum',hother⟩ := (mem_boundedParts_iff 1 B T (by omega) other).mp hq
    exact deleteSmall_injective_with_counts a T ha
      (fun b hb => (hparts b hb).1) (fun b hb => (hother b hb).1) hsum hsum'
      (congrArg Prod.fst he) (congrArg Prod.snd he)
  have hh := Finset.card_le_card_of_injOn f hmap hinj
  rw [Finset.product_eq_sprod,Finset.card_product] at hh
  simpa only [Finset.card_univ,Fintype.card_fun,Fintype.card_fin] using hh

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleCounting.lean =====
section
/-! Finite enumeration of all grid-tileable rectangle multisets and an
injection from independent cumulative width partitions into that set. -/

namespace RectanglePartitions

def blockTypes (N : ℕ) : Finset BlockType := Finset.range (N+1) ×ˢ Finset.range (N+1)

noncomputable def blockCandidates (N : ℕ) : Finset (Multiset BlockType) :=
  (N • (blockTypes N).val).powerset.toFinset

theorem card_le_totalArea (blocks : Multiset BlockType)
    (hpos : ∀ b ∈ blocks, 0 < b.1 ∧ b.1 ≤ b.2) : blocks.card ≤ totalArea blocks := by
  have hh := Multiset.card_nsmul_le_sum (s:=blocks.map blockArea) (a:=1) (by
    intro n hn
    obtain ⟨b,hb,rfl⟩ := Multiset.mem_map.mp hn
    obtain ⟨hp,hle⟩ := hpos b hb
    dsimp [blockArea]
    exact Nat.mul_pos hp (lt_of_lt_of_le hp hle))
  simpa only [Multiset.card_map,nsmul_eq_mul,Nat.cast_id,mul_one,totalArea] using hh

theorem mem_blockCandidates (N : ℕ) (blocks : Multiset BlockType)
    (hpos : ∀ b ∈ blocks, 0 < b.1 ∧ b.1 ≤ b.2) (harea : totalArea blocks=N) :
    blocks ∈ blockCandidates N := by
  apply Multiset.mem_toFinset.mpr
  apply Multiset.mem_powerset.mpr
  apply Multiset.le_iff_count.mpr
  intro b
  by_cases hb : b ∈ blocks
  · have ha : blockArea b ≤ N := by
      rw [← harea]
      exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
    obtain ⟨hp,hle⟩ := hpos b hb
    have hb₂ : b.2 ≤ N := by
      have hh := Nat.mul_le_mul_right b.2 (show 1 ≤ b.1 by omega)
      dsimp [blockArea] at ha
      omega
    have hb₁ : b.1 ≤ N := hle.trans hb₂
    have hmem : b ∈ (blockTypes N).val := by
      change b ∈ blockTypes N
      simp only [blockTypes,Finset.mem_product,Finset.mem_range]
      omega
    rw [Multiset.count_nsmul,Multiset.count_eq_one_of_mem (blockTypes N).nodup hmem,mul_one]
    exact (Multiset.count_le_card b blocks).trans (by simpa [harea] using card_le_totalArea blocks hpos)
  · rw [Multiset.count_eq_zero_of_notMem hb]
    exact Nat.zero_le _

noncomputable def rectangleMultisets (h w : ℕ) : Finset (Multiset BlockType) := by
  classical
  exact (blockCandidates (h*w)).filter (GridTiles h w)

noncomputable def rectangleCount (h w : ℕ) : ℕ := (rectangleMultisets h w).card

theorem mem_rectangleMultisets (h w : ℕ) (blocks : Multiset BlockType) :
    blocks ∈ rectangleMultisets h w ↔ GridTiles h w blocks := by
  classical
  constructor
  · exact fun hh => (Finset.mem_filter.mp hh).2
  · intro ht
    exact Finset.mem_filter.mpr ⟨mem_blockCandidates _ _ ht.blocks_positive ht.area,ht⟩

noncomputable def areaMultisets (h N : ℕ) : Finset (Multiset BlockType) := by
  classical
  exact (blockCandidates N).filter (fun blocks => totalArea blocks=N ∧
    ∀ b ∈ blocks, 0 < b.1 ∧ b.1 ≤ b.2 ∧ b.1 ≤ h)

theorem rectangleCount_le_areaMultisets (h w : ℕ) :
    rectangleCount h w ≤ (areaMultisets h (h*w)).card := by
  classical
  apply Finset.card_le_card
  intro blocks hb
  have ht := (mem_rectangleMultisets h w blocks).mp hb
  refine Finset.mem_filter.mpr ⟨mem_blockCandidates _ _ ht.blocks_positive ht.area,ht.area,?_⟩
  intro b hb
  exact ⟨(ht.blocks_positive b hb).1,(ht.blocks_positive b hb).2,
    ht.small_side_le_height b hb⟩

/-- Independent width partitions are recoverable from the block multiset.
This theorem uses any actual tiling construction satisfying the stated
family interface; the number of unit squares may vary with all choices. -/
theorem choice_product_le_rectangleCount (I : Finset ℕ) (C T : ℕ → ℕ) (h w : ℕ)
    (hI : ∀ a ∈ I, 1 < a)
    (htile : ∀ parts : I → Multiset ℕ,
      (∀ a : I, parts a ∈ boundedParts a.val (C a.val) (T a.val)) →
      TilesWithUnits h w (familyBlocks I parts)) :
    (∏ a : I, (boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w := by
  classical
  let Choice := ∀ a : I, {parts // parts ∈ boundedParts a.val (C a.val) (T a.val)}
  have hex : ∀ p : Choice, ∃ n, GridTiles h w (filledFamily I (fun a => (p a).val) n) := by
    intro p
    obtain ⟨n,hn⟩ := htile (fun a => (p a).val) (fun a => (p a).property)
    exact ⟨n,hn.gridTiles⟩
  let chooseTiles : Choice → {blocks // blocks ∈ rectangleMultisets h w} := fun p =>
    ⟨filledFamily I (fun a => (p a).val) (Classical.choose (hex p)),
      (mem_rectangleMultisets h w _).mpr (Classical.choose_spec (hex p))⟩
  have hinj : Function.Injective chooseTiles := by
    intro p q he
    funext a
    apply Subtype.ext
    have hh := congrArg (fun s : {blocks // blocks ∈ rectangleMultisets h w} =>
      recoverWidths a.val s.val) he
    simpa only [chooseTiles,recover_filledFamily I _ _ hI] using hh
  have hc := Fintype.card_le_of_injective chooseTiles hinj
  simpa only [Choice,Fintype.card_pi,Fintype.card_coe,rectangleCount] using hc

theorem stacked_choice_product_le_rectangleCount (I : Finset ℕ)
    (Q C T : ℕ → ℕ) (h w : ℕ) (hI : ∀ a ∈ I, 1 < a)
    (hcap : ∀ a ∈ I, C a ≤ w)
    (hbudget : ∀ a ∈ I, T a ≤ Q a*(w-C a))
    (hheight : (∑ a : I,a.val*Q a.val) ≤ h) :
    (∏ a : I,(boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w := by
  apply choice_product_le_rectangleCount I C T h w hI
  intro parts hp
  have ht : ∀ a : I, TilesWithUnits (a.val*Q a.val) w (tagWidths a.val (parts a)) := by
    intro a
    have ha : 0 < a.val := by have := hI a.val a.property; omega
    obtain ⟨hs,hparts⟩ := (mem_boundedParts_iff _ _ _ ha _).mp (hp a)
    exact shelf_tiling a.val (Q a.val) w (C a.val) (parts a) ha hparts
      (hcap a.val a.property) (hs.trans (hbudget a.val a.property))
  have hs := stack_tilings (Finset.univ : Finset I) (fun a => a.val*Q a.val) w
    (fun a => tagWidths a.val (parts a)) (fun a _ => ht a)
  exact hs.pad hheight le_rfl

theorem column_choice_product_le_rectangleCount (I : Finset ℕ)
    (Q B C T : ℕ → ℕ) (h w : ℕ) (hI : ∀ a ∈ I, 1 < a)
    (hcap : ∀ a ∈ I, C a ≤ B a)
    (hbudget : ∀ a ∈ I, T a ≤ Q a*(B a-C a))
    (hheight : ∀ a ∈ I, a*Q a ≤ h)
    (hwidth : (∑ a : I,B a.val) ≤ w) :
    (∏ a : I,(boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w := by
  apply choice_product_le_rectangleCount I C T h w hI
  intro parts hp
  have ht : ∀ a : I, TilesWithUnits h (B a.val) (tagWidths a.val (parts a)) := by
    intro a
    have ha : 0 < a.val := by have := hI a.val a.property; omega
    obtain ⟨hs,hparts⟩ := (mem_boundedParts_iff _ _ _ ha _).mp (hp a)
    exact (shelf_tiling a.val (Q a.val) (B a.val) (C a.val) (parts a) ha hparts
      (hcap a.val a.property) (hs.trans (hbudget a.val a.property))).pad
        (hheight a.val a.property) le_rfl
  have hs := column_tilings (Finset.univ : Finset I) h (fun a => B a.val)
    (fun a => tagWidths a.val (parts a)) (fun a _ => ht a)
  exact hs.pad le_rfl hwidth

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleEuler.lean =====
section
/-! Finite Euler-product estimates for cumulative integer partitions.
The Basel constant is kept as its convergent series so this analytic module
can be checked independently of the trigonometric evaluation of that series. -/
namespace RectangleEuler

open Finset

noncomputable def basel : ℝ := ∑' n : ℕ, 1 / ((n : ℝ) + 1) ^ 2

lemma basel_summable : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) := by
  simpa only [Nat.cast_add, Nat.cast_one] using
    (summable_nat_add_iff 1).2
      (Real.summable_one_div_nat_pow.mpr (by decide : 1 < (2 : ℕ)))

noncomputable def logEuler (B : ℕ) (t : ℝ) : ℝ :=
  ∑ a ∈ range B, -Real.log (1 - Real.exp (-((a : ℝ) + 1) * t))

lemma exp_sub_one_pos {u : ℝ} (hu : 0 < u) : 0 < Real.exp u - 1 := by
  simpa using (Real.exp_lt_exp.mpr hu)

lemma exp_sum (B : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u)) =
      (1 - Real.exp (-(B : ℝ) * u)) / (Real.exp u - 1) := by
  have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
  have hd : Real.exp u - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hu)
  induction B with
  | zero => simp
  | succ B ih =>
    rw [sum_range_succ, ih]
    have hx : -((B : ℝ) + 1) * u = -(B : ℝ) * u - u := by ring
    simp only [Nat.cast_add, Nat.cast_one]
    rw [hx, Real.exp_sub]
    field_simp
    ring

lemma exp_sum_le (B : ℕ) {u : ℝ} (hu : 0 < u) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u)) ≤ 1 / u := by
  rw [exp_sum B hu]
  calc
    (1 - Real.exp (-(B : ℝ) * u)) / (Real.exp u - 1)
        ≤ 1 / (Real.exp u - 1) := by
      exact div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-(B : ℝ) * u)])
        (le_of_lt (exp_sub_one_pos hu))
    _ ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

lemma inv_exp_sub_one_lower {u : ℝ} (hu : 0 < u) :
    1 / u - 1 ≤ 1 / (Real.exp u - 1) := by
  have he : 0 < Real.exp u := Real.exp_pos u
  have hd : 0 < Real.exp u - 1 := exp_sub_one_pos hu
  have hx := Real.add_one_le_exp (-u)
  rw [Real.exp_neg] at hx
  have hmul : (1 - u) * Real.exp u ≤ 1 := by
    apply (le_div_iff₀ he).1
    rw [one_div]
    linarith
  apply (le_div_iff₀ hd).2
  have heq : (1 / u - 1) * (Real.exp u - 1) =
      ((1 - u) * Real.exp u + u - 1) / u := by field_simp; ring
  rw [heq]
  apply (div_le_iff₀ hu).2
  linarith

lemma exp_sum_lower (B : ℕ) {u : ℝ} (hu : 0 < u) :
    1 / u - 1 - Real.exp (-(B : ℝ) * u) / u ≤
      ∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * u) := by
  rw [exp_sum B hu]
  have hlo := inv_exp_sub_one_lower hu
  have hhi : 1 / (Real.exp u - 1) ≤ 1 / u :=
    one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])
  have hm := mul_le_mul_of_nonneg_left hhi (le_of_lt (Real.exp_pos (-(B : ℝ) * u)))
  simp only [mul_one_div] at hm
  rw [sub_div, one_div] at *
  linarith

lemma logEuler_hasSum (B : ℕ) {t : ℝ} (ht : 0 < t) :
    HasSum (fun m : ℕ => ∑ a ∈ range B,
      Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) (logEuler B t) := by
  apply hasSum_sum
  intro a ha
  apply Real.hasSum_pow_div_log_of_abs_lt_one
  rw [abs_of_pos (Real.exp_pos _)]
  apply Real.exp_lt_one_iff.mpr
  nlinarith [show (0 : ℝ) ≤ a by positivity]

lemma logEuler_summand_eq (B m : ℕ) (t : ℝ) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) =
      (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * (t * ((m : ℝ) + 1)))) /
        ((m : ℝ) + 1) := by
  rw [sum_div]
  apply sum_congr rfl
  intro a ha
  congr 1
  rw [← Real.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma logEuler_summand_le (B m : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) ≤
      (1 / t) * (1 / ((m : ℝ) + 1) ^ 2) := by
  rw [logEuler_summand_eq]
  have hm : 0 < (m : ℝ) + 1 := by positivity
  calc
    _ ≤ (1 / (t * ((m : ℝ) + 1))) / ((m : ℝ) + 1) :=
      div_le_div_of_nonneg_right (exp_sum_le B (mul_pos ht hm)) hm.le
    _ = _ := by field_simp

/-- The finite Euler product has the sharp leading upper estimate. -/
theorem logEuler_le (B : ℕ) {t : ℝ} (ht : 0 < t) : logEuler B t ≤ basel / t := by
  have hsum := basel_summable.hasSum.mul_left (1 / t)
  have h := hasSum_le (logEuler_summand_le B · ht) (logEuler_hasSum B ht) hsum
  simpa only [basel, one_div, mul_comm, div_eq_mul_inv, one_mul, mul_one] using h

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleProducts.lean =====
section
/-! The exact finite counting bridge to rectangle Euler products. All
multisets are encoded by their bounded multiplicity vectors; no analytic
coefficient estimate is assumed. -/

/-- Backport (added in this port): the injective-map sum comparison of newer Mathlib. -/
theorem Finset.sum_le_sum_of_injOn {ι κ : Type*} [DecidableEq κ] {s : Finset ι} {t : Finset κ}
    {f : ι → ℝ} {g : κ → ℝ} (e : ι → κ) (he : Set.InjOn e s) (hest : s.image e ⊆ t)
    (h : ∀ i ∈ s, f i ≤ g (e i)) (hnn : ∀ i ∈ t, i ∉ s.image e → 0 ≤ g i) :
    ∑ i ∈ s, f i ≤ ∑ j ∈ t, g j := by
  calc ∑ i ∈ s, f i ≤ ∑ i ∈ s, g (e i) := Finset.sum_le_sum h
    _ = ∑ j ∈ s.image e, g j := (Finset.sum_image he).symm
    _ ≤ ∑ j ∈ t, g j := Finset.sum_le_sum_of_subset_of_nonneg hest hnn

namespace RectanglePartitions

open Finset

noncomputable def logTypeProduct (types : Finset BlockType) (t : ℝ) : ℝ :=
  ∑ b ∈ types, -Real.log (1-Real.exp (-(blockArea b : ℝ)*t))

def unorderedTypes (N : ℕ) : Finset BlockType :=
  (Icc 1 N ×ˢ Icc 1 N).filter (fun b => b.1 ≤ b.2)

def orderedTypes (h N : ℕ) : Finset BlockType := Icc 1 h ×ˢ Icc 1 N

noncomputable def unorderedLogProduct (N : ℕ) (t : ℝ) : ℝ :=
  logTypeProduct (unorderedTypes N) t

noncomputable def orderedLogProduct (h N : ℕ) (t : ℝ) : ℝ :=
  logTypeProduct (orderedTypes h N) t

def typeCounts (types : Finset BlockType) (N : ℕ) (blocks : Multiset BlockType) :
    types → Fin (N+1) :=
  fun b => ⟨min (blocks.count b.val) N,by have := min_le_right (blocks.count b.val) N; omega⟩

theorem typeCounts_val {types : Finset BlockType} {N : ℕ} {blocks : Multiset BlockType}
    (hc : blocks.card ≤ N) (b : types) : (typeCounts types N blocks b).val=blocks.count b.val := by
  exact min_eq_left ((Multiset.count_le_card _ _).trans hc)

theorem typeCounts_injective_on (types : Finset BlockType) (N : ℕ)
    {S : Finset (Multiset BlockType)}
    (hc : ∀ blocks ∈ S, blocks.card ≤ N)
    (hs : ∀ blocks ∈ S, ∀ b ∈ blocks, b ∈ types) :
    Set.InjOn (typeCounts types N) (↑S : Set (Multiset BlockType)) := by
  intro blocks hb other ho he
  apply Multiset.ext.mpr
  intro b
  by_cases hbt : b ∈ types
  · have hh := congrArg (fun f : types → Fin (N+1) => (f ⟨b,hbt⟩).val) he
    simpa only [typeCounts_val (hc blocks hb),typeCounts_val (hc other ho)] using hh
  · rw [Multiset.count_eq_zero_of_notMem (fun hh => hbt (hs blocks hb b hh)),
      Multiset.count_eq_zero_of_notMem (fun hh => hbt (hs other ho b hh))]

theorem multiset_exp_weight (blocks : Multiset BlockType) (t : ℝ) :
    (blocks.map (fun b => Real.exp (-(blockArea b : ℝ)*t))).prod =
      Real.exp (-(totalArea blocks : ℝ)*t) := by
  induction blocks using Multiset.induction with
  | empty => simp [totalArea]
  | cons b blocks ih =>
    simp only [Multiset.map_cons,Multiset.prod_cons,ih,totalArea,Multiset.sum_cons,Nat.cast_add]
    rw [← Real.exp_add]
    congr 1
    ring

theorem typeCounts_weight (types : Finset BlockType) (N : ℕ)
    (blocks : Multiset BlockType) (hc : blocks.card ≤ N)
    (hs : ∀ b ∈ blocks, b ∈ types) (ha : totalArea blocks=N) (t : ℝ) :
    (∏ b : types, Real.exp (-(blockArea b.val : ℝ)*t)^
      (typeCounts types N blocks b).val) = Real.exp (-(N : ℝ)*t) := by
  simp only [typeCounts_val hc]
  rw [Finset.prod_coe_sort types (fun b : BlockType =>
    Real.exp (-(blockArea b : ℝ)*t)^blocks.count b)]
  calc
    (∏ b ∈ types,Real.exp (-(blockArea b : ℝ)*t)^blocks.count b) =
        ∏ b ∈ blocks.toFinset,Real.exp (-(blockArea b : ℝ)*t)^blocks.count b := by
      symm
      apply Finset.prod_subset
      · intro b hb
        exact hs b (Multiset.mem_toFinset.mp hb)
      · intro b hb hn
        rw [Multiset.count_eq_zero_of_notMem (fun hh => hn (Multiset.mem_toFinset.mpr hh)),pow_zero]
    _ = (blocks.map (fun b => Real.exp (-(blockArea b : ℝ)*t))).prod :=
      (Finset.prod_multiset_map_count blocks _).symm
    _ = Real.exp (-(N : ℝ)*t) := by rw [multiset_exp_weight,ha]

theorem finite_geometric_le (q : ℝ) (hq : 0 ≤ q) (h1 : q < 1) (n : ℕ) :
    (∑ k : Fin n,q^k.val) ≤ 1/(1-q) := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (le_div_iff₀ (sub_pos.mpr h1)).mpr
  rw [geom_sum_mul_neg]
  exact sub_le_self _ (pow_nonneg hq n)

theorem inverse_product_eq_exp (types : Finset BlockType) {t : ℝ} (ht : 0 < t)
    (ha : ∀ b ∈ types, 0 < blockArea b) :
    (∏ b ∈ types,(1-Real.exp (-(blockArea b : ℝ)*t))⁻¹) = Real.exp (logTypeProduct types t) := by
  rw [logTypeProduct,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro b hb
  have hpos : 0 < (blockArea b : ℝ) := by exact_mod_cast ha b hb
  have hx : Real.exp (-(blockArea b : ℝ)*t) < 1 :=
    Real.exp_lt_one_iff.mpr (by nlinarith)
  rw [Real.exp_neg,Real.exp_log (sub_pos.mpr hx)]

/-- A finite family of fixed-area multisets is bounded by its complete
finite-type Euler product. The multiplicity-vector sum is finite throughout. -/
theorem fixed_area_card_le_exp (S : Finset (Multiset BlockType)) (types : Finset BlockType)
    (N : ℕ) {t : ℝ} (ht : 0 < t)
    (harea : ∀ blocks ∈ S,totalArea blocks=N)
    (hcard : ∀ blocks ∈ S,blocks.card ≤ N)
    (hsupport : ∀ blocks ∈ S,∀ b ∈ blocks,b ∈ types)
    (htypes : ∀ b ∈ types,0 < blockArea b) :
    (S.card : ℝ) ≤ Real.exp ((N : ℝ)*t+logTypeProduct types t) := by
  classical
  let weight : (types → Fin (N+1)) → ℝ := fun v =>
    ∏ b : types,Real.exp (-(blockArea b.val : ℝ)*t)^(v b).val
  have hsum : (S.card : ℝ)*Real.exp (-(N : ℝ)*t) ≤
      ∑ v : types → Fin (N+1),weight v := by
    have hh := Finset.sum_le_sum_of_injOn
      (f:=fun _ => Real.exp (-(N : ℝ)*t)) (g:=weight) (s:=S) (t:=Finset.univ)
      (typeCounts types N)
      (typeCounts_injective_on types N hcard hsupport)
      (Finset.subset_univ _)
      (fun blocks hb => le_of_eq
        (typeCounts_weight types N blocks (hcard blocks hb)
          (hsupport blocks hb) (harea blocks hb) t).symm)
      (fun v hv hn => by exact Finset.prod_nonneg (fun _ _ => by positivity))
    simpa only [Finset.sum_const,nsmul_eq_mul] using hh
  have hgeom : (∑ v : types → Fin (N+1),weight v) ≤
      ∏ b : types,(1-Real.exp (-(blockArea b.val : ℝ)*t))⁻¹ := by
    calc
      (∑ v : types → Fin (N+1),weight v) =
          ∏ b : types,∑ k : Fin (N+1),Real.exp (-(blockArea b.val : ℝ)*t)^k.val :=
        (Fintype.prod_sum (fun (b : types) (k : Fin (N+1)) =>
          Real.exp (-(blockArea b.val : ℝ)*t)^k.val)).symm
      _ ≤ _ := by
        apply Finset.prod_le_prod
        · intro b hb
          exact Finset.sum_nonneg (fun k _ => by positivity)
        · intro b hb
          have hpos : 0 < (blockArea b.val : ℝ) := by exact_mod_cast htypes b.val b.property
          have hq := Real.exp_lt_one_iff.mpr (show -(blockArea b.val : ℝ)*t < 0 by nlinarith)
          simpa only [one_div] using finite_geometric_le
            (Real.exp (-(blockArea b.val : ℝ)*t)) (Real.exp_pos _).le hq (N+1)
  have hprod := hsum.trans hgeom
  rw [Finset.prod_coe_sort types (fun b : BlockType =>
    (1-Real.exp (-(blockArea b : ℝ)*t))⁻¹),inverse_product_eq_exp types ht htypes] at hprod
  have hcancel : Real.exp (-(N : ℝ)*t)*Real.exp ((N : ℝ)*t)=1 := by
    rw [← Real.exp_add,show -(N : ℝ)*t+(N : ℝ)*t=0 by ring,Real.exp_zero]
  calc
    (S.card : ℝ) = ((S.card : ℝ)*Real.exp (-(N : ℝ)*t))*Real.exp ((N : ℝ)*t) := by
      rw [mul_assoc,hcancel,mul_one]
    _ ≤ Real.exp (logTypeProduct types t)*Real.exp ((N : ℝ)*t) :=
      mul_le_mul_of_nonneg_right hprod (Real.exp_pos _).le
    _ = Real.exp ((N : ℝ)*t+logTypeProduct types t) := by rw [← Real.exp_add,add_comm]

theorem areaMultisets_properties {h N : ℕ} {blocks : Multiset BlockType}
    (hb : blocks ∈ areaMultisets h N) :
    totalArea blocks=N ∧ blocks.card ≤ N ∧
      ∀ b ∈ blocks, 1 ≤ b.1 ∧ b.1 ≤ b.2 ∧ b.2 ≤ N ∧ b.1 ≤ h := by
  obtain ⟨_,ha,hpos⟩ := Finset.mem_filter.mp hb
  refine ⟨ha,?_,?_⟩
  · have hh := card_le_totalArea blocks (fun b hb => ⟨(hpos b hb).1,(hpos b hb).2.1⟩)
    simpa only [ha] using hh
  · intro b hb
    obtain ⟨hp,hle,hheight⟩ := hpos b hb
    have harea : blockArea b ≤ N := by
      rw [← ha]
      exact Multiset.le_sum_of_mem (Multiset.mem_map.mpr ⟨b,hb,rfl⟩)
    refine ⟨hp,hle,?_,hheight⟩
    have hh := Nat.mul_le_mul_right b.2 hp
    dsimp [blockArea] at harea
    omega

theorem areaMultisets_card_le_exp_unordered (h N : ℕ) {t : ℝ} (ht : 0 < t) :
    ((areaMultisets h N).card : ℝ) ≤ Real.exp ((N : ℝ)*t+unorderedLogProduct N t) := by
  apply fixed_area_card_le_exp _ (unorderedTypes N) N ht
  · exact fun blocks hb => (areaMultisets_properties hb).1
  · exact fun blocks hb => (areaMultisets_properties hb).2.1
  · intro blocks hb b hbb
    obtain ⟨hp,hle,hN,hh⟩ := (areaMultisets_properties hb).2.2 b hbb
    simp only [unorderedTypes,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc]
    omega
  · intro b hb
    simp only [unorderedTypes,Finset.mem_filter,Finset.mem_product,Finset.mem_Icc] at hb
    obtain ⟨⟨⟨ha,_⟩,⟨hw,_⟩⟩,_⟩ := hb
    exact Nat.mul_pos ha hw

theorem areaMultisets_card_le_exp_ordered (h N : ℕ) {t : ℝ} (ht : 0 < t) :
    ((areaMultisets h N).card : ℝ) ≤ Real.exp ((N : ℝ)*t+orderedLogProduct h N t) := by
  apply fixed_area_card_le_exp _ (orderedTypes h N) N ht
  · exact fun blocks hb => (areaMultisets_properties hb).1
  · exact fun blocks hb => (areaMultisets_properties hb).2.1
  · intro blocks hb b hbb
    obtain ⟨hp,hle,hN,hh⟩ := (areaMultisets_properties hb).2.2 b hbb
    simp only [orderedTypes,Finset.mem_product,Finset.mem_Icc]
    omega
  · intro b hb
    simp only [orderedTypes,Finset.mem_product,Finset.mem_Icc] at hb
    obtain ⟨⟨ha,_⟩,⟨hw,_⟩⟩ := hb
    exact Nat.mul_pos ha hw

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleProductIdentities.lean =====
section
/-! Indexing and symmetry identities connecting rectangle products to
the one-dimensional finite Euler product. -/

namespace RectanglePartitions

open Finset

theorem sum_Icc_one_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ a ∈ Icc 1 N,f a) = ∑ a ∈ range N,f (a+1) := by
  symm
  apply Finset.sum_bij (fun a _ => a+1)
  · intro a ha
    simp only [mem_range] at ha
    simp only [mem_Icc]
    omega
  · intro a ha b hb he
    omega
  · intro b hb
    simp only [mem_Icc] at hb
    refine ⟨b-1,?_,?_⟩
    · simp only [mem_range]
      omega
    · omega
  · intro a ha
    rfl

theorem orderedLogProduct_eq_sum_logEuler (h N : ℕ) (t : ℝ) :
    orderedLogProduct h N t =
      ∑ a ∈ range h, RectangleEuler.logEuler N (((a : ℝ)+1)*t) := by
  unfold orderedLogProduct logTypeProduct orderedTypes
  rw [Finset.sum_product,sum_Icc_one_eq_sum_range]
  apply Finset.sum_congr rfl
  intro a ha
  rw [sum_Icc_one_eq_sum_range]
  unfold RectangleEuler.logEuler
  apply Finset.sum_congr rfl
  intro b hb
  simp only [blockArea,Nat.cast_mul,Nat.cast_add,Nat.cast_one]
  congr 3
  ring

theorem symmetric_triangle_sum (I : Finset ℕ) (f : ℕ → ℕ → ℝ)
    (hsym : ∀ a b,f a b=f b a) :
    2*(∑ p ∈ (I ×ˢ I).filter (fun p => p.1 ≤ p.2),f p.1 p.2) =
      (∑ p ∈ I ×ˢ I,f p.1 p.2)+(∑ a ∈ I,f a a) := by
  classical
  simp only [Finset.sum_filter,Finset.sum_product]
  have hswap : (∑ a ∈ I,∑ b ∈ I,if b ≤ a then f a b else 0) =
      ∑ a ∈ I,∑ b ∈ I,if a ≤ b then f a b else 0 := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a ha
    apply Finset.sum_congr rfl
    intro b hb
    rw [hsym b a]
  have hdiag : (∑ a ∈ I,∑ b ∈ I,if a=b then f a b else 0) =
      ∑ a ∈ I,f a a := by
    apply Finset.sum_congr rfl
    intro a ha
    simp [ha]
  have hpoint : ∀ a b,
      (if a ≤ b then f a b else 0)+(if b ≤ a then f a b else 0) =
        f a b+(if a=b then f a b else 0) := by
    intro a b
    by_cases he : a=b
    · subst b
      simp
    · rcases lt_or_gt_of_ne he with hab|hba
      · simp [hab.le,not_le.mpr hab,he]
      · simp [hba.le,not_le.mpr hba,he]
  have hh :
      (∑ a ∈ I,∑ b ∈ I,((if a ≤ b then f a b else 0)+(if b ≤ a then f a b else 0))) =
        ∑ a ∈ I,∑ b ∈ I,(f a b+(if a=b then f a b else 0)) := by
    apply Finset.sum_congr rfl
    intro a ha
    exact Finset.sum_congr rfl (fun b hb => hpoint a b)
  simp only [Finset.sum_add_distrib] at hh
  rw [hswap,hdiag] at hh
  linarith

theorem unorderedLogProduct_symmetry (N : ℕ) (t : ℝ) :
    2*unorderedLogProduct N t = orderedLogProduct N N t +
      ∑ a ∈ range N,-Real.log (1-Real.exp (-(((a : ℝ)+1)^2)*t)) := by
  have hh := symmetric_triangle_sum (Icc 1 N)
    (fun a b => -Real.log (1-Real.exp (-((a*b : ℕ) : ℝ)*t))) (by
      intro a b
      rw [Nat.mul_comm a b])
  have hdiag : (∑ a ∈ Icc 1 N,-Real.log (1-Real.exp (-((a*a : ℕ) : ℝ)*t))) =
      ∑ a ∈ range N,-Real.log (1-Real.exp (-(((a : ℝ)+1)^2)*t)) := by
    rw [sum_Icc_one_eq_sum_range]
    simp only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,pow_two]
  rw [hdiag] at hh
  exact hh

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleEulerLimit.lean =====
section
/-! A sharp finite Euler-product limit with a moving largest-part cutoff. -/
namespace RectangleEuler

open Finset Filter
open scoped Topology

noncomputable def partialBasel (K : ℕ) : ℝ :=
  ∑ m ∈ range K, 1 / ((m : ℝ) + 1) ^ 2

noncomputable def harmonicSum (K : ℕ) : ℝ :=
  ∑ m ∈ range K, 1 / ((m : ℝ) + 1)

lemma basel_pos : 0 < basel := by
  have h := basel_summable.sum_le_tsum (range 1) (fun n hn => by positivity)
  have h' : 1 ≤ basel := by simpa [basel] using h
  linarith

lemma logEuler_summand_lower (B m : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-(B : ℝ) * t)) / ((m : ℝ) + 1) ^ 2 - t / ((m : ℝ) + 1) ≤
      t * (∑ a ∈ range B, Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) /
        ((m : ℝ) + 1)) := by
  have hm : 0 < (m : ℝ) + 1 := by positivity
  have he : Real.exp (-(B : ℝ) * (t * ((m : ℝ) + 1))) ≤
      Real.exp (-(B : ℝ) * t) := by
    apply Real.exp_le_exp.mpr
    have hBm : 0 ≤ (B : ℝ) * t * (m : ℝ) := by positivity
    nlinarith
  have hlo := mul_le_mul_of_nonneg_left (exp_sum_lower B (mul_pos ht hm))
    (by positivity : 0 ≤ t / ((m : ℝ) + 1))
  rw [logEuler_summand_eq]
  calc
    _ ≤ (1 - Real.exp (-(B : ℝ) * (t * ((m : ℝ) + 1)))) /
        ((m : ℝ) + 1) ^ 2 - t / ((m : ℝ) + 1) := by
      exact sub_le_sub_right (div_le_div_of_nonneg_right (sub_le_sub_left he 1)
        (by positivity)) _
    _ = (t / ((m : ℝ) + 1)) * (1 / (t * ((m : ℝ) + 1)) - 1 -
        Real.exp (-(B : ℝ) * (t * ((m : ℝ) + 1))) / (t * ((m : ℝ) + 1))) := by
      field_simp
      ring
    _ ≤ (t / ((m : ℝ) + 1)) * (∑ a ∈ range B,
        Real.exp (-((a : ℝ) + 1) * (t * ((m : ℝ) + 1)))) := hlo
    _ = _ := by ring

lemma logEuler_partial_le (B K : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ m ∈ range K, ∑ a ∈ range B,
      Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) ≤ logEuler B t := by
  have hs := logEuler_hasSum B ht
  rw [← hs.tsum_eq]
  apply hs.summable.sum_le_tsum
  intro m hm
  apply sum_nonneg
  intro a ha
  positivity

/-- Every finite partial Basel sum gives a uniform lower bound. -/
theorem scaled_logEuler_lower (B K : ℕ) {t : ℝ} (ht : 0 < t) :
    (1 - Real.exp (-(B : ℝ) * t)) * partialBasel K - t * harmonicSum K ≤
      t * logEuler B t := by
  have hs := sum_le_sum (fun m (_ : m ∈ range K) => logEuler_summand_lower B m ht)
  have hp := mul_le_mul_of_nonneg_left (logEuler_partial_le B K ht) ht.le
  calc
    _ = ∑ m ∈ range K, ((1 - Real.exp (-(B : ℝ) * t)) / ((m : ℝ) + 1) ^ 2 -
        t / ((m : ℝ) + 1)) := by
      simp only [partialBasel, harmonicSum, mul_sum, sum_sub_distrib, mul_one_div]
    _ ≤ ∑ m ∈ range K, t * (∑ a ∈ range B,
        Real.exp (-((a : ℝ) + 1) * t) ^ (m + 1) / ((m : ℝ) + 1)) := hs
    _ ≤ _ := by simpa only [← mul_sum] using hp

lemma scaled_logEuler_le (B : ℕ) {t : ℝ} (ht : 0 < t) :
    t * logEuler B t ≤ basel := by
  have h := (le_div_iff₀ ht).1 (logEuler_le B ht)
  simpa only [mul_comm] using h

/-- The logarithm of the Euler product has its sharp leading constant, even
when the largest permitted part varies, provided that its scaled cutoff tends
to infinity. -/
theorem tendsto_scaled_logEuler {ι : Type*} {l : Filter ι}
    (B : ι → ℕ) (t : ι → ℝ) (hpos : ∀ᶠ x in l, 0 < t x)
    (ht : Tendsto t l (𝓝 0))
    (hBt : Tendsto (fun x => (B x : ℝ) * t x) l atTop) :
    Tendsto (fun x => t x * logEuler (B x) (t x)) l (𝓝 basel) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have hsum : Tendsto partialBasel atTop (𝓝 basel) :=
      basel_summable.hasSum.tendsto_sum_nat
    obtain ⟨K, hK⟩ := ((tendsto_order.1 hsum).1 a ha).exists
    have hexp : Tendsto (fun x => Real.exp (-(B x : ℝ) * t x)) l (𝓝 0) := by
      have hn := tendsto_neg_atTop_atBot.comp hBt
      have hc : Tendsto (fun x => Real.exp (-((B x : ℝ) * t x))) l (𝓝 0) :=
        Real.tendsto_exp_atBot.comp hn
      simpa only [neg_mul] using hc
    have hlow : Tendsto (fun x => (1 - Real.exp (-(B x : ℝ) * t x)) * partialBasel K -
        t x * harmonicSum K) l (𝓝 (partialBasel K)) := by
      have h1 : Tendsto (fun _ : ι => (1 : ℝ)) l (𝓝 1) := tendsto_const_nhds
      simpa using ((h1.sub hexp).mul_const (partialBasel K)).sub
        (ht.mul_const (harmonicSum K))
    filter_upwards [(tendsto_order.1 hlow).1 a hK, hpos] with x hx htx
    exact hx.trans_le (scaled_logEuler_lower (B x) K htx)
  · intro b hb
    filter_upwards [hpos] with x htx
    exact (scaled_logEuler_le (B x) htx).trans_lt hb

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleEulerUpper.lean =====
section
/-! Uniform upper bounds for ordered and unordered rectangle Euler products. -/
namespace RectangleEuler

open Finset

noncomputable def logFactor (u : ℝ) : ℝ := -Real.log (1 - Real.exp (-u))

lemma logFactor_nonneg {u : ℝ} (hu : 0 < u) : 0 ≤ logFactor u := by
  have hq : Real.exp (-u) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h := Real.log_nonpos (by linarith : 0 ≤ 1 - Real.exp (-u))
    (by linarith [Real.exp_pos (-u)] : 1 - Real.exp (-u) ≤ 1)
  exact neg_nonneg.mpr h

lemma logFactor_le_geom {u : ℝ} (hu : 0 < u) :
    logFactor u ≤ Real.exp (-u) / (1 - Real.exp (-u)) := by
  have hq : 0 < 1 - Real.exp (-u) :=
    sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  calc
    logFactor u ≤ (1 - Real.exp (-u))⁻¹ - 1 := h
    _ = _ := by field_simp; ring

lemma logFactor_le_inv {u : ℝ} (hu : 0 < u) : logFactor u ≤ 1 / u := by
  calc
    logFactor u ≤ Real.exp (-u) / (1 - Real.exp (-u)) := logFactor_le_geom hu
    _ = 1 / (Real.exp u - 1) := by
      rw [Real.exp_neg]
      have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
      have hd : Real.exp u - 1 ≠ 0 := ne_of_gt (exp_sub_one_pos hu)
      field_simp
    _ ≤ 1 / u := one_div_le_one_div_of_le hu (by linarith [Real.add_one_le_exp u])

lemma exp_neg_le_half {u : ℝ} (hu : 1 ≤ u) : Real.exp (-u) ≤ 1 / 2 := by
  have he : 2 ≤ Real.exp u := by
    have h := Real.add_one_le_exp (1 : ℝ)
    exact (by linarith : 2 ≤ Real.exp 1).trans (Real.exp_le_exp.mpr hu)
  rw [Real.exp_neg, ← one_div]
  apply (div_le_iff₀ (Real.exp_pos u)).2
  linarith

lemma logFactor_le_exp {u : ℝ} (hu : 1 ≤ u) : logFactor u ≤ 2 * Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  have hq := exp_neg_le_half hu
  have hp : 0 < 1 - Real.exp (-u) := by linarith
  apply (logFactor_le_geom hu0).trans
  apply (div_le_iff₀ hp).2
  nlinarith [Real.exp_pos (-u)]

lemma logEuler_eq_sum_factor (B : ℕ) (t : ℝ) :
    logEuler B t = ∑ a ∈ range B, logFactor (((a : ℝ) + 1) * t) := by
  simp only [logEuler, logFactor, neg_mul]

lemma logEuler_nonneg (B : ℕ) {t : ℝ} (ht : 0 < t) : 0 ≤ logEuler B t := by
  rw [logEuler_eq_sum_factor]
  exact sum_nonneg (fun a ha => logFactor_nonneg (by positivity))

lemma logEuler_decay (B : ℕ) {u : ℝ} (hu : 1 ≤ u) :
    logEuler B u ≤ 4 * Real.exp (-u) := by
  have hu0 : 0 < u := by linarith
  have hq := exp_neg_le_half hu
  have hd : 0 < Real.exp u - 1 := exp_sub_one_pos hu0
  have he : Real.exp u ≠ 0 := ne_of_gt (Real.exp_pos u)
  calc
    logEuler B u ≤ ∑ a ∈ range B, 2 * Real.exp (-((a : ℝ) + 1) * u) := by
      rw [logEuler_eq_sum_factor]
      apply sum_le_sum
      intro a ha
      simpa only [neg_mul] using logFactor_le_exp
        (show 1 ≤ ((a : ℝ) + 1) * u by nlinarith [show (0 : ℝ) ≤ a by positivity])
    _ = 2 * ((1 - Real.exp (-(B : ℝ) * u)) / (Real.exp u - 1)) := by
      rw [← mul_sum, exp_sum B hu0]
    _ ≤ 2 * (1 / (Real.exp u - 1)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply div_le_div_of_nonneg_right _ hd.le
      linarith [Real.exp_pos (-(B : ℝ) * u)]
    _ = 2 * (Real.exp (-u) / (1 - Real.exp (-u))) := by
      rw [Real.exp_neg]
      field_simp
    _ ≤ 4 * Real.exp (-u) := by
      have hp : 0 < 1 - Real.exp (-u) := by linarith
      have hm : Real.exp (-u) / (1 - Real.exp (-u)) ≤ 2 * Real.exp (-u) := by
        apply (div_le_iff₀ hp).2
        nlinarith [Real.exp_pos (-u)]
      linarith

lemma harmonicSum_eq (K : ℕ) : harmonicSum K = (harmonic K : ℝ) := by
  simp [harmonicSum, harmonic, one_div]

lemma harmonicSum_le (K : ℕ) : harmonicSum K ≤ 1 + Real.log K := by
  rw [harmonicSum_eq]
  exact harmonic_le_one_add_log K

lemma partialBasel_le (K : ℕ) : partialBasel K ≤ basel := by
  exact basel_summable.sum_le_tsum (range K) (fun n hn => by positivity)

lemma sum_logFactor_sq_le (B : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ range B, logFactor (((a : ℝ) + 1) ^ 2 * t)) ≤ basel / t := by
  calc
    _ ≤ ∑ a ∈ range B, 1 / (((a : ℝ) + 1) ^ 2 * t) := by
      exact sum_le_sum (fun a ha => logFactor_le_inv (by positivity))
    _ = partialBasel B / t := by
      simp only [partialBasel, sum_div, div_mul_eq_div_div]
    _ ≤ basel / t := div_le_div_of_nonneg_right (partialBasel_le B) ht.le

lemma sum_logEuler_le_harmonic (h B : ℕ) {t : ℝ} (ht : 0 < t) :
    (∑ a ∈ range h, logEuler B (((a : ℝ) + 1) * t)) ≤ basel * harmonicSum h / t := by
  calc
    _ ≤ ∑ a ∈ range h, basel / (((a : ℝ) + 1) * t) :=
      sum_le_sum (fun a ha => logEuler_le B (by positivity))
    _ = _ := by
      simp only [harmonicSum, mul_sum, sum_div, mul_one_div, div_mul_eq_div_div]

lemma harmonicSum_floor_inv {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    harmonicSum (⌊1 / t⌋₊ + 1) ≤ Real.log (1 / t) + 2 := by
  have hf := Nat.floor_le (by positivity : (0 : ℝ) ≤ 1 / t)
  have htinv : (1 : ℝ) ≤ 1 / t := (le_div_iff₀ ht).2 (by simpa using ht1)
  have hn : ((⌊1 / t⌋₊ + 1 : ℕ) : ℝ) ≤ 2 / t := by
    push_cast
    rw [show (2 : ℝ) / t = 1 / t + 1 / t by ring]
    linarith
  have hp : (0 : ℝ) < (⌊1 / t⌋₊ + 1 : ℕ) := by positivity
  have hlog := Real.log_le_log hp hn
  have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
    have hh := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
    linarith
  have heq : Real.log (2 / t) = Real.log 2 + Real.log (1 / t) := by
    rw [show (2 : ℝ) / t = 2 * (1 / t) by ring, Real.log_mul (by norm_num) (by positivity)]
  have hh := harmonicSum_le (⌊1 / t⌋₊ + 1)
  rw [heq] at hlog
  linarith

/-- Uniform ordered-rectangle product bound; its logarithmic coefficient is sharp. -/
theorem sum_logEuler_le (h B : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    (∑ a ∈ range h, logEuler B (((a : ℝ) + 1) * t)) ≤
      (basel * (Real.log (1 / t) + 2) + 4) / t := by
  let K : ℕ := ⌊1 / t⌋₊ + 1
  have hK : 1 / t < (K : ℝ) := by
    simpa only [K, Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (1 / t)
  have hterm (a : ℕ) : logEuler B (((a : ℝ) + 1) * t) ≤
      (if a < K then basel / (((a : ℝ) + 1) * t) else 0) +
        4 * Real.exp (-((a : ℝ) + 1) * t) := by
    by_cases ha : a < K
    · rw [if_pos ha]
      exact (logEuler_le B (by positivity)).trans (le_add_of_nonneg_right (by positivity))
    · rw [if_neg ha, zero_add]
      have hKa : (K : ℝ) ≤ a := by exact_mod_cast (Nat.le_of_not_gt ha)
      have hua : 1 ≤ ((a : ℝ) + 1) * t := by
        have hKt := (div_lt_iff₀ ht).1 hK
        nlinarith
      simpa only [neg_mul] using logEuler_decay B hua
  have hfirst : (∑ a ∈ range h,
      if a < K then basel / (((a : ℝ) + 1) * t) else 0) ≤
      ∑ a ∈ range K, basel / (((a : ℝ) + 1) * t) := by
    rw [← sum_filter]
    apply sum_le_sum_of_subset_of_nonneg
    · intro a ha
      exact mem_range.mpr (mem_filter.mp ha).2
    · intro a ha hnot
      exact div_nonneg basel_pos.le (by positivity)
  have hsum := sum_le_sum (fun a (_ : a ∈ range h) => hterm a)
  rw [sum_add_distrib, ← mul_sum] at hsum
  have hexp := mul_le_mul_of_nonneg_left (exp_sum_le h ht) (by norm_num : (0 : ℝ) ≤ 4)
  have heq : (∑ a ∈ range K, basel / (((a : ℝ) + 1) * t)) =
      basel * harmonicSum K / t := by
    simp only [harmonicSum, mul_sum, sum_div, mul_one_div, div_mul_eq_div_div]
  rw [heq] at hfirst
  have hh := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (harmonicSum_floor_inv ht ht1) basel_pos.le) ht.le
  dsimp only [K] at hfirst
  calc
    _ ≤ basel * harmonicSum (⌊1 / t⌋₊ + 1) / t + 4 * (1 / t) := by linarith
    _ ≤ basel * (Real.log (1 / t) + 2) / t + 4 * (1 / t) := by linarith
    _ = _ := by ring

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleUpperBounds.lean =====
section
/-! Explicit finite upper bounds for the number of tileable rectangle
multisets, with the convergent Basel series as the analytic constant. -/

namespace RectanglePartitions

open Finset

theorem orderedLogProduct_le_harmonic (h N : ℕ) {t : ℝ} (ht : 0 < t) :
    orderedLogProduct h N t ≤ RectangleEuler.basel*RectangleEuler.harmonicSum h/t := by
  rw [orderedLogProduct_eq_sum_logEuler]
  exact RectangleEuler.sum_logEuler_le_harmonic h N ht

theorem orderedLogProduct_le (h N : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    orderedLogProduct h N t ≤ (RectangleEuler.basel*(Real.log (1/t)+2)+4)/t := by
  rw [orderedLogProduct_eq_sum_logEuler]
  exact RectangleEuler.sum_logEuler_le h N ht ht1

theorem unorderedLogProduct_le (N : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    unorderedLogProduct N t ≤
      (RectangleEuler.basel*Real.log (1/t)+3*RectangleEuler.basel+4)/(2*t) := by
  have ho := orderedLogProduct_le N N ht ht1
  have hd : (∑ a ∈ range N,-Real.log (1-Real.exp (-(((a : ℝ)+1)^2)*t))) ≤
      RectangleEuler.basel/t := by
    simpa only [RectangleEuler.logFactor,neg_mul] using RectangleEuler.sum_logFactor_sq_le N ht
  have hs := unorderedLogProduct_symmetry N t
  calc
    unorderedLogProduct N t = (orderedLogProduct N N t+
        ∑ a ∈ range N,-Real.log (1-Real.exp (-(((a : ℝ)+1)^2)*t)))/2 := by linarith
    _ ≤ ((RectangleEuler.basel*(Real.log (1/t)+2)+4)/t+RectangleEuler.basel/t)/2 := by linarith
    _ = _ := by field_simp; ring

theorem rectangleCount_pos (h w : ℕ) : 0 < rectangleCount h w := by
  apply Finset.card_pos.mpr
  refine ⟨unitBlocks (h*w),(mem_rectangleMultisets h w _).mpr ?_⟩
  exact (guillotine_unit_grid h w).gridTiles

theorem log_rectangleCount_le_ordered (h w : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (rectangleCount h w : ℝ) ≤ (h*w : ℕ)*t+orderedLogProduct h (h*w) t := by
  have hp : (0 : ℝ) < rectangleCount h w := by exact_mod_cast rectangleCount_pos h w
  have hc : (rectangleCount h w : ℝ) ≤ (areaMultisets h (h*w)).card :=
    by exact_mod_cast rectangleCount_le_areaMultisets h w
  have he := hc.trans (areaMultisets_card_le_exp_ordered h (h*w) ht)
  have hl := Real.log_le_log hp he
  simpa only [Real.log_exp] using hl

theorem log_rectangleCount_le_unordered (h w : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (rectangleCount h w : ℝ) ≤ (h*w : ℕ)*t+unorderedLogProduct (h*w) t := by
  have hp : (0 : ℝ) < rectangleCount h w := by exact_mod_cast rectangleCount_pos h w
  have hc : (rectangleCount h w : ℝ) ≤ (areaMultisets h (h*w)).card :=
    by exact_mod_cast rectangleCount_le_areaMultisets h w
  have he := hc.trans (areaMultisets_card_le_exp_unordered h (h*w) ht)
  have hl := Real.log_le_log hp he
  simpa only [Real.log_exp] using hl

theorem log_rectangleCount_le_harmonic (h w : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (rectangleCount h w : ℝ) ≤
      (h*w : ℕ)*t+RectangleEuler.basel*RectangleEuler.harmonicSum h/t := by
  exact (log_rectangleCount_le_ordered h w ht).trans
    (add_le_add le_rfl (orderedLogProduct_le_harmonic h (h*w) ht))

theorem log_rectangleCount_le_unrestricted (h w : ℕ) {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1) :
    Real.log (rectangleCount h w : ℝ) ≤ (h*w : ℕ)*t+
      (RectangleEuler.basel*Real.log (1/t)+3*RectangleEuler.basel+4)/(2*t) := by
  exact (log_rectangleCount_le_unordered h w ht).trans
    (add_le_add le_rfl (unorderedLogProduct_le (h*w) ht ht1))

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleOptimizedUpper.lean =====
section
/-! Optimization of the finite rectangle counting bounds. -/
namespace RectanglePartitions

open Finset

lemma harmonicSum_pos (h : ℕ) (hh : 0 < h) : 0 < RectangleEuler.harmonicSum h := by
  have hs : (∑ a ∈ range 1, (1 : ℝ) / ((a : ℝ) + 1)) ≤
      ∑ a ∈ range h, (1 : ℝ) / ((a : ℝ) + 1) := by
    apply sum_le_sum_of_subset_of_nonneg
    · exact range_mono (by omega)
    · intro a ha hnot
      positivity
  norm_num at hs
  simpa only [RectangleEuler.harmonicSum, one_div] using
    lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1) hs

lemma linear_inverse_upper {X N A : ℝ} (hN : 0 < N) (hA : 0 < A)
    (hbound : ∀ t : ℝ, 0 < t → X ≤ N*t+A/t) : X ≤ 2*Real.sqrt (N*A) := by
  let s := Real.sqrt (N*A)
  have hs : 0 < s := Real.sqrt_pos.2 (mul_pos hN hA)
  have he : s^2=N*A := Real.sq_sqrt (mul_pos hN hA).le
  have hb := hbound (s/N) (div_pos hs hN)
  have hid : N*(s/N)+A/(s/N)=2*s := by
    field_simp
    nlinarith
  rw [hid] at hb
  exact hb

/-- Exact finite upper estimate obtained by optimizing over the generating
parameter; no asymptotic hypothesis is involved. -/
theorem log_rectangleCount_le_sqrt_harmonic (h w : ℕ) (hh : 0 < h) (hw : 0 < w) :
    Real.log (rectangleCount h w : ℝ) ≤
      2*Real.sqrt ((h*w : ℕ)*RectangleEuler.basel*RectangleEuler.harmonicSum h) := by
  have hN : (0 : ℝ) < (h*w : ℕ) := by exact_mod_cast Nat.mul_pos hh hw
  have hA : 0 < RectangleEuler.basel*RectangleEuler.harmonicSum h :=
    mul_pos RectangleEuler.basel_pos (harmonicSum_pos h hh)
  have hb := linear_inverse_upper hN hA (fun t ht => log_rectangleCount_le_harmonic h w ht)
  simpa only [mul_assoc] using hb

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleAsymptoticUpper.lean =====
section
/-! Uniform asymptotic upper estimates in the height and unrestricted regimes. -/
namespace RectangleAsymptoticUpper

open Filter
open scoped Topology

noncomputable def saddle (N : ℝ) : ℝ :=
  Real.sqrt RectangleEuler.basel * Real.sqrt (Real.log N) / (2 * Real.sqrt N)

noncomputable def errorConstant : ℝ :=
  Real.sqrt RectangleEuler.basel * |Real.log (Real.sqrt RectangleEuler.basel / 2)| +
    (3 * RectangleEuler.basel + 4) / Real.sqrt RectangleEuler.basel

lemma saddle_pos {N : ℝ} (hN : 1 < N) : 0 < saddle N := by
  unfold saddle
  exact div_pos
    (mul_pos (Real.sqrt_pos.2 RectangleEuler.basel_pos) (Real.sqrt_pos.2 (Real.log_pos hN)))
    (mul_pos (by norm_num) (Real.sqrt_pos.2 (by linarith)))

lemma saddle_eq (N : ℝ) :
    saddle N = (Real.sqrt RectangleEuler.basel / 2) *
      (Real.sqrt (Real.log N) / Real.sqrt N) := by
  unfold saddle
  ring

lemma saddle_tendsto_zero : Tendsto saddle atTop (𝓝 0) := by
  have hl : Tendsto (fun N : ℝ => Real.log N / N) atTop (𝓝 0) := by
    simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num : (1 : ℝ) ≠ 0)
  have hs : Tendsto (fun N : ℝ => Real.sqrt (Real.log N / N)) atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.sqrt_zero] using
      Real.continuous_sqrt.continuousAt.tendsto.comp hl
  have hc : Tendsto (fun N : ℝ => (Real.sqrt RectangleEuler.basel / 2) *
      Real.sqrt (Real.log N / N)) atTop (𝓝 0) := by
    simpa using hs.const_mul (Real.sqrt RectangleEuler.basel / 2)
  apply hc.congr'
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with N hN
  rw [saddle_eq, Real.sqrt_div (Real.log_pos hN).le]

lemma log_inverse_saddle_le {N : ℝ} (hN : 0 < N) (hL : 1 ≤ Real.log N) :
    Real.log (1 / saddle N) ≤ Real.log N / 2 +
      |Real.log (Real.sqrt RectangleEuler.basel / 2)| := by
  have hc : 0 < Real.sqrt RectangleEuler.basel / 2 := by
    exact div_pos (Real.sqrt_pos.2 RectangleEuler.basel_pos) (by norm_num)
  have hr : 0 < Real.sqrt N := Real.sqrt_pos.2 hN
  have hs : 0 < Real.sqrt (Real.log N) := Real.sqrt_pos.2 (by linarith)
  have hs1 : 1 ≤ Real.sqrt (Real.log N) := by simpa using Real.sqrt_le_sqrt hL
  have hls : 0 ≤ Real.log (Real.sqrt (Real.log N)) := Real.log_nonneg hs1
  have ha := neg_le_abs (Real.log (Real.sqrt RectangleEuler.basel / 2))
  rw [saddle_eq, one_div, Real.log_inv,
    Real.log_mul (ne_of_gt hc) (ne_of_gt (div_pos hs hr)),
    Real.log_div (ne_of_gt hs) (ne_of_gt hr), Real.log_sqrt hN.le]
  linarith

lemma saddle_ratio_identity {N L C : ℝ} (hN : 0 < N) (hL : 0 < L) (hC : 0 < C)
    (q D : ℝ) :
    (N*(Real.sqrt C*Real.sqrt L/(2*Real.sqrt N)) +
      (C*q+D)/(2*(Real.sqrt C*Real.sqrt L/(2*Real.sqrt N)))) /
        Real.sqrt (N*L) =
      Real.sqrt C/2+(Real.sqrt C*q+D/Real.sqrt C)/L := by
  let r := Real.sqrt N
  let s := Real.sqrt L
  let c := Real.sqrt C
  have hr : r ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hN)
  have hs : s ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hL)
  have hc : c ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hC)
  have hr2 : r^2=N := Real.sq_sqrt hN.le
  have hs2 : s^2=L := Real.sq_sqrt hL.le
  have hc2 : c^2=C := Real.sq_sqrt hC.le
  rw [Real.sqrt_mul hN.le]
  change (N*(c*s/(2*r))+(C*q+D)/(2*(c*s/(2*r))))/(r*s) = c/2+(c*q+D/c)/L
  rw [←hr2,←hs2,←hc2]
  field_simp

lemma unrestricted_saddle_bound (h w : ℕ) (hN : (0 : ℝ) < (h*w : ℕ))
    (hL : 1 ≤ Real.log (h*w : ℕ)) (ht : saddle (h*w : ℕ) ≤ 1) :
    Real.log (RectanglePartitions.rectangleCount h w : ℝ) ≤
      (Real.sqrt RectangleEuler.basel + errorConstant/Real.log (h*w : ℕ)) *
        Real.sqrt ((h*w : ℕ)*Real.log (h*w : ℕ)) := by
  let N : ℝ := (h*w : ℕ)
  have hN1 : 1 < N := by
    by_contra hn
    have hl := Real.log_nonpos hN.le (le_of_not_gt hn)
    linarith
  have hLN : 0 < Real.log N := by dsimp [N]; linarith
  have hs := saddle_pos hN1
  have hR : 0 < Real.sqrt (N*Real.log N) := Real.sqrt_pos.2 (by positivity)
  have hc : 0 < Real.sqrt RectangleEuler.basel := Real.sqrt_pos.2 RectangleEuler.basel_pos
  have hb := RectanglePartitions.log_rectangleCount_le_unrestricted h w hs ht
  have hi := saddle_ratio_identity hN (by dsimp [N]; linarith : 0 < Real.log N)
    RectangleEuler.basel_pos (Real.log (1/saddle N)) (3*RectangleEuler.basel+4)
  have hl := log_inverse_saddle_le hN hL
  have hratio : Real.log (RectanglePartitions.rectangleCount h w : ℝ)/Real.sqrt (N*Real.log N) ≤
      Real.sqrt RectangleEuler.basel + errorConstant/Real.log N := by
    calc
      _ ≤ (N*saddle N+(RectangleEuler.basel*Real.log (1/saddle N)+
          3*RectangleEuler.basel+4)/(2*saddle N))/Real.sqrt (N*Real.log N) :=
        div_le_div_of_nonneg_right hb hR.le
      _ = Real.sqrt RectangleEuler.basel/2+
          (Real.sqrt RectangleEuler.basel*Real.log (1/saddle N)+
          (3*RectangleEuler.basel+4)/Real.sqrt RectangleEuler.basel)/Real.log N := by
        simpa only [saddle, add_assoc] using hi
      _ ≤ Real.sqrt RectangleEuler.basel/2+
          (Real.sqrt RectangleEuler.basel*(Real.log N/2+
            |Real.log (Real.sqrt RectangleEuler.basel/2)|)+
          (3*RectangleEuler.basel+4)/Real.sqrt RectangleEuler.basel)/Real.log N := by
        apply add_le_add le_rfl
        apply div_le_div_of_nonneg_right _ (by dsimp [N]; linarith)
        exact add_le_add (mul_le_mul_of_nonneg_left hl hc.le) le_rfl
      _ = _ := by
        unfold errorConstant
        field_simp [ne_of_gt hLN, ne_of_gt hc]; ring
  exact (div_le_iff₀ hR).1 hratio

/-- The unrestricted rectangle-product bound has leading constant sqrt(C). -/
theorem eventually_unrestricted_upper {ι : Type*} {l : Filter ι}
    (h w : ι → ℕ)
    (hN : Tendsto (fun x => ((h x*w x : ℕ) : ℝ)) l atTop)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, Real.log (RectanglePartitions.rectangleCount (h x) (w x) : ℝ) ≤
      (Real.sqrt RectangleEuler.basel+ε)*
        Real.sqrt (((h x*w x : ℕ) : ℝ)*Real.log (h x*w x : ℕ)) := by
  have hlog := Real.tendsto_log_atTop.comp hN
  have he := hlog.const_div_atTop errorConstant
  have ht := saddle_tendsto_zero.comp hN
  filter_upwards [hN.eventually (eventually_gt_atTop 0),
    hlog.eventually (eventually_ge_atTop 1),
    (tendsto_order.1 ht).2 1 (by norm_num),
    (tendsto_order.1 he).2 ε hε] with x hNx hLx htx hex
  apply (unrestricted_saddle_bound (h x) (w x) hNx hLx htx.le).trans
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl hex.le) (Real.sqrt_nonneg _)

noncomputable def heightFactor (h : ℝ) : ℝ :=
  2*Real.sqrt (RectangleEuler.basel*(1+1/Real.log h))

lemma heightFactor_tendsto : Tendsto heightFactor atTop (𝓝 (2*Real.sqrt RectangleEuler.basel)) := by
  change Tendsto (fun h : ℝ => 2*Real.sqrt (RectangleEuler.basel*(1+1/Real.log h)))
    atTop (𝓝 (2*Real.sqrt RectangleEuler.basel))
  have hi := Real.tendsto_log_atTop.const_div_atTop (1 : ℝ)
  have ha : Tendsto (fun h : ℝ => RectangleEuler.basel*(1+1/Real.log h)) atTop
      (𝓝 RectangleEuler.basel) := by
    simpa using ((tendsto_const_nhds : Tendsto (fun _ : ℝ => (1 : ℝ)) atTop
      (𝓝 1)).add hi).const_mul RectangleEuler.basel
  have hs := Real.continuous_sqrt.continuousAt.tendsto.comp ha
  simpa only [Function.comp_def] using hs.const_mul 2

lemma height_factor_bound (h w : ℕ) (hh : 1 < h) (hw : 0 < w) :
    Real.log (RectanglePartitions.rectangleCount h w : ℝ) ≤
      heightFactor h * Real.sqrt ((h*w : ℕ)*Real.log h) := by
  have hh0 : 0 < h := by omega
  have hN : (0 : ℝ) < (h*w : ℕ) := by exact_mod_cast Nat.mul_pos hh0 hw
  have hL : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast hh)
  have hH := RectangleEuler.harmonicSum_le h
  have hA : 0 ≤ RectangleEuler.basel*(1+1/Real.log (h : ℝ)) :=
    mul_nonneg RectangleEuler.basel_pos.le (by positivity)
  have hb := RectanglePartitions.log_rectangleCount_le_sqrt_harmonic h w hh0 hw
  calc
    Real.log (RectanglePartitions.rectangleCount h w : ℝ) ≤
        2*Real.sqrt ((h*w : ℕ)*RectangleEuler.basel*RectangleEuler.harmonicSum h) := hb
    _ ≤ 2*Real.sqrt ((h*w : ℕ)*RectangleEuler.basel*(1+Real.log h)) := by
      apply mul_le_mul_of_nonneg_left _ (by norm_num)
      apply Real.sqrt_le_sqrt
      exact mul_le_mul_of_nonneg_left hH (mul_nonneg hN.le RectangleEuler.basel_pos.le)
    _ = heightFactor h * Real.sqrt ((h*w : ℕ)*Real.log h) := by
      unfold heightFactor
      rw [show 2*Real.sqrt (RectangleEuler.basel*(1+1/Real.log (h : ℝ))) *
          Real.sqrt ((h*w : ℕ)*Real.log h) =
          2*(Real.sqrt (RectangleEuler.basel*(1+1/Real.log (h : ℝ))) *
          Real.sqrt ((h*w : ℕ)*Real.log h)) by ring,
        ←Real.sqrt_mul hA]
      congr 2
      field_simp [ne_of_gt hL]; ring

/-- The bounded-height upper estimate has leading constant 2sqrt(C). -/
theorem eventually_height_upper {ι : Type*} {l : Filter ι}
    (h w : ι → ℕ) (hh : Tendsto h l atTop) (hw : ∀ᶠ x in l, 0 < w x)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, Real.log (RectanglePartitions.rectangleCount (h x) (w x) : ℝ) ≤
      (2*Real.sqrt RectangleEuler.basel+ε)*
        Real.sqrt (((h x*w x : ℕ) : ℝ)*Real.log (h x)) := by
  have hhR : Tendsto (fun x => (h x : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hh
  have hf := heightFactor_tendsto.comp hhR
  filter_upwards [hh.eventually (eventually_gt_atTop 1), hw,
    (tendsto_order.1 hf).2 (2*Real.sqrt RectangleEuler.basel+ε) (by linarith)] with x hx hwx hfx
  apply (height_factor_bound (h x) (w x) hx hwx).trans
  exact mul_le_mul_of_nonneg_right hfx.le (Real.sqrt_nonneg _)

end RectangleAsymptoticUpper
end

-- ===== from sc/lean/Conjectures/RectangleUniformFilter.lean =====
section
/-! The joint filter for h tending to infinity uniformly over all w >= h. -/
namespace RectangleUniform

open Filter
open scoped Topology

def regime : Filter (ℕ × ℕ) :=
  (Filter.comap Prod.fst atTop) ⊓ Filter.principal {p | p.1 ≤ p.2}

theorem eventually_regime_iff (P : ℕ × ℕ → Prop) :
    (∀ᶠ p in regime, P p) ↔ ∀ᶠ h : ℕ in atTop, ∀ w : ℕ, h ≤ w → P (h,w) := by
  rw [regime, eventually_inf_principal, eventually_comap]
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hp
    filter_upwards [hp] with h hh
    intro w hw
    exact hh (h,w) rfl hw
  · intro hp
    filter_upwards [hp] with h hh
    rintro ⟨a,b⟩ hab hw
    dsimp only at hab hw ⊢
    subst a
    exact hh b hw

instance : NeBot regime := by
  refine ⟨fun hb => ?_⟩
  have hf : ∀ᶠ p in regime, False := by rw [hb]; simp
  have hh := (eventually_regime_iff (fun _ => False)).1 hf
  obtain ⟨h, hh⟩ := hh.exists
  exact hh h le_rfl

theorem fst_tendsto : Tendsto (fun p : ℕ × ℕ => p.1) regime atTop :=
  Filter.tendsto_comap.mono_left inf_le_left

theorem ordered_eventually : ∀ᶠ p in regime, p.1 ≤ p.2 := by
  rw [eventually_regime_iff]
  exact Eventually.of_forall (fun h w hw => hw)

theorem snd_tendsto : Tendsto (fun p : ℕ × ℕ => p.2) regime atTop :=
  tendsto_atTop_mono' _ ordered_eventually fst_tendsto

theorem area_tendsto : Tendsto (fun p : ℕ × ℕ => ((p.1*p.2 : ℕ) : ℝ)) regime atTop := by
  have hn : Tendsto (fun p : ℕ × ℕ => p.1*p.2) regime atTop := by
    apply tendsto_atTop_mono' _ ?_ fst_tendsto
    filter_upwards [fst_tendsto.eventually (eventually_gt_atTop 0), ordered_eventually] with p hp ho
    nlinarith
  exact tendsto_natCast_atTop_atTop.comp hn

/-- Two uniform multiplicative estimates determine the normalized limit. -/
theorem ratio_tendsto {ι : Type*} {l : Filter ι} (X S : ι → ℝ) (C : ℝ)
    (hS : ∀ᶠ x in l, 0 < S x)
    (hlo : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, (C-ε)*S x ≤ X x)
    (hhi : ∀ ε : ℝ, 0 < ε → ∀ᶠ x in l, X x ≤ (C+ε)*S x) :
    Tendsto (fun x => X x/S x) l (𝓝 C) := by
  apply tendsto_order.2
  constructor
  · intro a ha
    have he : 0 < (C-a)/2 := by linarith
    filter_upwards [hS,hlo ((C-a)/2) he] with x hs hx
    have hr := (le_div_iff₀ hs).2 hx
    linarith
  · intro b hb
    have he : 0 < (b-C)/2 := by linarith
    filter_upwards [hS,hhi ((b-C)/2) he] with x hs hx
    have hr := (div_le_iff₀ hs).2 hx
    linarith

end RectangleUniform
end

-- ===== from sc/lean/Conjectures/RectangleParameters.lean =====
section
/-! Shared parameters for the uniform growing-rectangle asymptotic and
the fixed-exponent lower reservations. -/

namespace RectangleAsymptotics

noncomputable def area (h w : ℕ) : ℝ := ((h*w : ℕ) : ℝ)

noncomputable def U (h w : ℕ) : ℝ := min (h : ℝ) ((area h w)^(1/4 : ℝ))

noncomputable def scale (h w : ℕ) : ℝ := Real.sqrt (area h w*Real.log (U h w))

noncomputable def a0 (ε : ℝ) (h : ℕ) : ℕ := ⌈(h : ℝ)^ε⌉₊

noncomputable def M (ε : ℝ) (h w : ℕ) : ℕ := ⌊(U h w)^(1-2*ε)⌋₊

noncomputable def active (ε : ℝ) (h w : ℕ) : Finset ℕ := Finset.Icc (a0 ε h) (M ε h w)

noncomputable def L (ε : ℝ) (h w : ℕ) : ℝ := ∑ a ∈ active ε h w,1/(a : ℝ)

def smallAspect (ε : ℝ) (h w : ℕ) : Prop := (w : ℝ) ≤ (h : ℝ)^(1+ε)

noncomputable instance smallAspectDecidable (ε : ℝ) (h w : ℕ) : Decidable (smallAspect ε h w) :=
  Classical.propDecidable _

noncomputable def Q (ε : ℝ) (h w a : ℕ) : ℕ :=
  if smallAspect ε h w then ⌊(h : ℝ)/(L ε h w*(a : ℝ)^2)⌋₊ else ⌊(h : ℝ)/(a : ℝ)⌋₊

noncomputable def B (ε : ℝ) (h w a : ℕ) : ℕ :=
  if smallAspect ε h w then w else ⌊(w : ℝ)/(L ε h w*(a : ℝ))⌋₊

noncomputable def C (ε : ℝ) (h w a : ℕ) : ℕ := ⌊ε*(B ε h w a : ℝ)⌋₊

noncomputable def T (ε : ℝ) (h w a : ℕ) : ℕ := Q ε h w a*(B ε h w a-C ε h w a)

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleParameterBounds.lean =====
section
/-! Shared algebraic bounds for area, the active side-length cutoff,
and the normalization in the uniform rectangle asymptotic. -/

namespace RectangleAsymptotics

theorem area_nonneg (h w : ℕ) : 0 ≤ area h w := by unfold area; positivity

theorem area_pos {h w : ℕ} (hh : 0 < h) (hw : h ≤ w) : 0 < area h w := by
  have hw' : 0 < w := lt_of_lt_of_le hh hw
  unfold area
  positivity

theorem area_ge_sq {h w : ℕ} (hw : h ≤ w) : (h : ℝ)^2 ≤ area h w := by
  have hw' : (h : ℝ) ≤ w := by exact_mod_cast hw
  simpa only [area,Nat.cast_mul,pow_two] using
    mul_le_mul_of_nonneg_left hw' (Nat.cast_nonneg h)

theorem U_le_height (h w : ℕ) : U h w ≤ h := min_le_left _ _

theorem U_le_quarter (h w : ℕ) : U h w ≤ (area h w)^(1/4 : ℝ) := min_le_right _ _

theorem U_pos {h w : ℕ} (hh : 0 < h) (hw : h ≤ w) : 0 < U h w := by
  unfold U
  exact lt_min (by exact_mod_cast hh) (Real.rpow_pos_of_pos (area_pos hh hw) _)

theorem sqrt_height_le_U {h w : ℕ} (hh : 1 ≤ h) (hw : h ≤ w) : Real.sqrt (h : ℝ) ≤ U h w := by
  have hhR : (1 : ℝ) ≤ h := by exact_mod_cast hh
  apply le_min
  · exact Real.sqrt_le_self_iff.mpr (Or.inr hhR)
  · calc
      Real.sqrt (h : ℝ) = ((h : ℝ)^2)^(1/4 : ℝ) := by
        rw [Real.sqrt_eq_rpow,← Real.rpow_natCast_mul (Nat.cast_nonneg h)]
        norm_num
      _ ≤ (area h w)^(1/4 : ℝ) := Real.rpow_le_rpow (sq_nonneg _) (area_ge_sq hw) (by norm_num)

theorem one_le_U {h w : ℕ} (hh : 1 ≤ h) (hw : h ≤ w) : 1 ≤ U h w :=
  (Real.one_le_sqrt.mpr (by exact_mod_cast hh)).trans (sqrt_height_le_U hh hw)

theorem log_U_lower {h w : ℕ} (hh : 1 ≤ h) (hw : h ≤ w) :
    Real.log (h : ℝ)/2 ≤ Real.log (U h w) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have ht := Real.log_le_log (Real.sqrt_pos.mpr hh0) (sqrt_height_le_U hh hw)
  simpa only [Real.log_sqrt hh0.le] using ht

theorem log_U_upper {h w : ℕ} (hh : 1 ≤ h) (hw : h ≤ w) :
    Real.log (U h w) ≤ Real.log (h : ℝ) :=
  Real.log_le_log (U_pos (by omega) hw) (U_le_height h w)

theorem scale_pos {h w : ℕ} (hh : 2 ≤ h) (hw : h ≤ w) : 0 < scale h w := by
  have hlog : 0 < Real.log (h : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < h by omega))
  have hlogU : 0 < Real.log (U h w) := by have := log_U_lower (by omega : 1 ≤ h) hw; linarith
  exact Real.sqrt_pos.mpr (mul_pos (area_pos (by omega) hw) hlogU)

theorem U_eq_height {h w : ℕ} (hc : (h : ℝ) ≤ (area h w)^(1/4 : ℝ)) : U h w=h := min_eq_left hc

theorem U_eq_quarter {h w : ℕ} (hc : (area h w)^(1/4 : ℝ) ≤ h) :
    U h w=(area h w)^(1/4 : ℝ) := min_eq_right hc

theorem log_U_eq_quarter {h w : ℕ} (hh : 0 < h) (hw : h ≤ w)
    (hc : (area h w)^(1/4 : ℝ) ≤ h) : Real.log (U h w)=(1/4 : ℝ)*Real.log (area h w) := by
  rw [U_eq_quarter hc,Real.log_rpow (area_pos hh hw)]

theorem scale_eq_height {h w : ℕ} (hc : (h : ℝ) ≤ (area h w)^(1/4 : ℝ)) :
    scale h w=Real.sqrt (area h w*Real.log (h : ℝ)) := by rw [scale,U_eq_height hc]

theorem scale_eq_quarter {h w : ℕ} (hh : 0 < h) (hw : h ≤ w)
    (hc : (area h w)^(1/4 : ℝ) ≤ h) :
    scale h w=Real.sqrt (area h w*Real.log (area h w))/2 := by
  rw [scale,log_U_eq_quarter hh hw hc]
  rw [show area h w*((1/4 : ℝ)*Real.log (area h w))=(area h w*Real.log (area h w))/4 by ring]
  rw [Real.sqrt_div' _ (by norm_num : (0 : ℝ) ≤ 4)]
  rw [show (4 : ℝ)=(2 : ℝ)^2 by norm_num,Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]

theorem active_lower (ε : ℝ) (h w a : ℕ) (ha : a ∈ active ε h w) : (h : ℝ)^ε ≤ a := by
  have hh := (Finset.mem_Icc.mp ha).1
  exact (Nat.le_ceil _).trans (by exact_mod_cast hh)

theorem active_positive (ε : ℝ) (h w : ℕ) (hε : 0 < ε) (hh : 2 ≤ h) :
    ∀ a ∈ active ε h w,1 < a := by
  intro a ha
  have hp := Real.one_lt_rpow (show (1 : ℝ) < h by exact_mod_cast (show 1 < h by omega)) hε
  have hh := hp.trans_le (active_lower ε h w a ha)
  exact_mod_cast hh

theorem M_le_power (ε : ℝ) (h w : ℕ) (hh : 1 ≤ h) (hw : h ≤ w) :
    (M ε h w : ℝ) ≤ (U h w)^(1-2*ε) :=
  Nat.floor_le (Real.rpow_nonneg (U_pos (by omega) hw).le _)

theorem M_le_height_power (ε : ℝ) (h w : ℕ) (hh : 1 ≤ h) (hw : h ≤ w) (hε : ε ≤ 1/2) :
    (M ε h w : ℝ) ≤ (h : ℝ)^(1-2*ε) :=
  (M_le_power ε h w hh hw).trans
    (Real.rpow_le_rpow (U_pos (by omega) hw).le (U_le_height h w) (by linarith))

theorem M_le_U (ε : ℝ) (h w : ℕ) (hh : 1 ≤ h) (hw : h ≤ w) (hε : 0 ≤ ε) :
    (M ε h w : ℝ) ≤ U h w := by
  have hr := Real.rpow_le_rpow_of_exponent_le (one_le_U hh hw) (show 1-2*ε ≤ (1 : ℝ) by linarith)
  rw [Real.rpow_one] at hr
  exact (M_le_power ε h w hh hw).trans hr

theorem M_sq_le_area_power (ε : ℝ) (h w : ℕ) (hh : 1 ≤ h) (hw : h ≤ w) (hε : ε ≤ 1/2) :
    (M ε h w : ℝ)^2 ≤ (area h w)^(1/2-ε) := by
  have hp : 0 ≤ 1-2*ε := by linarith
  have hm := (M_le_power ε h w hh hw).trans
    (Real.rpow_le_rpow (U_pos (by omega) hw).le (U_le_quarter h w) hp)
  rw [← Real.rpow_mul (area_nonneg h w)] at hm
  have hr : 0 ≤ (area h w)^((1/4 : ℝ)*(1-2*ε)) := Real.rpow_nonneg (area_nonneg h w) _
  have hs : (M ε h w : ℝ)^2 ≤ ((area h w)^((1/4 : ℝ)*(1-2*ε)))^2 := by
    exact (sq_le_sq₀ (Nat.cast_nonneg (M ε h w)) hr).mpr hm
  rw [← Real.rpow_mul_natCast (area_nonneg h w)] at hs
  convert hs using 1; congr 1; ring

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleUniformUpper.lean =====
section
/-! The full uniform upper half of the growing-rectangle asymptotic. -/
namespace RectangleAsymptotics

open Filter
open scoped Topology

/-- The upper estimate is uniform in every width w >= h. -/
theorem uniform_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop, ∀ w : ℕ, h ≤ w →
      Real.log (RectanglePartitions.rectangleCount h w : ℝ) ≤
        (2*Real.sqrt RectangleEuler.basel+ε)*scale h w := by
  apply (RectangleUniform.eventually_regime_iff (fun p =>
    Real.log (RectanglePartitions.rectangleCount p.1 p.2 : ℝ) ≤
      (2*Real.sqrt RectangleEuler.basel+ε)*scale p.1 p.2)).1
  have hp := RectangleUniform.fst_tendsto.eventually (eventually_ge_atTop 2)
  have hwpos := RectangleUniform.snd_tendsto.eventually (eventually_gt_atTop 0)
  have hheight := RectangleAsymptoticUpper.eventually_height_upper
    (fun p : ℕ × ℕ => p.1) (fun p => p.2) RectangleUniform.fst_tendsto hwpos hε
  have harea := RectangleAsymptoticUpper.eventually_unrestricted_upper
    (fun p : ℕ × ℕ => p.1) (fun p => p.2) RectangleUniform.area_tendsto
    (show 0 < ε/2 by linarith)
  filter_upwards [hp,RectangleUniform.ordered_eventually,hheight,harea] with p hph hpw hH hA
  rcases p with ⟨h,w⟩
  dsimp only at hph hpw hH hA ⊢
  by_cases hc : (h : ℝ) ≤ (area h w)^(1/4 : ℝ)
  · rw [scale_eq_height hc]
    exact hH
  · have hq : (area h w)^(1/4 : ℝ) ≤ h := le_of_lt (lt_of_not_ge hc)
    rw [scale_eq_quarter (by omega) hpw hq]
    convert hA using 1 <;> dsimp only [area] <;> ring

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeFinite.lean =====
section
namespace RectanglePartitionAsymptotics

open Finset

abbrev CappedConfig (B T : ℕ) := Fin B → Fin (T+1)

def mass {B T : ℕ} (f : CappedConfig B T) : ℕ :=
  ∑ i : Fin B, (i.val+1)*(f i).val

noncomputable def cumulativeConfigs (B T : ℕ) : Finset (CappedConfig B T) := by
  classical
  exact Finset.univ.filter (fun f => mass f ≤ T)

noncomputable def cumulativeCount (B T : ℕ) : ℕ := (cumulativeConfigs B T).card

noncomputable def Zcap (B T : ℕ) (t : ℝ) : ℝ :=
  ∑ f : CappedConfig B T, Real.exp (-t*(mass f : ℝ))

theorem mem_cumulativeConfigs {B T : ℕ} {f : CappedConfig B T} :
    f ∈ cumulativeConfigs B T ↔ mass f ≤ T := by
  classical
  simp only [cumulativeConfigs,Finset.mem_filter,Finset.mem_univ,true_and]

theorem cumulativeCount_pos (B T : ℕ) : 0 < cumulativeCount B T := by
  apply Finset.card_pos.mpr
  refine ⟨fun _ => 0,mem_cumulativeConfigs.mpr ?_⟩
  simp [mass]

theorem Zcap_pos (B T : ℕ) (t : ℝ) : 0 < Zcap B T t := by
  unfold Zcap
  exact Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

theorem exp_mass {B T : ℕ} (f : CappedConfig B T) (t : ℝ) :
    Real.exp (-t*(mass f : ℝ))=
      ∏ i : Fin B, Real.exp (-((i.val:ℝ)+1)*t)^(f i).val := by
  have he : -t*(mass f : ℝ)=
      ∑ i : Fin B, ((f i).val:ℝ)*(-((i.val:ℝ)+1)*t) := by
    simp only [mass,Nat.cast_sum,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_sum]
    apply Finset.sum_congr rfl
    intro i hi
    ring
  rw [he,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro i hi
  rw [Real.exp_nat_mul]

theorem Zcap_eq_prod (B T : ℕ) (t : ℝ) :
    Zcap B T t = ∏ a ∈ range B,
      ∑ r : Fin (T+1), Real.exp (-((a:ℝ)+1)*t)^r.val := by
  classical
  unfold Zcap
  simp_rw [exp_mass]
  rw [←Fintype.prod_sum (fun i : Fin B => fun r : Fin (T+1) =>
    Real.exp (-((i.val:ℝ)+1)*t)^r.val)]
  exact Fin.prod_univ_eq_prod_range (fun a : ℕ =>
    ∑ r : Fin (T+1),Real.exp (-((a:ℝ)+1)*t)^r.val) B

theorem finite_geometric_exact {q : ℝ} (hq : q ≠ 1) (n : ℕ) :
    (∑ r : Fin n,q^r.val)=(1-q^n)/(1-q) := by
  rw [Fin.sum_univ_eq_sum_range]
  apply (eq_div_iff (sub_ne_zero.mpr hq.symm)).mpr
  rw [geom_sum_mul_neg]

theorem Zcap_eq_exp (B T : ℕ) {t : ℝ} (ht : 0 < t) :
    Zcap B T t=Real.exp (RectangleEuler.logEuler B t-
      RectangleEuler.logEuler B (((T:ℝ)+1)*t)) := by
  have hexp (a : ℕ) : Real.exp (-((a:ℝ)+1)*t) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      have ha : (0:ℝ) ≤ a := by positivity
      nlinarith)
  have hexp' (a : ℕ) : Real.exp (-((a:ℝ)+1)*(((T:ℝ)+1)*t)) < 1 :=
    Real.exp_lt_one_iff.mpr (by
      have ha : (0:ℝ)<(a:ℝ)+1 := by positivity
      have hT : (0:ℝ)<(T:ℝ)+1 := by positivity
      have hp := mul_pos ha (mul_pos hT ht)
      nlinarith)
  rw [Zcap_eq_prod,RectangleEuler.logEuler,RectangleEuler.logEuler,
    ←Finset.sum_sub_distrib,Real.exp_sum]
  apply Finset.prod_congr rfl
  intro a ha
  rw [finite_geometric_exact (ne_of_lt (hexp a))]
  have he : Real.exp (-((a:ℝ)+1)*t)^(T+1)=
      Real.exp (-((a:ℝ)+1)*(((T:ℝ)+1)*t)) := by
    rw [←Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  rw [he,sub_neg_eq_add,Real.exp_add,Real.exp_neg,
    Real.exp_log (sub_pos.mpr (hexp a)),Real.exp_log (sub_pos.mpr (hexp' a))]
  ring

theorem log_Zcap (B T : ℕ) {t : ℝ} (ht : 0 < t) :
    Real.log (Zcap B T t)=RectangleEuler.logEuler B t-
      RectangleEuler.logEuler B (((T:ℝ)+1)*t) := by
  rw [Zcap_eq_exp B T ht,Real.log_exp]

/-- A finite weighted counting bound. No infinite configuration space or
analytic coefficient theorem enters this inequality. -/
theorem finite_weighted_count {α : Type*} [Fintype α] (w : α → ℕ) (T : ℕ)
    {t : ℝ} (ht : 0 ≤ t) :
    (((Finset.univ : Finset α).filter (fun x => w x ≤ T)).card : ℝ)*
      Real.exp (-t*(T:ℝ)) ≤ ∑ x : α, Real.exp (-t*(w x:ℝ)) := by
  classical
  let S := (Finset.univ : Finset α).filter (fun x => w x ≤ T)
  calc
    (S.card:ℝ)*Real.exp (-t*(T:ℝ)) = ∑ x ∈ S,Real.exp (-t*(T:ℝ)) := by
      simp only [Finset.sum_const,nsmul_eq_mul]
    _ ≤ ∑ x ∈ S,Real.exp (-t*(w x:ℝ)) := by
      apply Finset.sum_le_sum
      intro x hx
      have hw : (w x:ℝ) ≤ T := by exact_mod_cast (Finset.mem_filter.mp hx).2
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_left hw ht
      nlinarith only [hh]
    _ ≤ ∑ x : α,Real.exp (-t*(w x:ℝ)) := by
      apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      intro x hx hn
      exact (Real.exp_pos _).le

theorem cumulative_weighted_le (B T : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    (cumulativeCount B T:ℝ)*Real.exp (-t*(T:ℝ)) ≤ Zcap B T t := by
  classical
  simpa only [cumulativeCount,cumulativeConfigs,Zcap] using
    finite_weighted_count (mass (B:=B) (T:=T)) T ht

theorem log_cumulative_le (B T : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    Real.log (cumulativeCount B T:ℝ) ≤ t*(T:ℝ)+Real.log (Zcap B T t) := by
  have hc : (0:ℝ)<cumulativeCount B T := by exact_mod_cast cumulativeCount_pos B T
  have hh := Real.log_le_log (mul_pos hc (Real.exp_pos _)) (cumulative_weighted_le B T ht)
  rw [Real.log_mul hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
  linarith

/-- A finite three-region Chernoff bound. It holds for every nonnegative t,u
and every real lower cutoff L; later choices place L below the upper cutoff. -/
theorem finite_chernoff_bound {α : Type*} [Fintype α] (w : α → ℕ) (T : ℕ)
    (L t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    (∑ x : α,Real.exp (-t*(w x:ℝ))) ≤
      (((Finset.univ : Finset α).filter (fun x => w x ≤ T)).card:ℝ)*Real.exp (-t*L)+
      Real.exp (u*L)*(∑ x : α,Real.exp (-(t+u)*(w x:ℝ)))+
      Real.exp (-u*(T:ℝ))*(∑ x : α,Real.exp (-(t-u)*(w x:ℝ))) := by
  classical
  have hpoint (x : α) : Real.exp (-t*(w x:ℝ)) ≤
      (if w x ≤ T then Real.exp (-t*L) else 0)+
      Real.exp (u*L)*Real.exp (-(t+u)*(w x:ℝ))+
      Real.exp (-u*(T:ℝ))*Real.exp (-(t-u)*(w x:ℝ)) := by
    have ha : (0:ℝ) ≤ (if w x ≤ T then Real.exp (-t*L) else 0) := by
      split_ifs <;> positivity
    have hb : (0:ℝ) ≤ Real.exp (u*L)*Real.exp (-(t+u)*(w x:ℝ)) := by positivity
    have hc : (0:ℝ) ≤ Real.exp (-u*(T:ℝ))*Real.exp (-(t-u)*(w x:ℝ)) := by positivity
    by_cases hsmall : (w x:ℝ) ≤ L
    · have hh : Real.exp (-t*(w x:ℝ)) ≤
          Real.exp (u*L)*Real.exp (-(t+u)*(w x:ℝ)) := by
        calc
          _ = Real.exp (u*(w x:ℝ))*Real.exp (-(t+u)*(w x:ℝ)) := by
            rw [←Real.exp_add]
            congr 1
            ring
          _ ≤ _ := mul_le_mul_of_nonneg_right
            (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hsmall hu)) (Real.exp_pos _).le
      linarith
    · by_cases hmiddle : w x ≤ T
      · rw [if_pos hmiddle]
        have hh : Real.exp (-t*(w x:ℝ)) ≤ Real.exp (-t*L) := by
          apply Real.exp_le_exp.mpr
          have hm := mul_le_mul_of_nonneg_left (le_of_lt (lt_of_not_ge hsmall)) ht
          nlinarith only [hm]
        linarith
      · have hw : (T:ℝ) ≤ w x := by exact_mod_cast (le_of_lt (lt_of_not_ge hmiddle))
        have hh : Real.exp (-t*(w x:ℝ)) ≤
            Real.exp (-u*(T:ℝ))*Real.exp (-(t-u)*(w x:ℝ)) := by
          calc
            _ = Real.exp (-u*(w x:ℝ))*Real.exp (-(t-u)*(w x:ℝ)) := by
              rw [←Real.exp_add]
              congr 1
              ring
            _ ≤ _ := by
              apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
              apply Real.exp_le_exp.mpr
              have hm := mul_le_mul_of_nonneg_left hw hu
              nlinarith only [hm]
        linarith
  have hs := Finset.sum_le_sum (fun x (_ : x ∈ (Finset.univ : Finset α)) => hpoint x)
  simpa only [Finset.sum_add_distrib,←Finset.mul_sum,←Finset.sum_filter,
    Finset.sum_const,nsmul_eq_mul] using hs

theorem cumulative_chernoff (B T : ℕ) (L t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u) :
    Zcap B T t ≤ (cumulativeCount B T:ℝ)*Real.exp (-t*L)+
      Real.exp (u*L)*Zcap B T (t+u)+Real.exp (-u*(T:ℝ))*Zcap B T (t-u) := by
  classical
  simpa only [Zcap,cumulativeCount,cumulativeConfigs] using
    finite_chernoff_bound (mass (B:=B) (T:=T)) T L t u ht hu

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleEulerScale.lean =====
section
/-! Square-root-scaled Euler-product limits used by finite partition counting. -/
namespace RectangleEuler

open Filter
open scoped Topology

noncomputable def logTruncatedEuler (B : ℕ) (T t : ℝ) : ℝ :=
  logEuler B t - logEuler B ((T + 1) * t)

theorem tendsto_logEuler_sqrt {ι : Type*} {l : Filter ι}
    (B : ι → ℕ) (T : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hT : Tendsto T l atTop)
    (hB : Tendsto (fun x => (B x : ℝ) / Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => logEuler (B x) (c / Real.sqrt (T x)) / Real.sqrt (T x))
      l (𝓝 (basel / c)) := by
  have hp : ∀ᶠ x in l, 0 < T x := hT.eventually (eventually_gt_atTop 0)
  have hsqrt : Tendsto (fun x => Real.sqrt (T x)) l atTop :=
    Real.tendsto_sqrt_atTop.comp hT
  have ht : Tendsto (fun x => c / Real.sqrt (T x)) l (𝓝 0) :=
    hsqrt.const_div_atTop c
  have hpos : ∀ᶠ x in l, 0 < c / Real.sqrt (T x) := by
    filter_upwards [hp] with x hx
    exact div_pos hc (Real.sqrt_pos.2 hx)
  have hBt : Tendsto (fun x => (B x : ℝ) * (c / Real.sqrt (T x))) l atTop := by
    have hh := Filter.Tendsto.const_mul_atTop hc hB
    convert hh using 1
    funext x
    ring
  have he := (tendsto_scaled_logEuler B (fun x => c / Real.sqrt (T x)) hpos ht hBt).div_const c
  apply he.congr'
  filter_upwards [hp] with x hx
  have hsq : Real.sqrt (T x) ≠ 0 := ne_of_gt (Real.sqrt_pos.2 hx)
  field_simp

lemma truncated_tail_le {B : ℕ} {T c : ℝ} (hT : 0 < T) (hc : 0 < c) :
    0 ≤ logEuler B ((T + 1) * (c / Real.sqrt T)) / Real.sqrt T ∧
      logEuler B ((T + 1) * (c / Real.sqrt T)) / Real.sqrt T ≤ (basel / c) / T := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.2 hT
  have hp : 0 < (T + 1) * (c / Real.sqrt T) := by positivity
  constructor
  · exact div_nonneg (logEuler_nonneg B hp) hs.le
  · calc
      _ ≤ (basel / ((T + 1) * (c / Real.sqrt T))) / Real.sqrt T :=
        div_le_div_of_nonneg_right (logEuler_le B hp) hs.le
      _ = (basel / c) / (T + 1) := by field_simp
      _ ≤ (basel / c) / T :=
        div_le_div_of_nonneg_left (div_nonneg basel_pos.le hc.le) hT (by linarith)

theorem tendsto_truncated_tail_sqrt {ι : Type*} {l : Filter ι}
    (B : ι → ℕ) (T : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hT : Tendsto T l atTop) :
    Tendsto (fun x => logEuler (B x) ((T x + 1) * (c / Real.sqrt (T x))) /
      Real.sqrt (T x)) l (𝓝 0) := by
  have hp : ∀ᶠ x in l, 0 < T x := hT.eventually (eventually_gt_atTop 0)
  have hb := hT.const_div_atTop (basel / c)
  apply squeeze_zero' ?_ ?_ hb
  · filter_upwards [hp] with x hx
    exact (truncated_tail_le (B := B x) hx hc).1
  · filter_upwards [hp] with x hx
    exact (truncated_tail_le (B := B x) hx hc).2

/-- Truncating every multiplicity at the total-size budget leaves the leading
logarithmic Euler-product constant unchanged. -/
theorem tendsto_logTruncatedEuler_sqrt {ι : Type*} {l : Filter ι}
    (B : ι → ℕ) (T : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hT : Tendsto T l atTop)
    (hB : Tendsto (fun x => (B x : ℝ) / Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => logTruncatedEuler (B x) (T x) (c / Real.sqrt (T x)) /
      Real.sqrt (T x)) l (𝓝 (basel / c)) := by
  simpa only [logTruncatedEuler, sub_div, sub_zero] using
    (tendsto_logEuler_sqrt B T hc hT hB).sub (tendsto_truncated_tail_sqrt B T hc hT)

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeScale.lean =====
section
namespace RectanglePartitionAsymptotics

open Filter
open scoped Topology

theorem tendsto_log_Zcap_sqrt {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ) {c : ℝ} (hc : 0 < c)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => Real.log (Zcap (B x) (T x) (c/Real.sqrt (T x)))/
      Real.sqrt (T x)) l (𝓝 (RectangleEuler.basel/c)) := by
  have hh := RectangleEuler.tendsto_logTruncatedEuler_sqrt B (fun x => (T x:ℝ)) hc hT hB
  apply hh.congr'
  filter_upwards [hT.eventually (eventually_gt_atTop 0)] with x hx
  rw [log_Zcap _ _ (div_pos hc (Real.sqrt_pos.mpr hx))]
  rfl

theorem tendsto_exp_of_scaled_neg {ι : Type*} {l : Filter ι}
    (f s : ι → ℝ) {c : ℝ} (hc : c < 0) (hs : Tendsto s l atTop)
    (hf : Tendsto (fun x => f x/s x) l (𝓝 c)) :
    Tendsto (fun x => Real.exp (f x)) l (𝓝 0) := by
  have hbot : Tendsto f l atBot := by
    have hh := hs.atTop_mul_neg hc hf
    apply hh.congr'
    filter_upwards [hs.eventually (eventually_gt_atTop 0)] with x hx
    field_simp
  exact Real.tendsto_exp_atBot.comp hbot

theorem scaled_linear_sqrt {T : ℝ} (hT : 0 < T) (a c : ℝ) :
    (a*(c/Real.sqrt T)*T)/Real.sqrt T=a*c := by
  have hs : 0 < Real.sqrt T := Real.sqrt_pos.mpr hT
  calc
    _=a*c*(T/(Real.sqrt T)^2) := by field_simp
    _=a*c := by rw [Real.sq_sqrt hT.le,div_self hT.ne',mul_one]

theorem chernoff_constants_negative {C c δ : ℝ}
    (hc : 0 < c) (hδ : 0 < δ) (hδsmall : δ < 1/4)
    (hC : c^2*(1-δ)=C) :
    ((δ/2)*c*(1-2*δ)+C/(c*(1+δ/2))-C/c < 0) ∧
      (-(δ/2)*c+C/(c*(1-δ/2))-C/c < 0) := by
  have hp : 0 < 1+δ/2 := by linarith
  have hm : 0 < 1-δ/2 := by linarith
  have hp2 : 0 < 2+δ := by linarith
  have hm2 : 0 < 2-δ := by linarith
  constructor
  · have he : (δ/2)*c*(1-2*δ)+C/(c*(1+δ/2))-C/c=
        -(c*δ^2*(1+2*δ)/(2*(2+δ))) := by
      rw [←hC]
      field_simp
      ring
    rw [he]
    exact neg_neg_of_pos (by positivity)
  · have he : -(δ/2)*c+C/(c*(1-δ/2))-C/c=
        -(c*δ^2/(2*(2-δ))) := by
      rw [←hC]
      field_simp
      ring
    rw [he]
    exact neg_neg_of_pos (by positivity)

theorem chernoff_lower_constant {C c δ : ℝ} (hc : 0 < c)
    (hC : c^2*(1-δ)=C) : c*(1-2*δ)+C/c=c*(2-3*δ) := by
  rw [←hC]
  field_simp
  ring

theorem log_cumulative_lower (B T : ℕ) (L t u : ℝ) (ht : 0 ≤ t) (hu : 0 ≤ u)
    (htails : (Real.exp (u*L)*Zcap B T (t+u)+
      Real.exp (-u*(T:ℝ))*Zcap B T (t-u))/Zcap B T t ≤ 1/2) :
    Real.log (Zcap B T t)-Real.log 2+t*L ≤ Real.log (cumulativeCount B T:ℝ) := by
  have hz := Zcap_pos B T t
  have hc : (0:ℝ)<cumulativeCount B T := by exact_mod_cast cumulativeCount_pos B T
  have htail := (div_le_iff₀ hz).mp htails
  have hchernoff := cumulative_chernoff B T L t u ht hu
  have hmiddle : Zcap B T t/2 ≤ (cumulativeCount B T:ℝ)*Real.exp (-t*L) := by
    linarith
  have hh := Real.log_le_log (div_pos hz (by norm_num : (0:ℝ)<2)) hmiddle
  rw [Real.log_div hz.ne' (by norm_num : (2:ℝ)≠0),
    Real.log_mul hc.ne' (Real.exp_ne_zero _),Real.log_exp] at hh
  linarith

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeTails.lean =====
section
namespace RectanglePartitionAsymptotics

open Filter
open scoped Topology

noncomputable def scaledTail (B T : ℕ) (a c d : ℝ) : ℝ :=
  Real.exp (a*(c/Real.sqrt (T:ℝ))*(T:ℝ))*
    Zcap B T (d/Real.sqrt (T:ℝ))/Zcap B T (c/Real.sqrt (T:ℝ))

theorem tendsto_scaledTail_zero {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ) {a c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hrate : a*c+RectangleEuler.basel/d-RectangleEuler.basel/c < 0)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => scaledTail (B x) (T x) a c d) l (𝓝 0) := by
  have hbase := tendsto_log_Zcap_sqrt B T hc hT hB
  have hshift := tendsto_log_Zcap_sqrt B T hd hT hB
  have hsqrt := Real.tendsto_sqrt_atTop.comp hT
  have hlin : Tendsto (fun _ : ι => a*c) l (𝓝 (a*c)) := tendsto_const_nhds
  have hscaled : Tendsto (fun x =>
      (a*(c/Real.sqrt (T x))*(T x:ℝ)+
        Real.log (Zcap (B x) (T x) (d/Real.sqrt (T x)))-
        Real.log (Zcap (B x) (T x) (c/Real.sqrt (T x))))/Real.sqrt (T x))
      l (𝓝 (a*c+RectangleEuler.basel/d-RectangleEuler.basel/c)) := by
    apply ((hlin.add hshift).sub hbase).congr'
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with x hx
    rw [sub_div,add_div,scaled_linear_sqrt hx a c]
  have he := tendsto_exp_of_scaled_neg
    (fun x => a*(c/Real.sqrt (T x))*(T x:ℝ)+
      Real.log (Zcap (B x) (T x) (d/Real.sqrt (T x)))-
      Real.log (Zcap (B x) (T x) (c/Real.sqrt (T x))))
    (fun x => Real.sqrt (T x)) hrate hsqrt hscaled
  apply he.congr'
  filter_upwards [] with x
  unfold scaledTail
  rw [Real.exp_sub,Real.exp_add,
    Real.exp_log (Zcap_pos (B x) (T x) (d/Real.sqrt (T x))),
    Real.exp_log (Zcap_pos (B x) (T x) (c/Real.sqrt (T x)))]

theorem chernoff_tail_sum (B T : ℕ) (c δ : ℝ) :
    (Real.exp ((δ/2)*(c/Real.sqrt (T:ℝ))*((1-2*δ)*(T:ℝ)))*
        Zcap B T (c/Real.sqrt (T:ℝ)+(δ/2)*(c/Real.sqrt (T:ℝ)))+
      Real.exp (-((δ/2)*(c/Real.sqrt (T:ℝ)))*(T:ℝ))*
        Zcap B T (c/Real.sqrt (T:ℝ)-(δ/2)*(c/Real.sqrt (T:ℝ))))/
          Zcap B T (c/Real.sqrt (T:ℝ)) =
      scaledTail B T ((δ/2)*(1-2*δ)) c (c*(1+δ/2))+
      scaledTail B T (-(δ/2)) c (c*(1-δ/2)) := by
  have hp : c/Real.sqrt (T:ℝ)+(δ/2)*(c/Real.sqrt (T:ℝ))=
      (c*(1+δ/2))/Real.sqrt (T:ℝ) := by ring
  have hm : c/Real.sqrt (T:ℝ)-(δ/2)*(c/Real.sqrt (T:ℝ))=
      (c*(1-δ/2))/Real.sqrt (T:ℝ) := by ring
  have he : (δ/2)*(c/Real.sqrt (T:ℝ))*((1-2*δ)*(T:ℝ))=
      ((δ/2)*(1-2*δ))*(c/Real.sqrt (T:ℝ))*(T:ℝ) := by ring
  have hn : -((δ/2)*(c/Real.sqrt (T:ℝ)))*(T:ℝ)=
      (-(δ/2))*(c/Real.sqrt (T:ℝ))*(T:ℝ) := by ring
  simp only [scaledTail,add_div,hp,hm,he,hn]

theorem tendsto_chernoff_tail_sum {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδsmall : δ < 1/4) (hC : c^2*(1-δ)=RectangleEuler.basel)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    Tendsto (fun x =>
      scaledTail (B x) (T x) ((δ/2)*(1-2*δ)) c (c*(1+δ/2))+
      scaledTail (B x) (T x) (-(δ/2)) c (c*(1-δ/2))) l (𝓝 0) := by
  have hneg := chernoff_constants_negative hc hδ hδsmall hC
  have hp : 0 < c*(1+δ/2) := by positivity
  have hm : 0 < c*(1-δ/2) := by
    apply mul_pos hc
    linarith
  have hrate : ((δ/2)*(1-2*δ))*c+RectangleEuler.basel/(c*(1+δ/2))-
      RectangleEuler.basel/c < 0 := by nlinarith only [hneg.1]
  simpa only [add_zero] using
    (tendsto_scaledTail_zero B T hc hp hrate hT hB).add
      (tendsto_scaledTail_zero B T hc hm hneg.2 hT hB)

theorem eventually_log_cumulative_lower {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ) {c δ : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδsmall : δ < 1/4) (hC : c^2*(1-δ)=RectangleEuler.basel)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    ∀ᶠ x in l,
      (Real.log (Zcap (B x) (T x) (c/Real.sqrt (T x)))-Real.log 2+
        (c/Real.sqrt (T x))*((1-2*δ)*(T x:ℝ)))/Real.sqrt (T x) ≤
      Real.log (cumulativeCount (B x) (T x):ℝ)/Real.sqrt (T x) := by
  have hsum := tendsto_chernoff_tail_sum B T hc hδ hδsmall hC hT hB
  have htail := (tendsto_order.mp hsum).2 (1/2) (by norm_num)
  filter_upwards [htail,hT.eventually (eventually_gt_atTop 0)] with x hx hTx
  have hs : 0 < Real.sqrt (T x:ℝ) := Real.sqrt_pos.mpr hTx
  apply (div_le_div_iff_of_pos_right hs).mpr
  apply log_cumulative_lower (B x) (T x) ((1-2*δ)*(T x:ℝ))
    (c/Real.sqrt (T x)) ((δ/2)*(c/Real.sqrt (T x))) (by positivity) (by positivity)
  rw [chernoff_tail_sum]
  exact hx.le

theorem eventually_cumulative_gt_of_delta {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ) {c δ r : ℝ} (hc : 0 < c) (hδ : 0 < δ)
    (hδsmall : δ < 1/4) (hC : c^2*(1-δ)=RectangleEuler.basel)
    (hr : r < c*(2-3*δ))
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    ∀ᶠ x in l, r < Real.log (cumulativeCount (B x) (T x):ℝ)/Real.sqrt (T x) := by
  have hbase := tendsto_log_Zcap_sqrt B T hc hT hB
  have hsqrt := Real.tendsto_sqrt_atTop.comp hT
  have hlog2 := hsqrt.const_div_atTop (Real.log 2)
  have hlim : Tendsto (fun x =>
      (Real.log (Zcap (B x) (T x) (c/Real.sqrt (T x)))-Real.log 2+
        (c/Real.sqrt (T x))*((1-2*δ)*(T x:ℝ)))/Real.sqrt (T x))
      l (𝓝 (c*(2-3*δ))) := by
    have hh := (hbase.sub hlog2).add_const (c*(1-2*δ))
    have hcst : RectangleEuler.basel/c-0+c*(1-2*δ)=c*(2-3*δ) := by
      have he := chernoff_lower_constant hc hC
      linarith
    rw [hcst] at hh
    apply hh.congr'
    filter_upwards [hT.eventually (eventually_gt_atTop 0)] with x hx
    have he : ((c/Real.sqrt (T x))*((1-2*δ)*(T x:ℝ)))/Real.sqrt (T x)=
        c*(1-2*δ) := by
      calc
        _=((1-2*δ)*(c/Real.sqrt (T x))*(T x:ℝ))/Real.sqrt (T x) := by ring
        _=(1-2*δ)*c := scaled_linear_sqrt hx (1-2*δ) c
        _=c*(1-2*δ) := by ring
    rw [add_div,sub_div,he]
    rfl
  filter_upwards [(tendsto_order.mp hlim).1 r hr,
    eventually_log_cumulative_lower B T hc hδ hδsmall hC hT hB] with x hx hbound
  exact hx.trans_le hbound

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeEncoding.lean =====
section
namespace RectanglePartitionAsymptotics

open Finset

def configParts {B T : ℕ} (f : CappedConfig B T) : Multiset ℕ :=
  ∑ i : Fin B, Multiset.replicate (f i).val (i.val+1)

theorem configParts_sum {B T : ℕ} (f : CappedConfig B T) :
    (configParts f).sum=mass f := by
  change (Multiset.sumAddMonoidHom : Multiset ℕ →+ ℕ)
    (∑ i : Fin B, Multiset.replicate (f i).val (i.val+1))=mass f
  rw [map_sum]
  simp only [Multiset.coe_sumAddMonoidHom,Multiset.sum_replicate,nsmul_eq_mul,
    Nat.cast_id,mul_comm,mass]

theorem configParts_count {B T : ℕ} (f : CappedConfig B T) (i : Fin B) :
    (configParts f).count (i.val+1)=(f i).val := by
  rw [configParts,Multiset.count_sum']
  calc
    (∑ j : Fin B,(Multiset.replicate (f j).val (j.val+1)).count (i.val+1))=
        (Multiset.replicate (f i).val (i.val+1)).count (i.val+1) := by
      apply Finset.sum_eq_single i
      · intro j hj hji
        have hne : j.val+1 ≠ i.val+1 := by
          intro he
          apply hji
          apply Fin.ext
          omega
        simp only [Multiset.count_replicate,hne,ite_false]
      · intro hi
        exact False.elim (hi (Finset.mem_univ i))
    _=(f i).val := Multiset.count_replicate_self _ _

theorem configParts_count_outside {B T : ℕ} (f : CappedConfig B T) {a : ℕ}
    (ha : ¬(1 ≤ a ∧ a ≤ B)) : (configParts f).count a=0 := by
  rw [configParts,Multiset.count_sum']
  apply Finset.sum_eq_zero
  intro i hi
  have hne : i.val+1 ≠ a := by
    intro he
    apply ha
    have hi := i.isLt
    omega
  simp only [Multiset.count_replicate,hne,ite_false]

theorem configParts_support {B T : ℕ} (f : CappedConfig B T) {a : ℕ}
    (ha : a ∈ configParts f) : 1 ≤ a ∧ a ≤ B := by
  by_contra hn
  have hz := configParts_count_outside f hn
  have hp := Multiset.count_pos.mpr ha
  omega

theorem configParts_injective (B T : ℕ) :
    Function.Injective (configParts (B:=B) (T:=T)) := by
  intro f g hfg
  funext i
  apply Fin.ext
  have hh := congrArg (Multiset.count (i.val+1)) hfg
  simpa only [configParts_count] using hh

def partsConfig (B T : ℕ) (parts : Multiset ℕ) : CappedConfig B T :=
  fun i => ⟨min (parts.count (i.val+1)) T,
    by have := min_le_right (parts.count (i.val+1)) T; omega⟩

theorem partsConfig_val {B T : ℕ} {parts : Multiset ℕ}
    (hp : parts ∈ RectanglePartitions.boundedParts 1 B T) (i : Fin B) :
    (partsConfig B T parts i).val=parts.count (i.val+1) := by
  obtain ⟨hs,hparts⟩ := (RectanglePartitions.mem_boundedParts_iff 1 B T (by omega) parts).mp hp
  have hc := RectanglePartitions.count_le_budget parts T
    (fun b hb => (hparts b hb).1) hs (i.val+1)
  exact min_eq_left hc

theorem configParts_partsConfig {B T : ℕ} {parts : Multiset ℕ}
    (hp : parts ∈ RectanglePartitions.boundedParts 1 B T) :
    configParts (partsConfig B T parts)=parts := by
  apply Multiset.ext.mpr
  intro b
  by_cases hb : 1 ≤ b ∧ b ≤ B
  · let i : Fin B := ⟨b-1,by omega⟩
    have hi : i.val+1=b := by dsimp [i]; omega
    rw [←hi,configParts_count]
    exact partsConfig_val hp i
  · have hn : b ∉ parts := by
      intro hmem
      exact hb (((RectanglePartitions.mem_boundedParts_iff 1 B T (by omega) parts).mp hp).2 b hmem)
    rw [configParts_count_outside _ hb,Multiset.count_eq_zero_of_notMem hn]

theorem configParts_image (B T : ℕ) :
    (cumulativeConfigs B T).image configParts=RectanglePartitions.boundedParts 1 B T := by
  classical
  ext parts
  constructor
  · intro hp
    obtain ⟨f,hf,rfl⟩ := Finset.mem_image.mp hp
    apply (RectanglePartitions.mem_boundedParts_iff 1 B T (by omega) _).mpr
    constructor
    · rw [configParts_sum]
      exact mem_cumulativeConfigs.mp hf
    · intro b hb
      exact configParts_support f hb
  · intro hp
    refine Finset.mem_image.mpr ⟨partsConfig B T parts,?_,configParts_partsConfig hp⟩
    apply mem_cumulativeConfigs.mpr
    rw [←configParts_sum,configParts_partsConfig hp]
    exact ((RectanglePartitions.mem_boundedParts_iff 1 B T (by omega) parts).mp hp).1

/-- The finite multiplicity count is exactly the cumulative multiset partition
count consumed by the geometric lower bound. -/
theorem cumulativeCount_eq_boundedParts (B T : ℕ) :
    cumulativeCount B T=(RectanglePartitions.boundedParts 1 B T).card := by
  classical
  unfold cumulativeCount
  rw [←configParts_image B T]
  exact (Finset.card_image_of_injective _ (configParts_injective B T)).symm

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeLimit.lean =====
section
namespace RectanglePartitionAsymptotics

open Filter
open scoped Topology

/-- The full cumulative partition asymptotic on an arbitrary filter. The
largest permitted part may vary independently of the total-size budget. -/
theorem tendsto_log_cumulative_sqrt {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => Real.log (cumulativeCount (B x) (T x):ℝ)/Real.sqrt (T x))
      l (𝓝 (2*Real.sqrt RectangleEuler.basel)) := by
  let g : ℝ := Real.sqrt RectangleEuler.basel
  have hg : 0 < g := Real.sqrt_pos.mpr RectangleEuler.basel_pos
  have hg2 : g^2=RectangleEuler.basel := Real.sq_sqrt RectangleEuler.basel_pos.le
  apply tendsto_order.mpr
  constructor
  · intro r hr
    change r < 2*g at hr
    let δ : ℝ := min (1/8) ((2*g-r)/(6*g))
    have hδ : 0 < δ := lt_min (by norm_num) (div_pos (by linarith) (by positivity))
    have hδsmall : δ < 1/4 :=
      lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hδrate : δ*(6*g) ≤ 2*g-r :=
      (le_div_iff₀ (by positivity : (0:ℝ)<6*g)).mp (min_le_right _ _)
    have hnear : r < g*(2-3*δ) := by nlinarith only [hδrate,hr]
    have hd : 0 < 1-δ := by linarith
    let c : ℝ := Real.sqrt (RectangleEuler.basel/(1-δ))
    have hc : 0 < c := Real.sqrt_pos.mpr (div_pos RectangleEuler.basel_pos hd)
    have hC : c^2*(1-δ)=RectangleEuler.basel := by
      have hh : c^2=RectangleEuler.basel/(1-δ) :=
        Real.sq_sqrt (div_nonneg RectangleEuler.basel_pos.le hd.le)
      exact (eq_div_iff hd.ne').mp hh
    have hgc : g ≤ c := by
      apply Real.sqrt_le_sqrt
      apply (le_div_iff₀ hd).mpr
      have hh := mul_nonneg RectangleEuler.basel_pos.le hδ.le
      nlinarith only [hh]
    have hfactor : 0 ≤ 2-3*δ := by linarith
    have hrc : r < c*(2-3*δ) :=
      hnear.trans_le (mul_le_mul_of_nonneg_right hgc hfactor)
    exact eventually_cumulative_gt_of_delta B T hc hδ hδsmall hC hrc hT hB
  · intro r hr
    change 2*g < r at hr
    have hbase := tendsto_log_Zcap_sqrt B T hg hT hB
    have hcst : g+RectangleEuler.basel/g=2*g := by
      field_simp
      nlinarith only [hg2]
    have hU : Tendsto (fun x => g+
        Real.log (Zcap (B x) (T x) (g/Real.sqrt (T x)))/Real.sqrt (T x))
        l (𝓝 (2*g)) := by
      have hh : Tendsto (fun x => g+
          Real.log (Zcap (B x) (T x) (g/Real.sqrt (T x)))/Real.sqrt (T x))
          l (𝓝 (g+RectangleEuler.basel/g)) := tendsto_const_nhds.add hbase
      rwa [hcst] at hh
    filter_upwards [(tendsto_order.mp hU).2 r hr,
      hT.eventually (eventually_gt_atTop 0)] with x hx hTx
    have hs : 0 < Real.sqrt (T x:ℝ) := Real.sqrt_pos.mpr hTx
    have hh := div_le_div_of_nonneg_right
      (log_cumulative_le (B x) (T x) (show 0 ≤ g/Real.sqrt (T x) by positivity)) hs.le
    have he : ((g/Real.sqrt (T x))*(T x:ℝ))/Real.sqrt (T x)=g := by
      simpa only [one_mul] using scaled_linear_sqrt hTx 1 g
    rw [add_div,he] at hh
    exact hh.trans_lt hx

/-- The same asymptotic for the exact multiset-valued partition family used
in the rectangle constructions. -/
theorem tendsto_log_boundedParts_sqrt {ι : Type*} {l : Filter ι}
    (B T : ι → ℕ)
    (hT : Tendsto (fun x => (T x:ℝ)) l atTop)
    (hB : Tendsto (fun x => (B x:ℝ)/Real.sqrt (T x)) l atTop) :
    Tendsto (fun x => Real.log ((RectanglePartitions.boundedParts 1 (B x) (T x)).card:ℝ)/
      Real.sqrt (T x)) l (𝓝 (2*Real.sqrt RectangleEuler.basel)) := by
  simpa only [cumulativeCount_eq_boundedParts] using tendsto_log_cumulative_sqrt B T hT hB

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleCumulativeUniform.lean =====
section
namespace RectanglePartitionAsymptotics

open Filter
open scoped Topology

/-- A uniform form of the cumulative partition lower bound. One pair of
thresholds works for every total budget and every sufficiently large cutoff. -/
theorem uniform_log_boundedParts_lower {ε : ℝ} (hε : 0 < ε) :
    ∃ T0 : ℕ, ∃ R : ℝ, 0 < R ∧ ∀ B T : ℕ,
      T0 ≤ T → R ≤ (B:ℝ)/Real.sqrt (T:ℝ) →
      (2*Real.sqrt RectangleEuler.basel-ε)*Real.sqrt (T:ℝ) ≤
        Real.log ((RectanglePartitions.boundedParts 1 B T).card:ℝ) := by
  let θ : ℕ×ℕ → ℝ×ℝ := fun p => ((p.2:ℝ),(p.1:ℝ)/Real.sqrt (p.2:ℝ))
  let l : Filter (ℕ×ℕ) := Filter.comap θ (atTop : Filter (ℝ×ℝ))
  have hg : Tendsto θ l ((atTop : Filter ℝ) ×ˢ (atTop : Filter ℝ)) := by
    rw [Filter.prod_atTop_atTop_eq]
    exact Filter.tendsto_comap
  have hT : Tendsto (fun p : ℕ×ℕ => (p.2:ℝ)) l atTop := hg.fst
  have hB : Tendsto (fun p : ℕ×ℕ => (p.1:ℝ)/Real.sqrt (p.2:ℝ)) l atTop := hg.snd
  have hh := tendsto_log_boundedParts_sqrt (fun p : ℕ×ℕ => p.1)
    (fun p : ℕ×ℕ => p.2) hT hB
  have he := (tendsto_order.mp hh).1 (2*Real.sqrt RectangleEuler.basel-ε) (by linarith)
  have he' := Filter.eventually_comap.mp he
  obtain ⟨q,hq⟩ := Filter.eventually_atTop.mp he'
  obtain ⟨T0,hT0⟩ := exists_nat_gt (max q.1 (1:ℝ))
  refine ⟨T0,max q.2 1,lt_of_lt_of_le (by norm_num) (le_max_right _ _),?_⟩
  intro B T hTge hBge
  have hcast : (T0:ℝ) ≤ T := by exact_mod_cast hTge
  have hfirst : q.1 ≤ (T:ℝ) := by
    have hx := le_max_left q.1 (1:ℝ)
    linarith
  have hsecond : q.2 ≤ (B:ℝ)/Real.sqrt (T:ℝ) := (le_max_left _ _).trans hBge
  have hpositive : (0:ℝ)<T := by
    have hx := le_max_right q.1 (1:ℝ)
    linarith
  have hb := hq (θ (B,T)) ⟨hfirst,hsecond⟩ (B,T) rfl
  have hs : (0:ℝ)<Real.sqrt (T:ℝ) := Real.sqrt_pos.mpr hpositive
  exact ((lt_div_iff₀ hs).mp hb).le

end RectanglePartitionAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleLogBounds.lean =====
section
/-! Exact logarithmic lower bounds before any asymptotic estimates. -/

namespace RectanglePartitions

theorem boundedParts_log_deletion_bound (a B T : ℕ) (ha : 0 < a) :
    Real.log ((boundedParts 1 B T).card : ℝ) -
      ((a-1 : ℕ) : ℝ)*Real.log ((T : ℝ)+1) ≤
        Real.log ((boundedParts a B T).card : ℝ) := by
  have hp : (0 : ℝ) < (boundedParts 1 B T).card :=
    by exact_mod_cast boundedParts_card_pos 1 B T (by omega)
  have hq : (0 : ℝ) < (boundedParts a B T).card :=
    by exact_mod_cast boundedParts_card_pos a B T ha
  have hc : ((boundedParts 1 B T).card : ℝ) ≤
      (boundedParts a B T).card*((T : ℝ)+1)^(a-1) := by
    exact_mod_cast boundedParts_deletion_bound a B T ha
  have hh := Real.log_le_log hp hc
  rw [Real.log_mul (ne_of_gt hq) (by positivity),Real.log_pow] at hh
  linarith

theorem log_choice_product_lower (I : Finset ℕ) (C T : ℕ → ℕ) (h w : ℕ)
    (hI : ∀ a ∈ I, 1 < a)
    (hprod : (∏ a : I,(boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w) :
    (∑ a : I,Real.log ((boundedParts a.val (C a.val) (T a.val)).card : ℝ)) ≤
      Real.log (rectangleCount h w : ℝ) := by
  classical
  have hpos : ∀ a : I, (0 : ℝ) < (boundedParts a.val (C a.val) (T a.val)).card := by
    intro a
    exact_mod_cast boundedParts_card_pos a.val (C a.val) (T a.val)
      (by have := hI a.val a.property; omega)
  have hreal : (∏ a : I,((boundedParts a.val (C a.val) (T a.val)).card : ℝ)) ≤
      (rectangleCount h w : ℝ) := by exact_mod_cast hprod
  have hh := Real.log_le_log (Finset.prod_pos (fun a _ => hpos a)) hreal
  rw [Real.log_prod (fun a _ => ne_of_gt (hpos a))] at hh
  exact hh

theorem log_partition_lower (I : Finset ℕ) (C T : ℕ → ℕ) (h w : ℕ)
    (hI : ∀ a ∈ I, 1 < a)
    (hprod : (∏ a : I,(boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w) :
    (∑ a : I,(Real.log ((boundedParts 1 (C a.val) (T a.val)).card : ℝ) -
      ((a.val-1 : ℕ) : ℝ)*Real.log ((T a.val : ℝ)+1))) ≤
        Real.log (rectangleCount h w : ℝ) := by
  apply le_trans (Finset.sum_le_sum ?_) (log_choice_product_lower I C T h w hI hprod)
  intro a ha
  exact boundedParts_log_deletion_bound a.val (C a.val) (T a.val)
    (by have := hI a.val a.property; omega)

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleReservationFinite.lean =====
section
/-! Exact budgets for the two reservations, and their floor losses. No
asymptotic hypothesis is used in this finite bookkeeping module. -/

namespace RectangleAsymptotics

open Finset

noncomputable def idealQ (ε : ℝ) (h w a : ℕ) : ℝ :=
  if smallAspect ε h w then (h : ℝ)/(L ε h w*(a : ℝ)^2) else (h : ℝ)/(a : ℝ)

noncomputable def idealB (ε : ℝ) (h w a : ℕ) : ℝ :=
  if smallAspect ε h w then (w : ℝ) else (w : ℝ)/(L ε h w*(a : ℝ))

theorem Q_eq_floor_ideal (ε : ℝ) (h w a : ℕ) : Q ε h w a=⌊idealQ ε h w a⌋₊ := by
  by_cases hs : smallAspect ε h w <;> simp [Q,idealQ,hs]

theorem B_eq_floor_ideal (ε : ℝ) (h w a : ℕ) : B ε h w a=⌊idealB ε h w a⌋₊ := by
  by_cases hs : smallAspect ε h w <;> simp [B,idealB,hs]

theorem idealQ_nonneg (ε : ℝ) (h w a : ℕ) (hL : 0 ≤ L ε h w) : 0 ≤ idealQ ε h w a := by
  unfold idealQ
  split <;> positivity

theorem idealB_nonneg (ε : ℝ) (h w a : ℕ) (hL : 0 ≤ L ε h w) : 0 ≤ idealB ε h w a := by
  unfold idealB
  split <;> positivity

theorem ideal_product (ε : ℝ) (h w a : ℕ) (hL : 0 < L ε h w) (ha : 0 < a) :
    idealQ ε h w a*idealB ε h w a=area h w/(L ε h w*(a : ℝ)^2) := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  by_cases hs : smallAspect ε h w
  · simp only [idealQ,idealB,if_pos hs,area,Nat.cast_mul]
    field_simp
  · simp only [idealQ,idealB,if_neg hs,area,Nat.cast_mul]
    field_simp

theorem cap_le_width (ε : ℝ) (h w a : ℕ) (hε : ε ≤ 1) : C ε h w a ≤ B ε h w a := by
  apply Nat.floor_le_of_le
  nlinarith [show (0 : ℝ) ≤ B ε h w a by positivity]

theorem small_height_budget (ε : ℝ) (h w : ℕ) (hs : smallAspect ε h w)
    (hL : 0 < L ε h w) (hpos : ∀ a ∈ active ε h w,0 < a) :
    (∑ a ∈ active ε h w,a*Q ε h w a) ≤ h := by
  have hterm : ∀ a ∈ active ε h w,
      (a : ℝ)*(Q ε h w a : ℝ) ≤ ((h : ℝ)/L ε h w)*(1/(a : ℝ)) := by
    intro a ha
    have haR : (0 : ℝ) < a := by exact_mod_cast hpos a ha
    have hf := Nat.floor_le (show 0 ≤ (h : ℝ)/(L ε h w*(a : ℝ)^2) by positivity)
    calc
      (a : ℝ)*(Q ε h w a : ℝ) ≤ (a : ℝ)*((h : ℝ)/(L ε h w*(a : ℝ)^2)) := by
        simpa only [Q,if_pos hs] using mul_le_mul_of_nonneg_left hf haR.le
      _ = ((h : ℝ)/L ε h w)*(1/(a : ℝ)) := by field_simp
  have hh : (∑ a ∈ active ε h w,(a : ℝ)*(Q ε h w a : ℝ)) ≤ h := by
    calc
      _ ≤ ∑ a ∈ active ε h w,((h : ℝ)/L ε h w)*(1/(a : ℝ)) := sum_le_sum hterm
      _ = ((h : ℝ)/L ε h w)*L ε h w := by rw [← mul_sum]; rfl
      _ = h := div_mul_cancel₀ _ (ne_of_gt hL)
  exact_mod_cast hh

theorem large_column_budget (ε : ℝ) (h w : ℕ) (hs : ¬ smallAspect ε h w)
    (hL : 0 < L ε h w) (hpos : ∀ a ∈ active ε h w,0 < a) :
    (∑ a ∈ active ε h w,B ε h w a) ≤ w := by
  have hterm : ∀ a ∈ active ε h w,
      (B ε h w a : ℝ) ≤ ((w : ℝ)/L ε h w)*(1/(a : ℝ)) := by
    intro a ha
    have haR : (0 : ℝ) < a := by exact_mod_cast hpos a ha
    have hf := Nat.floor_le (show 0 ≤ (w : ℝ)/(L ε h w*(a : ℝ)) by positivity)
    calc
      (B ε h w a : ℝ) ≤ (w : ℝ)/(L ε h w*(a : ℝ)) := by simpa only [B,if_neg hs] using hf
      _ = ((w : ℝ)/L ε h w)*(1/(a : ℝ)) := by field_simp
  have hh : (∑ a ∈ active ε h w,(B ε h w a : ℝ)) ≤ w := by
    calc
      _ ≤ ∑ a ∈ active ε h w,((w : ℝ)/L ε h w)*(1/(a : ℝ)) := sum_le_sum hterm
      _ = ((w : ℝ)/L ε h w)*L ε h w := by rw [← mul_sum]; rfl
      _ = w := div_mul_cancel₀ _ (ne_of_gt hL)
  exact_mod_cast hh

theorem large_height_budget (ε : ℝ) (h w a : ℕ) (hs : ¬ smallAspect ε h w) (ha : 0 < a) :
    a*Q ε h w a ≤ h := by
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hf := Nat.floor_le (show 0 ≤ (h : ℝ)/(a : ℝ) by positivity)
  have hh : (a : ℝ)*(Q ε h w a : ℝ) ≤ h := by
    calc
      _ ≤ (a : ℝ)*((h : ℝ)/(a : ℝ)) := by
        simpa only [Q,if_neg hs] using mul_le_mul_of_nonneg_left hf haR.le
      _ = h := by field_simp
  exact_mod_cast hh

theorem reservation_product_lower (ε : ℝ) (h w : ℕ) (hε : ε ≤ 1)
    (hL : 0 < L ε h w) (hI : ∀ a ∈ active ε h w,1 < a) :
    (∏ a : active ε h w,
      (RectanglePartitions.boundedParts a.val (C ε h w a.val) (T ε h w a.val)).card) ≤
        RectanglePartitions.rectangleCount h w := by
  have hpos : ∀ a ∈ active ε h w,0 < a := fun a ha => lt_trans (by omega) (hI a ha)
  by_cases hs : smallAspect ε h w
  · apply RectanglePartitions.stacked_choice_product_le_rectangleCount
      (active ε h w) (Q ε h w) (C ε h w) (T ε h w) h w hI
    · intro a ha
      simpa only [B,if_pos hs] using cap_le_width ε h w a hε
    · intro a ha
      simp only [T,B,if_pos hs]
      exact le_rfl
    · rw [Finset.sum_coe_sort (active ε h w) (fun a => a*Q ε h w a)]
      exact small_height_budget ε h w hs hL hpos
  · apply RectanglePartitions.column_choice_product_le_rectangleCount
      (active ε h w) (Q ε h w) (B ε h w) (C ε h w) (T ε h w) h w hI
    · exact fun a ha => cap_le_width ε h w a hε
    · exact fun a ha => le_rfl
    · exact fun a ha => large_height_budget ε h w a hs (hpos a ha)
    · rw [Finset.sum_coe_sort (active ε h w) (B ε h w)]
      exact large_column_budget ε h w hs hL hpos

theorem reservation_log_lower (ε : ℝ) (h w : ℕ) (hε : ε ≤ 1)
    (hL : 0 < L ε h w) (hI : ∀ a ∈ active ε h w,1 < a) :
    (∑ a : active ε h w,
      (Real.log ((RectanglePartitions.boundedParts 1 (C ε h w a.val) (T ε h w a.val)).card : ℝ) -
        ((a.val-1 : ℕ) : ℝ)*Real.log ((T ε h w a.val : ℝ)+1))) ≤
          Real.log (RectanglePartitions.rectangleCount h w : ℝ) :=
  RectanglePartitions.log_partition_lower (active ε h w) (C ε h w) (T ε h w) h w hI
    (reservation_product_lower ε h w hε hL hI)

theorem floor_relative_lower {ε x : ℝ} (hε : 0 < ε) (hx : 1/ε ≤ x) :
    (1-ε)*x ≤ (⌊x⌋₊ : ℝ) := by
  have hm : 1 ≤ ε*x := by
    have hh := (div_le_iff₀ hε).mp hx
    nlinarith
  have hf := Nat.lt_floor_add_one x
  nlinarith

theorem T_le_volume (ε : ℝ) (h w a : ℕ) (hL : 0 < L ε h w) (ha : 0 < a) :
    (T ε h w a : ℝ) ≤ area h w/(L ε h w*(a : ℝ)^2) := by
  have hq : (Q ε h w a : ℝ) ≤ idealQ ε h w a := by
    rw [Q_eq_floor_ideal]
    exact Nat.floor_le (idealQ_nonneg ε h w a hL.le)
  have hb : (B ε h w a : ℝ) ≤ idealB ε h w a := by
    rw [B_eq_floor_ideal]
    exact Nat.floor_le (idealB_nonneg ε h w a hL.le)
  have ht : (T ε h w a : ℝ) ≤ (Q ε h w a : ℝ)*(B ε h w a : ℝ) := by
    exact_mod_cast Nat.mul_le_mul_left (Q ε h w a) (Nat.sub_le (B ε h w a) (C ε h w a))
  exact ht.trans ((mul_le_mul hq hb (Nat.cast_nonneg _) (idealQ_nonneg ε h w a hL.le)).trans_eq
    (ideal_product ε h w a hL ha))

theorem T_ge_volume (ε : ℝ) (h w a : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L ε h w) (ha : 0 < a)
    (hq : (1-ε)*idealQ ε h w a ≤ (Q ε h w a : ℝ))
    (hb : (1-ε)*idealB ε h w a ≤ (B ε h w a : ℝ)) :
    (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) ≤ (T ε h w a : ℝ) := by
  have hε' : 0 ≤ 1-ε := by linarith
  have hcap : (C ε h w a : ℝ) ≤ ε*(B ε h w a : ℝ) :=
    Nat.floor_le (by positivity)
  have hremain : (1-ε)*(B ε h w a : ℝ) ≤ ((B ε h w a-C ε h w a : ℕ) : ℝ) := by
    rw [Nat.cast_sub (cap_le_width ε h w a hε1)]
    linarith
  have hprod := mul_le_mul hq hb
    (mul_nonneg hε' (idealB_nonneg ε h w a hL.le)) (Nat.cast_nonneg (Q ε h w a))
  have hprod' := mul_le_mul_of_nonneg_left hprod hε'
  have hret := mul_le_mul_of_nonneg_left hremain (Nat.cast_nonneg (Q ε h w a))
  rw [T,Nat.cast_mul]
  calc
    (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) =
        (1-ε)*(((1-ε)*idealQ ε h w a)*((1-ε)*idealB ε h w a)) := by
      rw [← ideal_product ε h w a hL ha]
      ring
    _ ≤ (1-ε)*((Q ε h w a : ℝ)*(B ε h w a : ℝ)) := hprod'
    _ = (Q ε h w a : ℝ)*((1-ε)*(B ε h w a : ℝ)) := by ring
    _ ≤ _ := hret

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleDeletionLoss.lean =====
section
/-! The cost of deleting small partition parts, with an explicit finite bound
and the elementary logarithm-versus-power limit used in the uniform estimate. -/

namespace RectanglePartitions

open Filter
open scoped Topology

theorem deletion_sum_nonneg (I : Finset ℕ) (T : ℕ → ℕ) :
    0 ≤ ∑ a ∈ I, ((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1) := by
  apply Finset.sum_nonneg
  intro a _
  exact mul_nonneg (Nat.cast_nonneg _)
    (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _)))

theorem deletion_sum_le (I : Finset ℕ) (K N : ℕ) (T : ℕ → ℕ)
    (hpos : ∀ a ∈ I, 1 ≤ a) (hcap : ∀ a ∈ I, a ≤ K)
    (hT : ∀ a ∈ I, T a ≤ N) :
    (∑ a ∈ I, ((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1)) ≤
      (K : ℝ)^2*Real.log ((N : ℝ)+1) := by
  have hcard : I.card ≤ K := by
    calc
      I.card ≤ (Finset.Icc 1 K).card := Finset.card_le_card (by
        intro a ha
        exact Finset.mem_Icc.mpr ⟨hpos a ha,hcap a ha⟩)
      _ = K := by simp
  have hlog : 0 ≤ Real.log ((N : ℝ)+1) :=
    Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))
  calc
    _ ≤ ∑ _a ∈ I, (K : ℝ)*Real.log ((N : ℝ)+1) := by
      apply Finset.sum_le_sum
      intro a ha
      have haK : ((a-1 : ℕ) : ℝ) ≤ K := by
        exact_mod_cast (Nat.sub_le a 1).trans (hcap a ha)
      have htlog : Real.log ((T a : ℝ)+1) ≤ Real.log ((N : ℝ)+1) := by
        apply Real.log_le_log (by positivity)
        have hTR : (T a : ℝ) ≤ (N : ℝ) := by exact_mod_cast hT a ha
        linarith
      exact mul_le_mul haK htlog
        (Real.log_nonneg (le_add_of_nonneg_left (Nat.cast_nonneg _))) (Nat.cast_nonneg K)
    _ = (I.card : ℝ)*((K : ℝ)*Real.log ((N : ℝ)+1)) := by simp
    _ ≤ (K : ℝ)*((K : ℝ)*Real.log ((N : ℝ)+1)) :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hcard)
        (mul_nonneg (Nat.cast_nonneg K) hlog)
    _ = _ := by ring

/-- A logarithmic deletion cost is negligible compared with every positive power. -/
theorem tendsto_log_add_one_div_rpow {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun N : ℝ => Real.log (N+1)/N^ε) atTop (𝓝 0) := by
  have hp := tendsto_rpow_atTop hε
  have hc := hp.const_div_atTop (Real.log 2)
  have hl := (isLittleO_log_rpow_atTop hε).tendsto_div_nhds_zero
  have hu : Tendsto (fun N : ℝ => (Real.log 2+Real.log N)/N^ε) atTop (𝓝 0) := by
    simpa only [add_div,zero_add] using hc.add hl
  apply squeeze_zero' ?_ ?_ hu
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    exact div_nonneg (Real.log_nonneg (by linarith)) (Real.rpow_nonneg (by linarith) _)
  · filter_upwards [eventually_ge_atTop (1 : ℝ)] with N hN
    have hN0 : 0 < N := by linarith
    have hlog := Real.log_le_log (by linarith : 0 < N+1)
      (show N+1 ≤ 2*N by linarith)
    rw [Real.log_mul (by norm_num) (ne_of_gt hN0)] at hlog
    exact div_le_div_of_nonneg_right hlog (Real.rpow_nonneg hN0.le _)

theorem deletion_power_identity {N ε : ℝ} (hN : 0 < N) :
    N^((1/2 : ℝ)-ε)*Real.log (N+1) =
      (Real.log (N+1)/N^ε)*Real.sqrt N := by
  rw [Real.rpow_sub hN,Real.sqrt_eq_rpow]
  ring

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleUniformDeletion.lean =====
section
/-! The total cost of deleting small parts is uniformly negligible for w >= h. -/

namespace RectangleAsymptotics

open Filter
open scoped Topology

noncomputable def deletionLoss (ε : ℝ) (h w : ℕ) : ℝ :=
  ∑ a ∈ active ε h w,((a-1 : ℕ) : ℝ)*Real.log ((T ε h w a : ℝ)+1)

theorem log_U_tendsto :
    Tendsto (fun p : ℕ × ℕ => Real.log (U p.1 p.2)) RectangleUniform.regime atTop := by
  have hh : Tendsto (fun p : ℕ × ℕ => (p.1 : ℝ)) RectangleUniform.regime atTop :=
    tendsto_natCast_atTop_atTop.comp RectangleUniform.fst_tendsto
  have hl := (Real.tendsto_log_atTop.comp hh).atTop_div_const (by norm_num : (0 : ℝ)<2)
  apply tendsto_atTop_mono' _ ?_ hl
  filter_upwards [RectangleUniform.fst_tendsto.eventually (eventually_ge_atTop 1),
    RectangleUniform.ordered_eventually] with p hp ho
  exact log_U_lower hp ho

theorem deletionLoss_le {ε : ℝ} {h w : ℕ} (hε : 0 < ε) (hh : 2 ≤ h)
    (hT : ∀ a ∈ active ε h w,T ε h w a ≤ h*w) :
    deletionLoss ε h w ≤ (M ε h w : ℝ)^2*Real.log (area h w+1) := by
  apply RectanglePartitions.deletion_sum_le
  · intro a ha
    exact (active_positive ε h w hε hh a ha).le
  · intro a ha
    exact (Finset.mem_Icc.mp ha).2
  · exact hT

theorem sqrt_area_le_scale {h w : ℕ} (hlog : 1 ≤ Real.log (U h w)) :
    Real.sqrt (area h w) ≤ scale h w := by
  apply Real.sqrt_le_sqrt
  simpa only [mul_one] using mul_le_mul_of_nonneg_left hlog (area_nonneg h w)

/-- The only reservation-specific input is the elementary total-area budget. -/
theorem uniform_deletion_bound {ε δ : ℝ} (hε : 0 < ε) (hεmax : ε ≤ 1/2) (hδ : 0 < δ)
    (hT : ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      ∀ a ∈ active ε h w,T ε h w a ≤ h*w) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w → deletionLoss ε h w ≤ δ*scale h w := by
  apply (RectangleUniform.eventually_regime_iff (fun p =>
    deletionLoss ε p.1 p.2 ≤ δ*scale p.1 p.2)).1
  have hb := (RectangleUniform.eventually_regime_iff (fun p =>
    ∀ a ∈ active ε p.1 p.2,T ε p.1 p.2 a ≤ p.1*p.2)).2 hT
  have hr := (RectanglePartitions.tendsto_log_add_one_div_rpow hε).comp RectangleUniform.area_tendsto
  filter_upwards [RectangleUniform.fst_tendsto.eventually (eventually_ge_atTop 2),
    RectangleUniform.ordered_eventually,log_U_tendsto.eventually (eventually_ge_atTop 1),
    (tendsto_order.1 hr).2 δ hδ,hb] with p hp ho hlog he ht
  rcases p with ⟨h,w⟩
  dsimp only at hp ho hlog he ht ⊢
  have hN : 0 < area h w := area_pos (by omega) ho
  have hlogN : 0 ≤ Real.log (area h w+1) :=
    Real.log_nonneg (le_add_of_nonneg_left hN.le)
  calc
    deletionLoss ε h w ≤ (M ε h w : ℝ)^2*Real.log (area h w+1) :=
      deletionLoss_le hε hp ht
    _ ≤ (area h w)^((1/2 : ℝ)-ε)*Real.log (area h w+1) :=
      mul_le_mul_of_nonneg_right (M_sq_le_area_power ε h w (by omega) ho hεmax) hlogN
    _ = (Real.log (area h w+1)/(area h w)^ε)*Real.sqrt (area h w) :=
      RectanglePartitions.deletion_power_identity hN
    _ ≤ δ*Real.sqrt (area h w) :=
      mul_le_mul_of_nonneg_right he.le (Real.sqrt_nonneg _)
    _ ≤ δ*scale h w := mul_le_mul_of_nonneg_left (sqrt_area_le_scale hlog) hδ.le

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleLowerAssembly.lean =====
section
/-! Exact assembly of the independent partition counts and their deletion loss. -/

namespace RectanglePartitions

open Filter
open scoped Topology

theorem partition_lower_assembly (I : Finset ℕ) (C T : ℕ → ℕ) (h w : ℕ)
    {c ε S : ℝ} (hc : 0 < c) (hεc : ε ≤ c) (hS : 0 ≤ S)
    (hI : ∀ a ∈ I, 1 < a)
    (hprod : (∏ a : I,(boundedParts a.val (C a.val) (T a.val)).card) ≤ rectangleCount h w)
    (hpart : ∀ a ∈ I, (2*c-ε)*Real.sqrt (T a : ℝ) ≤
      Real.log ((boundedParts 1 (C a) (T a)).card : ℝ))
    (hsqrt : (1-7*ε)*S ≤ ∑ a ∈ I,Real.sqrt (T a : ℝ))
    (hloss : (∑ a ∈ I,((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1)) ≤ ε*S) :
    (2*c-(14*c+2)*ε)*S ≤ Real.log (rectangleCount h w : ℝ) := by
  have hcoef : 0 ≤ 2*c-ε := by linarith
  have hp := Finset.sum_le_sum hpart
  rw [←Finset.mul_sum] at hp
  have hl := log_partition_lower I C T h w hI hprod
  rw [Finset.sum_coe_sort I (fun a : ℕ =>
      Real.log ((boundedParts 1 (C a) (T a)).card : ℝ) -
      ((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1)),Finset.sum_sub_distrib] at hl
  have hs := mul_le_mul_of_nonneg_left hsqrt hcoef
  have hm := mul_nonneg (sq_nonneg ε) hS
  have hbase : (2*c-ε)*((1-7*ε)*S)-ε*S ≤
      Real.log (rectangleCount h w : ℝ) := by
    calc
      _ ≤ (2*c-ε)*(∑ a ∈ I,Real.sqrt (T a : ℝ)) -
          (∑ a ∈ I,((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1)) := sub_le_sub hs hloss
      _ ≤ (∑ a ∈ I,Real.log ((boundedParts 1 (C a) (T a)).card : ℝ)) -
          (∑ a ∈ I,((a-1 : ℕ) : ℝ)*Real.log ((T a : ℝ)+1)) := sub_le_sub_right hp _
      _ ≤ _ := hl
  apply le_trans _ hbase
  calc
    (2*c-(14*c+2)*ε)*S ≤ (2*c-(14*c+2)*ε)*S + 7*(ε^2*S) :=
      le_add_of_nonneg_right (mul_nonneg (by norm_num) hm)
    _ = _ := by ring

/-- The fixed positive exponent can be chosen after the requested final error. -/
theorem eventually_lower_of_approximants {ι : Type*} {l : Filter ι}
    (X S : ι → ℝ) {c : ℝ} (hc : 0 < c)
    (hS : ∀ᶠ x in l, 0 ≤ S x)
    (h : ∀ ε : ℝ, 0 < ε → ε < c → ε < 1/10 →
      ∀ᶠ x in l, (2*c-(14*c+2)*ε)*S x ≤ X x)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, (2*c-δ)*S x ≤ X x := by
  let K : ℝ := 14*c+2
  have hK : 0 < K := by dsimp [K]; linarith
  let ε : ℝ := min (c/2) (min (1/20) (δ/(2*K)))
  have hε : 0 < ε := lt_min (by positivity) (lt_min (by norm_num) (by positivity))
  have hεc : ε < c := (min_le_left _ _).trans_lt (by linarith)
  have hεsmall : ε < 1/10 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (by norm_num)
  have hεδ : ε ≤ δ/(2*K) := (min_le_right _ _).trans (min_le_right _ _)
  have hKε : K*ε ≤ δ := by
    have hh := (le_div_iff₀ (mul_pos (by norm_num : (0 : ℝ)<2) hK)).1 hεδ
    nlinarith
  filter_upwards [h ε hε hεc hεsmall,hS] with x hx hs
  apply le_trans _ hx
  apply mul_le_mul_of_nonneg_right _ hs
  dsimp [K] at hKε
  linarith

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleUniformLower.lean =====
section
/-! Assembly of the uniform lower bound from the explicit reservation estimates.
The reservation estimates are stated in full; the final theorem supplies them. -/

namespace RectangleAsymptotics

open Filter
open scoped Topology

theorem uniform_lower_of_reservations
    (hres : ∀ ε : ℝ,0 < ε → ε < 1/10 → ∀ K : ℕ,∀ R : ℝ,
      ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
        0 < L ε h w ∧
        ((1-7*ε)*scale h w ≤ ∑ a ∈ active ε h w,Real.sqrt (T ε h w a : ℝ)) ∧
        ∀ a ∈ active ε h w,K ≤ T ε h w a ∧
          R ≤ (C ε h w a : ℝ)/Real.sqrt (T ε h w a : ℝ) ∧ T ε h w a ≤ h*w)
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      (2*Real.sqrt RectangleEuler.basel-δ)*scale h w ≤
        Real.log (RectanglePartitions.rectangleCount h w : ℝ) := by
  apply (RectangleUniform.eventually_regime_iff (fun p =>
    (2*Real.sqrt RectangleEuler.basel-δ)*scale p.1 p.2 ≤
      Real.log (RectanglePartitions.rectangleCount p.1 p.2 : ℝ))).1
  have hc : 0 < Real.sqrt RectangleEuler.basel := Real.sqrt_pos.mpr RectangleEuler.basel_pos
  apply RectanglePartitions.eventually_lower_of_approximants
    (fun p : ℕ × ℕ => Real.log (RectanglePartitions.rectangleCount p.1 p.2 : ℝ))
    (fun p => scale p.1 p.2) hc
    (Eventually.of_forall (fun _ => Real.sqrt_nonneg _)) ?_ hδ
  intro ε hε hεc hεsmall
  obtain ⟨K,R,_hR,hpart⟩ := RectanglePartitionAsymptotics.uniform_log_boundedParts_lower hε
  have hbudget : ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      ∀ a ∈ active ε h w,T ε h w a ≤ h*w := by
    filter_upwards [hres ε hε hεsmall 0 0] with h hh
    intro w hw a ha
    exact ((hh w hw).2.2 a ha).2.2
  have hdel := uniform_deletion_bound hε (by linarith) hε hbudget
  have hdel' : ∀ᶠ p in RectangleUniform.regime,
      deletionLoss ε p.1 p.2 ≤ ε*scale p.1 p.2 :=
    (RectangleUniform.eventually_regime_iff _).2 hdel
  have hr : ∀ᶠ p in RectangleUniform.regime,
      0 < L ε p.1 p.2 ∧
      ((1-7*ε)*scale p.1 p.2 ≤ ∑ a ∈ active ε p.1 p.2,Real.sqrt (T ε p.1 p.2 a : ℝ)) ∧
      ∀ a ∈ active ε p.1 p.2,K ≤ T ε p.1 p.2 a ∧
        R ≤ (C ε p.1 p.2 a : ℝ)/Real.sqrt (T ε p.1 p.2 a : ℝ) ∧
        T ε p.1 p.2 a ≤ p.1*p.2 :=
    (RectangleUniform.eventually_regime_iff _).2 (hres ε hε hεsmall K R)
  filter_upwards [hr,hdel',RectangleUniform.fst_tendsto.eventually (eventually_ge_atTop 2)]
    with p hp hd hh
  rcases p with ⟨h,w⟩
  dsimp only at hp hd hh ⊢
  rcases hp with ⟨hL,hsqrt,ht⟩
  have hI := active_positive ε h w hε hh
  apply RectanglePartitions.partition_lower_assembly
    (active ε h w) (C ε h w) (T ε h w) h w hc hεc.le (Real.sqrt_nonneg _) hI
    (reservation_product_lower ε h w (by linarith) hL hI)
  · intro a ha
    exact hpart (C ε h w a) (T ε h w a) (ht a ha).1 (ht a ha).2.1
  · exact hsqrt
  · exact hd

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleHarmonicRange.lean =====
section
/-! Exact harmonic-range identities and logarithmic bounds for the
active rectangle heights. -/

namespace RectangleAsymptotics

open Finset

theorem harmonicSum_eq_Icc (n : ℕ) : RectangleEuler.harmonicSum n=
    ∑ a ∈ Icc 1 n,1/(a : ℝ) := by
  rw [RectangleEuler.harmonicSum_eq]
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast,one_div]

theorem reciprocal_Icc_eq_harmonicSub (A M : ℕ) (hA : 1 ≤ A) (hAM : A ≤ M+1) :
    (∑ a ∈ Icc A M,1/(a : ℝ)) =
      RectangleEuler.harmonicSum M-RectangleEuler.harmonicSum (A-1) := by
  have hs := Finset.sum_Ico_consecutive (fun a : ℕ => 1/(a : ℝ)) hA hAM
  have he₁ : Ico 1 A=Icc 1 (A-1) := by ext a; simp only [mem_Ico,mem_Icc]; omega
  have he₂ : Ico A (M+1)=Icc A M := by ext a; simp only [mem_Ico,mem_Icc]; omega
  have he₃ : Ico 1 (M+1)=Icc 1 M := by ext a; simp only [mem_Ico,mem_Icc]; omega
  rw [he₁,he₂,he₃,← harmonicSum_eq_Icc,← harmonicSum_eq_Icc] at hs
  linarith

theorem L_eq_harmonicSub (ε : ℝ) (h w : ℕ) (hA : 1 ≤ a0 ε h) (hAM : a0 ε h ≤ M ε h w+1) :
    L ε h w=RectangleEuler.harmonicSum (M ε h w)-RectangleEuler.harmonicSum (a0 ε h-1) :=
  reciprocal_Icc_eq_harmonicSub _ _ hA hAM

theorem L_nonneg (ε : ℝ) (h w : ℕ) : 0 ≤ L ε h w := by
  exact sum_nonneg (fun a ha => by positivity)

theorem L_pos (ε : ℝ) (h w : ℕ) (hA : 0 < a0 ε h) (hAM : a0 ε h ≤ M ε h w) :
    0 < L ε h w := by
  apply Finset.sum_pos'
  · intro a ha
    positivity
  · refine ⟨a0 ε h,Finset.mem_Icc.mpr ⟨le_rfl,hAM⟩,?_⟩
    have hp : (0 : ℝ) < a0 ε h := by exact_mod_cast hA
    exact one_div_pos.mpr hp

theorem L_le_log_height (ε : ℝ) (h w : ℕ) (hh : 2 ≤ h) (hw : h ≤ w) (hε : 0 < ε) :
    L ε h w ≤ 1+Real.log (h : ℝ) := by
  have hm : M ε h w ≤ h := by
    exact_mod_cast (M_le_U ε h w (by omega) hw hε.le).trans (U_le_height h w)
  have hsub : active ε h w ⊆ Icc 1 h := by
    intro a ha
    have hp := active_positive ε h w hε hh a ha
    have hmax := (Finset.mem_Icc.mp ha).2
    exact Finset.mem_Icc.mpr ⟨by omega,hmax.trans hm⟩
  have hs : L ε h w ≤ ∑ a ∈ Icc 1 h,1/(a : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub (fun a ha hn => by positivity)
  rw [← harmonicSum_eq_Icc] at hs
  exact hs.trans (RectangleEuler.harmonicSum_le h)

theorem L_lower (ε : ℝ) (h w : ℕ) (hh : 2 ≤ h) (hw : h ≤ w) (hε : 0 < ε)
    (hAM : a0 ε h ≤ M ε h w) :
    (1-4*ε)*Real.log (U h w)-1 ≤ L ε h w := by
  have hha : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hA : 1 < a0 ε h := active_positive ε h w hε hh _ (Finset.mem_Icc.mpr ⟨le_rfl,hAM⟩)
  have hpredpos : (0 : ℝ) < (a0 ε h-1 : ℕ) := by exact_mod_cast (show 0 < a0 ε h-1 by omega)
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hha.le ε)
  change (a0 ε h : ℝ) < (h : ℝ)^ε+1 at hceil
  have hpred : ((a0 ε h-1 : ℕ) : ℝ) < (h : ℝ)^ε := by
    rw [Nat.cast_sub (by omega : 1 ≤ a0 ε h),Nat.cast_one]
    linarith
  have hlogpred := Real.log_le_log hpredpos hpred.le
  rw [Real.log_rpow hha] at hlogpred
  have hupper : RectangleEuler.harmonicSum (a0 ε h-1) ≤ 1+ε*Real.log (h : ℝ) := by
    exact (RectangleEuler.harmonicSum_le _).trans (add_le_add le_rfl hlogpred)
  have hU := U_pos (by omega : 0 < h) hw
  have hfloor := Nat.lt_floor_add_one ((U h w)^(1-2*ε))
  change (U h w)^(1-2*ε) < (M ε h w : ℝ)+1 at hfloor
  have hlogM := Real.log_le_log (Real.rpow_pos_of_pos hU _) hfloor.le
  rw [Real.log_rpow hU] at hlogM
  have hhar : Real.log ((M ε h w : ℝ)+1) ≤ RectangleEuler.harmonicSum (M ε h w) := by
    simpa only [RectangleEuler.harmonicSum_eq,Nat.cast_add,Nat.cast_one] using log_add_one_le_harmonic (M ε h w)
  have hlower := hlogM.trans hhar
  have hlogU := log_U_lower (by omega : 1 ≤ h) hw
  have heps := mul_le_mul_of_nonneg_left
    (show Real.log (h : ℝ) ≤ 2*Real.log (U h w) by linarith) hε.le
  rw [L_eq_harmonicSub ε h w (by omega) (by omega)]
  nlinarith only [hupper,hlower,heps]

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleActiveRange.lean =====
section
/-! Uniform nonemptiness of the active range and its logarithmic mass.
All eventual statements are uniform over every width at least the height. -/

namespace RectangleAsymptotics

open Filter
open scoped Topology

theorem nat_rpow_tendsto_atTop (r : ℝ) (hr : 0 < r) :
    Tendsto (fun h : ℕ => (h : ℝ)^r) atTop atTop :=
  (tendsto_rpow_atTop hr).comp tendsto_natCast_atTop_atTop

theorem one_add_log_le_rpow_eventually (r : ℝ) (hr : 0 < r) :
    ∀ᶠ h : ℕ in atTop,1+Real.log (h : ℝ) ≤ (h : ℝ)^r := by
  have hn : Tendsto (fun h : ℕ => (h : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hl := (isLittleO_log_rpow_atTop hr).tendsto_div_nhds_zero.comp hn
  have hi := (nat_rpow_tendsto_atTop r hr).inv_tendsto_atTop
  have hs : Tendsto (fun h : ℕ => (1+Real.log (h : ℝ))/(h : ℝ)^r) atTop (𝓝 0) := by
    simpa only [add_div,one_div,zero_add,Function.comp_apply,Pi.inv_apply] using hi.add hl
  have he := (tendsto_order.mp hs).2 1 (by norm_num)
  filter_upwards [he,eventually_ge_atTop 1] with h hh hh1
  have hp : (0 : ℝ) < (h : ℝ)^r := Real.rpow_pos_of_pos (by exact_mod_cast (show 0 < h by omega)) _
  have hh' := (div_le_iff₀ hp).mp hh.le
  simpa only [one_mul] using hh'

theorem cutoff_power_ge_height (ε : ℝ) (h w : ℕ) (hh : 1 ≤ h) (hw : h ≤ w) (hε : ε ≤ 1/2) :
    (h : ℝ)^(1/2-ε) ≤ (U h w)^(1-2*ε) := by
  have hs := Real.rpow_le_rpow (Real.sqrt_nonneg (h : ℝ)) (sqrt_height_le_U hh hw)
    (show 0 ≤ 1-2*ε by linarith)
  rw [Real.sqrt_eq_rpow,← Real.rpow_mul (Nat.cast_nonneg h)] at hs
  convert hs using 1 <;> congr 1 <;> ring

theorem active_nonempty_eventually (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1/10) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w → a0 ε h ≤ M ε h w := by
  have hp := (nat_rpow_tendsto_atTop ε hε).eventually (eventually_ge_atTop (2 : ℝ))
  have hq := (nat_rpow_tendsto_atTop (1/2-2*ε) (by linarith)).eventually (eventually_ge_atTop (2 : ℝ))
  filter_upwards [eventually_ge_atTop 2,hp,hq] with h hh hhpow hhpow'
  intro w hw
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hcut := cutoff_power_ge_height ε h w (by omega) hw (by linarith)
  have heq : (h : ℝ)^ε*(h : ℝ)^(1/2-2*ε)=(h : ℝ)^(1/2-ε) := by
    rw [← Real.rpow_add hh0]
    congr 1
    ring
  have hlarge : 2*(h : ℝ)^ε ≤ (U h w)^(1-2*ε) := by
    have hm := mul_le_mul_of_nonneg_left hhpow' (Real.rpow_nonneg hh0.le ε)
    rw [heq] at hm
    calc
      2*(h : ℝ)^ε = (h : ℝ)^ε*2 := mul_comm _ _
      _ ≤ (h : ℝ)^(1/2-ε) := hm
      _ ≤ _ := hcut
  have hceil := Nat.ceil_lt_add_one (Real.rpow_nonneg hh0.le ε)
  have hfloor := Nat.lt_floor_add_one ((U h w)^(1-2*ε))
  change (a0 ε h : ℝ) < (h : ℝ)^ε+1 at hceil
  change (U h w)^(1-2*ε) < (M ε h w : ℝ)+1 at hfloor
  have hm : (a0 ε h : ℝ) ≤ M ε h w := by linarith only [hceil,hfloor,hlarge,hhpow]
  exact_mod_cast hm

theorem L_eventually_ge (ε R : ℝ) (hε : 0 < ε) (hεsmall : ε < 1/10) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w → R ≤ L ε h w := by
  have hl : Tendsto (fun h : ℕ => Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hl.eventually (eventually_ge_atTop (max 0 (4*(R+1))))
  filter_upwards [active_nonempty_eventually ε hε hεsmall,eventually_ge_atTop 2,hlarge]
    with h hactive hh hlog
  intro w hw
  have hlo := L_lower ε h w hh hw hε (hactive w hw)
  have hUlo := log_U_lower (by omega : 1 ≤ h) hw
  have hlog0 : 0 ≤ Real.log (h : ℝ) := (le_max_left _ _).trans hlog
  have hlogR : 4*(R+1) ≤ Real.log (h : ℝ) := (le_max_right _ _).trans hlog
  have hlogU0 : 0 ≤ Real.log (U h w) := by linarith
  have hmul := mul_le_mul_of_nonneg_right (show (1/2 : ℝ) ≤ 1-4*ε by linarith) hlogU0
  linarith only [hlo,hUlo,hlogR,hmul]

theorem L_eventually_le_power (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w → L ε h w ≤ (h : ℝ)^(ε/2) := by
  filter_upwards [one_add_log_le_rpow_eventually (ε/2) (by linarith),eventually_ge_atTop 2]
    with h hh hh2
  intro w hw
  exact (L_le_log_height ε h w hh2 hw hε).trans hh

theorem L_eventually_relative_lower (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1/10) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      (1-5*ε)*Real.log (U h w) ≤ L ε h w := by
  have hl : Tendsto (fun h : ℕ => Real.log (h : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hlarge := hl.eventually (eventually_ge_atTop (2/ε))
  filter_upwards [active_nonempty_eventually ε hε hεsmall,eventually_ge_atTop 2,hlarge]
    with h hactive hh hlog
  intro w hw
  have hlo := L_lower ε h w hh hw hε (hactive w hw)
  have hUlo := log_U_lower (by omega : 1 ≤ h) hw
  have hnum := (div_le_iff₀ hε).mp hlog
  have hmul := mul_le_mul_of_nonneg_left hUlo hε.le
  linarith only [hlo,hnum,hmul]

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleReservationPowers.lean =====
section
/-! Coarse power margins for the reservations. These deterministic bounds
make all floor and partition thresholds uniform over active heights. -/

namespace RectangleAsymptotics

theorem active_le_height_power (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : ε ≤ 1/2) (ha : a ∈ active ε h w) : (a : ℝ) ≤ (h : ℝ)^(1-2*ε) := by
  have ham : (a : ℝ) ≤ M ε h w := by exact_mod_cast (Finset.mem_Icc.mp ha).2
  exact ham.trans (M_le_height_power ε h w (by omega) hw hε)

theorem smallAspect_M_sq (ε : ℝ) (h w : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (hs : smallAspect ε h w) :
    (M ε h w : ℝ)^2 ≤ (h : ℝ)^(1-ε) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have harea : area h w ≤ (h : ℝ)^(2+ε) := by
    calc
      area h w = (h : ℝ)*(w : ℝ) := by simp only [area,Nat.cast_mul]
      _ ≤ (h : ℝ)*((h : ℝ)^(1+ε)) := mul_le_mul_of_nonneg_left hs hh0.le
      _ = (h : ℝ)^(1 : ℝ)*(h : ℝ)^(1+ε) := by rw [Real.rpow_one]
      _ = (h : ℝ)^(2+ε) := by rw [← Real.rpow_add hh0]; congr 1; ring
  have hmono := Real.rpow_le_rpow (area_nonneg h w) harea (show 0 ≤ 1/2-ε by linarith)
  rw [← Real.rpow_mul hh0.le] at hmono
  have hexp : (2+ε)*(1/2-ε) ≤ 1-ε := by nlinarith only [hε,sq_nonneg ε]
  exact (M_sq_le_area_power ε h w (by omega) hw (by linarith)).trans
    (hmono.trans (Real.rpow_le_rpow_of_exponent_le hh1 hexp))

theorem power_le_height_div (h : ℕ) (r D : ℝ) (hh : 0 < h) (hD : 0 < D)
    (hbound : D ≤ (h : ℝ)^(1-r)) : (h : ℝ)^r ≤ (h : ℝ)/D := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast hh
  apply (le_div_iff₀ hD).mpr
  calc
    (h : ℝ)^r*D ≤ (h : ℝ)^r*(h : ℝ)^(1-r) :=
      mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hh0.le r)
    _ = h := by rw [← Real.rpow_add hh0,show r+(1-r)=(1 : ℝ) by ring,Real.rpow_one]

theorem idealQ_ge_power (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (ha : a ∈ active ε h w)
    (hL : 1 ≤ L ε h w) (hLp : L ε h w ≤ (h : ℝ)^(ε/2)) :
    (h : ℝ)^(ε/2) ≤ idealQ ε h w a := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := active_positive ε h w hε hh a ha; omega)
  have hL0 : 0 < L ε h w := by linarith
  by_cases hs : smallAspect ε h w
  · have ham : (a : ℝ) ≤ M ε h w := by exact_mod_cast (Finset.mem_Icc.mp ha).2
    have haSq : (a : ℝ)^2 ≤ (h : ℝ)^(1-ε) :=
      ((sq_le_sq₀ (Nat.cast_nonneg a) (Nat.cast_nonneg (M ε h w))).mpr ham).trans
        (smallAspect_M_sq ε h w hh hw hε hεsmall hs)
    have hD : L ε h w*(a : ℝ)^2 ≤ (h : ℝ)^(1-ε/2) := by
      calc
        _ ≤ (h : ℝ)^(ε/2)*(h : ℝ)^(1-ε) :=
          mul_le_mul hLp haSq (sq_nonneg _) (Real.rpow_nonneg hh0.le _)
        _ = _ := by rw [← Real.rpow_add hh0]; congr 1; ring
    have hdpos : 0 < L ε h w*(a : ℝ)^2 := mul_pos hL0 (sq_pos_of_pos ha0)
    simpa only [idealQ,if_pos hs] using power_le_height_div h (ε/2) _ (by omega) hdpos hD
  · have haUpper := (active_le_height_power ε h w a hh hw (by linarith) ha).trans
      (Real.rpow_le_rpow_of_exponent_le hh1 (show 1-2*ε ≤ 1-ε/2 by linarith))
    simpa only [idealQ,if_neg hs] using power_le_height_div h (ε/2) (a : ℝ) (by omega) ha0 haUpper

theorem idealB_ge_power (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (ha : a ∈ active ε h w)
    (hL : 1 ≤ L ε h w) (hLp : L ε h w ≤ (h : ℝ)^(ε/2)) :
    (h : ℝ)^(ε/2) ≤ idealB ε h w a := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hwR : (h : ℝ) ≤ w := by exact_mod_cast hw
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := active_positive ε h w hε hh a ha; omega)
  have hL0 : 0 < L ε h w := by linarith
  by_cases hs : smallAspect ε h w
  · have hp := Real.rpow_le_rpow_of_exponent_le hh1 (show ε/2 ≤ (1 : ℝ) by linarith)
    rw [Real.rpow_one] at hp
    exact hp.trans (by simpa only [idealB,if_pos hs] using hwR)
  · have haUpper := active_le_height_power ε h w a hh hw (by linarith) ha
    have hD : L ε h w*(a : ℝ) ≤ (h : ℝ)^(1-ε/2) := by
      calc
        _ ≤ (h : ℝ)^(ε/2)*(h : ℝ)^(1-2*ε) :=
          mul_le_mul hLp haUpper ha0.le (Real.rpow_nonneg hh0.le _)
        _ = (h : ℝ)^(1-3*ε/2) := by rw [← Real.rpow_add hh0]; congr 1; ring
        _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
    have hdpos : 0 < L ε h w*(a : ℝ) := mul_pos hL0 ha0
    have hp := (power_le_height_div h (ε/2) _ (by omega) hdpos hD).trans
      (div_le_div_of_nonneg_right hwR hdpos.le)
    simpa only [idealB,if_neg hs] using hp

theorem volume_ge_height_power (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (ha : a ∈ active ε h w)
    (hL : 1 ≤ L ε h w) (hLp : L ε h w ≤ (h : ℝ)^(ε/2)) :
    (h : ℝ)^(3*ε) ≤ area h w/(L ε h w*(a : ℝ)^2) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := active_positive ε h w hε hh a ha; omega)
  have hL0 : 0 < L ε h w := by linarith
  have haUpper := active_le_height_power ε h w a hh hw (by linarith) ha
  have haSq : (a : ℝ)^2 ≤ (h : ℝ)^(2-4*ε) := by
    have hh := (sq_le_sq₀ ha0.le (Real.rpow_nonneg hh0.le (1-2*ε))).mpr haUpper
    rw [← Real.rpow_mul_natCast hh0.le] at hh
    convert hh using 1 <;> congr 1 <;> ring
  have hD : L ε h w*(a : ℝ)^2 ≤ (h : ℝ)^(2-3*ε) := by
    calc
      _ ≤ (h : ℝ)^(ε/2)*(h : ℝ)^(2-4*ε) :=
        mul_le_mul hLp haSq (sq_nonneg _) (Real.rpow_nonneg hh0.le _)
      _ = (h : ℝ)^(2-7*ε/2) := by rw [← Real.rpow_add hh0]; congr 1; ring
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
  apply (le_div_iff₀ (mul_pos hL0 (sq_pos_of_pos ha0))).mpr
  calc
    _ ≤ (h : ℝ)^(3*ε)*(h : ℝ)^(2-3*ε) :=
      mul_le_mul_of_nonneg_left hD (Real.rpow_nonneg hh0.le _)
    _ = (h : ℝ)^2 := by
      rw [← Real.rpow_add hh0,show 3*ε+(2-3*ε)=(2 : ℝ) by ring]
      exact Real.rpow_natCast _ 2
    _ ≤ area h w := area_ge_sq hw

theorem T_le_area (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hε : 0 < ε)
    (ha : a ∈ active ε h w) (hL : 1 ≤ L ε h w) : T ε h w a ≤ h*w := by
  have haNat : 1 ≤ a := by have := active_positive ε h w hε hh a ha; omega
  have ha0 : 0 < a := by omega
  have haR : (1 : ℝ) ≤ a := by exact_mod_cast haNat
  have hL0 : 0 < L ε h w := by linarith
  have hD : 1 ≤ L ε h w*(a : ℝ)^2 := by
    have hs : (1 : ℝ) ≤ (a : ℝ)^2 := by
      simpa only [one_pow] using
        (sq_le_sq₀ (by norm_num : (0 : ℝ) ≤ 1) (Nat.cast_nonneg a)).mpr haR
    simpa only [one_mul] using mul_le_mul hL hs (by norm_num : (0 : ℝ) ≤ 1) hL0.le
  have hvol : area h w/(L ε h w*(a : ℝ)^2) ≤ area h w := by
    apply (div_le_iff₀ (show 0 < L ε h w*(a : ℝ)^2 by linarith)).mpr
    simpa only [mul_one] using mul_le_mul_of_nonneg_left hD (area_nonneg h w)
  have ht := (T_le_volume ε h w a hL0 ha0).trans hvol
  change (T ε h w a : ℝ) ≤ ((h*w : ℕ) : ℝ) at ht
  exact_mod_cast ht

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleReservationCap.lean =====
section
/-! A uniform lower margin for the width cap compared with the square root
of the partition budget. -/

namespace RectangleAsymptotics

theorem power_mul_volume_le_idealB_sq (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (ha : a ∈ active ε h w)
    (hL : 1 ≤ L ε h w) (hLp : L ε h w ≤ (h : ℝ)^(ε/2)) :
    (h : ℝ)^(ε/2)*(area h w/(L ε h w*(a : ℝ)^2)) ≤ (idealB ε h w a)^2 := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have hh1 : (1 : ℝ) ≤ h := by exact_mod_cast (show 1 ≤ h by omega)
  have hwR : (h : ℝ) ≤ w := by exact_mod_cast hw
  have ha0 : (0 : ℝ) < a := by exact_mod_cast (show 0 < a by have := active_positive ε h w hε hh a ha; omega)
  have hL0 : 0 < L ε h w := by linarith
  have hvol : 0 ≤ area h w/(L ε h w*(a : ℝ)^2) :=
    div_nonneg (area_nonneg h w) (mul_nonneg hL0.le (sq_nonneg (a : ℝ)))
  by_cases hs : smallAspect ε h w
  · have haLower := active_lower ε h w a ha
    have hpSq : (h : ℝ)^(2*ε) ≤ (a : ℝ)^2 := by
      have hh := (sq_le_sq₀ (Real.rpow_nonneg hh0.le ε) ha0.le).mpr haLower
      rw [← Real.rpow_mul_natCast hh0.le] at hh
      convert hh using 1 <;> congr 1 <;> ring
    have hD : (h : ℝ)^(ε/2) ≤ L ε h w*(a : ℝ)^2 := by
      calc
        _ ≤ (h : ℝ)^(2*ε) := Real.rpow_le_rpow_of_exponent_le hh1 (by linarith)
        _ ≤ (a : ℝ)^2 := hpSq
        _ ≤ _ := by simpa only [one_mul] using mul_le_mul_of_nonneg_right hL (sq_nonneg (a : ℝ))
    calc
      _ ≤ (L ε h w*(a : ℝ)^2)*(area h w/(L ε h w*(a : ℝ)^2)) :=
        mul_le_mul_of_nonneg_right hD hvol
      _ = area h w := by field_simp
      _ ≤ (w : ℝ)^2 := by
        simpa only [area,Nat.cast_mul,pow_two] using mul_le_mul_of_nonneg_right hwR (Nat.cast_nonneg w)
      _ = _ := by rw [idealB,if_pos hs]
  · have hlarge : (h : ℝ)^(1+ε) < w := lt_of_not_ge hs
    have hmul : (h : ℝ)^(ε/2)*(L ε h w*(h : ℝ)) ≤ w := by
      calc
        _ = (h : ℝ)*((h : ℝ)^(ε/2)*L ε h w) := by ring
        _ ≤ (h : ℝ)*((h : ℝ)^(ε/2)*(h : ℝ)^(ε/2)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left hLp (Real.rpow_nonneg hh0.le _)) hh0.le
        _ = (h : ℝ)^(1+ε) := by
          rw [← Real.rpow_add hh0,show ε/2+ε/2=ε by ring]
          calc
            (h : ℝ)*(h : ℝ)^ε=(h : ℝ)^(1 : ℝ)*(h : ℝ)^ε := by rw [Real.rpow_one]
            _ = _ := (Real.rpow_add hh0 1 ε).symm
        _ ≤ w := hlarge.le
    have hr : (h : ℝ)^(ε/2) ≤ (w : ℝ)/(L ε h w*(h : ℝ)) :=
      (le_div_iff₀ (mul_pos hL0 hh0)).mpr hmul
    calc
      _ ≤ ((w : ℝ)/(L ε h w*(h : ℝ)))*(area h w/(L ε h w*(a : ℝ)^2)) :=
        mul_le_mul_of_nonneg_right hr hvol
      _ = _ := by
        simp only [idealB,if_neg hs,area,Nat.cast_mul]
        field_simp <;> ring

theorem cap_ratio_ge_power (ε : ℝ) (h w a : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (ha : a ∈ active ε h w)
    (hL : 1 ≤ L ε h w) (hLp : L ε h w ≤ (h : ℝ)^(ε/2))
    (hq : (1-ε)*idealQ ε h w a ≤ (Q ε h w a : ℝ))
    (hb : (1-ε)*idealB ε h w a ≤ (B ε h w a : ℝ))
    (hc : (1-ε)*(ε*(B ε h w a : ℝ)) ≤ (C ε h w a : ℝ)) :
    ((1-ε)^2*ε)*(h : ℝ)^(ε/4) ≤ (C ε h w a : ℝ)/Real.sqrt (T ε h w a : ℝ) := by
  have hh0 : (0 : ℝ) < h := by exact_mod_cast (show 0 < h by omega)
  have haNat : 0 < a := by have := active_positive ε h w hε hh a ha; omega
  have ha0 : (0 : ℝ) < a := by exact_mod_cast haNat
  have hL0 : 0 < L ε h w := by linarith
  have hqpos : 0 < 1-ε := by linarith
  have hVpos : 0 < area h w/(L ε h w*(a : ℝ)^2) := by
    exact div_pos (area_pos (by omega) hw) (mul_pos hL0 (sq_pos_of_pos ha0))
  have hT := T_ge_volume ε h w a hε (by linarith) hL0 haNat hq hb
  have hTpos : (0 : ℝ) < T ε h w a := (mul_pos (pow_pos hqpos 3) hVpos).trans_le hT
  let k : ℝ := (1-ε)^2*ε
  have hk : 0 ≤ k := by dsimp [k]; positivity
  have hcap : k*idealB ε h w a ≤ (C ε h w a : ℝ) := by
    calc
      k*idealB ε h w a=((1-ε)*ε)*((1-ε)*idealB ε h w a) := by dsimp [k]; ring
      _ ≤ ((1-ε)*ε)*(B ε h w a : ℝ) :=
        mul_le_mul_of_nonneg_left hb (mul_nonneg hqpos.le hε.le)
      _ ≤ _ := by simpa only [mul_assoc] using hc
  have hsqcap := (sq_le_sq₀ (mul_nonneg hk (idealB_nonneg ε h w a hL0.le))
    (Nat.cast_nonneg (C ε h w a))).mpr hcap
  have hvol := power_mul_volume_le_idealB_sq ε h w a hh hw hε hεsmall ha hL hLp
  have hbudget : (h : ℝ)^(ε/2)*(T ε h w a : ℝ) ≤ (idealB ε h w a)^2 :=
    (mul_le_mul_of_nonneg_left (T_le_volume ε h w a hL0 haNat) (Real.rpow_nonneg hh0.le _)).trans hvol
  have hsq : k^2*((h : ℝ)^(ε/2)*(T ε h w a : ℝ)) ≤ (C ε h w a : ℝ)^2 := by
    calc
      _ ≤ k^2*(idealB ε h w a)^2 := mul_le_mul_of_nonneg_left hbudget (sq_nonneg k)
      _ = (k*idealB ε h w a)^2 := by ring
      _ ≤ _ := hsqcap
  have hpow : ((h : ℝ)^(ε/4))^2=(h : ℝ)^(ε/2) := by
    rw [← Real.rpow_mul_natCast hh0.le]
    congr 1
    ring
  have hsq' : ((k*(h : ℝ)^(ε/4))*Real.sqrt (T ε h w a : ℝ))^2 ≤ (C ε h w a : ℝ)^2 := by
    simpa only [mul_pow,hpow,Real.sq_sqrt (Nat.cast_nonneg (T ε h w a)),mul_assoc] using hsq
  have hlin := (sq_le_sq₀
    (mul_nonneg (mul_nonneg hk (Real.rpow_nonneg hh0.le _)) (Real.sqrt_nonneg _))
    (Nat.cast_nonneg (C ε h w a))).mp hsq'
  exact (le_div_iff₀ (Real.sqrt_pos.mpr hTpos)).mpr hlin

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleReservationSum.lean =====
section
/-! The aggregate square-root budget obtained from the pointwise volume
and harmonic-mass bounds. -/

namespace RectangleAsymptotics

open Finset

theorem sqrt_volume (N L a : ℝ) (hN : 0 ≤ N) (hL : 0 < L) (ha : 0 < a) :
    Real.sqrt (N/(L*a^2))=Real.sqrt (N/L)/a := by
  rw [div_mul_eq_div_div,Real.sqrt_div (div_nonneg hN hL.le),Real.sqrt_sq ha.le]

theorem sqrt_div_mul (N L : ℝ) (hN : 0 ≤ N) (hL : 0 < L) :
    Real.sqrt (N/L)*L=Real.sqrt (N*L) := by
  calc
    Real.sqrt (N/L)*L=Real.sqrt ((N/L)*L^2) := by
      rw [Real.sqrt_mul (div_nonneg hN hL.le),Real.sqrt_sq hL.le]
    _ = Real.sqrt (N*L) := by congr 1; field_simp <;> ring

theorem sqrt_T_lower (ε : ℝ) (h w a : ℕ) (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hL : 0 < L ε h w) (ha : 0 < a)
    (hT : (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) ≤ (T ε h w a : ℝ)) :
    ((1-ε)^2*Real.sqrt (area h w/L ε h w))*(1/(a : ℝ)) ≤ Real.sqrt (T ε h w a : ℝ) := by
  have hq : 0 ≤ 1-ε := by linarith
  have hq1 : 1-ε ≤ 1 := by linarith
  have haR : (0 : ℝ) < a := by exact_mod_cast ha
  have hvol : 0 ≤ area h w/(L ε h w*(a : ℝ)^2) :=
    div_nonneg (area_nonneg h w) (mul_nonneg hL.le (sq_nonneg (a : ℝ)))
  have hp : (1-ε)^4 ≤ (1-ε)^3 := by
    calc
      (1-ε)^4=(1-ε)^3*(1-ε) := by ring
      _ ≤ (1-ε)^3*1 := mul_le_mul_of_nonneg_left hq1 (pow_nonneg hq 3)
      _ = _ := by ring
  have hh := (mul_le_mul_of_nonneg_right hp hvol).trans hT
  have hs := Real.sqrt_le_sqrt hh
  rw [show (1-ε)^4=((1-ε)^2)^2 by ring,
    Real.sqrt_mul (sq_nonneg ((1-ε)^2)),Real.sqrt_sq (sq_nonneg (1-ε)),
    sqrt_volume _ _ _ (area_nonneg h w) hL haR] at hs
  simpa only [mul_one_div,mul_div_assoc] using hs

theorem reservation_sum_sqrt_lower (ε : ℝ) (h w : ℕ) (hh : 2 ≤ h) (hw : h ≤ w)
    (hε : 0 < ε) (hεsmall : ε < 1/10) (hL : 0 < L ε h w)
    (hLrelative : (1-5*ε)*Real.log (U h w) ≤ L ε h w)
    (hT : ∀ a ∈ active ε h w,
      (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) ≤ (T ε h w a : ℝ)) :
    (1-7*ε)*scale h w ≤ ∑ a ∈ active ε h w,Real.sqrt (T ε h w a : ℝ) := by
  have hq : 0 ≤ 1-ε := by linarith
  have hk : 0 ≤ 1-5*ε := by linarith
  have hk1 : 1-5*ε ≤ 1 := by linarith
  have hlog : 0 ≤ Real.log (U h w) := Real.log_nonneg (one_le_U (by omega) hw)
  have hsum :
      (∑ a ∈ active ε h w,((1-ε)^2*Real.sqrt (area h w/L ε h w))*(1/(a : ℝ))) ≤
        ∑ a ∈ active ε h w,Real.sqrt (T ε h w a : ℝ) := by
    apply Finset.sum_le_sum
    intro a ha
    exact sqrt_T_lower ε h w a hε (by linarith) hL
      (by have := active_positive ε h w hε hh a ha; omega) (hT a ha)
  rw [← Finset.mul_sum] at hsum
  change ((1-ε)^2*Real.sqrt (area h w/L ε h w))*L ε h w ≤ _ at hsum
  rw [mul_assoc,sqrt_div_mul _ _ (area_nonneg h w) hL] at hsum
  have hkl : (1-5*ε)^2*Real.log (U h w) ≤ L ε h w := by
    have hs : (1-5*ε)^2 ≤ 1-5*ε := by
      nlinarith only [mul_nonneg hk (sub_nonneg.mpr hk1)]
    exact (mul_le_mul_of_nonneg_right hs hlog).trans hLrelative
  have hprod : (1-5*ε)^2*(area h w*Real.log (U h w)) ≤ area h w*L ε h w := by
    calc
      _ = area h w*((1-5*ε)^2*Real.log (U h w)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hkl (area_nonneg h w)
  have hsqrt := Real.sqrt_le_sqrt hprod
  rw [Real.sqrt_mul (sq_nonneg (1-5*ε)),Real.sqrt_sq hk] at hsqrt
  change (1-5*ε)*scale h w ≤ Real.sqrt (area h w*L ε h w) at hsqrt
  have hcoef : 1-7*ε ≤ (1-ε)^2*(1-5*ε) := by
    have hm := mul_nonneg (sq_nonneg ε) (show 0 ≤ 11-5*ε by linarith)
    nlinarith only [hm]
  calc
    (1-7*ε)*scale h w ≤ ((1-ε)^2*(1-5*ε))*scale h w :=
      mul_le_mul_of_nonneg_right hcoef (Real.sqrt_nonneg _)
    _ = (1-ε)^2*((1-5*ε)*scale h w) := by ring
    _ ≤ (1-ε)^2*Real.sqrt (area h w*L ε h w) :=
      mul_le_mul_of_nonneg_left hsqrt (sq_nonneg (1-ε))
    _ ≤ _ := hsum

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleUniformReservations.lean =====
section
/-! Uniform legal reservation budgets for all widths at least the height.
The lower bounds here quantify over every active part size simultaneously. -/

namespace RectangleAsymptotics

open Filter
open scoped Topology

theorem reservation_floor_bounds (ε : ℝ) (h w a : ℕ)
    (hh : 2 ≤ h) (hw : h ≤ w) (hε : 0 < ε) (hεsmall : ε < 1/10)
    (ha : a ∈ active ε h w) (hL : 1 ≤ L ε h w)
    (hLp : L ε h w ≤ (h : ℝ)^(ε/2))
    (hp : 1/ε ≤ (h : ℝ)^(ε/2))
    (hp' : (1/ε)/(ε*(1-ε)) ≤ (h : ℝ)^(ε/2)) :
    (1-ε)*idealQ ε h w a ≤ (Q ε h w a : ℝ) ∧
    (1-ε)*idealB ε h w a ≤ (B ε h w a : ℝ) ∧
    (1-ε)*(ε*(B ε h w a : ℝ)) ≤ (C ε h w a : ℝ) := by
  have hqpos : 0 < 1-ε := by linarith
  have hQ := idealQ_ge_power ε h w a hh hw hε hεsmall ha hL hLp
  have hB := idealB_ge_power ε h w a hh hw hε hεsmall ha hL hLp
  have hq : (1-ε)*idealQ ε h w a ≤ (Q ε h w a : ℝ) := by
    rw [Q_eq_floor_ideal]
    exact floor_relative_lower hε (hp.trans hQ)
  have hb : (1-ε)*idealB ε h w a ≤ (B ε h w a : ℝ) := by
    rw [B_eq_floor_ideal]
    exact floor_relative_lower hε (hp.trans hB)
  have hcap : 1/ε ≤ ε*(B ε h w a : ℝ) := by
    calc
      1/ε ≤ idealB ε h w a*(ε*(1-ε)) :=
        (div_le_iff₀ (mul_pos hε hqpos)).mp (hp'.trans hB)
      _ = ε*((1-ε)*idealB ε h w a) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hb hε.le
  refine ⟨hq,hb,?_⟩
  exact floor_relative_lower hε hcap

theorem uniform_reservation_estimates (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1/10)
    (K : ℕ) (R : ℝ) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      0 < L ε h w ∧
      (1-7*ε)*scale h w ≤ ∑ a ∈ active ε h w,Real.sqrt (T ε h w a : ℝ) ∧
      ∀ a ∈ active ε h w,
        K ≤ T ε h w a ∧
        R ≤ (C ε h w a : ℝ)/Real.sqrt (T ε h w a : ℝ) ∧
        T ε h w a ≤ h*w := by
  have hqpos : 0 < 1-ε := by linarith
  have hcpos : 0 < (1-ε)^2*ε := mul_pos (sq_pos_of_pos hqpos) hε
  have hqcube : 0 < (1-ε)^3 := pow_pos hqpos 3
  have hp := (nat_rpow_tendsto_atTop (ε/2) (by linarith)).eventually
    (eventually_ge_atTop (max (1/ε) ((1/ε)/(ε*(1-ε)))))
  have hTlarge := (nat_rpow_tendsto_atTop (3*ε) (by linarith)).eventually
    (eventually_ge_atTop ((K : ℝ)/(1-ε)^3))
  have hClarge := (nat_rpow_tendsto_atTop (ε/4) (by linarith)).eventually
    (eventually_ge_atTop (R/((1-ε)^2*ε)))
  filter_upwards [eventually_ge_atTop 2,L_eventually_ge ε 1 hε hεsmall,
    L_eventually_le_power ε hε,L_eventually_relative_lower ε hε hεsmall,
    hp,hTlarge,hClarge] with h hh hL hLp hLrelative hpower hTpower hCpower
  intro w hw
  have hL1 := hL w hw
  have hL0 : 0 < L ε h w := by linarith
  have hLp' := hLp w hw
  have hfloor : ∀ a ∈ active ε h w,
      (1-ε)*idealQ ε h w a ≤ (Q ε h w a : ℝ) ∧
      (1-ε)*idealB ε h w a ≤ (B ε h w a : ℝ) ∧
      (1-ε)*(ε*(B ε h w a : ℝ)) ≤ (C ε h w a : ℝ) := by
    intro a ha
    exact reservation_floor_bounds ε h w a hh hw hε hεsmall ha hL1 hLp'
      ((le_max_left _ _).trans hpower) ((le_max_right _ _).trans hpower)
  have hT : ∀ a ∈ active ε h w,
      (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) ≤ (T ε h w a : ℝ) := by
    intro a ha
    have ha0 : 0 < a := by have := active_positive ε h w hε hh a ha; omega
    exact T_ge_volume ε h w a hε (by linarith) hL0 ha0
      (hfloor a ha).1 (hfloor a ha).2.1
  refine ⟨hL0,reservation_sum_sqrt_lower ε h w hh hw hε hεsmall hL0
    (hLrelative w hw) hT,?_⟩
  intro a ha
  have hvolume := volume_ge_height_power ε h w a hh hw hε hεsmall ha hL1 hLp'
  have hbudget : (K : ℝ) ≤ (T ε h w a : ℝ) := by
    calc
      (K : ℝ) ≤ (h : ℝ)^(3*ε)*(1-ε)^3 := (div_le_iff₀ hqcube).mp hTpower
      _ = (1-ε)^3*(h : ℝ)^(3*ε) := by ring
      _ ≤ (1-ε)^3*(area h w/(L ε h w*(a : ℝ)^2)) :=
        mul_le_mul_of_nonneg_left hvolume hqcube.le
      _ ≤ _ := hT a ha
  have hcap : R ≤ (C ε h w a : ℝ)/Real.sqrt (T ε h w a : ℝ) := by
    calc
      R ≤ (h : ℝ)^(ε/4)*((1-ε)^2*ε) := (div_le_iff₀ hcpos).mp hCpower
      _ = ((1-ε)^2*ε)*(h : ℝ)^(ε/4) := by ring
      _ ≤ _ := cap_ratio_ge_power ε h w a hh hw hε hεsmall ha hL1 hLp'
        (hfloor a ha).1 (hfloor a ha).2.1 (hfloor a ha).2.2
  exact ⟨by exact_mod_cast hbudget,hcap,T_le_area ε h w a hh hε ha hL1⟩

theorem uniform_reservation_product (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1/10) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      (∏ a : active ε h w,
        (RectanglePartitions.boundedParts a.val (C ε h w a.val) (T ε h w a.val)).card) ≤
          RectanglePartitions.rectangleCount h w := by
  filter_upwards [eventually_ge_atTop 2,L_eventually_ge ε 1 hε hεsmall] with h hh hL
  intro w hw
  exact reservation_product_lower ε h w (by linarith) (by have := hL w hw; linarith)
    (active_positive ε h w hε hh)

end RectangleAsymptotics
end

-- ===== from sc/lean/Conjectures/RectangleBasel.lean =====
section
namespace RectangleEuler

/-- Identification of the convergent analytic constant with its exact value. -/
theorem basel_eq_pi_sq_div_six : basel = Real.pi ^ 2 / 6 := by
  have hs : HasSum (fun n : ℕ => (1 : ℝ) / ((n : ℝ) + 1) ^ 2) (Real.pi ^ 2 / 6) := by
    have h := (hasSum_nat_add_iff 1 (f := fun n : ℕ => (1 : ℝ) / (n : ℝ) ^ 2)
      (g := Real.pi ^ 2 / 6)).2
    simpa only [Nat.cast_add, Nat.cast_one] using h (by simpa using hasSum_zeta_two)
  exact hs.tsum_eq

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleLimitConstant.lean =====
section
namespace RectangleEuler

/-- The partition/rectangle leading constant in the notation of the note. -/
theorem twice_sqrt_basel : 2*Real.sqrt basel = Real.pi*Real.sqrt (2/3 : ℝ) := by
  have hs4 : Real.sqrt (4 : ℝ) = 2 := by
    calc
      Real.sqrt (4 : ℝ) = Real.sqrt ((2 : ℝ)^2) := by norm_num
      _ = 2 := Real.sqrt_sq (by norm_num)
  calc
    2*Real.sqrt basel = Real.sqrt 4*Real.sqrt (Real.pi^2/6) := by
      rw [basel_eq_pi_sq_div_six,hs4]
    _ = Real.sqrt (4*(Real.pi^2/6)) := (Real.sqrt_mul (by norm_num) _).symm
    _ = Real.sqrt (Real.pi^2*(2/3 : ℝ)) := by congr 1; ring
    _ = Real.pi*Real.sqrt (2/3 : ℝ) := by
      rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq Real.pi_pos.le]

end RectangleEuler
end

-- ===== from sc/lean/Conjectures/RectangleRealIntervals.lean =====
section
/-! A finite exact interval partition by integer lengths has integral
endpoints. This is the one-dimensional step in passing from arbitrary real
positions of rectangle tiles to the integer grid. -/

namespace RectanglePartitions

theorem interval_left_natural {ι : Type*} [DecidableEq ι]
    (I : Finset ι) (left : ι → ℝ) (length : ι → ℕ) (W : ℝ)
    (hpos : ∀ i ∈ I,0 < length i)
    (hbound : ∀ i ∈ I,0 ≤ left i ∧ left i+(length i : ℝ) ≤ W)
    (hcover : ∀ x : ℝ,0 < x → x < W →
      ∃ i ∈ I,left i ≤ x ∧ x ≤ left i+(length i : ℝ))
    (hdisjoint : ∀ i ∈ I,∀ j ∈ I,i ≠ j → ∀ x : ℝ,
      ¬ (left i < x ∧ x < left i+(length i : ℝ) ∧
        left j < x ∧ x < left j+(length j : ℝ))) :
    ∀ i ∈ I,∃ n : ℕ,left i=(n : ℝ) := by
  classical
  intro i hi
  by_contra hni
  let bad := I.filter (fun j => ¬ ∃ n : ℕ,left j=(n : ℝ))
  have hb : bad.Nonempty := ⟨i,Finset.mem_filter.mpr ⟨hi,hni⟩⟩
  obtain ⟨j,hj,hmin⟩ := Finset.exists_min_image bad left hb
  obtain ⟨hjI,hjn⟩ := Finset.mem_filter.mp hj
  have hx0 : 0 < left j := by
    by_contra hx
    have he : left j=0 := le_antisymm (le_of_not_gt hx) (hbound j hjI).1
    exact hjn ⟨0,by simpa using he⟩
  have hdj : (0 : ℝ) < length j := by exact_mod_cast hpos j hjI
  have hxW : left j < W := by linarith [(hbound j hjI).2]
  let previous : Finset ℝ := insert 0
    ((I.image (fun k => left k+(length k : ℝ))).filter (fun r => r < left j))
  have hpne : previous.Nonempty := ⟨0,Finset.mem_insert_self _ _⟩
  let m := previous.max' hpne
  have hm0 : 0 ≤ m := Finset.le_max' previous 0 (Finset.mem_insert_self _ _)
  have hmx : m < left j := by
    have hm := Finset.max'_mem previous hpne
    rcases Finset.mem_insert.mp hm with he|he
    · simpa only [m,he] using hx0
    · exact (Finset.mem_filter.mp he).2
  let z := (m+left j)/2
  have hz0 : 0 < z := by dsimp [z]; linarith
  have hzx : z < left j := by dsimp [z]; linarith
  have hmz : m < z := by dsimp [z]; linarith
  obtain ⟨k,hk,hkl,hkr⟩ := hcover z hz0 (hzx.trans hxW)
  have hkx : left k < left j := hkl.trans_lt hzx
  have hrge : left j ≤ left k+(length k : ℝ) := by
    by_contra hh
    have hrlt : left k+(length k : ℝ) < left j := lt_of_not_ge hh
    have hrmem : left k+(length k : ℝ) ∈ previous := by
      apply Finset.mem_insert_of_mem
      exact Finset.mem_filter.mpr ⟨Finset.mem_image.mpr ⟨k,hk,rfl⟩,hrlt⟩
    have hrle := Finset.le_max' previous _ hrmem
    linarith
  have hreq : left k+(length k : ℝ)=left j := by
    by_contra he
    have hrgt : left j < left k+(length k : ℝ) := lt_of_le_of_ne hrge (Ne.symm he)
    have hh : left j < min (left k+(length k : ℝ)) (left j+(length j : ℝ)) :=
      lt_min hrgt (by linarith)
    obtain ⟨x,hjx,hxr⟩ := exists_between hh
    have hkj : k ≠ j := by intro he; subst k; exact lt_irrefl _ hkx
    apply hdisjoint j hjI k hk hkj.symm x
    exact ⟨hjx,hxr.trans_le (min_le_right _ _),hkx.trans hjx,
      hxr.trans_le (min_le_left _ _)⟩
  have hkn : ∃ n : ℕ,left k=(n : ℝ) := by
    by_contra hn
    have hkb : k ∈ bad := Finset.mem_filter.mpr ⟨hk,hn⟩
    exact not_le_of_gt hkx (hmin k hkb)
  obtain ⟨n,hn⟩ := hkn
  apply hjn
  refine ⟨n+length k,?_⟩
  rw [Nat.cast_add,← hn]
  exact hreq.symm

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleRealTiles.lean =====
section
/-! Finite axis-parallel rectangle tilings at arbitrary real positions.
The side lengths are positive integers, and interiors are disjoint.
Horizontal and vertical slices force all positions to be integral. -/

namespace RectanglePartitions

structure RealRectangle where
  row : ℝ
  column : ℝ
  height : ℕ
  width : ℕ

def RealRectangle.closedAt (r : RealRectangle) (x y : ℝ) : Prop :=
  r.row ≤ x ∧ x ≤ r.row+(r.height : ℝ) ∧
    r.column ≤ y ∧ y ≤ r.column+(r.width : ℝ)

def RealRectangle.openAt (r : RealRectangle) (x y : ℝ) : Prop :=
  r.row < x ∧ x < r.row+(r.height : ℝ) ∧
    r.column < y ∧ y < r.column+(r.width : ℝ)

def RealRectangle.transpose (r : RealRectangle) : RealRectangle :=
  ⟨r.column,r.row,r.width,r.height⟩

def RealRectangle.blockType (r : RealRectangle) : BlockType :=
  canonicalBlock r.height r.width

/-- Coverage is required at every point in the interior of the board by
closed tiles. Tile boundaries may meet; tile interiors must be disjoint. -/
structure RealTiling (h w : ℕ) where
  Index : Type
  finiteIndex : Fintype Index
  rectangle : Index → RealRectangle
  positive : ∀ i,0 < (rectangle i).height ∧ 0 < (rectangle i).width
  bounds : ∀ i,0 ≤ (rectangle i).row ∧ 0 ≤ (rectangle i).column ∧
    (rectangle i).row+((rectangle i).height : ℝ) ≤ h ∧
    (rectangle i).column+((rectangle i).width : ℝ) ≤ w
  disjoint : ∀ i j,i ≠ j → ∀ x y : ℝ,
    ¬ ((rectangle i).openAt x y ∧ (rectangle j).openAt x y)
  cover : ∀ x y : ℝ,0 < x → x < h → 0 < y → y < w →
    ∃ i,(rectangle i).closedAt x y

attribute [instance] RealTiling.finiteIndex

noncomputable def RealTiling.blocks {h w : ℕ} (T : RealTiling h w) : Multiset BlockType :=
  (Finset.univ : Finset T.Index).val.map (fun i => (T.rectangle i).blockType)

def RealTiles (h w : ℕ) (blocks : Multiset BlockType) : Prop :=
  ∃ T : RealTiling h w,T.blocks=blocks

def RealTiling.transpose {h w : ℕ} (T : RealTiling h w) : RealTiling w h where
  Index := T.Index
  finiteIndex := T.finiteIndex
  rectangle := fun i => (T.rectangle i).transpose
  positive := fun i => ⟨(T.positive i).2,(T.positive i).1⟩
  bounds := fun i => ⟨(T.bounds i).2.1,(T.bounds i).1,(T.bounds i).2.2.2,(T.bounds i).2.2.1⟩
  disjoint := by
    intro i j hij x y hi
    apply T.disjoint i j hij y x
    rcases hi with ⟨⟨hix,hix',hiy,hiy'⟩,⟨hjx,hjx',hjy,hjy'⟩⟩
    exact ⟨⟨hiy,hiy',hix,hix'⟩,⟨hjy,hjy',hjx,hjx'⟩⟩
  cover := by
    intro x y hx hxw hy hyh
    obtain ⟨i,hiy,hiy',hix,hix'⟩ := T.cover y x hy hyh hx hxw
    exact ⟨i,hix,hix',hiy,hiy'⟩

theorem RealTiling.column_natural {h w : ℕ} (T : RealTiling h w) (i : T.Index) :
    ∃ n : ℕ,(T.rectangle i).column=(n : ℝ) := by
  classical
  let edges : Finset ℝ :=
    (Finset.univ.image (fun j : T.Index => (T.rectangle j).row)) ∪
      (Finset.univ.image (fun j : T.Index =>
        (T.rectangle j).row+((T.rectangle j).height : ℝ)))
  have hp : (0 : ℝ) < (T.rectangle i).height := by exact_mod_cast (T.positive i).1
  have hinf := Set.Ioo_infinite (show (T.rectangle i).row <
    (T.rectangle i).row+((T.rectangle i).height : ℝ) by linarith)
  obtain ⟨y,hy,hyedge⟩ := hinf.exists_notMem_finite edges.finite_toSet
  have hy0 : 0 < y := (T.bounds i).1.trans_lt hy.1
  have hyh : y < h := hy.2.trans_le (T.bounds i).2.2.1
  let active : Finset T.Index := Finset.univ.filter (fun j =>
    (T.rectangle j).row < y ∧ y < (T.rectangle j).row+((T.rectangle j).height : ℝ))
  have hi : i ∈ active := Finset.mem_filter.mpr ⟨Finset.mem_univ _,hy⟩
  apply interval_left_natural active (fun j => (T.rectangle j).column)
    (fun j => (T.rectangle j).width) (w : ℝ)
    (fun j hj => (T.positive j).2)
    (fun j hj => ⟨(T.bounds j).2.1,(T.bounds j).2.2.2⟩) ?_ ?_ i hi
  · intro x hx0 hxw
    obtain ⟨j,hjy,hjy',hjx,hjx'⟩ := T.cover y x hy0 hyh hx0 hxw
    have hne₁ : y ≠ (T.rectangle j).row := by
      intro he
      apply hyedge
      apply Finset.mem_union_left
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩
    have hne₂ : y ≠ (T.rectangle j).row+((T.rectangle j).height : ℝ) := by
      intro he
      apply hyedge
      apply Finset.mem_union_right
      exact Finset.mem_image.mpr ⟨j,Finset.mem_univ _,he.symm⟩
    refine ⟨j,Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_,?_⟩,hjx,hjx'⟩
    · exact lt_of_le_of_ne hjy hne₁.symm
    · exact lt_of_le_of_ne hjy' hne₂
  · intro j hj k hk hjk x hx
    have hjy := (Finset.mem_filter.mp hj).2
    have hky := (Finset.mem_filter.mp hk).2
    apply T.disjoint j k hjk y x
    exact ⟨⟨hjy.1,hjy.2,hx.1,hx.2.1⟩,⟨hky.1,hky.2,hx.2.2.1,hx.2.2.2⟩⟩

theorem RealTiling.row_natural {h w : ℕ} (T : RealTiling h w) (i : T.Index) :
    ∃ n : ℕ,(T.rectangle i).row=(n : ℝ) :=
  T.transpose.column_natural i

theorem RealTiling.positions_natural {h w : ℕ} (T : RealTiling h w) :
    ∀ i,∃ r c : ℕ,(T.rectangle i).row=(r : ℝ) ∧ (T.rectangle i).column=(c : ℝ) := by
  intro i
  obtain ⟨r,hr⟩ := T.row_natural i
  obtain ⟨c,hc⟩ := T.column_natural i
  exact ⟨r,c,hr,hc⟩

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleGridFamilies.lean =====
section
/-! Indexed families of grid rectangles and the half-cell representatives
used to compare continuous and discrete coverage. -/

namespace RectanglePartitions

theorem boxCells_nodup (x y h w : ℕ) : (boxCells x y h w).Nodup := by
  unfold boxCells
  apply Multiset.nodup_bind.mpr
  refine ⟨?_,?_⟩
  · intro i hi
    apply (Multiset.nodup_map_iff_of_injective ?_).mpr (Multiset.nodup_range w)
    intro j k he
    have hh := congrArg Prod.snd he
    dsimp at hh
    omega
  · apply Multiset.Nodup.pairwise ?_ (Multiset.nodup_range h)
    intro i hi j hj hij
    apply Multiset.disjoint_left.mpr
    intro p hp hq
    obtain ⟨u,hu,hup⟩ := Multiset.mem_map.mp hp
    obtain ⟨v,hv,hvp⟩ := Multiset.mem_map.mp hq
    have hh := congrArg Prod.fst (hup.trans hvp.symm)
    dsimp at hh
    exact hij (by omega)

theorem GridTiles.of_family {ι : Type*} [Fintype ι] (h w : ℕ)
    (r : ι → PlacedRectangle)
    (hpos : ∀ i,0 < (r i).height ∧ 0 < (r i).width)
    (hcover : ∀ p : Cell,p ∈ boxCells 0 0 h w ↔ ∃ i,p ∈ (r i).cells)
    (hunique : ∀ i j (p : Cell),p ∈ (r i).cells → p ∈ (r j).cells → i=j) :
    GridTiles h w ((Finset.univ : Finset ι).val.map (fun i => (r i).blockType)) := by
  classical
  refine ⟨(Finset.univ : Finset ι).val.map r,?_,?_,?_⟩
  · intro a ha
    obtain ⟨i,hi,rfl⟩ := Multiset.mem_map.mp ha
    exact hpos i
  · rw [Multiset.bind_map]
    have hn : ((Finset.univ : Finset ι).val.bind (fun i => (r i).cells)).Nodup := by
      apply Multiset.nodup_bind.mpr
      refine ⟨fun i hi => boxCells_nodup _ _ _ _,?_⟩
      apply Multiset.Nodup.pairwise ?_ (Finset.univ : Finset ι).nodup
      intro i hi j hj hij
      apply Multiset.disjoint_left.mpr
      intro p hp hq
      exact hij (hunique i j p hp hq)
    apply (Multiset.Nodup.ext hn (boxCells_nodup 0 0 h w)).mpr
    intro p
    simpa only [Multiset.mem_bind,Finset.mem_val,Finset.mem_univ,true_and] using (hcover p).symm
  · rw [Multiset.map_map]
    rfl

theorem nat_le_center_iff (a b : ℕ) : (a : ℝ) ≤ (b : ℝ)+1/2 ↔ a ≤ b := by
  constructor
  · intro hh
    by_contra hn
    have hab : b+1 ≤ a := by omega
    have hab' : (b : ℝ)+1 ≤ a := by exact_mod_cast hab
    linarith
  · intro hh
    have hh' : (a : ℝ) ≤ b := by exact_mod_cast hh
    linarith

theorem nat_lt_center_iff (a b : ℕ) : (a : ℝ) < (b : ℝ)+1/2 ↔ a ≤ b := by
  constructor
  · intro hh
    exact (nat_le_center_iff a b).mp hh.le
  · intro hh
    have hh' : (a : ℝ) ≤ b := by exact_mod_cast hh
    linarith

theorem center_le_nat_iff (a b : ℕ) : (a : ℝ)+1/2 ≤ (b : ℝ) ↔ a < b := by
  constructor
  · intro hh
    by_contra hn
    have hab : b ≤ a := by omega
    have hab' : (b : ℝ) ≤ a := by exact_mod_cast hab
    linarith
  · intro hh
    have hh' : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith

theorem center_lt_nat_iff (a b : ℕ) : (a : ℝ)+1/2 < (b : ℝ) ↔ a < b := by
  constructor
  · intro hh
    exact (center_le_nat_iff a b).mp hh.le
  · intro hh
    have hh' : (a : ℝ)+1 ≤ b := by exact_mod_cast (show a+1 ≤ b by omega)
    linarith

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleNaturalization.lean =====
section
/-! Every finite real-position integer-sided tiling gives an exact grid
tiling of the same unordered block multiset. -/

namespace RectanglePartitions

noncomputable def RealTiling.naturalRectangle {h w : ℕ} (T : RealTiling h w)
    (i : T.Index) : PlacedRectangle :=
  ⟨Classical.choose (T.row_natural i),Classical.choose (T.column_natural i),
    (T.rectangle i).height,(T.rectangle i).width⟩

theorem RealTiling.natural_row_cast {h w : ℕ} (T : RealTiling h w) (i : T.Index) :
    ((T.naturalRectangle i).row : ℝ)=(T.rectangle i).row :=
  (Classical.choose_spec (T.row_natural i)).symm

theorem RealTiling.natural_column_cast {h w : ℕ} (T : RealTiling h w) (i : T.Index) :
    ((T.naturalRectangle i).column : ℝ)=(T.rectangle i).column :=
  (Classical.choose_spec (T.column_natural i)).symm

theorem RealTiling.natural_bounds {h w : ℕ} (T : RealTiling h w) (i : T.Index) :
    (T.naturalRectangle i).row+(T.naturalRectangle i).height ≤ h ∧
      (T.naturalRectangle i).column+(T.naturalRectangle i).width ≤ w := by
  constructor
  · have hh : ((T.naturalRectangle i).row : ℝ)+((T.naturalRectangle i).height : ℝ) ≤ h := by
      rw [T.natural_row_cast]
      exact (T.bounds i).2.2.1
    exact_mod_cast hh
  · have hh : ((T.naturalRectangle i).column : ℝ)+((T.naturalRectangle i).width : ℝ) ≤ w := by
      rw [T.natural_column_cast]
      exact (T.bounds i).2.2.2
    exact_mod_cast hh

theorem RealTiling.natural_cells_iff_closed {h w : ℕ} (T : RealTiling h w)
    (i : T.Index) (p : Cell) :
    p ∈ (T.naturalRectangle i).cells ↔
      (T.rectangle i).closedAt ((p.1 : ℝ)+1/2) ((p.2 : ℝ)+1/2) := by
  rw [PlacedRectangle.cells,mem_boxCells]
  unfold RealRectangle.closedAt
  rw [← T.natural_row_cast i,← T.natural_column_cast i]
  rw [← Nat.cast_add,← Nat.cast_add]
  change _ ↔ ((T.naturalRectangle i).row : ℝ) ≤ (p.1 : ℝ)+1/2 ∧
    (p.1 : ℝ)+1/2 ≤ ((T.naturalRectangle i).row+(T.naturalRectangle i).height : ℕ) ∧
    ((T.naturalRectangle i).column : ℝ) ≤ (p.2 : ℝ)+1/2 ∧
    (p.2 : ℝ)+1/2 ≤ ((T.naturalRectangle i).column+(T.naturalRectangle i).width : ℕ)
  simp only [nat_le_center_iff,center_le_nat_iff]

theorem RealTiling.natural_cells_iff_open {h w : ℕ} (T : RealTiling h w)
    (i : T.Index) (p : Cell) :
    p ∈ (T.naturalRectangle i).cells ↔
      (T.rectangle i).openAt ((p.1 : ℝ)+1/2) ((p.2 : ℝ)+1/2) := by
  rw [PlacedRectangle.cells,mem_boxCells]
  unfold RealRectangle.openAt
  rw [← T.natural_row_cast i,← T.natural_column_cast i]
  rw [← Nat.cast_add,← Nat.cast_add]
  change _ ↔ ((T.naturalRectangle i).row : ℝ) < (p.1 : ℝ)+1/2 ∧
    (p.1 : ℝ)+1/2 < ((T.naturalRectangle i).row+(T.naturalRectangle i).height : ℕ) ∧
    ((T.naturalRectangle i).column : ℝ) < (p.2 : ℝ)+1/2 ∧
    (p.2 : ℝ)+1/2 < ((T.naturalRectangle i).column+(T.naturalRectangle i).width : ℕ)
  simp only [nat_lt_center_iff,center_lt_nat_iff]

theorem RealTiling.gridTiles {h w : ℕ} (T : RealTiling h w) : GridTiles h w T.blocks := by
  apply GridTiles.of_family h w T.naturalRectangle (fun i => T.positive i)
  · intro p
    constructor
    · intro hp
      have hp' := (mem_boxCells 0 0 h w p).mp hp
      simp only [Nat.zero_add,Nat.zero_le,true_and] at hp'
      have hx0 : (0 : ℝ) < (p.1 : ℝ)+1/2 := by positivity
      have hy0 : (0 : ℝ) < (p.2 : ℝ)+1/2 := by positivity
      have hxh := (center_lt_nat_iff p.1 h).mpr hp'.1
      have hyw := (center_lt_nat_iff p.2 w).mpr hp'.2
      obtain ⟨i,hi⟩ := T.cover _ _ hx0 hxh hy0 hyw
      exact ⟨i,(T.natural_cells_iff_closed i p).mpr hi⟩
    · rintro ⟨i,hi⟩
      have hi' := (mem_boxCells _ _ _ _ p).mp hi
      have hb := T.natural_bounds i
      apply (mem_boxCells 0 0 h w p).mpr
      omega
  · intro i j p hi hj
    by_contra hij
    exact T.disjoint i j hij _ _
      ⟨(T.natural_cells_iff_open i p).mp hi,(T.natural_cells_iff_open j p).mp hj⟩

theorem RealTiles.gridTiles {h w : ℕ} {blocks : Multiset BlockType}
    (ht : RealTiles h w blocks) : GridTiles h w blocks := by
  obtain ⟨T,rfl⟩ := ht
  exact T.gridTiles

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleContinuous.lean =====
section
/-! Integer-grid tilings and arbitrary real-position integer-sided tilings
have exactly the same block multisets. -/

namespace RectanglePartitions

def PlacedRectangle.toReal (r : PlacedRectangle) : RealRectangle :=
  ⟨r.row,r.column,r.height,r.width⟩

noncomputable def RealTiling.of_grid_family {ι : Type} [Fintype ι] (h w : ℕ)
    (r : ι → PlacedRectangle)
    (hpos : ∀ i,0 < (r i).height ∧ 0 < (r i).width)
    (hbound : ∀ i,(r i).row+(r i).height ≤ h ∧ (r i).column+(r i).width ≤ w)
    (hcover : ∀ p : Cell,p ∈ boxCells 0 0 h w ↔ ∃ i,p ∈ (r i).cells)
    (hunique : ∀ i j (p : Cell),p ∈ (r i).cells → p ∈ (r j).cells → i=j) : RealTiling h w where
  Index := ι
  finiteIndex := inferInstance
  rectangle := fun i => (r i).toReal
  positive := hpos
  bounds := by
    intro i
    dsimp only [PlacedRectangle.toReal]
    refine ⟨by positivity,by positivity,?_,?_⟩
    · have hh := (hbound i).1
      exact_mod_cast hh
    · have hh := (hbound i).2
      exact_mod_cast hh
  disjoint := by
    intro i j hij x y hi
    rcases hi with ⟨⟨hix,hix',hiy,hiy'⟩,⟨hjx,hjx',hjy,hjy'⟩⟩
    change ((r i).row : ℝ) < x at hix
    change ((r i).column : ℝ) < y at hiy
    have hx0 : 0 ≤ x := (Nat.cast_nonneg (r i).row).trans hix.le
    have hy0 : 0 ≤ y := (Nat.cast_nonneg (r i).column).trans hiy.le
    let p : Cell := (⌊x⌋₊,⌊y⌋₊)
    have hcell (k : ι) (hx : ((r k).row : ℝ) < x)
        (hx' : x < ((r k).row : ℝ)+((r k).height : ℝ))
        (hy : ((r k).column : ℝ) < y)
        (hy' : y < ((r k).column : ℝ)+((r k).width : ℝ)) : p ∈ (r k).cells := by
      apply (mem_boxCells _ _ _ _ p).mpr
      refine ⟨Nat.le_floor hx.le,?_,Nat.le_floor hy.le,?_⟩
      · apply (Nat.floor_lt hx0).mpr
        simpa only [Nat.cast_add] using hx'
      · apply (Nat.floor_lt hy0).mpr
        simpa only [Nat.cast_add] using hy'
    exact hij (hunique i j p (hcell i hix hix' hiy hiy') (hcell j hjx hjx' hjy hjy'))
  cover := by
    intro x y hx0 hxh hy0 hyw
    let p : Cell := (⌊x⌋₊,⌊y⌋₊)
    have hp : p ∈ boxCells 0 0 h w := by
      apply (mem_boxCells 0 0 h w p).mpr
      exact ⟨Nat.zero_le _,by simpa using (Nat.floor_lt hx0.le).mpr hxh,
        Nat.zero_le _,by simpa using (Nat.floor_lt hy0.le).mpr hyw⟩
    obtain ⟨i,hi⟩ := (hcover p).mp hp
    obtain ⟨hix,hix',hiy,hiy'⟩ := (mem_boxCells _ _ _ _ p).mp hi
    refine ⟨i,?_,?_,?_,?_⟩
    · exact (Nat.cast_le.mpr hix).trans (Nat.floor_le hx0.le)
    · have hh := Nat.lt_of_floor_lt hix'
      simpa only [Nat.cast_add,PlacedRectangle.toReal] using hh.le
    · exact (Nat.cast_le.mpr hiy).trans (Nat.floor_le hy0.le)
    · have hh := Nat.lt_of_floor_lt hiy'
      simpa only [Nat.cast_add,PlacedRectangle.toReal] using hh.le

theorem placed_corner_mem (r : PlacedRectangle) (hp : 0 < r.height ∧ 0 < r.width) :
    (r.row,r.column) ∈ r.cells := by
  apply (mem_boxCells _ _ _ _ _).mpr
  dsimp
  omega

theorem grid_placed_bounds (h w : ℕ) (placed : Multiset PlacedRectangle)
    (hpos : ∀ r ∈ placed,0 < r.height ∧ 0 < r.width)
    (hcover : placed.bind PlacedRectangle.cells=boxCells 0 0 h w) :
    ∀ r ∈ placed,r.row+r.height ≤ h ∧ r.column+r.width ≤ w := by
  intro r hr
  have hp := hpos r hr
  have hm : (r.row+r.height-1,r.column+r.width-1) ∈ r.cells := by
    apply (mem_boxCells _ _ _ _ _).mpr
    dsimp
    omega
  have hh := Multiset.mem_bind.mpr ⟨r,hr,hm⟩
  rw [hcover,mem_boxCells] at hh
  dsimp at hh
  omega

theorem GridTiles.realTiles {h w : ℕ} {blocks : Multiset BlockType}
    (ht : GridTiles h w blocks) : RealTiles h w blocks := by
  classical
  obtain ⟨placed,hpos,hcover,htypes⟩ := ht
  have hnode : (placed.bind PlacedRectangle.cells).Nodup := by
    rw [hcover]
    exact boxCells_nodup 0 0 h w
  have hpairs := (Multiset.nodup_bind.mp hnode).2
  have hplaced : placed.Nodup := by
    obtain ⟨l,hl,hpairl⟩ := hpairs
    apply Multiset.nodup_iff_pairwise.mpr
    refine ⟨l,hl,hpairl.imp_of_mem ?_⟩
    intro a b ha hb hd he
    subst b
    have ham : a ∈ placed := by rw [hl]; exact ha
    have hc := placed_corner_mem a (hpos a ham)
    exact Multiset.disjoint_left.mp hd hc hc
  let I := placed.toFinset
  have hm (i : I) : i.val ∈ placed := Multiset.mem_toFinset.mp i.property
  have hc : ∀ p : Cell,p ∈ boxCells 0 0 h w ↔ ∃ i : I,p ∈ i.val.cells := by
    intro p
    rw [← hcover,Multiset.mem_bind]
    constructor
    · rintro ⟨r,hr,hp⟩
      exact ⟨⟨r,Multiset.mem_toFinset.mpr hr⟩,hp⟩
    · rintro ⟨i,hi⟩
      exact ⟨i.val,hm i,hi⟩
  have hu : ∀ i j : I,∀ p : Cell,p ∈ i.val.cells → p ∈ j.val.cells → i=j := by
    intro i j p hi hj
    apply Subtype.ext
    by_contra hne
    have hd : Disjoint i.val.cells j.val.cells := hpairs.forall (hm i) (hm j) hne
    exact Multiset.disjoint_left.mp hd hi hj
  let T := RealTiling.of_grid_family h w (fun i : I => i.val)
    (fun i => hpos i.val (hm i))
    (fun i => grid_placed_bounds h w placed hpos hcover i.val (hm i)) hc hu
  have hmap : ((Finset.univ : Finset I).val.map (fun i : I => i.val))=placed := by
    change placed.toFinset.val.attach.map Subtype.val=placed
    rw [Multiset.attach_map_val]
    exact hplaced.dedup
  refine ⟨T,?_⟩
  change (Finset.univ : Finset I).val.map (fun i : I => i.val.blockType)=blocks
  calc
    _ = ((Finset.univ : Finset I).val.map (fun i : I => i.val)).map
        PlacedRectangle.blockType := by rw [Multiset.map_map]; rfl
    _ = blocks := by rw [hmap,htypes]

theorem realTiles_iff_gridTiles (h w : ℕ) (blocks : Multiset BlockType) :
    RealTiles h w blocks ↔ GridTiles h w blocks :=
  ⟨RealTiles.gridTiles,GridTiles.realTiles⟩

noncomputable def realRectangleMultisets (h w : ℕ) : Finset (Multiset BlockType) := by
  classical
  exact (blockCandidates (h*w)).filter (RealTiles h w)

noncomputable def realRectangleCount (h w : ℕ) : ℕ := (realRectangleMultisets h w).card

theorem realRectangleMultisets_eq (h w : ℕ) : realRectangleMultisets h w=rectangleMultisets h w := by
  classical
  apply Finset.filter_congr
  intro blocks hb
  exact realTiles_iff_gridTiles h w blocks

theorem realRectangleCount_eq (h w : ℕ) : realRectangleCount h w=rectangleCount h w := by
  unfold realRectangleCount rectangleCount
  rw [realRectangleMultisets_eq]

end RectanglePartitions
end

-- ===== from sc/lean/Conjectures/RectangleAsymptotic.lean =====
section
/-! The growing-rectangle logarithmic asymptotic, uniform over every width
at least the height. The count permits arbitrary real tile positions and
identifies rotations and arrangements of the same block multiset. -/

namespace RectangleAsymptotics

open Filter
open scoped Topology

theorem uniform_lower {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ h : ℕ in atTop,∀ w : ℕ,h ≤ w →
      (2*Real.sqrt RectangleEuler.basel-ε)*scale h w ≤
        Real.log (RectanglePartitions.rectangleCount h w : ℝ) :=
  uniform_lower_of_reservations uniform_reservation_estimates hε

theorem grid_log_asymptotic :
    Tendsto (fun p : ℕ × ℕ =>
      Real.log (RectanglePartitions.rectangleCount p.1 p.2 : ℝ)/scale p.1 p.2)
      RectangleUniform.regime (𝓝 (Real.pi*Real.sqrt (2/3 : ℝ))) := by
  rw [←RectangleEuler.twice_sqrt_basel]
  apply RectangleUniform.ratio_tendsto
    (fun p : ℕ × ℕ => Real.log (RectanglePartitions.rectangleCount p.1 p.2 : ℝ))
    (fun p => scale p.1 p.2) (2*Real.sqrt RectangleEuler.basel)
  · filter_upwards [RectangleUniform.fst_tendsto.eventually (eventually_ge_atTop 2),
      RectangleUniform.ordered_eventually] with p hp hw
    exact scale_pos hp hw
  · intro ε hε
    exact (RectangleUniform.eventually_regime_iff _).2 (uniform_lower hε)
  · intro ε hε
    exact (RectangleUniform.eventually_regime_iff _).2 (uniform_upper hε)

/-- The theorem for finite tilings with arbitrary real positions. -/
theorem rectangle_log_asymptotic :
    Tendsto (fun p : ℕ × ℕ =>
      Real.log (RectanglePartitions.realRectangleCount p.1 p.2 : ℝ)/scale p.1 p.2)
      RectangleUniform.regime (𝓝 (Real.pi*Real.sqrt (2/3 : ℝ))) := by
  simpa only [RectanglePartitions.realRectangleCount_eq] using grid_log_asymptotic

/-- One height threshold works for all larger heights and every width w >= h. -/
theorem uniform_log_asymptotic {ε : ℝ} (hε : 0 < ε) :
    ∃ H : ℕ,2 ≤ H ∧ ∀ h : ℕ,H ≤ h → ∀ w : ℕ,h ≤ w →
      |Real.log (RectanglePartitions.realRectangleCount h w : ℝ)/scale h w -
        Real.pi*Real.sqrt (2/3 : ℝ)| < ε := by
  have he := (Metric.tendsto_nhds.mp rectangle_log_asymptotic) ε hε
  simp only [Real.dist_eq] at he
  have hh := (RectangleUniform.eventually_regime_iff _).1 he
  obtain ⟨H,hH⟩ := eventually_atTop.mp hh
  refine ⟨max H 2,le_max_right _ _,?_⟩
  intro h hh w hw
  exact hH h ((le_max_left _ _).trans hh) w hw

/-- Every sequence or filtered family of growing shorter sides has the same limit. -/
theorem rectangle_log_asymptotic_along {ι : Type*} {l : Filter ι}
    (h w : ι → ℕ) (hh : Tendsto h l atTop) (hw : ∀ᶠ x in l,h x ≤ w x) :
    Tendsto (fun x => Real.log (RectanglePartitions.realRectangleCount (h x) (w x) : ℝ)/
      scale (h x) (w x)) l (𝓝 (Real.pi*Real.sqrt (2/3 : ℝ))) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨H,_hH,hbound⟩ := uniform_log_asymptotic hε
  filter_upwards [hh.eventually (eventually_ge_atTop H),hw] with x hx horder
  simpa only [Real.dist_eq] using hbound (h x) hx (w x) horder

end RectangleAsymptotics
end

open Prove2MeGrowingRectanglePartitions

open scoped BigOperators


/-! ## Bridge to the Prove2Me statement (new in this port) -/

namespace RectangleBridge

open RectanglePartitions

theorem hasTiling_realTiles {h w : ℕ} {P : Multiset (ℕ × ℕ)}
    (hT : Prove2MeGrowingRectanglePartitions.HasTiling h w P) : RealTiles h w P := by
  obtain ⟨m, B, hpos, hdisj, hunion, hP⟩ := hT
  let r : Fin m → RealRectangle := fun i => ⟨(B i).x, (B i).y, (B i).height, (B i).width⟩
  have hsub : ∀ i, Prove2MeGrowingRectanglePartitions.closed (B i) ⊆
      Set.Icc (0 : ℝ) (h : ℝ) ×ˢ Set.Icc (0 : ℝ) (w : ℝ) := by
    intro i
    rw [← hunion]
    exact Set.subset_iUnion (fun i => Prove2MeGrowingRectanglePartitions.closed (B i)) i
  refine ⟨RealTiling.mk (Fin m) inferInstance r hpos ?_ ?_ ?_, ?_⟩
  · intro i
    have hh : (0 : ℝ) ≤ ((B i).height : ℝ) := Nat.cast_nonneg _
    have hw : (0 : ℝ) ≤ ((B i).width : ℝ) := Nat.cast_nonneg _
    have c1 := hsub i (show ((B i).x, (B i).y) ∈ Prove2MeGrowingRectanglePartitions.closed (B i)
      from ⟨⟨le_rfl, by linarith⟩, ⟨le_rfl, by linarith⟩⟩)
    have c2 := hsub i (show ((B i).x + (B i).height, (B i).y + (B i).width) ∈
      Prove2MeGrowingRectanglePartitions.closed (B i)
      from ⟨⟨by linarith, le_rfl⟩, ⟨by linarith, le_rfl⟩⟩)
    exact ⟨c1.1.1, c1.2.1, c2.1.2, c2.2.2⟩
  · intro i j hij x y ⟨hi, hj⟩
    exact Set.disjoint_left.mp (hdisj i j hij)
      (show (x, y) ∈ Prove2MeGrowingRectanglePartitions.inside (B i) from
        ⟨⟨hi.1, hi.2.1⟩, ⟨hi.2.2.1, hi.2.2.2⟩⟩)
      (show (x, y) ∈ Prove2MeGrowingRectanglePartitions.inside (B j) from
        ⟨⟨hj.1, hj.2.1⟩, ⟨hj.2.2.1, hj.2.2.2⟩⟩)
  · intro x y hx0 hxh hy0 hyw
    have hm : (x, y) ∈ ⋃ i, Prove2MeGrowingRectanglePartitions.closed (B i) := by
      rw [hunion]; exact ⟨⟨hx0.le, hxh.le⟩, ⟨hy0.le, hyw.le⟩⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hm
    exact ⟨i, hi.1.1, hi.1.2, hi.2.1, hi.2.2⟩
  · rw [← hP]
    change (Finset.univ : Finset (Fin m)).val.map (fun i => (r i).blockType) = _
    rw [Fin.univ_val_map]
    rfl

theorem realTiles_hasTiling {h w : ℕ} (hh : 0 < h) (hw : 0 < w) {P : Multiset (ℕ × ℕ)}
    (hT : RealTiles h w P) : Prove2MeGrowingRectanglePartitions.HasTiling h w P := by
  obtain ⟨T, hTb⟩ := hT
  let e := Fintype.equivFin T.Index
  let B : Fin (Fintype.card T.Index) → Prove2MeGrowingRectanglePartitions.Block := fun k =>
    ⟨(T.rectangle (e.symm k)).row, (T.rectangle (e.symm k)).column,
      (T.rectangle (e.symm k)).height, (T.rectangle (e.symm k)).width⟩
  refine ⟨Fintype.card T.Index, B, fun k => T.positive _, ?_, ?_, ?_⟩
  · intro i j hij
    rw [Set.disjoint_left]
    rintro ⟨x, y⟩ ⟨⟨hx1, hx2⟩, ⟨hy1, hy2⟩⟩ ⟨⟨hx1', hx2'⟩, ⟨hy1', hy2'⟩⟩
    exact T.disjoint (e.symm i) (e.symm j) (fun he => hij (e.symm.injective he)) x y
      ⟨⟨hx1, hx2, hy1, hy2⟩, ⟨hx1', hx2', hy1', hy2'⟩⟩
  · apply Set.Subset.antisymm
    · intro p hp
      obtain ⟨k, hk⟩ := Set.mem_iUnion.mp hp
      obtain ⟨b1, b2, b3, b4⟩ := T.bounds (e.symm k)
      have hh0 : (0 : ℝ) ≤ ((T.rectangle (e.symm k)).height : ℝ) := Nat.cast_nonneg _
      have hw0 : (0 : ℝ) ≤ ((T.rectangle (e.symm k)).width : ℝ) := Nat.cast_nonneg _
      obtain ⟨⟨c1, c2⟩, ⟨c3, c4⟩⟩ := hk
      exact ⟨⟨by simp only [B] at c1; linarith, by simp only [B] at c2; linarith⟩,
        ⟨by simp only [B] at c3; linarith, by simp only [B] at c4; linarith⟩⟩
    · have hclosed : IsClosed (⋃ k, Prove2MeGrowingRectanglePartitions.closed (B k)) :=
        isClosed_iUnion_of_finite fun k => isClosed_Icc.prod isClosed_Icc
      have hopen : Set.Ioo (0 : ℝ) (h : ℝ) ×ˢ Set.Ioo (0 : ℝ) (w : ℝ) ⊆
          ⋃ k, Prove2MeGrowingRectanglePartitions.closed (B k) := by
        rintro ⟨x, y⟩ ⟨⟨hx0, hxh⟩, ⟨hy0, hyw⟩⟩
        obtain ⟨i, hi⟩ := T.cover x y hx0 hxh hy0 hyw
        refine Set.mem_iUnion.mpr ⟨e i, ?_⟩
        simp only [B, Equiv.symm_apply_apply]
        exact ⟨⟨hi.1, hi.2.1⟩, ⟨hi.2.2.1, hi.2.2.2⟩⟩
      have hcl := closure_minimal hopen hclosed
      rw [closure_prod_eq, closure_Ioo (by exact_mod_cast hh.ne),
        closure_Ioo (by exact_mod_cast hw.ne)] at hcl
      exact hcl
  · rw [← hTb]
    change _ = (Finset.univ : Finset T.Index).val.map (fun i => (T.rectangle i).blockType)
    rw [← Fin.univ_val_map]
    have huniv : (Finset.univ : Finset T.Index).val =
        (Finset.univ : Finset (Fin (Fintype.card T.Index))).val.map e.symm := by
      have h1 := congrArg Finset.val (Finset.map_univ_equiv e.symm)
      rw [Finset.map_val] at h1
      exact h1.symm
    rw [huniv, Multiset.map_map]
    rfl

theorem count_eq (h w : ℕ) (hh : 0 < h) (hw : 0 < w) :
    Prove2MeGrowingRectanglePartitions.rectangleCount h w = realRectangleCount h w := by
  classical
  unfold Prove2MeGrowingRectanglePartitions.rectangleCount realRectangleCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext P
  simp only [Set.mem_setOf_eq, Finset.mem_coe, realRectangleMultisets, Finset.mem_filter]
  constructor
  · intro hT
    have hR := hasTiling_realTiles hT
    have hG := (realTiles_iff_gridTiles h w P).mp hR
    exact ⟨mem_blockCandidates _ _ hG.blocks_positive hG.area, hR⟩
  · rintro ⟨_, hR⟩
    exact realTiles_hasTiling hh hw hR

theorem scale_eq (h w : ℕ) :
    Prove2MeGrowingRectanglePartitions.scale h w = RectangleAsymptotics.scale h w := by
  simp only [Prove2MeGrowingRectanglePartitions.scale, RectangleAsymptotics.scale,
    RectangleAsymptotics.U, RectangleAsymptotics.area, Nat.cast_mul]
  try norm_num

end RectangleBridge

theorem solution :
    ∀ ε : ℝ, 0 < ε → ∃ H : ℕ, 2 ≤ H ∧ ∀ h w : ℕ, H ≤ h → h ≤ w →
      |Real.log (rectangleCount h w : ℝ) / scale h w -
        Real.pi*Real.sqrt (2/3)| < ε := by
  intro ε hε
  obtain ⟨H, hH2, hb⟩ := RectangleAsymptotics.uniform_log_asymptotic hε
  refine ⟨H, hH2, fun h w hh hw => ?_⟩
  rw [RectangleBridge.count_eq h w (by omega) (by omega), RectangleBridge.scale_eq]
  exact hb h hh w hw
