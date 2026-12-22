import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cyclic additive Steiner 2-(511,7,1) design

Contributed by NHLOCAL with OpenAI ChatGPT (GPT-6.2) in
https://github.com/1337isnot1337/solved-conjectures/issues/997.
Port of DesignTables.lean, CyclicIncidence.lean, BinaryCoordinates.lean, Steiner511.lean to Lean 4.35.
-/

namespace NHLocal

namespace Steiner511
abbrev Pt := ZMod 511
abbrev Row := Fin 13
abbrev Col := Fin 7

def baseData : Array (Array ℕ) := #[#[0, 8, 439, 187, 462, 230, 60], #[0, 16, 367, 374, 413, 460, 120], #[0, 32, 223, 237, 315, 409, 240], #[0, 64, 446, 474, 119, 307, 480], #[0, 128, 381, 437, 238, 103, 449], #[0, 256, 251, 363, 476, 206, 387], #[0, 1, 502, 215, 441, 412, 263], #[0, 2, 493, 430, 371, 313, 15], #[0, 4, 475, 349, 231, 115, 30], #[0, 76, 97, 265, 318, 500, 423], #[0, 152, 194, 19, 125, 489, 335], #[0, 304, 388, 38, 250, 467, 159], #[0, 73, 146, 219, 292, 365, 438]]
def entry (i : Row) (j : Col) : Pt := ((baseData[i.val]!)[j.val]! : ℕ)
def ownerData : Array ℕ := #[0, 42, 49, 17, 56, 37, 24, 9, 0, 44, 44, 68, 31, 50, 16, 49, 7, 16, 51, 70, 51, 64, 75, 2, 38, 33, 57, 74, 23, 47, 56, 27, 14, 51, 23, 39, 58, 24, 77, 10, 58, 75, 71, 3, 82, 40, 9, 11, 45, 4, 40, 12, 1, 66, 81, 22, 30, 4, 54, 53, 0, 46, 34, 52, 21, 23, 58, 12, 30, 74, 46, 46, 2, 84, 31, 20, 63, 69, 17, 79, 2, 52, 82, 52, 78, 62, 10, 68, 69, 41, 47, 83, 16, 9, 18, 27, 52, 63, 11, 47, 47, 24, 19, 28, 8, 67, 73, 36, 68, 4, 29, 57, 37, 38, 11, 56, 61, 54, 60, 21, 7, 80, 53, 79, 41, 70, 59, 6, 28, 23, 30, 36, 2, 73, 19, 33, 37, 10, 81, 26, 53, 72, 53, 32, 9, 83, 84, 75, 38, 48, 27, 58, 70, 10, 76, 53, 24, 40, 66, 77, 9, 79, 59, 78, 69, 34, 59, 26, 65, 20, 6, 12, 17, 26, 75, 73, 76, 31, 48, 1, 54, 40, 67, 71, 23, 69, 16, 0, 25, 64, 34, 15, 59, 67, 70, 76, 18, 45, 54, 32, 54, 62, 31, 82, 26, 15, 35, 78, 15, 5, 74, 32, 80, 54, 43, 42, 75, 81, 11, 84, 36, 65, 1, 14, 44, 37, 45, 57, 18, 83, 0, 56, 5, 30, 61, 66, 4, 14, 28, 48, 14, 39, 64, 22, 60, 78, 66, 13, 48, 48, 77, 35, 3, 29, 13, 36, 35, 10, 30, 2, 37, 81, 43, 42, 9, 63, 80, 58, 26, 67, 40, 20, 44, 32, 17, 3, 68, 59, 33, 4, 60, 5, 79, 15, 60, 46, 39, 45, 16, 5, 67, 39, 84, 13, 82, 72, 45, 45, 55, 81, 34, 76, 2, 20, 77, 40, 17, 21, 83, 29, 60, 50, 31, 49, 47, 14, 73, 72, 63, 62, 16, 29, 66, 26, 3, 19, 65, 25, 76, 68, 41, 51, 3, 46, 33, 70, 72, 71, 27, 19, 13, 5, 19, 66, 24, 57, 33, 64, 82, 56, 80, 8, 83, 69, 38, 25, 55, 75, 8, 71, 61, 25, 47, 35, 74, 84, 78, 7, 30, 50, 76, 49, 23, 79, 7, 41, 32, 15, 71, 6, 41, 28, 22, 29, 3, 58, 74, 35, 77, 51, 83, 13, 25, 59, 52, 60, 61, 8, 39, 38, 61, 32, 6, 65, 38, 74, 69, 13, 33, 14, 22, 43, 42, 7, 65, 55, 22, 19, 12, 18, 81, 44, 39, 63, 64, 12, 61, 79, 50, 80, 49, 1, 82, 18, 68, 64, 18, 28, 84, 0, 43, 42, 72, 34, 8, 62, 21, 22, 51, 28, 44, 6, 52, 53, 1, 31, 25, 78, 67, 6, 7, 36, 0, 48, 12, 11, 37, 77, 5, 72, 73, 57, 11, 80, 21, 56, 35, 27, 55, 15, 21, 62, 46, 24, 71, 62, 29, 41, 4, 70, 65, 50, 73, 49, 20, 8, 55, 17, 55, 34, 63, 43, 42, 1, 10, 27, 36, 57, 20, 50, 43]
def owner (d : Pt) : Row × Col := let c := ownerData[d.val]!; (⟨(c/7)%13, Nat.mod_lt _ (by decide)⟩, ⟨c%7, Nat.mod_lt _ (by decide)⟩)
def binaryLabels : Array ℕ := #[1, 2, 4, 8, 16, 32, 64, 128, 256, 17, 34, 68, 136, 272, 49, 98, 196, 392, 257, 19, 38, 76, 152, 304, 113, 226, 452, 409, 291, 87, 174, 348, 169, 338, 181, 362, 197, 394, 261, 27, 54, 108, 216, 432, 369, 243, 486, 477, 427, 327, 159, 318, 109, 218, 436, 377, 227, 454, 413, 299, 71, 142, 284, 41, 82, 164, 328, 129, 258, 21, 42, 84, 168, 336, 177, 354, 213, 426, 325, 155, 310, 125, 250, 500, 505, 483, 471, 447, 367, 207, 414, 301, 75, 150, 300, 73, 146, 292, 89, 178, 356, 217, 434, 373, 251, 502, 509, 491, 455, 415, 303, 79, 158, 316, 105, 210, 420, 345, 163, 326, 157, 314, 101, 202, 404, 313, 99, 198, 396, 265, 3, 6, 12, 24, 48, 96, 192, 384, 273, 51, 102, 204, 408, 289, 83, 166, 332, 137, 274, 53, 106, 212, 424, 321, 147, 294, 93, 186, 372, 249, 498, 501, 507, 487, 479, 431, 335, 143, 286, 45, 90, 180, 360, 193, 386, 277, 59, 118, 236, 472, 417, 339, 183, 366, 205, 410, 293, 91, 182, 364, 201, 402, 309, 123, 246, 492, 457, 387, 279, 63, 126, 252, 504, 481, 467, 439, 383, 239, 478, 429, 331, 135, 270, 13, 26, 52, 104, 208, 416, 337, 179, 358, 221, 442, 357, 219, 438, 381, 235, 470, 445, 363, 199, 398, 269, 11, 22, 44, 88, 176, 352, 209, 418, 341, 187, 374, 253, 506, 485, 475, 423, 351, 175, 350, 173, 346, 165, 330, 133, 266, 5, 10, 20, 40, 80, 160, 320, 145, 290, 85, 170, 340, 185, 370, 245, 490, 453, 411, 295, 95, 190, 380, 233, 466, 437, 379, 231, 462, 397, 267, 7, 14, 28, 56, 112, 224, 448, 401, 307, 119, 238, 476, 425, 323, 151, 302, 77, 154, 308, 121, 242, 484, 473, 419, 343, 191, 382, 237, 474, 421, 347, 167, 334, 141, 282, 37, 74, 148, 296, 65, 130, 260, 25, 50, 100, 200, 400, 305, 115, 230, 460, 393, 259, 23, 46, 92, 184, 368, 241, 482, 469, 443, 359, 223, 446, 365, 203, 406, 317, 107, 214, 428, 329, 131, 262, 29, 58, 116, 232, 464, 433, 371, 247, 494, 461, 395, 263, 31, 62, 124, 248, 496, 497, 499, 503, 511, 495, 463, 399, 271, 15, 30, 60, 120, 240, 480, 465, 435, 375, 255, 510, 493, 459, 391, 287, 47, 94, 188, 376, 225, 450, 405, 315, 103, 206, 412, 297, 67, 134, 268, 9, 18, 36, 72, 144, 288, 81, 162, 324, 153, 306, 117, 234, 468, 441, 355, 215, 430, 333, 139, 278, 61, 122, 244, 488, 449, 403, 311, 127, 254, 508, 489, 451, 407, 319, 111, 222, 444, 361, 195, 390, 285, 43, 86, 172, 344, 161, 322, 149, 298, 69, 138, 276, 57, 114, 228, 456, 385, 275, 55, 110, 220, 440, 353, 211, 422, 349, 171, 342, 189, 378, 229, 458, 389, 283, 39, 78, 156, 312, 97, 194, 388, 281, 35, 70, 140, 280, 33, 66, 132, 264]
def bits (x : Pt) : ℕ := binaryLabels[x.val]!
def label (x : Pt) (c : Fin 9) : ZMod 2 := if (bits x).testBit c.val then 1 else 0

end Steiner511

namespace Steiner511
set_option maxRecDepth 100000
set_option maxHeartbeats 0

/-- The 7-element translate with offset t of base block i. -/
def block (i : Row) (t : Pt) : Finset Pt :=
  Finset.univ.image (fun c : Col => t + entry i c)

def Blocks (S : Finset Pt) : Prop := ∃ i t, S = block i t

theorem block_mem (x t : Pt) (i : Row) :
    x ∈ block i t ↔ ∃ j, t + entry i j = x := by simp [block]

theorem point_distinct : ∀ i : Row, Function.Injective (entry i) := by
  change ∀ i : Row, ∀ j k : Col, entry i j = entry i k → j = k
  intro i; fin_cases i <;> decide +kernel

theorem block_card (i : Row) (t : Pt) : (block i t).card = 7 := by
  apply (Finset.card_image_of_injective _ (fun _ _ h => point_distinct i (add_left_cancel h))).trans
  decide

/-- Re-root a block at an arbitrary point in it. -/
def root (i : Row) (j : Col) := block i (-(entry i j))

/-- Each nonzero difference has a canonical block through zero. -/
private theorem completed : ∀ d : Pt, d ≠ 0 →
    ∃ k : Col, -entry (owner d).1 (owner d).2 + entry (owner d).1 k = d := by decide +kernel

/-- All ordered base-pairs with the same nonzero difference induce the
same translated 7-set when their first entry is moved to the origin. -/
private theorem single_root : ∀ (i : Row) (j k : Col),
    let d := entry i k - entry i j
    d ≠ 0 → root i j = root (owner d).1 (owner d).2 := by
  intro i; fin_cases i <;> decide +kernel

private theorem block_at (x t : Pt) (i : Row) (j : Col) (h : t + entry i j = x) :
    block i t = (root i j).image (fun z => x + z) := by
  ext w
  rw [block_mem, Finset.mem_image]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨-entry i j + entry i k, (block_mem ..).2 ⟨k,rfl⟩, ?_⟩
    rw [← h, ← hk]; abel
  · rintro ⟨z,hz,hxz⟩
    obtain ⟨k,hk⟩ := (block_mem ..).1 hz
    exact ⟨k, by rw [← hxz, ← hk, ← h]; abel⟩

theorem unique_block (x y : Pt) (hne : x ≠ y) :
    ∃! S : Finset Pt, Blocks S ∧ x ∈ S ∧ y ∈ S := by
  let d := y-x
  let i := (owner d).1
  let j := (owner d).2
  let t := x-entry i j
  have hd : d ≠ 0 := sub_ne_zero.mpr hne.symm
  have hx : t + entry i j = x := sub_add_cancel x _
  obtain ⟨k,hk⟩ := completed d hd
  have hy : t + entry i k = y := by
    change -entry i j + entry i k = y-x at hk
    dsimp [t]
    rw [sub_eq_add_neg, add_assoc, hk]
    abel
  refine ⟨block i t, ⟨⟨i,t,rfl⟩,(block_mem ..).2 ⟨j,hx⟩,(block_mem ..).2 ⟨k,hy⟩⟩, ?_⟩
  rintro S ⟨⟨a,u,rfl⟩, hu,hv⟩
  obtain ⟨b,hb⟩ := (block_mem ..).1 hu
  obtain ⟨c,hc⟩ := (block_mem ..).1 hv
  have he : entry a c - entry a b = d := by dsimp [d]; rw [← hc, ← hb]; abel
  have eq := single_root a b c
  dsimp only at eq
  rw [he] at eq
  rw [block_at x u a b hb, block_at x t i j hx, eq hd]

theorem shift_preserves (S : Finset Pt) (hS : Blocks S) (v : Pt) :
    Blocks (S.image (fun x => v + x)) := by
  obtain ⟨i,t,rfl⟩ := hS
  refine ⟨i,v+t,?_⟩
  unfold block
  rw [Finset.image_image]
  congr 1
  funext j
  exact (add_assoc ..).symm

end Steiner511

namespace Steiner511
set_option maxRecDepth 100000
set_option maxHeartbeats 0

private def packed (v : Fin 9 → ZMod 2) : ℕ := ∑ c : Fin 9, (v c).val * 2^c.val

private def reverseLabels : Array ℕ :=  #[0, 0, 1, 130, 2, 260, 131, 290, 3, 420, 261, 235, 132, 213, 291, 390, 4, 9, 421, 19, 262, 69, 236, 343, 133, 332, 214, 39, 292, 365, 391, 377, 5, 507, 10, 503, 422, 325, 20, 495, 263, 63, 70, 462, 237, 169, 344, 405, 134, 14, 333, 139, 215, 149, 40, 479, 293, 473, 366, 176, 392, 441, 378, 199, 6, 329, 508, 417, 11, 470, 504, 60, 423, 95, 326, 92, 21, 306, 496, 111, 264, 426, 64, 144, 71, 269, 463, 29, 238, 98, 170, 187, 345, 156, 406, 279, 135, 499, 15, 126, 334, 122, 140, 413, 216, 114, 150, 359, 41, 52, 480, 455, 294, 24, 474, 338, 367, 431, 177, 299, 393, 309, 442, 193, 379, 81, 200, 448, 7, 67, 330, 363, 509, 258, 418, 211, 12, 147, 471, 439, 505, 323, 61, 167, 424, 267, 96, 154, 327, 468, 93, 304, 22, 429, 307, 79, 497, 120, 112, 50, 265, 466, 427, 118, 65, 256, 145, 321, 72, 32, 270, 487, 464, 254, 30, 252, 239, 74, 99, 220, 171, 34, 188, 182, 346, 272, 157, 244, 407, 489, 280, 315, 136, 173, 500, 459, 16, 36, 127, 232, 335, 190, 123, 356, 141, 184, 414, 89, 217, 241, 115, 484, 151, 76, 360, 436, 42, 101, 53, 225, 481, 222, 456, 353, 295, 409, 25, 56, 475, 491, 339, 286, 368, 282, 432, 228, 178, 317, 300, 207, 394, 348, 310, 45, 443, 274, 194, 372, 380, 159, 82, 104, 201, 246, 449, 399, 8, 18, 68, 342, 331, 38, 364, 376, 510, 129, 259, 289, 419, 234, 212, 389, 13, 138, 148, 478, 472, 175, 440, 198, 506, 502, 324, 494, 62, 461, 168, 404, 425, 143, 268, 28, 97, 186, 155, 278, 328, 416, 469, 59, 94, 91, 305, 110, 23, 337, 430, 298, 308, 192, 80, 447, 498, 125, 121, 412, 113, 358, 51, 454, 266, 153, 467, 303, 428, 78, 119, 49, 66, 362, 257, 210, 146, 438, 322, 166, 73, 219, 33, 181, 271, 243, 488, 314, 465, 117, 255, 320, 31, 486, 253, 251, 240, 483, 75, 435, 100, 224, 221, 352, 172, 458, 35, 231, 189, 355, 183, 88, 347, 44, 273, 371, 158, 103, 245, 398, 408, 55, 490, 285, 281, 227, 316, 206, 137, 477, 174, 197, 501, 493, 460, 403, 17, 341, 37, 375, 128, 288, 233, 388, 336, 297, 191, 446, 124, 411, 357, 453, 142, 27, 185, 277, 415, 58, 90, 109, 218, 180, 242, 313, 116, 319, 485, 250, 152, 302, 77, 48, 361, 209, 437, 165, 43, 370, 102, 397, 54, 284, 226, 205, 482, 434, 223, 351, 457, 230, 354, 87, 296, 445, 410, 452, 26, 276, 57, 108, 476, 196, 492, 402, 340, 374, 287, 387, 369, 396, 283, 204, 433, 350, 229, 86, 179, 312, 318, 249, 301, 47, 208, 164, 395, 203, 349, 85, 311, 248, 46, 163, 444, 451, 275, 107, 195, 401, 373, 386, 381, 382, 160, 383, 83, 161, 105, 384, 202, 84, 247, 162, 450, 106, 400, 385]

/-- Multiplication by x modulo x^9+x^4+1, as a binary linear map. -/
private def advance (v : Fin 9 → ZMod 2) (c : Fin 9) : ZMod 2 :=
  if c=0 then v 8 else if c=4 then v 3 + v 8 else v ⟨c.val-1, by omega⟩


private def PointCert (x : Pt) : Prop :=
  packed (label x) = bits x ∧ (reverseLabels[bits x]! : ℕ) = x.val ∧ bits x ≠ 0 ∧
  ∀ c, label (x+1) c = advance (label x) c

private instance (x : Pt) : Decidable (PointCert x) := by unfold PointCert; infer_instance

private theorem rows_0 : ∀ r : Fin 16, PointCert (((16*0+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_1 : ∀ r : Fin 16, PointCert (((16*1+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_2 : ∀ r : Fin 16, PointCert (((16*2+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_3 : ∀ r : Fin 16, PointCert (((16*3+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_4 : ∀ r : Fin 16, PointCert (((16*4+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_5 : ∀ r : Fin 16, PointCert (((16*5+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_6 : ∀ r : Fin 16, PointCert (((16*6+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_7 : ∀ r : Fin 16, PointCert (((16*7+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_8 : ∀ r : Fin 16, PointCert (((16*8+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_9 : ∀ r : Fin 16, PointCert (((16*9+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_10 : ∀ r : Fin 16, PointCert (((16*10+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_11 : ∀ r : Fin 16, PointCert (((16*11+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_12 : ∀ r : Fin 16, PointCert (((16*12+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_13 : ∀ r : Fin 16, PointCert (((16*13+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_14 : ∀ r : Fin 16, PointCert (((16*14+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_15 : ∀ r : Fin 16, PointCert (((16*15+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_16 : ∀ r : Fin 16, PointCert (((16*16+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_17 : ∀ r : Fin 16, PointCert (((16*17+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_18 : ∀ r : Fin 16, PointCert (((16*18+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_19 : ∀ r : Fin 16, PointCert (((16*19+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_20 : ∀ r : Fin 16, PointCert (((16*20+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_21 : ∀ r : Fin 16, PointCert (((16*21+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_22 : ∀ r : Fin 16, PointCert (((16*22+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_23 : ∀ r : Fin 16, PointCert (((16*23+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_24 : ∀ r : Fin 16, PointCert (((16*24+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_25 : ∀ r : Fin 16, PointCert (((16*25+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_26 : ∀ r : Fin 16, PointCert (((16*26+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_27 : ∀ r : Fin 16, PointCert (((16*27+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_28 : ∀ r : Fin 16, PointCert (((16*28+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_29 : ∀ r : Fin 16, PointCert (((16*29+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_30 : ∀ r : Fin 16, PointCert (((16*30+r.val : ℕ) : Pt)) := by decide +kernel
private theorem rows_31 : ∀ r : Fin 16, PointCert (((16*31+r.val : ℕ) : Pt)) := by decide +kernel

private theorem all_rows (q : Fin 32) : ∀ r : Fin 16, PointCert (((16*q.val+r.val : ℕ) : Pt)) := by
  fin_cases q
  · exact rows_0
  · exact rows_1
  · exact rows_2
  · exact rows_3
  · exact rows_4
  · exact rows_5
  · exact rows_6
  · exact rows_7
  · exact rows_8
  · exact rows_9
  · exact rows_10
  · exact rows_11
  · exact rows_12
  · exact rows_13
  · exact rows_14
  · exact rows_15
  · exact rows_16
  · exact rows_17
  · exact rows_18
  · exact rows_19
  · exact rows_20
  · exact rows_21
  · exact rows_22
  · exact rows_23
  · exact rows_24
  · exact rows_25
  · exact rows_26
  · exact rows_27
  · exact rows_28
  · exact rows_29
  · exact rows_30
  · exact rows_31

private theorem point_cert (x : Pt) : PointCert x := by
  have hx := ZMod.val_lt x
  let q : Fin 32 := ⟨x.val / 16, by omega⟩
  let r : Fin 16 := ⟨x.val % 16, Nat.mod_lt _ (by decide)⟩
  have h : 16*q.val + r.val = x.val := by dsimp [q,r]; omega
  have hl := all_rows q r
  simpa only [h, ZMod.natCast_zmod_val] using hl

private theorem packed_correct (x : Pt) : packed (label x) = bits x := (point_cert x).1
private theorem recover (x : Pt) : (reverseLabels[bits x]! : ℕ) = x.val := (point_cert x).2.1
private theorem positive_codes (x : Pt) : bits x ≠ 0 := (point_cert x).2.2.1
private theorem next_label (x : Pt) (c : Fin 9) :
    label (x+1) c = advance (label x) c := (point_cert x).2.2.2 c
theorem label_injective : Function.Injective label := by
  intro x y h
  have he := congrArg packed h
  rw [packed_correct, packed_correct] at he
  apply ZMod.val_injective 511
  rw [← recover x, ← recover y, he]

theorem label_nonzero (x : Pt) : label x ≠ 0 := by
  intro h
  have he := packed_correct x
  rw [h] at he
  simp [packed] at he
  exact positive_codes x he.symm


private theorem base_zero : ∀ (i : Row) (c : Fin 9),
    (∑ j : Col, label (entry i j) c) = 0 := by
  intro i; fin_cases i <;> decide +kernel

private theorem advance_zero (v : Col → Fin 9 → ZMod 2)
    (h : ∀ c, (∑ j : Col, v j c) = 0) (c : Fin 9) :
    (∑ j : Col, advance (v j) c) = 0 := by
  by_cases h0 : c=0
  · simpa [advance,h0] using h 8
  · by_cases h4 : c=4
    · simp [advance,h4,Finset.sum_add_distrib,h]
    · simpa [advance,h0,h4] using h ⟨c.val-1, by omega⟩

/-- Every developed block sums to zero in each of the nine binary coordinates. -/
theorem columns_zero (i : Row) (t : Pt) (c : Fin 9) :
    (∑ j : Col, label (t + entry i j) c) = 0 := by
  have induction_step (n : ℕ) : ∀ k : Fin 9, (∑ j : Col, label ((n : Pt) + entry i j) k) = 0 := by
    induction n with
    | zero => simpa using base_zero i
    | succ n ih =>
      intro k
      have hv (j : Col) : label (((n+1:ℕ):Pt) + entry i j) k =
          advance (label ((n:Pt)+entry i j)) k := by
        rw [Nat.cast_add_one, add_right_comm]
        exact next_label _ _
      simp_rw [hv]
      exact advance_zero _ ih k
  simpa using induction_step t.val c

end Steiner511

namespace Steiner511

/-- The design uses each nonzero vector of the elementary abelian group. -/
theorem all_nonzero_labels (v : Fin 9 → ZMod 2) (hv : v ≠ 0) :
    ∃ x : Pt, label x = v := by
  classical
  let f (x : Pt) : {v : Fin 9 → ZMod 2 // v ≠ 0} := ⟨label x, label_nonzero x⟩
  have hi : Function.Injective f := fun _ _ h => label_injective (congrArg Subtype.val h)
  have hc : Fintype.card Pt = Fintype.card {v : Fin 9 → ZMod 2 // v ≠ 0} := by
    rw [Fintype.card_subtype_compl (fun v : Fin 9 → ZMod 2 => v = 0)]
    simp
  obtain ⟨x,hx⟩ := ((Fintype.bijective_iff_injective_and_card f).2 ⟨hi,hc⟩).2 ⟨v,hv⟩
  exact ⟨x,congrArg Subtype.val hx⟩

/-- The sum of each block is the zero vector of F₂⁹. -/
theorem block_zero (S : Finset Pt) (hS : Blocks S) : (∑ x ∈ S, label x) = 0 := by
  obtain ⟨i,t,rfl⟩ := hS
  unfold block
  rw [Finset.sum_image (fun _ _ _ _ h => point_distinct i (add_left_cancel h))]
  funext c
  simp only [Finset.sum_apply, Pi.zero_apply]
  exact columns_zero i t c

/-- Adding 1 generates a single cycle on the points. -/
theorem cycle_transitive (x y : Pt) :
    ∃ k : ℕ, k < 511 ∧ (k : Pt) + x = y :=
  ⟨(y-x).val, ZMod.val_lt _, by rw [ZMod.natCast_zmod_val, sub_add_cancel]⟩

/-- There is a cyclic EA(512)-additive Steiner 2-(511,7,1) design.
The points are the residues modulo 511; L bijects them with the nonzero
vectors of F₂⁹. Every block is a 7-set summing to zero. Every two
different points lie in exactly one block. Every cyclic shift preserves
the family, and adding 1 reaches each point from each other point. -/
theorem exists_cyclic_additive_Steiner_511 :
    ∃ (L : Pt → Fin 9 → ZMod 2) (D : Set (Finset Pt)),
      Function.Injective L ∧ (∀ x, L x ≠ 0) ∧
      (∀ v, v ≠ 0 → ∃ x, L x = v) ∧
      (∀ S ∈ D, S.card = 7 ∧ (∑ x ∈ S, L x) = 0) ∧
      (∀ x y : Pt, x ≠ y → ∃! S : Finset Pt, S ∈ D ∧ x ∈ S ∧ y ∈ S) ∧
      (∀ S ∈ D, ∀ t : Pt, S.image (fun x => t + x) ∈ D) ∧
      (∀ x y : Pt, ∃ k : ℕ, k < 511 ∧ (k : Pt) + x = y) := by
  refine ⟨label, Blocks, label_injective, label_nonzero, all_nonzero_labels, ?_,
    unique_block, shift_preserves, cycle_transitive⟩
  rintro S hs
  refine ⟨?_, block_zero S hs⟩
  obtain ⟨i,t,rfl⟩ := hs
  exact block_card i t


end Steiner511

end NHLocal
