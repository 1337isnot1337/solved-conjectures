import WildDensityShifts

/-!
# Three lists of admitted permutations

Each row is written in hexadecimal with the image of zero at the right. Check each row on the eleven inputs, and
compare all pairs of rows in the same list as functions.
-/

namespace WildExchange.Double.Density.Shifts
open Cyclic

private def codes (i : Layer) : List ℕ :=
  if i = 0 then
    [0xa7698123450,0x6789a123450,0xa7892143650,0xa2178943650,0x1287a943650,
     0xa2678143950,0x6287a143950,0x6517a923480,0x1567a923480,0x6719a325480,
     0x1769a325480,0xa5172943680,0xa7192345680,0xa5672143980,0x6217a345980,
     0x1267a345980,0x651789234a0,0x156789234a0,0x671983254a0,0x176983254a0,
     0x158729436a0,0x178923456a0,0x658721439a0,0x621783459a0,0x126783459a0,
     0xa0678123459,0x6087a123459,0xa0872143659,0x6017a325489,0x1067a325489,
     0xa0172345689,0x601783254a9,0x106783254a9,0x108723456a9]
  else if i = 1 then
    [0x6a978045321,0x0a896745321,0x0a498765321,0x0a876549321,0x0a478569321,
     0x654780a9321,0x0a978563421,0x659780a3421,0x058967a3421,0x0a938765421,
     0x058367a9421,0x0a976543821,0x054967a3821,0x0a936745821,0x054367a9821,
     0x6a892045371,0x0a892563471,0x658920a3471,0x0a832569471,0x658320a9471,
     0x0a492563871,0x654920a3871,0x6a932045871,0x0a432569871,0x654320a9871,
     0x0a978145326,0x054781a9326,0x059781a3426,0x0a892145376,0x058921a3476,
     0x058321a9476,0x054921a3876,0x0a932145876,0x054321a9876]
  else
    [0x8a957324601,0x9845732a601,0x3845792a601,0x8a657934021,0x9a657384021,
     0x3a657984021,0x8546793a021,0x9546738a021,0x3546798a021,0x8540793a621,
     0x9540738a621,0x3540798a621,0x8a967324051,0x9846732a051,0x3846792a051,
     0x8a907324651,0x9840732a651,0x3840792a651,0x8a652934107,0x9a652384107,
     0x3a652984107,0x8546293a107,0x9546238a107,0x3546298a107,0x8a952134607,
     0x3a952184607,0x9845213a607,0x8a962134057,0x3a962184057,0x9846213a057,
     0x8a602934157,0x9a602384157,0x3a602984157,0x8a902134657,0x3a902184657,
     0x9840213a657]

abbrev Plan := Fin 34 × Fin 34 × Fin 36

def index (s : Plan) (i : Layer) : Fin 36 :=
  if i = 0 then ⟨s.1.val,by omega⟩ else if i = 1 then ⟨s.2.1.val,by omega⟩ else s.2.2

def digit (i : Layer) (a : Fin 36) (x : Block) : Block :=
  let n := (codes i)[a.val]?.getD 0
  ⟨(n >>> (4*x.val)) % 16 % 11,Nat.mod_lt _ (by decide)⟩

def shift (s : Plan) (p : Port) := digit p.2 (index s p.2) p.1

private theorem present (s : Plan) (i : Layer) : (index s i).val < (codes i).length := by
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 by revert i; decide) with rfl|rfl|rfl
  · exact s.1.isLt
  · exact s.2.1.isLt
  exact s.2.2.isLt

set_option maxHeartbeats 20000000

theorem accepted (s : Plan) (p : Port) : fits p (shift s p) = true := by
  have test : ∀ i (a : Fin 36), a.val < (codes i).length →
      ∀ x, fits (x,i) (digit i a x) = true := by decide +kernel
  exact test p.2 _ (present s p.2) p.1

theorem separate (s : Plan) (i : Layer) (x y : Block)
    (e : shift s (x,i) = shift s (y,i)) : x = y := by
  have test : ∀ i (a : Fin 36), a.val < (codes i).length → ∀ r t,
      digit i a r = digit i a t → r = t := by decide +kernel
  exact test i _ (present s i) x y e

theorem unique : Function.Injective shift := by
  have test : ∀ i (a b : Fin 36), a.val < (codes i).length → b.val < (codes i).length →
      (∀ x, digit i a x = digit i b x) → a = b := by decide +kernel
  intro s t e
  have z (i : Layer) : index s i = index t i :=
    test i _ _ (present s i) (present t i) fun x => congrFun e (x,i)
  exact Prod.ext (Fin.ext (congrArg (@Fin.val 36) (z 0)))
    (Prod.ext (Fin.ext (congrArg (@Fin.val 36) (z 1))) (z 2))

end WildExchange.Double.Density.Shifts
