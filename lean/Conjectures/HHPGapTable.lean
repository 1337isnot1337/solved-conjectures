import Mathlib.Tactic

/-!
# Restricted sums with one exceptional order

Hegyvári, Hennecart and Plagne, Conjecture 6. Numerical data from
Cinna Davis's exact-spectrum construction. All computations in the
certificate are checked by kernel reduction.
-/

namespace HHPGap

def digits : ℕ → List ℕ
  | 0 => [0,2,7]
  | 1 => [0,5,7]
  | 2 => [0,1,4]
  | 3 => [0,4,6]
  | 4 => [0,7]
  | 5 => [0,2,5,7]
  | 6 | 7 => [0,1,8]
  | _ => [0,1,11]

def tag : ℕ → ℕ
  | 0 => 606
  | 1 => 285
  | 2 => 417
  | 3 => 332
  | 4 => 0
  | 5 => 681
  | 6 => 758
  | 7 => 849
  | 8 => 14
  | _ => 347

def pool : List ℕ := [1858,1537,2773,2028,1042,1723,2565,2414,1967,2633,
  4,10,136,188,214,305,308,369,491,538,563,582,714,858]

def val (i : ℕ) : ℕ :=
  if i < 24 then pool[i]?.getD 0 else 4 + 900 * (i-23)

/-- Decode a marker residue, with 0 for a residue outside the table.
All the additional markers are represented by the value 4. -/
def lookup (x : ℕ) : ℕ :=
  if !Nat.testBit 1921924365507746455038310187684382822753534809395031193577857470683757714495281195093654565640450321973096259520189462034437275240115764104590683299318687234236427210575761168656150552488680213021540151318968333462390287711716529665073906676972471186484102160 x then 0 else
  if x = 58 then 1858 else
  if x = 637 then 1537 else
  if x = 73 then 2773 else
  if x = 228 then 2028 else
  if x = 142 then 1042 else
  if x = 823 then 1723 else
  if x = 765 then 2565 else
  if x = 614 then 2414 else
  if x = 167 then 1967 else
  if x = 833 then 2633 else
  x

theorem marker (i : ℕ) :
    0 < val i ∧ lookup (val i % 900) ≠ 0 ∧ (lookup (val i % 900) ≠ 4 →
      lookup (val i % 900) = val i) := by
  by_cases h : i < 24
  · have ht : (List.range 24).all (fun j => decide (0 < val j) &&
        (lookup (val j % 900) != 0) &&
        ((lookup (val j % 900) == 4) || (lookup (val j % 900) == val j))) := by
      decide +kernel
    have he := List.all_eq_true.mp ht i (List.mem_range.mpr h)
    simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne,
      beq_iff_eq] at he
    exact ⟨he.1.1,he.1.2,fun hn => he.2.resolve_left hn⟩
  · have hv : val i % 900 = 4 := by unfold val; rw [ite_eq_right h]; omega
    rw [hv, show lookup 4 = 4 by decide +kernel]
    simp only [val, ite_eq_right h]
    omega

theorem val_inj : Function.Injective val := by
  have h : (List.range 24).all fun i => (List.range 24).all fun j =>
      (val i != val j) || (i == j) := by decide +kernel
  have hx : ∀ i j, i < 24 → 24 ≤ j → val i ≠ val j := by
    intro i j hi hj
    have hr : (List.range 24).all fun i => (val i % 900 != 4) || (val i == 4) := by
      decide +kernel
    have ht := List.all_eq_true.mp hr i (List.mem_range.mpr hi)
    simp only [Bool.or_eq_true,bne_iff_ne,beq_iff_eq] at ht
    rw [show val j = 4 + 900 * (j-23) by simp [val,not_lt.mpr hj]]
    omega
  intro i j he
  by_cases hi : i < 24
  · by_cases hj : j < 24
    · have ht := List.all_eq_true.mp (List.all_eq_true.mp h i
        (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)
      simpa [he] using ht
    · exact (hx i j hi (by omega) he).elim
  · by_cases hj : j < 24
    · exact (hx j i hj (by omega) he.symm).elim
    · simp only [val, ite_eq_right hi, ite_eq_right hj] at he
      omega

theorem tag_info {i : ℕ} (hi : i < 10) : tag i < 900 ∧ 0 ∈ digits i ∧
    ∃ d ∈ digits i, 0 < d ∧ d < 23 := by
  have hc : (List.range 10).all fun j => decide (tag j < 900) &&
      (digits j).contains 0 && (digits j).any (fun d => decide (0 < d ∧ d < 23)) := by
    decide +kernel
  have h := List.all_eq_true.mp hc i (List.mem_range.mpr hi)
  simp at h
  exact ⟨h.1.1,h.1.2,h.2⟩

theorem tag_inj {i j : ℕ} (hi : i < 10) (hj : j < 10) (he : tag i = tag j) : i = j := by
  have h : (List.range 10).all fun i => (List.range 10).all fun j =>
      (tag i != tag j) || (i == j) := by decide +kernel
  simpa [he] using List.all_eq_true.mp (List.all_eq_true.mp h i
    (List.mem_range.mpr hi)) j (List.mem_range.mpr hj)

def tailTypes (a : ℕ) := List.range' a (10-a)

theorem mem_tailTypes {a b : ℕ} : b ∈ tailTypes a ↔ a ≤ b ∧ b < 10 := by
  rw [tailTypes, List.mem_range'_1]
  omega

/-- The omitted marker would have to match a sum of fewer than four labels.
The shift for three words is 51, chosen to miss all triple residues. -/
theorem small_cert : (List.range 10).all fun i =>
    (lookup (tag i % 900) == 0) && (List.range 10).all fun j =>
    (lookup ((tag i + tag j) % 900) == 0) && (List.range 10).all fun k =>
    lookup ((tag i + tag j + tag k + 849) % 900) == 0 := by
  decide +kernel

/-- Position of the double label in a sorted five-tuple. -/
def dup (a b c d : ℕ) : ℕ :=
  if a = b then 0 else if b = c then 1 else if c = d then 2 else 3

def paired (j a b c d e : ℕ) : Bool :=
  if j = 0 then a == b else if j = 1 then b == c else
    if j = 2 then c == d else d == e

def forces (j a b c d e : ℕ) : Bool :=
  paired j a b c d e &&
  (digits a).all fun x => (digits b).all fun y => (digits c).all fun z =>
  (digits d).all fun u => (digits e).all fun v =>
    let n := x+y+z+u+v
    (n % 23 != 22) || ((n == 22) && paired j x y z u v)

def checkFive (a b c d e : ℕ) : Bool :=
  let s := tag a + tag b + tag c + tag d + tag e
  let v := lookup (s % 900)
  (v == 0) || ((v != 4) && (v == s) && forces (dup a b c d) a b c d e)

set_option maxHeartbeats 1500000 in
theorem five_cert : (tailTypes 0).all fun a => (tailTypes a).all fun b =>
    (tailTypes b).all fun c => (tailTypes c).all fun d =>
      (tailTypes d).all (checkFive a b c d) := by
  decide +kernel

end HHPGap
