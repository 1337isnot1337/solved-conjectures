-- Prove2me | solution 1 for Prove2MePlambeckSiegel03312.infinite_quotient
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T03:42:36.804293+00:00
-- url     : https://prove2.me/submissions/1552ede1-6110-430c-94e7-3f9c40e04b8d
-- Apache-2.0. See lean/LICENSE-formalpedia.
-- https://github.com/prove2me/formalpedia/blob/9486ba4ce0ddd840ee9b40d13080bb2d2ff1913e/envs/0df444a/Solutions/hex_e2/hex_50/Sol_Prove2MePlambeckSiegel03312_infinite_quotient.lean
-- Ported to Lean 4.35 with explicit imports and the repository mission
-- definitions from integrations/prove2me/Definitions/Def_Prove2MePlambeckSiegel03312.lean (MIT).

import Mathlib.Tactic.IntervalCases
import Mathlib.Data.List.Range
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Prove2MePlambeckSiegel03312

def Step (P Q : List ℕ) : Prop :=
  ∃ l r : List ℕ, ∃ h h' : ℕ,
    P=l++h::r ∧ Q=l++h'::r ∧
    ((h'=0 ∧ (h=1 ∨ h=2 ∨ h=3)) ∨
      (0 < h' ∧ (h=h'+1 ∨ h=h'+2 ∨ h=h'+4)))

def winsUpTo : ℕ → List ℕ → Prop
  | 0, _ => True
  | fuel+1, P => (¬ ∃ Q, Step P Q) ∨ ∃ Q, Step P Q ∧ ¬ winsUpTo fuel Q

def winning (P : List ℕ) : Prop := winsUpTo P.sum P

def equivalent (P Q : List ℕ) : Prop := ∀ C, winning (C++P) ↔ winning (C++Q)

def heap (j : ℕ) : ℕ := 21+6*j

def normalize (b p x : ℕ) : ℕ := if x < b then x else b+(x-b)%p

def triple (a d e : ℕ) : List ℕ := [a,a+d,a+d+e]

end Prove2MePlambeckSiegel03312

open Prove2MePlambeckSiegel03312




namespace M120Aux

def TAB : ℕ := 35843506756689183257468343083680633897686062770419187288259017089955232656399348263353466429023929374035914820425592971563006165732048761762591899075055106066846762685285216463805294066808153170215817506430438140941857267633712037009282804455557358325774464562505192461797584605551053083906640730486754283611765072611709358551976305469092556637981553486942843521705772538321108336886655002505305663659419145835874331802406892695167049881049590675009098668883419045548330624467220431514744528558148136825798981466009333564567736397310560194893763113037309927379147884426546688249066179443819728125207887766891581346954943726476437046011391931092186324240704425309409436093832943349549273164908124805329785217750917558664731483834918258500957239870572609450451636898204737207171935200495850861012000881882818378760265850916494041021953366148294544917678155456228311190032016741913644685482792825367440053854888962734609373903533166247182873268467154331356023857945429662634676261244572579439874808818885206331847950456494659259754878523935976572898796352968372164436607535346517349079887533615953999122066369255347378546642105789785506351685915197509715920715043089899501559231811485021102416847291298318476162865519310492542488399927140871458696602997921852525625250360549137514885260547369615520467468025082515810151302487270095839312898849896579353988313554313681727766721442254455698470933975950127107061028528863940250596893500508016465828360763642221057696156572333229903863440791078034

def nm (b p x : ℕ) : ℕ := if x < b then x else b + (x - b) % p

theorem nm_spec (b p x : ℕ) : (x < b ∧ nm b p x = x) ∨ (b ≤ x ∧ nm b p x = b + (x - b) % p) := by
  unfold nm; split_ifs with h
  · exact Or.inl ⟨h, rfl⟩
  · exact Or.inr ⟨by omega, rfl⟩

def k1 (x y z : ℕ) : ℕ := nm 19 6 (min x (min y z))
def k2 (x y z : ℕ) : ℕ := nm 15 3 (x + y + z - min x (min y z) - max x (max y z) - min x (min y z))
def k3 (x y z : ℕ) : ℕ := nm 8 3 (max x (max y z) - (x + y + z - min x (min y z) - max x (max y z)))

def good (x y z : ℕ) : Bool := TAB.testBit (k1 x y z * 198 + k2 x y z * 11 + k3 x y z)

theorem good_congr {x y z x' y' z' : ℕ} (h1 : k1 x y z = k1 x' y' z') (h2 : k2 x y z = k2 x' y' z')
    (h3 : k3 x y z = k3 x' y' z') : good x y z = good x' y' z' := by
  simp only [good, h1, h2, h3]

theorem good_swap12 (x y z : ℕ) : good x y z = good y x z := by
  have h1 : min y (min x z) = min x (min y z) := by omega
  have h2 : max y (max x z) = max x (max y z) := by omega
  have h3 : y + x + z = x + y + z := by omega
  simp only [good, k1, k2, k3, h1, h2, h3]

theorem good_swap23 (x y z : ℕ) : good x y z = good x z y := by
  have h1 : min x (min z y) = min x (min y z) := by omega
  have h2 : max x (max z y) = max x (max y z) := by omega
  have h3 : x + z + y = x + y + z := by omega
  simp only [good, k1, k2, k3, h1, h2, h3]

def mvAny (h : ℕ) (f : ℕ → Bool) : Bool :=
  (decide (1 ≤ h ∧ h ≤ 3) && f 0) || (decide (2 ≤ h) && f (h-1)) ||
  (decide (3 ≤ h) && f (h-2)) || (decide (5 ≤ h) && f (h-4))

def anyGood (x y z : ℕ) : Bool :=
  mvAny x (fun x' => good x' y z) || mvAny y (fun y' => good x y' z) || mvAny z (fun z' => good x y z')

def kOK (x y z : ℕ) : Bool :=
  good x y z == !((x + y + z == 0) || anyGood x y z)

theorem anyGood_swap12 (x y z : ℕ) : anyGood x y z = anyGood y x z := by
  have e1 : (fun a => good a y z) = (fun a => good y a z) := funext fun a => good_swap12 a y z
  have e2 : (fun a => good x a z) = (fun a => good a x z) := funext fun a => good_swap12 x a z
  have e3 : (fun a => good x y a) = (fun a => good y x a) := funext fun a => good_swap12 x y a
  simp only [anyGood, e1, e2, e3, Bool.or_comm (mvAny x _)]

theorem anyGood_swap23 (x y z : ℕ) : anyGood x y z = anyGood x z y := by
  have e1 : (fun a => good a y z) = (fun a => good a z y) := funext fun a => good_swap23 a y z
  have e2 : (fun a => good x a z) = (fun a => good x z a) := funext fun a => good_swap23 x a z
  have e3 : (fun a => good x y a) = (fun a => good x a y) := funext fun a => good_swap23 x y a
  simp only [anyGood, e1, e2, e3, Bool.or_assoc, Bool.or_comm (mvAny y _)]

theorem kOK_swap12 (x y z : ℕ) : kOK x y z = kOK y x z := by
  simp only [kOK, good_swap12 x y z, anyGood_swap12 x y z, show x + y + z = y + x + z by omega]

theorem kOK_swap23 (x y z : ℕ) : kOK x y z = kOK x z y := by
  simp only [kOK, good_swap23 x y z, anyGood_swap23 x y z, show x + y + z = x + z + y by omega]

-- Split the same 9570 table tests into independent kernel reductions.
private def rowOK (A : ℕ) : Bool :=
  (List.range 22).all fun E1 => (List.range 15).all fun E2 =>
    kOK A (A+E1) (A+E1+E2)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000
private theorem row0 : rowOK 0 = true := by decide +kernel
private theorem row1 : rowOK 1 = true := by decide +kernel
private theorem row2 : rowOK 2 = true := by decide +kernel
private theorem row3 : rowOK 3 = true := by decide +kernel
private theorem row4 : rowOK 4 = true := by decide +kernel
private theorem row5 : rowOK 5 = true := by decide +kernel
private theorem row6 : rowOK 6 = true := by decide +kernel
private theorem row7 : rowOK 7 = true := by decide +kernel
private theorem row8 : rowOK 8 = true := by decide +kernel
private theorem row9 : rowOK 9 = true := by decide +kernel
private theorem row10 : rowOK 10 = true := by decide +kernel
private theorem row11 : rowOK 11 = true := by decide +kernel
private theorem row12 : rowOK 12 = true := by decide +kernel
private theorem row13 : rowOK 13 = true := by decide +kernel
private theorem row14 : rowOK 14 = true := by decide +kernel
private theorem row15 : rowOK 15 = true := by decide +kernel
private theorem row16 : rowOK 16 = true := by decide +kernel
private theorem row17 : rowOK 17 = true := by decide +kernel
private theorem row18 : rowOK 18 = true := by decide +kernel
private theorem row19 : rowOK 19 = true := by decide +kernel
private theorem row20 : rowOK 20 = true := by decide +kernel
private theorem row21 : rowOK 21 = true := by decide +kernel
private theorem row22 : rowOK 22 = true := by decide +kernel
private theorem row23 : rowOK 23 = true := by decide +kernel
private theorem row24 : rowOK 24 = true := by decide +kernel
private theorem row25 : rowOK 25 = true := by decide +kernel
private theorem row26 : rowOK 26 = true := by decide +kernel
private theorem row27 : rowOK 27 = true := by decide +kernel
private theorem row28 : rowOK 28 = true := by decide +kernel
set_option maxRecDepth 4000
set_option maxHeartbeats 400000

theorem kOK_small (A E1 E2 : ℕ) (hA : A < 29) (h1 : E1 < 22) (h2 : E2 < 15) :
    kOK A (A+E1) (A+E1+E2) = true := by
  have row : rowOK A = true := by
    interval_cases A
    · exact row0
    · exact row1
    · exact row2
    · exact row3
    · exact row4
    · exact row5
    · exact row6
    · exact row7
    · exact row8
    · exact row9
    · exact row10
    · exact row11
    · exact row12
    · exact row13
    · exact row14
    · exact row15
    · exact row16
    · exact row17
    · exact row18
    · exact row19
    · exact row20
    · exact row21
    · exact row22
    · exact row23
    · exact row24
    · exact row25
    · exact row26
    · exact row27
    · exact row28
  simp only [rowOK, List.all_eq_true, List.mem_range] at row
  exact row E1 h1 E2 h2

theorem and_cong {p q : Prop} [Decidable p] [Decidable q] {u v : Bool} (hp : p ↔ q) (h : p → u = v) :
    (decide p && u) = (decide q && v) := by
  by_cases hp' : p
  · rw [h hp']; simp [hp', hp.mp hp']
  · simp [hp', (not_congr hp).mp hp']


def G (p d e : ℕ) : Bool := TAB.testBit (nm 19 6 p * 198 + nm 15 3 d * 11 + nm 8 3 e)

theorem G_congr {p d e p' d' e' : ℕ} (h1 : nm 19 6 p = nm 19 6 p') (h2 : nm 15 3 d = nm 15 3 d')
    (h3 : nm 8 3 e = nm 8 3 e') : G p d e = G p' d' e' := by
  simp only [G, h1, h2, h3]

theorem nm_eq6 {x y : ℕ} (h : (x < 19 ∧ y = x) ∨ (19 ≤ x ∧ 19 ≤ y ∧ x % 6 = y % 6)) :
    nm 19 6 x = nm 19 6 y := by
  unfold nm; split_ifs <;> omega

theorem nm_eq15 {x y : ℕ} (h : (x < 15 ∧ y = x) ∨ (15 ≤ x ∧ 15 ≤ y ∧ x % 3 = y % 3)) :
    nm 15 3 x = nm 15 3 y := by
  unfold nm; split_ifs <;> omega

theorem nm_eq8 {x y : ℕ} (h : (x < 8 ∧ y = x) ∨ (8 ≤ x ∧ 8 ≤ y ∧ x % 3 = y % 3)) :
    nm 8 3 x = nm 8 3 y := by
  unfold nm; split_ifs <;> omega

theorem gs123 (x y z : ℕ) (h1 : x ≤ y) (h2 : y ≤ z) : good x y z = G x (y - x) (z - y) := by
  simp only [good, G, k1, k2, k3]
  rw [show min x (min y z) = x by omega, show max x (max y z) = z by omega,
    show x + y + z - x - z = y by omega]
theorem gs132 (x y z : ℕ) (h1 : x ≤ z) (h2 : z ≤ y) : good x y z = G x (z - x) (y - z) := by
  rw [good_swap23]; exact gs123 x z y h1 h2
theorem gs213 (x y z : ℕ) (h1 : y ≤ x) (h2 : x ≤ z) : good x y z = G y (x - y) (z - x) := by
  rw [good_swap12]; exact gs123 y x z h1 h2
theorem gs231 (x y z : ℕ) (h1 : y ≤ z) (h2 : z ≤ x) : good x y z = G y (z - y) (x - z) := by
  rw [good_swap12, good_swap23]; exact gs123 y z x h1 h2
theorem gs312 (x y z : ℕ) (h1 : z ≤ x) (h2 : x ≤ y) : good x y z = G z (x - z) (y - x) := by
  rw [good_swap23, good_swap12]; exact gs123 z x y h1 h2
theorem gs321 (x y z : ℕ) (h1 : z ≤ y) (h2 : y ≤ x) : good x y z = G z (y - z) (x - y) := by
  rw [good_swap23, good_swap12, good_swap23]; exact gs123 z y x h1 h2


set_option maxHeartbeats 4000000 in
theorem red0 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (1 ≤ a ∧ a ≤ 3) && good 0 b c) = (decide (1 ≤ A ∧ A ≤ 3) && good 0 (A + E1) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs123 0 b c (by omega) (by omega), gs123 0 B C (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red1 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (2 ≤ a) && good (a-1) b c) = (decide (2 ≤ A) && good (A-1) (A + E1) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs123 (a-1) b c (by omega) (by omega), gs123 (A-1) B C (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red2 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (3 ≤ a) && good (a-2) b c) = (decide (3 ≤ A) && good (A-2) (A + E1) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs123 (a-2) b c (by omega) (by omega), gs123 (A-2) B C (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red3 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (5 ≤ a) && good (a-4) b c) = (decide (5 ≤ A) && good (A-4) (A + E1) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs123 (a-4) b c (by omega) (by omega), gs123 (A-4) B C (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red4 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (1 ≤ b ∧ b ≤ 3) && good a 0 c) = (decide (1 ≤ (A + E1) ∧ (A + E1) ≤ 3) && good A 0 (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs213 a 0 c (by omega) (by omega), gs213 A 0 C (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red5 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (2 ≤ b) && good a (b-1) c) = (decide (2 ≤ (A + E1)) && good A ((A + E1)-1) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : a ≤ b - 1
    · rw [gs123 a (b-1) c (by omega) (by omega), gs123 A (B-1) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · rw [gs213 a (b-1) c (by omega) (by omega), gs213 A (B-1) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red6 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (3 ≤ b) && good a (b-2) c) = (decide (3 ≤ (A + E1)) && good A ((A + E1)-2) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : a ≤ b - 2
    · rw [gs123 a (b-2) c (by omega) (by omega), gs123 A (B-2) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · rw [gs213 a (b-2) c (by omega) (by omega), gs213 A (B-2) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red7 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (5 ≤ b) && good a (b-4) c) = (decide (5 ≤ (A + E1)) && good A ((A + E1)-4) (A + E1 + E2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : a ≤ b - 4
    · rw [gs123 a (b-4) c (by omega) (by omega), gs123 A (B-4) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · rw [gs213 a (b-4) c (by omega) (by omega), gs213 A (B-4) C (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red8 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (1 ≤ c ∧ c ≤ 3) && good a b 0) = (decide (1 ≤ (A + E1 + E2) ∧ (A + E1 + E2) ≤ 3) && good A (A + E1) 0) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    rw [gs312 a b 0 (by omega) (by omega), gs312 A B 0 (by omega) (by omega)]
    apply G_congr
    · apply nm_eq6; omega
    · apply nm_eq15; omega
    · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red9 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (2 ≤ c) && good a b (c-1)) = (decide (2 ≤ (A + E1 + E2)) && good A (A + E1) ((A + E1 + E2)-1)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : b ≤ c - 1
    · rw [gs123 a b (c-1) (by omega) (by omega), gs123 A B (C-1) (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · by_cases h' : a ≤ c - 1
      · rw [gs132 a b (c-1) (by omega) (by omega), gs132 A B (C-1) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega
      · rw [gs312 a b (c-1) (by omega) (by omega), gs312 A B (C-1) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red10 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (3 ≤ c) && good a b (c-2)) = (decide (3 ≤ (A + E1 + E2)) && good A (A + E1) ((A + E1 + E2)-2)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : b ≤ c - 2
    · rw [gs123 a b (c-2) (by omega) (by omega), gs123 A B (C-2) (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · by_cases h' : a ≤ c - 2
      · rw [gs132 a b (c-2) (by omega) (by omega), gs132 A B (C-2) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega
      · rw [gs312 a b (c-2) (by omega) (by omega), gs312 A B (C-2) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red11 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    (decide (5 ≤ c) && good a b (c-4)) = (decide (5 ≤ (A + E1 + E2)) && good A (A + E1) ((A + E1 + E2)-4)) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  apply and_cong
  · omega
  · intro hc
    by_cases h : b ≤ c - 4
    · rw [gs123 a b (c-4) (by omega) (by omega), gs123 A B (C-4) (by omega) (by omega)]
      apply G_congr
      · apply nm_eq6; omega
      · apply nm_eq15; omega
      · apply nm_eq8; omega
    · by_cases h' : a ≤ c - 4
      · rw [gs132 a b (c-4) (by omega) (by omega), gs132 A B (C-4) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega
      · rw [gs312 a b (c-4) (by omega) (by omega), gs312 A B (C-4) (by omega) (by omega)]
        apply G_congr
        · apply nm_eq6; omega
        · apply nm_eq15; omega
        · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem red12 (a b c A E1 E2 : ℕ) (hab : a ≤ b) (hbc : b ≤ c) (hA : (a < 23 ∧ A = a) ∨ (23 ≤ a ∧ A = 23 + (a - 23) % 6)) (hE1 : (b - a < 19 ∧ E1 = b - a) ∨ (19 ≤ b - a ∧ E1 = 19 + (b - a - 19) % 3)) (hE2 : (c - b < 12 ∧ E2 = c - b) ∨ (12 ≤ c - b ∧ E2 = 12 + (c - b - 12) % 3)) :
    good a b c = good A (A + E1) (A + E1 + E2) := by
  generalize hB : A + E1 = B
  generalize hC : B + E2 = C
  rw [gs123 a b c (by omega) (by omega), gs123 A B C (by omega) (by omega)]
  apply G_congr
  · apply nm_eq6; omega
  · apply nm_eq15; omega
  · apply nm_eq8; omega

set_option maxHeartbeats 4000000 in
theorem kOK_sorted (a b c : ℕ) (hab : a ≤ b) (hbc : b ≤ c) : kOK a b c = true := by
  have hA := nm_spec 23 6 a
  have hE1 := nm_spec 19 3 (b - a)
  have hE2 := nm_spec 12 3 (c - b)
  have key := kOK_small (nm 23 6 a) (nm 19 3 (b - a)) (nm 12 3 (c - b))
    (by omega) (by omega) (by omega)
  rw [← key]
  generalize nm 23 6 a = A at *
  generalize nm 19 3 (b - a) = E1 at *
  generalize nm 12 3 (c - b) = E2 at *
  have z0 : (a + b + c == 0) = (A + (A + E1) + (A + E1 + E2) == 0) := by
    by_cases h : a + b + c = 0
    · have h' : A + (A + E1) + (A + E1 + E2) = 0 := by omega
      rw [h, h']
    · have h' : A + (A + E1) + (A + E1 + E2) ≠ 0 := by omega
      simp only [beq_eq_false_iff_ne.mpr h, beq_eq_false_iff_ne.mpr h']
  simp only [kOK, anyGood, mvAny, z0, red0 a b c A E1 E2 hab hbc hA hE1 hE2, red1 a b c A E1 E2 hab hbc hA hE1 hE2, red2 a b c A E1 E2 hab hbc hA hE1 hE2, red3 a b c A E1 E2 hab hbc hA hE1 hE2, red4 a b c A E1 E2 hab hbc hA hE1 hE2, red5 a b c A E1 E2 hab hbc hA hE1 hE2, red6 a b c A E1 E2 hab hbc hA hE1 hE2, red7 a b c A E1 E2 hab hbc hA hE1 hE2, red8 a b c A E1 E2 hab hbc hA hE1 hE2, red9 a b c A E1 E2 hab hbc hA hE1 hE2, red10 a b c A E1 E2 hab hbc hA hE1 hE2, red11 a b c A E1 E2 hab hbc hA hE1 hE2, red12 a b c A E1 E2 hab hbc hA hE1 hE2]

theorem kOK_all (x y z : ℕ) : kOK x y z = true := by
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3
  all_goals first
    | exact kOK_sorted _ _ _ h1 h2
    | (rw [kOK_swap23]; exact kOK_sorted _ _ _ (by omega) (by omega))
    | (rw [kOK_swap12]; exact kOK_sorted _ _ _ (by omega) (by omega))
    | (rw [kOK_swap12, kOK_swap23]; exact kOK_sorted _ _ _ (by omega) (by omega))
    | (rw [kOK_swap23, kOK_swap12]; exact kOK_sorted _ _ _ (by omega) (by omega))
    | (rw [kOK_swap12, kOK_swap23, kOK_swap12]; exact kOK_sorted _ _ _ (by omega) (by omega))


theorem good000 : good 0 0 0 = false := by decide +kernel

def mv (h h' : ℕ) : Prop := (h'=0 ∧ (h=1 ∨ h=2 ∨ h=3)) ∨ (0 < h' ∧ (h=h'+1 ∨ h=h'+2 ∨ h=h'+4))

theorem step3 (x y z : ℕ) (Q : List ℕ) : Step [x,y,z] Q ↔
    (∃ x', mv x x' ∧ Q = [x',y,z]) ∨ (∃ y', mv y y' ∧ Q = [x,y',z]) ∨ (∃ z', mv z z' ∧ Q = [x,y,z']) := by
  constructor
  · rintro ⟨l, r, h, h', hP, hQ, hm⟩
    rcases l with _ | ⟨u, _ | ⟨v, _ | ⟨w, l⟩⟩⟩
    · simp only [List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl⟩ := hP
      exact Or.inl ⟨h', hm, by simpa using hQ⟩
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, rfl⟩ := hP
      exact Or.inr (Or.inl ⟨h', hm, by simpa using hQ⟩)
    · simp only [List.cons_append, List.nil_append, List.cons.injEq] at hP
      obtain ⟨rfl, rfl, rfl, rfl⟩ := hP
      exact Or.inr (Or.inr ⟨h', hm, by simpa using hQ⟩)
    · simp at hP
  · rintro (⟨x', hm, rfl⟩ | ⟨y', hm, rfl⟩ | ⟨z', hm, rfl⟩)
    · exact ⟨[], [y,z], x, x', rfl, rfl, hm⟩
    · exact ⟨[x], [z], y, y', rfl, rfl, hm⟩
    · exact ⟨[x,y], [], z, z', rfl, rfl, hm⟩

theorem mv_lt {h h' : ℕ} (hm : mv h h') : h' < h := by
  unfold mv at hm; omega

theorem mvAny_iff (h : ℕ) (f : ℕ → Bool) : mvAny h f = true ↔ ∃ h', mv h h' ∧ f h' = true := by
  unfold mvAny mv
  constructor
  · intro H
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at H
    rcases H with ((⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩) | ⟨h1, h2⟩
    · exact ⟨0, Or.inl ⟨rfl, by omega⟩, h2⟩
    · exact ⟨h-1, Or.inr ⟨by omega, by omega⟩, h2⟩
    · exact ⟨h-2, Or.inr ⟨by omega, by omega⟩, h2⟩
    · exact ⟨h-4, Or.inr ⟨by omega, by omega⟩, h2⟩
  · rintro ⟨h', hm, hf⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    rcases hm with ⟨rfl, hh⟩ | ⟨hp, hh | hh | hh⟩
    · exact Or.inl (Or.inl (Or.inl ⟨by omega, hf⟩))
    · subst hh; exact Or.inl (Or.inl (Or.inr ⟨by omega, by simpa using hf⟩))
    · subst hh; exact Or.inl (Or.inr ⟨by omega, by simpa using hf⟩)
    · subst hh; exact Or.inr ⟨by omega, by simpa using hf⟩

theorem exists_mv (h : ℕ) : (∃ h', mv h h') ↔ h ≠ 0 := by
  constructor
  · rintro ⟨h', hm⟩; have := mv_lt hm; omega
  · intro hh
    by_cases h3 : h ≤ 3
    · exact ⟨0, Or.inl ⟨rfl, by omega⟩⟩
    · exact ⟨h-1, Or.inr ⟨by omega, by omega⟩⟩

theorem main : ∀ m x y z, x + y + z ≤ m → (winsUpTo m [x,y,z] ↔ good x y z = false) := by
  intro m
  induction m with
  | zero =>
    intro x y z hs
    obtain ⟨rfl, rfl, rfl⟩ : x = 0 ∧ y = 0 ∧ z = 0 := by omega
    simp [winsUpTo, good000]
  | succ m ih =>
    intro x y z hs
    have hk := kOK_all x y z
    have hex : (∃ Q, Step [x,y,z] Q) ↔ ¬ (x + y + z = 0) := by
      simp only [step3]
      constructor
      · rintro ⟨Q, hQ⟩
        rcases hQ with ⟨x', hm, _⟩ | ⟨y', hm, _⟩ | ⟨z', hm, _⟩
        · have := mv_lt hm; omega
        · have := mv_lt hm; omega
        · have := mv_lt hm; omega
      · intro hne
        by_cases hx : x = 0
        · by_cases hy : y = 0
          · obtain ⟨z', hz⟩ := (exists_mv z).2 (by omega)
            exact ⟨_, Or.inr (Or.inr ⟨z', hz, rfl⟩)⟩
          · obtain ⟨y', hy'⟩ := (exists_mv y).2 hy
            exact ⟨_, Or.inr (Or.inl ⟨y', hy', rfl⟩)⟩
        · obtain ⟨x', hx'⟩ := (exists_mv x).2 hx
          exact ⟨_, Or.inl ⟨x', hx', rfl⟩⟩
    have hmv : (∃ Q, Step [x,y,z] Q ∧ ¬ winsUpTo m Q) ↔ anyGood x y z = true := by
      simp only [anyGood, Bool.or_eq_true, mvAny_iff]
      constructor
      · rintro ⟨Q, hS, hw⟩
        rcases (step3 _ _ _ _).1 hS with ⟨x', hm, rfl⟩ | ⟨y', hm, rfl⟩ | ⟨z', hm, rfl⟩ <;> have := mv_lt hm
        · rw [ih _ _ _ (by omega)] at hw
          exact Or.inl (Or.inl ⟨x', hm, by simpa using hw⟩)
        · rw [ih _ _ _ (by omega)] at hw
          exact Or.inl (Or.inr ⟨y', hm, by simpa using hw⟩)
        · rw [ih _ _ _ (by omega)] at hw
          exact Or.inr ⟨z', hm, by simpa using hw⟩
      · rintro ((⟨x', hm, hg⟩ | ⟨y', hm, hg⟩) | ⟨z', hm, hg⟩) <;> have := mv_lt hm
        · exact ⟨_, (step3 _ _ _ _).2 (Or.inl ⟨x', hm, rfl⟩), by rw [ih _ _ _ (by omega)]; simp [hg]⟩
        · exact ⟨_, (step3 _ _ _ _).2 (Or.inr (Or.inl ⟨y', hm, rfl⟩)), by rw [ih _ _ _ (by omega)]; simp [hg]⟩
        · exact ⟨_, (step3 _ _ _ _).2 (Or.inr (Or.inr ⟨z', hm, rfl⟩)), by rw [ih _ _ _ (by omega)]; simp [hg]⟩
    show ((¬ ∃ Q, Step [x,y,z] Q) ∨ ∃ Q, Step [x,y,z] Q ∧ ¬ winsUpTo m Q) ↔ _
    rw [hex, hmv]
    simp only [kOK, beq_iff_eq] at hk
    rw [hk]
    by_cases h0 : x + y + z = 0 <;> cases anyGood x y z <;> simp [h0, and_assoc]

theorem winning3 (x y z : ℕ) : winning [x,y,z] ↔ good x y z = false := by
  unfold winning
  exact main _ x y z (by simp; omega)

theorem good_a : ∀ i : ℕ, good (heap i) (heap i) (heap i + 1) = false := by
  intro i
  have h1 : k1 (heap i) (heap i) (heap i + 1) = 21 := by
    simp only [k1, heap]; have := nm_spec 19 6 (min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * i + 1))); omega
  have h2 : k2 (heap i) (heap i) (heap i + 1) = 0 := by
    simp only [k2, heap]; have := nm_spec 15 3 ((21 + 6 * i) + (21 + 6 * i) + (21 + 6 * i + 1) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * i + 1)) - max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * i + 1)) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * i + 1))); omega
  have h3 : k3 (heap i) (heap i) (heap i + 1) = 1 := by
    simp only [k3, heap]; have := nm_spec 8 3 (max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * i + 1)) - ((21 + 6 * i) + (21 + 6 * i) + (21 + 6 * i + 1) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * i + 1)) - max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * i + 1)))); omega
  simp only [good, h1, h2, h3]
  decide +kernel

theorem good_b : ∀ i j : ℕ, i < j → good (heap i) (heap i) (heap j + 1) = true := by
  intro i j hij
  have h1 : k1 (heap i) (heap i) (heap j + 1) = 21 := by
    simp only [k1, heap]; have := nm_spec 19 6 (min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * j + 1))); omega
  have h2 : k2 (heap i) (heap i) (heap j + 1) = 0 := by
    simp only [k2, heap]; have := nm_spec 15 3 ((21 + 6 * i) + (21 + 6 * i) + (21 + 6 * j + 1) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * j + 1)) - max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * j + 1)) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * j + 1))); omega
  have h3 : k3 (heap i) (heap i) (heap j + 1) = 7 ∨ k3 (heap i) (heap i) (heap j + 1) = 10 := by
    simp only [k3, heap]; have := nm_spec 8 3 (max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * j + 1)) - ((21 + 6 * i) + (21 + 6 * i) + (21 + 6 * j + 1) - min (21 + 6 * i) (min (21 + 6 * i) (21 + 6 * j + 1)) - max (21 + 6 * i) (max (21 + 6 * i) (21 + 6 * j + 1)))); omega
  rcases h3 with h3 | h3
  · simp only [good, h1, h2, h3]
    decide +kernel
  · simp only [good, h1, h2, h3]
    decide +kernel

end M120Aux

open M120Aux in
theorem Prove2MePlambeckSiegel03312.infinite_quotient (i j : ℕ) (hij : i < j) :
    winning [heap i,heap i,heap i+1] ∧ ¬ winning [heap i,heap i,heap j+1] ∧
    ¬ equivalent [heap i+1] [heap j+1] := by
  have hA : winning [heap i,heap i,heap i+1] := (winning3 _ _ _).2 (good_a i)
  have hB : ¬ winning [heap i,heap i,heap j+1] := by
    rw [winning3, good_b i j hij]; simp
  refine ⟨hA, hB, fun h => hB ((h [heap i, heap i]).1 hA)⟩
