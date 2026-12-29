import WildThreeBad
import Mathlib.Data.Fintype.Powerset
import WildThreeSides
import WildThreeFills
import Mathlib.Data.Fin.VecNotation
import WildProjectionDefs

/-!
# Conditional price when the first team is fixed

Each choice of row labels determines exactly which A points occur
and how many B and D points occur. The first coordinate of each word
records a subset of A by the sum of its distinct powers of two.
The other two coordinates still count points. A unit of price pays
for 144 assignments to the two free teams.
-/

namespace WildFour.Factorization
open Finset ThreeProfile

def projectionPrice (π : ThreeSlot ≃ Fin 6) (ws : List (ℕ × ℕ × ℕ)) : ℕ :=
  ∑ I : Finset (Fin 2), ∑ J : Finset (Fin 2), ∑ K : Finset (Fin 2),
    if I.card + J.card + K.card = 0 then 0 else
      countWeights ws ((∑ i ∈ selectedSlots I J, 2^(π i).val), 2*J.card+K.card, 2*K.card+I.card) *
        (slots (2*J.card+K.card) * slots (2*K.card+I.card) / 144)

/-- The division in the conditional price is exact for every choice
of row labels. Each free team contributes a multiple of twelve. -/
theorem slots_scale (q r : ℕ) (hq : q ≤ 6) (hr : r ≤ 6) :
    144 * (slots q * slots r / 144) = slots q * slots r := by
  have twelve : ∀ n : Fin 7, 12 ∣ slots n.val := by decide
  exact Nat.mul_div_cancel' (Nat.mul_dvd_mul (twelve ⟨q,Nat.lt_succ_of_le hq⟩)
    (twelve ⟨r,Nat.lt_succ_of_le hr⟩))

end WildFour.Factorization

/-!
# Packing the subset counts into one natural number

The coordinates have radices 64 and 7. Each address reserves ten bits,
more than enough for all the submultisets of nine labelled occurrences.
-/

namespace WildFour.Factorization.ThreeProfile

def address (t : ℕ × ℕ × ℕ) : ℕ := 10 * (t.1 + 64 * (t.2.1 + 7 * t.2.2))

def fastpoly : List (ℕ × ℕ × ℕ) → ℕ
  | [] => 1
  | x :: xs => fastpoly xs * (1 + (1 <<< address x))

def packed (ws : List (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ) : ℕ :=
  (fastpoly ws >>> address w) % 1024

private theorem address_add (t u : ℕ × ℕ × ℕ) : address (t + u) = address t + address u := by
  simp only [address, Prod.fst_add, Prod.snd_add]
  omega

private theorem address_gap {t w : ℕ × ℕ × ℕ} (ht : t ≤ (63,6,6)) (hw : w ≤ (63,6,6)) :
    w = t ∨ address t + 10 ≤ address w ∨ address w + 10 ≤ address t := by
  rcases t with ⟨a,b,c⟩
  rcases w with ⟨d,e,f⟩
  change a ≤ 63 ∧ b ≤ 6 ∧ c ≤ 6 at ht
  change d ≤ 63 ∧ e ≤ 6 ∧ f ≤ 6 at hw
  simp only [Prod.mk.injEq, address]
  omega

private theorem fastpoly_eq (ws : List (ℕ × ℕ × ℕ)) :
    fastpoly ws =
      (((ws : Multiset (ℕ × ℕ × ℕ)).powerset.map Multiset.sum).map
        (fun t => 2 ^ address t)).sum := by
  induction ws with
  | nil => simp [fastpoly, address]
  | cons x xs ih =>
    simp only [fastpoly, ih, Nat.shiftLeft_eq, one_mul, mul_add, mul_one,
      ← Multiset.cons_coe, Multiset.powerset_cons, Multiset.map_add, Multiset.sum_add]
    rw [add_right_inj, ← Multiset.sum_map_mul_right]
    simp only [Multiset.map_map]
    congr 1
    apply Multiset.map_congr rfl
    intro s _
    simp only [Function.comp_apply, Multiset.sum_cons, address_add, Nat.pow_add, mul_comm]

/-- The contribution below the requested address is bounded by the number of
terms times one place value at the previous address. -/
private theorem split_at (S : Multiset (ℕ × ℕ × ℕ)) (w : ℕ × ℕ × ℕ)
    (hs : ∀ t ∈ S, t ≤ (63,6,6)) (hw : w ≤ (63,6,6)) :
    ∃ lo hi : ℕ,
      (S.map (fun t => 2 ^ address t)).sum = lo + (S.count w + 1024 * hi) * 2 ^ address w ∧
      1024 * lo ≤ S.card * 2 ^ address w := by
  induction S using Multiset.induction_on with
  | empty => exact ⟨0, 0, by simp⟩
  | cons t S ih =>
    obtain ⟨lo, hi, eq, bound⟩ := ih (fun u h => hs u (Multiset.mem_cons_of_mem h))
    rw [Multiset.map_cons, Multiset.sum_cons, eq, Multiset.card_cons, Multiset.count_cons]
    rcases address_gap (hs t (Multiset.mem_cons_self _ _)) hw with rfl | lt | gt
    · refine ⟨lo, hi, ?_, ?_⟩
      · rw [ite_eq_left rfl]
        ring
      · exact bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    · have ne : w ≠ t := by rintro rfl; omega
      have low : 1024 * 2 ^ address t ≤ 2 ^ address w := by
        rw [show 1024 = 2 ^ 10 from rfl, ← Nat.pow_add, add_comm]
        exact Nat.pow_le_pow_right (by decide) lt
      refine ⟨2 ^ address t + lo, hi, ?_, ?_⟩
      · rw [ite_eq_right ne, add_zero, add_assoc]
      · rw [mul_add, add_mul, one_mul]
        omega
    · have ne : w ≠ t := by rintro rfl; omega
      obtain ⟨n, hn⟩ := Nat.exists_eq_add_of_le gt
      refine ⟨lo, hi + 2 ^ n, ?_, ?_⟩
      · rw [ite_eq_right ne, hn, Nat.pow_add, Nat.pow_add, show 2 ^ 10 = 1024 from rfl]
        ring
      · exact bound.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))

/-- Reading ten bits gives the number of subsets of the requested weight,
including all multiplicities when several entries coincide. -/
theorem packed_eq {ws : List (ℕ × ℕ × ℕ)} {w : ℕ × ℕ × ℕ} (len : ws.length ≤ 9)
    (small : ws.sum ≤ (63,6,6)) (smallw : w ≤ (63,6,6)) :
    packed ws w = countWeights ws w := by
  let S := (ws : Multiset (ℕ × ℕ × ℕ)).powerset.map Multiset.sum
  have hs : ∀ t ∈ S, t ≤ (63,6,6) := by
    intro t ht
    obtain ⟨T,mem,rfl⟩ := Multiset.mem_map.mp ht
    obtain ⟨U,eq⟩ := Multiset.le_iff_exists_add.mp (Multiset.mem_powerset.mp mem)
    rw [← Multiset.sum_coe, eq, Multiset.sum_add] at small
    refine le_trans ?_ small
    exact ⟨Nat.le_add_right .., Nat.le_add_right .., Nat.le_add_right ..⟩
  have card : S.card < 1024 := by
    unfold S
    rw [Multiset.card_map, Multiset.card_powerset, Multiset.coe_card]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide) len) (by decide)
  obtain ⟨lo, hi, eq, bound⟩ := split_at S w hs smallw
  have pos : 0 < 2 ^ address w := Nat.pow_pos (by decide)
  have lt : lo < 2 ^ address w :=
    Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt bound ((Nat.mul_lt_mul_right pos).mpr card))
  rw [packed, Nat.shiftRight_eq_div_pow, fastpoly_eq, eq, Nat.add_mul_div_right _ _ pos,
    Nat.div_eq_of_lt lt, zero_add, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (lt_of_le_of_lt (Multiset.count_le_card w S) card), countWeights_eq]

end WildFour.Factorization.ThreeProfile

/-!
# Conditional price by integer arithmetic

There are four choices each of the double and single rows for the fixed
team. The remaining two rows affect only the team sizes, so their four
choices use just three coefficients with multiplicities one, two, one.
-/

namespace WildFour.Factorization
open Finset ThreeProfile

private def rowChoices (f : Fin 2 → ℕ) (g : ℕ → ℕ → ℕ) : ℕ :=
  g 0 0 + (g (f 0) 1 + (g (f 1) 1 + g (f 0 + f 1) 2))

private def pairMask (π : ThreeSlot ≃ Fin 6) (i : Fin 2) : ℕ :=
  2 ^ (π (.inl (i,0))).val + 2 ^ (π (.inl (i,1))).val

private def singleMask (π : ThreeSlot ≃ Fin 6) (i : Fin 2) : ℕ :=
  2 ^ (π (.inr i)).val

private def termPrice (p a i j k : ℕ) : ℕ :=
  if i+j+k = 0 then 0 else
    let q := 2*j+k
    let r := 2*k+i
    ((p >>> address (a,q,r)) % 1024) * (slots q * slots r / 144)

/-- Evaluating a single packed product gives all the coefficients needed
for this layout. The empty side contributes zero. -/
def fastPrice (π : ThreeSlot ≃ Fin 6) (ws : List (ℕ × ℕ × ℕ)) : ℕ :=
  let p := fastpoly ws
  rowChoices (pairMask π) fun a i =>
    rowChoices (singleMask π) fun b j =>
      let c := termPrice p (a+b) i j
      c 0 + 2 * c 1 + c 2

private theorem rowChoices_eq (f : Fin 2 → ℕ) (g : ℕ → ℕ → ℕ) :
    rowChoices f g = ∑ I : Finset (Fin 2), g (∑ i ∈ I, f i) I.card := by
  rw [show (univ : Finset (Finset (Fin 2))) = {∅,{0},{1},{0,1}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_pair (by decide)]
  simp [rowChoices]

private theorem remaining_eq (c : ℕ → ℕ) :
    c 0 + 2 * c 1 + c 2 = ∑ K : Finset (Fin 2), c K.card := by
  rw [← rowChoices_eq (fun _ => 0) (fun _ k => c k)]
  simp [rowChoices, two_mul, add_assoc]

private theorem selectedMask (π : ThreeSlot ≃ Fin 6) (I J : Finset (Fin 2)) :
    (∑ i ∈ I, pairMask π i) + (∑ i ∈ J, singleMask π i) =
      ∑ i ∈ selectedSlots I J, 2 ^ (π i).val := by
  rw [selectedSlots, sum_disjSum, sum_product]
  simp only [show (univ : Finset (Fin 2)) = {0,1} by decide,
    sum_pair (show (0 : Fin 2) ≠ 1 by decide), pairMask, singleMask]

private theorem selectedBound (π : ThreeSlot ≃ Fin 6) (I J : Finset (Fin 2)) :
    (∑ i ∈ selectedSlots I J, 2 ^ (π i).val) ≤ 63 := by
  calc
    _ ≤ ∑ i : ThreeSlot, 2 ^ (π i).val := sum_le_sum_of_subset (subset_univ _)
    _ = ∑ j : Fin 6, 2 ^ j.val := Equiv.sum_comp π (fun j => 2 ^ j.val)
    _ = 63 := by decide

theorem fastPrice_eq (π : ThreeSlot ≃ Fin 6) {ws : List (ℕ × ℕ × ℕ)}
    (len : ws.length ≤ 9) (small : ws.sum ≤ (63,6,6)) :
    fastPrice π ws = projectionPrice π ws := by
  simp only [fastPrice, rowChoices_eq, remaining_eq, selectedMask, projectionPrice]
  refine sum_congr rfl fun I _ => sum_congr rfl fun J _ => sum_congr rfl fun K _ => ?_
  have bound (L : Finset (Fin 2)) : L.card ≤ 2 := by
    simpa only [Fintype.card_fin] using card_le_univ L
  have hI := bound I
  have hJ := bound J
  have hK := bound K
  have eq := packed_eq (w := ((∑ i ∈ selectedSlots I J, 2 ^ (π i).val),
    2*J.card+K.card, 2*K.card+I.card)) len small
      ⟨selectedBound π I J, show 2*J.card + K.card ≤ 6 by omega,
        show 2*K.card + I.card ≤ 6 by omega⟩
  rw [← eq]
  rfl

end WildFour.Factorization

/-!
# Direct price by integer arithmetic

The three row multiplicities each range from zero to two. All 26
nonempty choices read coefficients from the same packed product.
-/

namespace WildFour.Factorization
open Finset ThreeProfile

private def threeTerms (f : ℕ → ℕ) : ℕ := f 0 + f 1 + f 2

private theorem threeTerms_eq (f : ℕ → ℕ) :
    threeTerms f = ∑ i ∈ range 3, f i := by
  simp [threeTerms, sum_range_succ]

def fastDirect (P : ThreeProfile) : ℕ :=
  let p := fastpoly P.words
  threeTerms fun x => threeTerms fun y => threeTerms fun z =>
    if x+y+z = 0 then 0 else
      let a := 2*x+y
      let b := 2*y+z
      let c := 2*z+x
      (Nat.choose 2 x * Nat.choose 2 y * Nat.choose 2 z) *
        ((p >>> address (a,b,c)) % 1024) * (slots a * slots b * slots c)

def directOK (P : ThreeProfile) : Bool :=
  decide (P.words.length ≤ 9) && decide (P.words.sum ≤ (6,6,6))

theorem fastDirect_eq (P : ThreeProfile) (len : P.words.length ≤ 9)
    (small : P.words.sum ≤ (6,6,6)) : fastDirect P = P.price := by
  simp only [fastDirect, threeTerms_eq, price, coeff]
  refine sum_congr rfl fun x hx => sum_congr rfl fun y hy => sum_congr rfl fun z hz => ?_
  simp only [mem_range] at hx hy hz
  have ok := small.trans (show (6,6,6) ≤ (63,6,6) by decide)
  have eq := packed_eq (w := (2*x+y, 2*y+z, 2*z+x)) len ok
    ⟨show 2*x+y ≤ 63 by omega, show 2*y+z ≤ 6 by omega, show 2*z+x ≤ 6 by omega⟩
  rw [← eq]
  rfl

theorem fastDirect_ok (P : ThreeProfile) (h : directOK P = true) :
    fastDirect P = P.price := by
  simp only [directOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fastDirect_eq P h.1 h.2

end WildFour.Factorization

/-!
# Fixing the first team

Only the two unordered pairs of first-team points need be recorded.
The other two points occupy single positions. The failed fillings of
the remaining teams are bounded by summing the colour counts.
-/

namespace WildFour.Factorization
open Finset
open scoped Classical

def projectionPairs (π : ThreeSlot ≃ Fin 6) : Finset (Finset (Fin 6)) :=
  univ.image fun j : Fin 2 => {π (.inl (j,0)), π (.inl (j,1))}

variable {V C : Type*} [DecidableEq V] {A B D : Finset V}

/-- The two pairs of points placed in the double slots of A. -/
def doublePairs (p : ThreeSlot ≃ ↥A) : Finset (Finset V) :=
  univ.image fun j : Fin 2 => {↑(p (.inl (j,0))), ↑(p (.inl (j,1)))}

theorem doublePairs_transport (i : ↥A ≃ Fin 6) (π ρ : ThreeSlot ≃ Fin 6)
    (h : projectionPairs π ≠ projectionPairs ρ) :
    doublePairs (π.trans i.symm) ≠ doublePairs (ρ.trans i.symm) := by
  let label (x : V) := if hx : x ∈ A then i ⟨x,hx⟩ else 0
  have recover (p : ThreeSlot ≃ Fin 6) :
      (doublePairs (p.trans i.symm)).image (fun T => T.image label) = projectionPairs p := by
    unfold doublePairs projectionPairs
    rw [image_image]
    apply image_congr
    intro j _
    simp [label]
  intro eq
  exact h (by rw [← recover π, ← recover ρ, eq])

variable (F : Factorization V C)

/-- Failed completions after choosing the first team's slots. -/
noncomputable def projectionLost (z : V) (A B D : Finset V) (p : ThreeSlot ≃ ↥A) : ℕ :=
  (univ.filter fun q : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
    ∃ c, F.SpoiledSeven z (threeRows (p,q)) c).card

/-- Each of the 3600 units of conditional cost represents 144 of the
518400 labelled completions. -/
theorem projectionLost_le [Fintype C] {z : V} (p : ThreeSlot ≃ ↥A) (cost : C → ℕ)
    (h : ∀ c, (univ.filter fun q : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
      F.SpoiledSeven z (threeRows (p,q)) c).card ≤ 144 * cost c) :
    F.projectionLost z A B D p ≤ 144 * ∑ c, cost c := by
  let bad (c : C) := univ.filter fun q : (ThreeSlot ≃ ↥B) × (ThreeSlot ≃ ↥D) =>
    F.SpoiledSeven z (threeRows (p,q)) c
  unfold projectionLost
  rw [mul_sum]
  refine (card_le_card (t := univ.biUnion bad) ?_).trans
    (card_biUnion_le.trans (sum_le_sum (fun c _ => h c)))
  intro q hq
  simp only [mem_filter] at hq
  obtain ⟨_, c, fail⟩ := hq
  exact mem_biUnion.mpr ⟨c, mem_univ _, mem_filter.mpr ⟨mem_univ _, fail⟩⟩

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

/-- The forty-five choices of two singleton positions and two unordered pairs. -/
def chargeRows : Fin 45 → Fin 6 → Fin 6 := ![
  ![2,3,4,5,0,1],
  ![2,4,3,5,0,1],
  ![2,5,3,4,0,1],
  ![1,3,4,5,0,2],
  ![1,4,3,5,0,2],
  ![1,5,3,4,0,2],
  ![1,2,4,5,0,3],
  ![1,4,2,5,0,3],
  ![1,5,2,4,0,3],
  ![1,2,3,5,0,4],
  ![1,3,2,5,0,4],
  ![1,5,2,3,0,4],
  ![1,2,3,4,0,5],
  ![1,3,2,4,0,5],
  ![1,4,2,3,0,5],
  ![0,3,4,5,1,2],
  ![0,4,3,5,1,2],
  ![0,5,3,4,1,2],
  ![0,2,4,5,1,3],
  ![0,4,2,5,1,3],
  ![0,5,2,4,1,3],
  ![0,2,3,5,1,4],
  ![0,3,2,5,1,4],
  ![0,5,2,3,1,4],
  ![0,2,3,4,1,5],
  ![0,3,2,4,1,5],
  ![0,4,2,3,1,5],
  ![0,1,4,5,2,3],
  ![0,4,1,5,2,3],
  ![0,5,1,4,2,3],
  ![0,1,3,5,2,4],
  ![0,3,1,5,2,4],
  ![0,5,1,3,2,4],
  ![0,1,3,4,2,5],
  ![0,3,1,4,2,5],
  ![0,4,1,3,2,5],
  ![0,1,2,5,3,4],
  ![0,2,1,5,3,4],
  ![0,5,1,2,3,4],
  ![0,1,2,4,3,5],
  ![0,2,1,4,3,5],
  ![0,4,1,2,3,5],
  ![0,1,2,3,4,5],
  ![0,2,1,3,4,5],
  ![0,3,1,2,4,5]
]

def chargeSlotIndex : ThreeSlot → Fin 6
  | .inl (i,j) => ⟨2*i.val+j.val, by omega⟩
  | .inr i => ⟨4+i.val, by omega⟩

noncomputable def chargeLayout (l : Fin 45) : ThreeSlot ≃ Fin 6 :=
  Equiv.ofBijective (fun s => chargeRows l (chargeSlotIndex s)) (by
    revert l
    decide)

def chargeSingles (π : ThreeSlot ≃ Fin 6) : Finset (Fin 6) :=
  {π (.inr 0), π (.inr 1)}

def chargeTriple (π : ThreeSlot ≃ Fin 6) (j : Fin 2) : ℕ :=
  2^(π (.inl (j,0))).val + 2^(π (.inl (j,1))).val + 2^(π (.inr 0)).val

def chargeSplits (π : ThreeSlot ≃ Fin 6) : Finset ℕ :=
  {min (chargeTriple π 0) (63-chargeTriple π 0),
   min (chargeTriple π 1) (63-chargeTriple π 1)}

theorem chargeSingles_card (l : Fin 45) : (chargeSingles (chargeLayout l)).card = 2 := by
  revert l
  decide

theorem chargeSplits_card (l : Fin 45) : (chargeSplits (chargeLayout l)).card = 2 := by
  revert l
  decide

end WildFour.Factorization

namespace WildFour.Factorization
open Finset ThreeProfile

def chargeD (j : Fin 45) (o : Bool) : Fin 6 := chargeRows j (if o then 5 else 4)
def chargeE (j : Fin 45) (o : Bool) : Fin 6 := chargeRows j (if o then 4 else 5)

def chargeHomeWordsAt (j : Fin 45) (o : Bool) (v : Fin 2) : List (ℕ × ℕ × ℕ) :=
  [(2^(chargeRows j 0).val + 2^(chargeRows j 1).val,0,0),
   (2^(chargeRows j 2).val + 2^(chargeRows j 3).val,0,0),
   (2^(chargeD j o).val,0,0)] ++ List.replicate (5+v.val) (0,1,1)

noncomputable def chargeHomeFormulaAt (π : ThreeSlot ≃ Fin 6) (j : Fin 45) (o : Bool) (v : Fin 2) : ℕ :=
  80*(1+2*v.val)*(if chargeD j o ∈ chargeSingles π then 1 else 0) +
  80*(2+v.val)*(if chargeE j o ∈ chargeSingles π then 1 else 0) +
  180*(1+v.val)*(chargeSplits π ∩ chargeSplits (chargeLayout j)).card

def chargeNonhomeWords (e : Fin 6) (t : Fin 3) (swap : Bool) : List (ℕ × ℕ × ℕ) :=
  let u := if t = 1 then 1 else 0
  let v := if t = 2 then 1 else 0
  let ws := ((List.finRange 6).filter (fun i => i != e || v == 1)).map (fun i => (2^i.val,0,1)) ++
    List.replicate (2+u) (0,2,0) ++ List.replicate (1-u) (0,1,0)
  if swap then ws.map (fun w => (w.1,w.2.2,w.2.1)) else ws

def chargeNonhomeCost (t : Fin 3) : ℕ :=
  if t = 0 then 152 else if t = 1 then 0 else 304

set_option maxRecDepth 10000 in
set_option maxHeartbeats 2000000 in
theorem chargePairs_injective : Function.Injective (fun l => projectionPairs (chargeLayout l)) := by
  decide

end WildFour.Factorization

/-! # The cost of one oriented layout -/

namespace WildFour.Factorization
open Finset
open scoped Classical

abbrev ProjMove := Fin 45 × Bool

noncomputable def projSingles (i : ProjMove) : Finset (Fin 6) :=
  chargeSingles (chargeLayout i.1)

noncomputable def projSplits (i : ProjMove) : Finset ℕ :=
  chargeSplits (chargeLayout i.1)

noncomputable def projBase (i : ProjMove) : ℕ :=
  12 * 152 + 80 * (6 - (if 4 ∈ projSingles i then 1 else 0) -
    2 * (if 5 ∈ projSingles i then 1 else 0))

noncomputable def projExtra (T : ProjProfiles) (q : ProjPlacement) (i : ProjMove)
    (j : Fin 3) : ℕ :=
  fastPrice (chargeLayout i.1) (if i.2 then (q.words T j).map projectionFlip else q.words T j)

noncomputable def projExtras (T : ProjProfiles) (q : ProjPlacement) (i : ProjMove) : ℕ :=
  projExtra T q i 0 + projExtra T q i 1 + projExtra T q i 2

variable {V C : Type*} [DecidableEq V] (F : Factorization V C)

noncomputable def projFailures (z : V) (M : Fin 3 → Finset V) (ix : ↥(M 0) ≃ Fin 6)
    (i : ProjMove) (c : C) : ℕ :=
  let p := (chargeLayout i.1).trans ix.symm
  if i.2 then
    (univ.filter (fun w : (ThreeSlot ≃ ↥(M 2)) × (ThreeSlot ≃ ↥(M 1)) =>
      F.SpoiledSeven z (threeRows (p,w)) c)).card
  else
    (univ.filter (fun w : (ThreeSlot ≃ ↥(M 1)) × (ThreeSlot ≃ ↥(M 2)) =>
      F.SpoiledSeven z (threeRows (p,w)) c)).card

end WildFour.Factorization

namespace WildFour.Factorization
open Finset

/-- Count membership over a family of layouts. -/
def budgetInc {L P : Type*} [DecidableEq P] (W : Finset L)
    (sets : L → Finset P) (p : P) : ℕ :=
  ∑ i ∈ W, if p ∈ sets i then 1 else 0

end WildFour.Factorization
