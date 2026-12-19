module

public import Conjectures.MajorityRegular.PairedPrices

/-!
# Transferring weight to earlier marks
-/

@[expose] public section

/-! Use the list transfer at the exact pivot level. Price the exact
remaining intersection at each step. Fifteen steps, with payments
in units of 10⁻⁵. -/

namespace RegularMajority.Paired

open Finset
open RegularMajority.Smooth (tally tally_cap edge)
open RegularMajority.ListBound (Moves)
open RegularMajority.ListBound (g raw denom denom_pos ticket ticket_bound ceil_bound)

structure Plan where
  hi : ℕ
  a : ℕ
  b : ℕ
  c : ℕ
  d : ℕ
  e : ℕ
  r32 : ℕ
  r33 : ℕ
  r34 : ℕ
  r35 : ℕ
  r36 : ℕ

def usePlan (m w : ℕ) (f : Plan → Bool) : Bool :=
  if m = 76 then
    if w ≤ 0 then f ⟨0,216169,719070,535467,439380,10,0,8302,33088,90077,99483⟩
    else if w ≤ 2 then f ⟨2,212303,738024,280714,712134,10,0,5787,26421,77249,88997⟩
    else if w ≤ 5 then f ⟨5,210621,748582,74309,958744,10,0,0,12701,53151,74639⟩
    else if w ≤ 12 then f ⟨12,220729,724808,10,1165053,10,0,0,0,14249,47543⟩
    else if w ≤ 30 then f ⟨30,316260,594066,10,1475210,10,0,0,0,0,0⟩
    else f ⟨75,292764,593233,10,1769755,10,0,0,0,0,0⟩
  else if m = 75 then
    if w ≤ 2 then f ⟨2,209526,755834,6535,1025999,10,0,1996,18315,64560,79858⟩
    else if w ≤ 7 then f ⟨7,222000,726976,10,1143228,10,0,419,0,25529,57712⟩
    else if w ≤ 18 then f ⟨18,314378,608977,10,1387163,10,0,0,0,0,24462⟩
    else f ⟨74,340740,528402,10,1916213,10,0,0,0,0,0⟩
  else if m = 74 then
    if w ≤ 2 then f ⟨2,212403,740255,10,1119103,10,0,0,7867,46224,70528⟩
    else if w ≤ 7 then f ⟨7,285118,656260,10,1252549,10,0,0,0,17388,50870⟩
    else if w ≤ 17 then f ⟨17,278602,634711,10,1488263,10,0,0,0,0,22238⟩
    else f ⟨73,414517,436040,10,2092645,10,0,0,0,0,0⟩
  else if m = 73 then
    if w ≤ 2 then f ⟨2,200150,835095,10,183146,896106,325,0,12392,53252,67521⟩
    else if w ≤ 8 then f ⟨8,201580,821810,10,10,1194703,0,0,0,17563,46963⟩
    else if w ≤ 25 then f ⟨25,208127,768498,10,10,1522765,0,0,0,0,1936⟩
    else f ⟨72,212549,740307,10,10,1913033,0,0,0,0,0⟩
  else if m = 72 then
    if w ≤ 2 then f ⟨2,199732,839140,10,10,1143778,0,0,5684,39922,60342⟩
    else if w ≤ 8 then f ⟨8,204083,801463,10,10,1297768,0,0,0,9274,40325⟩
    else if w ≤ 24 then f ⟨24,213730,753366,10,10,1644545,0,0,0,0,0⟩
    else f ⟨71,225868,718067,10,10,2090476,0,0,0,0,0⟩
  else
    if w ≤ 4 then f ⟨4,204733,797815,10,10,1316670,0,0,0,16203,46230⟩
    else if w ≤ 14 then f ⟨14,219893,752653,10,10,1600910,0,0,0,0,20074⟩
    else f ⟨70,266169,666154,10,10,2308421,0,0,0,0,0⟩

def cash (p : Plan) (k : ℕ) :=
  if k = 15 then p.a else if k = 10 then p.b else if k = 2 then p.c else
  if k = 1 then p.d else if k = 0 then p.e else 0

def share (p : Plan) (k j z : ℕ) : ℕ :=
  if 37 ≤ j + (14-k) then z else if k = 4 then
    let r := if j = 22 then p.r32 else if j = 23 then p.r33 else if j = 24 then p.r34
             else if j = 25 then p.r35 else if j = 26 then p.r36 else 0
    min z (z*r/100000)
  else 0

/-- The lower bound uses the original upper width even after erasures. -/
def grid (m : ℕ) (p : Plan) : ℕ → ℕ → ℕ
  | 0, _ => cash p 0
  | k+1, j =>
    let n := m-15+k
    let a := grid m p k (j-1)
    let b := grid m p k j
    cash p (k+1) + (j * (3*a - 2 * share p k (j-1) a) +
      (n-j-p.hi) * share p k j b) / n

/-- The upper bound keeps the exact remaining width. -/
def tariff (m : ℕ) (p : Plan) : ℕ → ℕ → ℕ
  | 0, _ => cash p 0
  | k+1, w =>
    let n := m-15+k
    let z := 21 * (20*(n-w)*tariff m p k w + 17*w*tariff m p k (w-1))
    cash p (k+1) + (z + (400*n-1)) / (400*n)

def valid (m w : ℕ) (p : Plan) : Bool :=
  decide (w ≤ p.hi) && decide (tariff m p 15 w ≤ 1000 * cap m) &&
  checkBelow (fun j => decide (100000 * m * raw m (j+1) ≤ grid m p 15 j * denom)) 38

def validRow (m : ℕ) := checkBelow (fun w => usePlan m w (valid m w)) m

set_option maxRecDepth 4096 in
set_option maxHeartbeats 30000000 in
theorem plan_check : checkBelow (fun i => validRow (71+i)) 6 = true := by decide +kernel

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem select_plan {m w : ℕ} (hm : 71 ≤ m) (hm' : m ≤ 76) (hw : w < m) :
    ∃ p, valid m w p = true := by
  have e : validRow (71+(m-71)) = true :=
    checked (test := fun r => validRow (71+r)) (n := 6) plan_check (show m-71 < 6 by omega)
  rw [show 71+(m-71) = m by omega] at e
  have h := checked (test := fun u => usePlan m u (valid m u)) e hw
  change usePlan m w (valid m w) = true at h
  unfold usePlan at h
  split_ifs at h <;> exact ⟨_,h⟩

noncomputable section
open scoped Classical

def G (m : ℕ) (p : Plan) (k j : ℕ) : ℝ := grid m p k j
def M (m : ℕ) (p : Plan) (k j : ℕ) : ℝ := share p k j (grid m p k j)
def C (m : ℕ) (p : Plan) (k w : ℕ) : ℝ := tariff m p k w

lemma share_le (p : Plan) (k j z : ℕ) : share p k j z ≤ z := by
  unfold share
  split
  · exact le_rfl
  split
  · exact min_le_left _ _
  exact Nat.zero_le _

lemma initial {m w : ℕ} {p : Plan} (hp : valid m w p = true) (j : ℕ) :
    100000 * m * g m 38 (j+1) ≤ G m p 15 j := by
  by_cases hj : j < 38
  · have h := checked (Bool.and_eq_true _ _ |>.mp hp).2 hj
    simp only [decide_eq_true_eq] at h
    have e := Nat.cast_le (α := ℝ) |>.mpr h
    simp only [Nat.cast_mul,Nat.cast_ofNat] at e
    rw [g,ite_eq_left (show j+1 ≤ 38 by omega),← mul_div_assoc]
    exact (div_le_iff₀ denom_pos).mpr e
  · rw [g,ite_eq_right (show ¬j+1 ≤ 38 by omega),mul_zero]
    exact Nat.cast_nonneg _

lemma grid_step (m : ℕ) (p : Plan) (k j : ℕ) :
    let n := m-15+k
    (n : ℝ) * G m p (k+1) j ≤ (n : ℝ) * cash p (k+1) +
      j * (3 * G m p k (j-1) - 2 * M m p k (j-1)) + ((n-j-p.hi : ℕ) : ℝ) * M m p k j := by
  intro n
  let a := grid m p k (j-1)
  let r := share p k (j-1) a
  have he : 2*r ≤ 3*a := by
    have : r ≤ a := share_le _ _ _ _
    omega
  have h : n * grid m p (k+1) j ≤ n * cash p (k+1) + j * (3*a - 2*r) +
      (n-j-p.hi) * share p k j (grid m p k j) := by
    rw [grid,Nat.mul_add,add_assoc]
    exact Nat.add_le_add_left (Nat.mul_div_le _ _) _
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub he,Nat.cast_ofNat] at e
  unfold G M
  exact e

lemma tariff_step (m : ℕ) (p : Plan) (k w : ℕ) (hn : 0 < m-15+k) :
    let n := m-15+k
    (n : ℝ) * cash p (k+1) +
      (w * (C m p k (w-1) * rho) + ((n-w : ℕ) : ℝ) * C m p k w) * L ≤
        (n : ℝ) * C m p (k+1) w := by
  intro n
  have h : 400*n * cash p (k+1) +
      21 * (20*(n-w)*tariff m p k w + 17*w*tariff m p k (w-1)) ≤
      400*n * tariff m p (k+1) w := by
    rw [tariff,Nat.mul_add (400*n) (cash p (k+1))]
    exact Nat.add_le_add_left (ceil_bound _ _ (Nat.mul_pos (by decide : 0 < 400) hn)) _
  have e := Nat.cast_le (α := ℝ) |>.mpr h
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] at e
  unfold C rho L
  linarith only [e]

end

/-! ## One-site comparison

A hit can be redrawn freely.
Outside W an unchanged miss is also available. The functions u and r
below may be any next weight and any reserve between zero and u.
-/

noncomputable section
open scoped Classical

variable {V : Type*} [Fintype V] {b : Draw V} {A W : Finset V}
  {E F : Draw V → Prop} {x : V} {B : ℝ} {p : Plan} {k m : ℕ}

def price (W : Finset V) (x : V) : ℝ := if x ∈ W then rho else 1

omit [Fintype V] in
lemma price_nn (W : Finset V) (x : V) : 0 ≤ price W x := by
  unfold price
  split
  · exact rhonn
  · exact zero_le_one

/-- The next event may depend on which site is marked. -/
def Funded (b : Draw V) : ℕ → Finset V → Finset V → (Draw V → Prop) → ℝ → Prop
  | 0, _, _, E, B => mass E ≤ B
  | k+1, A, W, E, B => mass E ≤ B ∧
      ∀ x ∈ A, ∃ F, Moves b W x E F ∧
        Funded b k (A.erase x) (W.erase x) F (price W x * L * B)

omit [Fintype V] in
lemma tickets (m : ℕ) (p : Plan) (k : ℕ) (b c : Draw V)
    (ha : A.card = m-15+k) (hw : W.card ≤ p.hi) :
    (A.card : ℝ) * G m p (k+1) (hits A b c) ≤ (A.card : ℝ) * cash p (k+1) +
      ∑ x ∈ A, ticket (G m p k) (M m p k) A W b c x := by
  let D := (A.filter fun x => ¬c x = b x).filter fun x => x ∉ W
  have sub : A ⊆ (A.filter fun x => c x = b x) ∪ (W ∪ D) := by
    intro x hx
    by_cases h : c x = b x
    · exact mem_union_left _ (mem_filter.mpr ⟨hx,h⟩)
    apply mem_union_right
    by_cases h' : x ∈ W
    · exact mem_union_left _ h'
    exact mem_union_right _ (mem_filter.mpr ⟨mem_filter.mpr ⟨hx,h⟩,h'⟩)
  have size := (card_le_card sub).trans (card_union_le _ _)
  have hi : m-15+k - hits A b c - p.hi ≤ D.card := by
    have := card_union_le W D
    unfold hits
    omega
  unfold ticket
  rw [sum_ite,sum_ite,sum_const,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,
    smul_zero,add_zero,ha,← add_assoc]
  exact (grid_step m p k _).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi) (Nat.cast_nonneg _)))

omit [Fintype V] in
lemma sum_prices (h : W ⊆ A) (f : ℕ → ℝ) (B : ℝ) :
    ∑ x ∈ A, f (W.erase x).card * (price W x * L * B) =
      (W.card * (f (W.card-1) * rho) + ((A.card-W.card : ℕ) : ℝ) * f W.card) * L * B := by
  have e : (A.filter fun x => x ∈ W) = W := by
    ext x
    exact mem_filter.trans ⟨fun h => h.2,fun hw => ⟨h hw,hw⟩⟩
  have hc := card_filter_add_card_filter_not (s := A) (fun x => x ∈ W)
  rw [e] at hc
  have hd : (A.filter fun x => x ∉ W).card = A.card - W.card := by omega
  have eq (x : V) :
      f (W.erase x).card * (price W x * L * B) =
        if x ∈ W then f (W.card-1) * (rho*L*B) else f W.card * (L*B) := by
    by_cases hx : x ∈ W
    · simp [card_erase_of_mem hx,price,hx]
    · simp [price,hx]
  simp_rw [eq]
  rw [sum_ite,e,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,hd]
  ring

/-- Iterate the conditional comparison with the actual remaining width.
The initial width upper bound in the grid remains valid after erasures. -/
theorem transfer_aux (hm : 16 ≤ m) (ha : A.card = m-16+k) (hw : W ⊆ A)
    (hu : W.card ≤ p.hi) (h : Funded b k A W E B) :
    tally (fun c => G m p k (hits A b c)) E ≤ C m p k W.card * B := by
  induction k generalizing A W E B with
  | zero =>
    exact (tally_cap (H := C m p 0 W.card) (fun _ => le_rfl) E).trans
      (mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _))
  | succ k ih =>
    rw [Funded] at h
    have hb := (mass_nn _).trans h.1
    have size : A.card = m-15+k := by omega
    have step (x : V) (hx : x ∈ A) :
        tally (fun c => ticket (G m p k) (M m p k) A W b c x) E ≤
          C m p k (W.erase x).card * (price W x * L * B) := by
      obtain ⟨F,mv,hf⟩ := h.2 x hx
      refine (ticket_bound hx mv _ _ (fun _ => Nat.cast_nonneg _)
        (fun _ => Nat.cast_le.mpr (share_le _ _ _ _))).trans
        (ih ?_ (erase_subset_erase x hw) (le_trans (card_le_card (erase_subset _ _)) hu) hf)
      rw [card_erase_of_mem hx]
      omega
    have all := sum_le_sum step
    unfold tally at all
    rw [sum_comm,sum_prices hw] at all
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < A.card by exact_mod_cast (show 0 < A.card by omega))
    have base : (A.card : ℝ) * (cash p (k+1) : ℝ) * mass E ≤
        (A.card : ℝ) * cash p (k+1) * B :=
      mul_le_mul_of_nonneg_left h.1 (by positivity)
    refine le_trans ?_ ((add_le_add base all).trans ?_)
    · unfold tally mass
      rw [mul_sum,mul_sum,← sum_add_distrib]
      apply sum_le_sum
      intro c _
      rw [← sum_mul,← add_mul,← mul_assoc]
      exact mul_le_mul_of_nonneg_right (tickets m p k b c size hu) (mark_nn _)
    · rw [size,← add_mul,← mul_assoc _ (C m p (k+1) W.card) B]
      exact mul_le_mul_of_nonneg_right (tariff_step m p k W.card (by omega)) hb

/-- The target is a pivotal row of length m. The event E is one
possible explanation of the missing alternative at the chosen site. -/
theorem weighted_comparison (hm : 71 ≤ m) (hm' : m ≤ 76) (ha : A.card = m-1)
    (hw : W ⊆ A) (h : Funded b 15 A W E B) :
    m * tally (edge A b (g m 38)) E ≤ limit m * B := by
  have hw' := card_le_card hw
  obtain ⟨p,hp⟩ := select_plan hm hm' (show W.card < m by omega)
  have check := hp
  simp only [valid,Bool.and_eq_true,decide_eq_true_eq] at check
  have main := transfer_aux (m := m) (by omega) (by omega) hw check.1.1 h
  have hb : 0 ≤ B := by
    rw [Funded] at h
    exact (mass_nn _).trans h.1
  have hl : C m p 15 W.card ≤ (100000:ℝ) * limit m := by
    have e : C m p 15 W.card ≤ (1000:ℝ) * cap m := by
      unfold C
      exact_mod_cast check.1.2
    unfold limit
    linarith only [e]
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < 100000 by norm_num)
  rw [← mul_assoc,← mul_assoc]
  refine le_trans ?_ (main.trans (mul_le_mul_of_nonneg_right hl hb))
  unfold tally edge
  rw [mul_sum]
  apply sum_le_sum
  intro c _
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (initial hp _) (mark_nn _)

end

end RegularMajority.Paired
