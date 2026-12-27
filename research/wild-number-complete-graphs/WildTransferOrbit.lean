import WildTransferDefs

/-!
# Recovering the two old doubles from an orbit bit

Each stage of the index sorts two digits before radix encoding.
Reading the remainder and quotient therefore recovers the unordered
pair exactly. The bit in the coverage theorem then supplies both a
representative row and a relabelling fixing the root.
-/

namespace WildFour.Factorization.Rooted.Transfer
open Finset WildExtensions

def Same (a b : Pairing) : Prop := a = b ∨ a = b.swap

def relabelPair (σ : List ℕ) (p : Pairing) : Pairing := (relabel σ p.1, relabel σ p.2)

theorem mem_pairs {p : Pairing} : p ∈ WildExtensions.pairs ↔
    p.1 ∈ edges ∧ p.2 ∈ edges ∧ p.1 < p.2 ∧ p.1 &&& p.2 = 0 := by
  simp only [WildExtensions.pairs, List.mem_flatMap, List.mem_map, List.mem_filter, Bool.and_eq_true,
    decide_eq_true_eq, beq_iff_eq]
  constructor
  · rintro ⟨a, ha, b, ⟨hb, lt, dis⟩, rfl⟩
    exact ⟨ha, hb, lt, dis⟩
  rintro ⟨ha, hb, lt, dis⟩
  exact ⟨_, ha, _, ⟨hb, lt, dis⟩, rfl⟩

private theorem read_pair {r a b x y : ℕ} (ha : a < r) (hb : b < r)
    (hx : x < r) (hy : y < r) (eq : pairIndex r a b = pairIndex r x y) :
    a = x ∧ b = y ∨ a = y ∧ b = x := by
  unfold pairIndex at eq
  have hi := congrArg (· % r) eq
  rw [Nat.mul_add_mod, Nat.mul_add_mod, Nat.mod_eq_of_lt (max_lt ha hb),
    Nat.mod_eq_of_lt (max_lt hx hy)] at hi
  rw [hi] at eq
  have lo := Nat.mul_left_cancel (Nat.zero_lt_of_lt ha) (Nat.add_right_cancel eq)
  omega

private def ValidEdges (p : Pairing) : Prop := p.1 ∈ edges ∧ p.2 ∈ edges

private theorem edges_read {x y : ℕ} (hx : x ∈ edges) (hy : y ∈ edges)
    (eq : edges.idxOf x = edges.idxOf y) : x = y := by
  have h := List.getElem?_idxOf hx
  rw [eq, List.getElem?_idxOf hy] at h
  exact (Option.some.inj h).symm

private theorem edge_bound {x : ℕ} (hx : x ∈ edges) : edges.idxOf x < 15 :=
  List.idxOf_lt_length_of_mem hx

private theorem double_read {p q : Pairing} (hp : ValidEdges p) (hq : ValidEdges q)
    (eq : doubleIndex p = doubleIndex q) : Same p q := by
  rcases read_pair (edge_bound hp.1) (edge_bound hp.2) (edge_bound hq.1)
      (edge_bound hq.2) eq with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl (Prod.ext (edges_read hp.1 hq.1 h) (edges_read hp.2 hq.2 k))
  exact Or.inr (Prod.ext (edges_read hp.1 hq.2 h) (edges_read hp.2 hq.1 k))

private theorem double_bound {p : Pairing} (hp : ValidEdges p) : doubleIndex p < 225 := by
  have := edge_bound hp.1
  have := edge_bound hp.2
  unfold doubleIndex pairIndex
  omega

/-- The lookup of a nonedge returns 15. Such a lookup would make
the encoded double divisible by 15. Genuine doubles have nonzero
remainder since their two edges have distinct indices below 15. -/
private theorem nonzero {p : Pairing} (hp : p ∈ WildExtensions.pairs) : doubleIndex p % 15 ≠ 0 := by
  obtain ⟨x, y, lt, _⟩ := mem_pairs.mp hp
  have ne := mt (edges_read x y) lt.ne
  have := edge_bound x
  have := edge_bound y
  unfold doubleIndex pairIndex
  omega

private theorem valid_of_nonzero {p : Pairing} (h : doubleIndex p % 15 ≠ 0) :
    ValidEdges p := by
  have a : edges.idxOf p.1 ≤ 15 := List.idxOf_le_length
  have b : edges.idxOf p.2 ≤ 15 := List.idxOf_le_length
  unfold doubleIndex pairIndex at h
  exact ⟨List.idxOf_lt_length_iff.mp (show edges.idxOf p.1 < 15 by omega),
    List.idxOf_lt_length_iff.mp (show edges.idxOf p.2 < 15 by omega)⟩

private theorem decode_double {p q : Pairing} (hq : q ∈ WildExtensions.pairs)
    (eq : doubleIndex p = doubleIndex q) : Same p q := by
  have ok := nonzero hq
  exact double_read (valid_of_nonzero (eq.symm ▸ ok)) (valid_of_nonzero ok) eq

/-- A bit for a genuine pattern identifies even an arbitrary input
pair of pairs, up to the two stages of sorting. -/
private theorem decode_pattern {a b p q : Pairing} (hp : p ∈ WildExtensions.pairs) (hq : q ∈ WildExtensions.pairs)
    (eq : pairIndex 225 (doubleIndex a) (doubleIndex b) =
      pairIndex 225 (doubleIndex p) (doubleIndex q)) :
    (Same a p ∧ Same b q) ∨ (Same a q ∧ Same b p) := by
  have lp := nonzero hp
  have lq := nonzero hq
  have nz : max (doubleIndex a) (doubleIndex b) % 15 ≠ 0 := by
    unfold pairIndex at eq
    rcases max_choice (doubleIndex p) (doubleIndex q) with h | h <;> omega
  have lim : max (doubleIndex a) (doubleIndex b) < 225 := by
    rcases max_choice (doubleIndex a) (doubleIndex b) with h | h <;>
      rw [h] at nz ⊢ <;> exact double_bound (valid_of_nonzero nz)
  obtain ⟨la, lb⟩ := max_lt_iff.mp lim
  rcases read_pair la lb (double_bound (valid_of_nonzero lp))
      (double_bound (valid_of_nonzero lq)) eq with ⟨h, k⟩ | ⟨h, k⟩
  · exact Or.inl ⟨decode_double hp h, decode_double hq k⟩
  exact Or.inr ⟨decode_double hq h, decode_double hp k⟩

theorem orbit_single {p : Pairing} (hp : p ∈ WildExtensions.pairs) :
    ∃ σ ∈ orders, Same (relabelPair σ (3,12)) p ∨ Same (relabelPair σ (6,24)) p := by
  have check : (WildExtensions.pairs.all fun q => orders.any fun s =>
      let a := relabelPair s (3,12)
      let b := relabelPair s (6,24)
      decide ((a = q ∨ a = q.swap) ∨ (b = q ∨ b = q.swap))) = true := by
    decide +kernel
  obtain ⟨σ, hs, eq⟩ := List.any_eq_true.mp (List.all_eq_true.mp check p hp)
  unfold Same
  exact ⟨σ, hs, of_decide_eq_true eq⟩

private theorem fold_hit {A : Type*} (xs : List A) (step : ℕ → A → ℕ) (k : ℕ)
    (P : A → Prop) (spec : ∀ m x, (step m x).testBit k = true ↔ m.testBit k = true ∨ P x)
    (m : ℕ) : (xs.foldl step m).testBit k = true ↔
      m.testBit k = true ∨ ∃ x ∈ xs, P x := by
  induction xs generalizing m with
  | nil => simp
  | cons a l ih =>
    rw [List.foldl_cons, ih, spec]
    simp only [List.mem_cons, or_and_right, exists_or, exists_eq_left, or_assoc]

private theorem orbit_hit {A : Type*} (xs : List A) (f : A → ℕ) (k : ℕ) :
    (xs.foldl (fun m x => m ||| f x) 0).testBit k = true ↔
      ∃ x ∈ xs, (f x).testBit k = true := by
  have h := fold_hit xs (fun m x => m ||| f x) k (fun x => (f x).testBit k = true)
    (fun _ _ => by rw [Nat.testBit_or, Bool.or_eq_true]) 0
  simpa only [Nat.zero_testBit, Bool.false_eq_true, false_or] using h

private theorem bitFor_hit (a b : Pairing) (k : ℕ) :
    (bitFor a b).testBit k = true ↔ pairIndex 225 (doubleIndex a) (doubleIndex b) = k := by
  rw [bitFor, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow, decide_eq_true_eq]

private theorem pattern_hit {p q : Pairing} (hp : p ∈ WildExtensions.pairs)
    (hq : q ∈ WildExtensions.pairs)
    (dis : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    allPatterns.testBit (pairIndex 225 (doubleIndex p) (doubleIndex q)) = true := by
  let k := pairIndex 225 (doubleIndex p) (doubleIndex q)
  let clash (u v : Pairing) := u.1 == v.1 || u.1 == v.2 || u.2 == v.1 || u.2 == v.2
  let step (u : Pairing) (m : ℕ) (v : Pairing) :=
    if clash u v then m else m ||| bitFor u v
  let P (u v : Pairing) := clash u v = false ∧ (bitFor u v).testBit k = true
  have inner (m : ℕ) (u : Pairing) :
      (WildExtensions.pairs.foldl (step u) m).testBit k = true ↔
        m.testBit k = true ∨ ∃ v ∈ WildExtensions.pairs, P u v := by
    apply fold_hit
    intro n v
    unfold step P
    cases h : clash u v <;> simp [Nat.testBit_or]
  refine (fold_hit WildExtensions.pairs
    (fun m u => WildExtensions.pairs.foldl (step u) m) k
    (fun u => ∃ v ∈ WildExtensions.pairs, P u v) inner 0).mpr ?_
  refine Or.inr ⟨p, hp, q, hq, ?_, (bitFor_hit p q k).mpr rfl⟩
  simp [clash, dis.1, dis.2.1, dis.2.2.1, dis.2.2.2]

/-- The checked coverage mask identifies a row and relabelling for
any two legal doubles sharing no edge. -/
theorem orbit_covers {p q : Pairing} (hp : p ∈ WildExtensions.pairs)
    (hq : q ∈ WildExtensions.pairs)
    (dis : p.1 ≠ q.1 ∧ p.1 ≠ q.2 ∧ p.2 ≠ q.1 ∧ p.2 ≠ q.2) :
    ∃ r ∈ rows, ∃ σ ∈ orders,
      (Same (relabelPair σ r.first) p ∧ Same (relabelPair σ r.second) q) ∨
      (Same (relabelPair σ r.first) q ∧ Same (relabelPair σ r.second) p) := by
  let k := pairIndex 225 (doubleIndex p) (doubleIndex q)
  have h := pattern_hit hp hq dis
  rw [← WildExtensions.covers] at h
  obtain ⟨r, hr, hit⟩ := (orbit_hit rows orbit k).mp h
  let f (σ : List ℕ) := bitFor (relabelPair σ r.first) (relabelPair σ r.second)
  obtain ⟨σ, hs, eq⟩ := (orbit_hit orders f k).mp hit
  exact ⟨r, hr, σ, hs, decode_pattern hp hq
    ((bitFor_hit (relabelPair σ r.first) (relabelPair σ r.second) k).mp eq)⟩

end WildFour.Factorization.Rooted.Transfer
