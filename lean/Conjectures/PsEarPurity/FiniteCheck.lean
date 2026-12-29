import Conjectures.PsEarPurity.ThreeTops
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Nat.Bitwise

/-!
# The finite part of the two obstructions

For three different monomials `T1, T2, T3` of the same degree the following data are finite: the
exponents cut off at a small number, and for each pair the variables exchanged between the two
monomials if they share a divisor of the next lower degree. The numbers of divisors in low degrees
and bounds for the numbers in the two degrees below the top depend only on these data. The function
`checkRow` runs through all possibilities.
-/

namespace PsEarPurity

open Finset

variable {m : ℕ}

/-! ### Low degrees -/

/-- The set of the monomials `w` in the list that divide `T`, as the binary digits of a number. -/
def mask : List (Fin m → ℕ) → (Fin m → ℕ) → ℕ
  | [], _ => 0
  | w :: W, T => 2 * mask W T + if ∀ i, w i ≤ T i then 1 else 0

/-- The number of ones among the last `n` binary digits. -/
def ones : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n + 1, x => x % 2 + ones n (x / 2)

theorem ones_two_mul_add (n x b : ℕ) (hb : b < 2) : ones (n + 1) (2 * x + b) = b + ones n x := by
  rw [ones]
  congr 2 <;> omega

theorem lor_two_mul_add (x y b c : ℕ) (hb : b < 2) (hc : c < 2) :
    (2 * x + b) ||| (2 * y + c) = 2 * (x ||| y) + (b ||| c) := by
  have h1 : ((2 * x + b) ||| (2 * y + c)) / 2 = x ||| y := by
    rw [Nat.or_div_two]
    congr 1 <;> omega
  have h2 : ((2 * x + b) ||| (2 * y + c)) % 2 = b ||| c := by
    have h := Nat.or_mod_two_pow (a := 2 * x + b) (b := 2 * y + c) (n := 1)
    rw [pow_one] at h
    rw [h]
    congr 1 <;> omega
  omega

theorem ones_mask (W : List (Fin m → ℕ)) (T : Fin m → ℕ) :
    ones W.length (mask W T) = W.countP (fun w => ∀ i, w i ≤ T i) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [mask, List.length_cons, ones_two_mul_add _ _ _ (by split_ifs <;> omega), ih,
      List.countP_cons, add_comm]
    simp

theorem ones_mask_two (W : List (Fin m → ℕ)) (T S : Fin m → ℕ) :
    ones W.length (mask W T ||| mask W S) =
      W.countP (fun w => (∀ i, w i ≤ T i) ∨ ∀ i, w i ≤ S i) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [mask, mask, lor_two_mul_add _ _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega),
      List.length_cons, ones_two_mul_add _ _ _ (by split_ifs <;> decide), ih, List.countP_cons,
      add_comm]
    congr 1
    by_cases h1 : ∀ i, w i ≤ T i <;> by_cases h2 : ∀ i, w i ≤ S i <;> simp [h1, h2]

theorem ones_mask_three (W : List (Fin m → ℕ)) (T S R : Fin m → ℕ) :
    ones W.length (mask W T ||| mask W S ||| mask W R) =
      W.countP (fun w => (∀ i, w i ≤ T i) ∨ (∀ i, w i ≤ S i) ∨ ∀ i, w i ≤ R i) := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [mask, mask, mask,
      lor_two_mul_add _ _ _ _ (by split_ifs <;> omega) (by split_ifs <;> omega),
      lor_two_mul_add _ _ _ _ (by split_ifs <;> decide) (by split_ifs <;> omega),
      List.length_cons, ones_two_mul_add _ _ _ (by split_ifs <;> decide), ih, List.countP_cons,
      add_comm]
    congr 1
    by_cases h1 : ∀ i, w i ≤ T i <;> by_cases h2 : ∀ i, w i ≤ S i <;>
      by_cases h3 : ∀ i, w i ≤ R i <;> simp [h1, h2, h3]

/-- The number of divisors of degree `j` is the number of members of a list. -/
theorem card_level_eq_countP (Ts : List (Fin m → ℕ)) (j : ℕ) (p : (Fin m → ℕ) → Prop)
    [DecidablePred p] (hp : ∀ w, p w ↔ ∃ T ∈ Ts, w ≤ T) :
    #(level Ts j) = (List.Nat.antidiagonalTuple m j).countP p := by
  rw [List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup ((List.Nat.nodup_antidiagonalTuple m j).filter _)]
  congr 1
  ext v
  rw [mem_level, List.mem_toFinset, List.mem_filter, List.Nat.mem_antidiagonalTuple,
    decide_eq_true_iff, hp, deg]

/-- The exponents of `T`, cut off at `k`. -/
def clip (k : ℕ) (T : Fin m → ℕ) : Fin m → ℕ := fun i => min (T i) k

theorem mask_clip {k : ℕ} {W : List (Fin m → ℕ)} (h : ∀ w ∈ W, ∀ i, w i ≤ k) (T : Fin m → ℕ) :
    mask W (clip k T) = mask W T := by
  induction W with
  | nil => rfl
  | cons w W ih =>
    rw [mask, mask, ih fun x hx => h x (List.mem_cons_of_mem _ hx)]
    congr 2
    refine propext (forall_congr' fun i => ?_)
    have := h w List.mem_cons_self i
    simp only [clip]
    omega

/-- All comparisons `ones n (a ||| b) ≤ t`, for the entries `(n, t)` of the first list. -/
def lowTwo : List (ℕ × ℕ) → List ℕ → List ℕ → Bool
  | (n, t) :: s, a :: as, b :: bs => Nat.ble (ones n (a ||| b)) t && lowTwo s as bs
  | _, _, _ => true

/-- All equalities `ones n (a ||| b ||| c) = t`, for the entries `(n, t)` of the first list. -/
def lowThree : List (ℕ × ℕ) → List ℕ → List ℕ → List ℕ → Bool
  | (n, t) :: s, a :: as, b :: bs, c :: cs => ones n (a ||| b ||| c) == t && lowThree s as bs cs
  | _, _, _, _ => true

/-- The masks of `T` for the degrees in `js`. -/
def masks (js : List ℕ) (T : Fin m → ℕ) : List ℕ :=
  js.map fun j => mask (List.Nat.antidiagonalTuple m j) T

/-- The lengths of the lists of monomials and the required numbers of divisors. -/
def spec (m : ℕ) (js : List ℕ) (N : ℕ → ℕ) : List (ℕ × ℕ) :=
  js.map fun j => ((List.Nat.antidiagonalTuple m j).length, N j)

theorem lowThree_masks {js : List ℕ} {N : ℕ → ℕ} {T S R : Fin m → ℕ}
    (h : ∀ j ∈ js, #(level [T, S, R] j) = N j) :
    lowThree (spec m js N) (masks js T) (masks js S) (masks js R) = true := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h1 := h j List.mem_cons_self
    rw [card_level_eq_countP _ _
      (fun w => (∀ i, w i ≤ T i) ∨ (∀ i, w i ≤ S i) ∨ ∀ i, w i ≤ R i) fun w => by
        simp [Pi.le_def], ← ones_mask_three] at h1
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [spec, masks, List.map_cons, lowThree, Bool.and_eq_true, beq_iff_eq] at h2 ⊢
    exact ⟨h1, h2⟩

theorem lowTwo_masks {js : List ℕ} {N : ℕ → ℕ} {Ts : List (Fin m → ℕ)} {T S : Fin m → ℕ}
    (hT : T ∈ Ts) (hS : S ∈ Ts) (h : ∀ j ∈ js, #(level Ts j) = N j) :
    lowTwo (spec m js N) (masks js T) (masks js S) = true := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h1 := h j List.mem_cons_self
    have h2 := ih fun j hj => h j (List.mem_cons_of_mem _ hj)
    simp only [spec, masks, List.map_cons, lowTwo, Bool.and_eq_true, Nat.ble_eq] at h2 ⊢
    refine ⟨?_, h2⟩
    rw [ones_mask_two, ← h1, ← card_level_eq_countP [T, S] j _ fun w => by simp [Pi.le_def]]
    refine card_le_card fun v hv => ?_
    rw [mem_level] at hv ⊢
    obtain ⟨h3, U, hU, hvU⟩ := hv
    refine ⟨h3, U, ?_, hvU⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl
    · exact hT
    · exact hS

/-! ### High degrees -/

/-- The number of `v` with `f v = true`. -/
def count : {m : ℕ} → (Fin m → Bool) → ℕ
  | 0, _ => 0
  | _ + 1, f => (f 0).toNat + count fun i => f i.succ

/-- The number of ways to remove two factors that belong to `K` from a monomial whose variables with
exponent at least two are given by `R`. -/
def pairsB (K R : Fin m → Bool) : ℕ := count K * (count K - 1) / 2 + count fun v => K v && R v

/-- The two counting functions are correct for `m` variables. It is checked for `m = 3, 4`. -/
def CountOK (m : ℕ) : Prop :=
  (∀ f : Fin m → Bool, #{v | f v = true} = count f) ∧ ∀ K R : Fin m → Bool,
    #{p : Fin m × Fin m | p.1 ≤ p.2 ∧ K p.1 = true ∧ K p.2 = true ∧ (p.1 = p.2 → R p.1 = true)} =
      pairsB K R

/-- The variables of the monomial `c` that are not in `s` or `t`. -/
def rest (c : Fin m → ℕ) (s t : Fin m → Bool) : Fin m → Bool :=
  fun v => Nat.ble 1 (c v) && !(s v) && !(t v)

/-- The number of ways to remove two factors that belong to `rest c s t`. -/
def pairs (c : Fin m → ℕ) (s t : Fin m → Bool) : ℕ :=
  pairsB (rest c s t) fun v => Nat.ble 2 (c v)

/-- No variable. -/
def nov : Fin m → Bool := fun _ => false

/-- The variable removed from the first monomial of a linked pair. -/
def shL : Option (Fin m × Fin m) → Fin m → Bool
  | none, _ => false
  | some (x, _), v => decide (v = x)

/-- The variable removed from the second monomial of a linked pair. -/
def shR : Option (Fin m × Fin m) → Fin m → Bool
  | none, _ => false
  | some (_, y), v => decide (v = y)

/-- Necessary conditions on the cut off exponents of a linked pair. -/
def consistent (c e : Fin m → ℕ) : Option (Fin m × Fin m) → Bool
  | none => true
  | some (x, y) => !(decide (x = y)) && Nat.ble 1 (c x) && Nat.ble 1 (e y) &&
      (Nat.ble 2 (c x) == Nat.ble 1 (e x)) && (Nat.ble 2 (e y) == Nat.ble 1 (c y)) &&
      (List.finRange m).all fun v => decide (v = x) || decide (v = y) || c v == e v

/-- Test all possible links. -/
def allLinks (f : Option (Fin m × Fin m) → Bool) : Bool :=
  f none && (List.finRange m).all fun x => (List.finRange m).all fun y => f (some (x, y))

/-- For all orders of the three monomials the bound for the number of divisors two degrees below the
top is at least `N2`. -/
def orders (N2 : ℕ) (c1 c2 c3 : Fin m → ℕ) (a12 a13 a23 : Option (Fin m × Fin m)) : Bool :=
  Nat.ble N2 (pairs c1 nov nov + pairs c2 (shR a12) nov + pairs c3 (shR a13) (shR a23)) &&
  Nat.ble N2 (pairs c2 nov nov + pairs c1 (shL a12) nov + pairs c3 (shR a13) (shR a23)) &&
  Nat.ble N2 (pairs c1 nov nov + pairs c3 (shR a13) nov + pairs c2 (shR a12) (shL a23)) &&
  Nat.ble N2 (pairs c3 nov nov + pairs c1 (shL a13) nov + pairs c2 (shR a12) (shL a23)) &&
  Nat.ble N2 (pairs c2 nov nov + pairs c3 (shR a23) nov + pairs c1 (shL a12) (shL a13)) &&
  Nat.ble N2 (pairs c3 nov nov + pairs c2 (shL a23) nov + pairs c1 (shL a12) (shL a13))

/-- Run through all finite data in which the first monomial is `x1`. The numbers of variables of the
three monomials decrease. In every case that satisfies the conditions the conclusion `concl` must
hold. -/
def checkRow (N1 N2 : ℕ) (sp : List (ℕ × ℕ))
    (concl : (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Bool)
    (cls : List ((Fin m → ℕ) × List ℕ)) (x1 : (Fin m → ℕ) × List ℕ) : Bool :=
  cls.all fun x2 =>
    Nat.blt (count (rest x1.1 nov nov)) (count (rest x2.1 nov nov)) || !lowTwo sp x1.2 x2.2 ||
    allLinks fun a12 => !consistent x1.1 x2.1 a12 ||
      Nat.blt N1 (count (rest x1.1 nov nov) + count (rest x2.1 (shR a12) nov)) ||
      Nat.blt (pairs x1.1 nov nov + pairs x2.1 (shR a12) nov +
        (N1 - (count (rest x1.1 nov nov) + count (rest x2.1 (shR a12) nov))) *
        (N1 - (count (rest x1.1 nov nov) + count (rest x2.1 (shR a12) nov)) + 1) / 2) N2 ||
      cls.all fun x3 =>
        Nat.blt (count (rest x2.1 nov nov)) (count (rest x3.1 nov nov)) ||
        !lowThree sp x1.2 x2.2 x3.2 ||
        allLinks fun a13 => !consistent x1.1 x3.1 a13 || allLinks fun a23 =>
          !consistent x2.1 x3.1 a23 ||
          !(count (rest x1.1 nov nov) + count (rest x2.1 (shR a12) nov) +
            count (rest x3.1 (shR a13) (shR a23)) == N1) ||
          !orders N2 x1.1 x2.1 x3.1 a12 a13 a23 || concl x1.1 x2.1 x3.1

theorem allLinks_spec {f : Option (Fin m × Fin m) → Bool} (h : allLinks f = true)
    (a : Option (Fin m × Fin m)) : f a = true := by
  simp only [allLinks, Bool.and_eq_true, List.all_eq_true, List.mem_finRange, true_implies] at h
  rcases a with _ | ⟨x, y⟩
  · exact h.1
  · exact h.2 x y

theorem Linked.left {T S : Fin m → ℕ} {a : Option (Fin m × Fin m)} (h : Linked T S a) {v : Fin m}
    (hv : 1 ≤ T v) : dec T v ≤ S ↔ shL a v = true := by
  rcases a with _ | ⟨x, y⟩
  · simpa [shL] using (h v).1 hv
  · simpa [shL] using (h.2.2.2.2 v).1 hv

theorem Linked.right {T S : Fin m → ℕ} {a : Option (Fin m × Fin m)} (h : Linked T S a) {v : Fin m}
    (hv : 1 ≤ S v) : dec S v ≤ T ↔ shR a v = true := by
  rcases a with _ | ⟨x, y⟩
  · simpa [shR] using (h v).2 hv
  · simpa [shR] using (h.2.2.2.2 v).2 hv

theorem Linked.consistent {T S : Fin m → ℕ} {a : Option (Fin m × Fin m)} (h : Linked T S a) {k : ℕ}
    (hk : 2 ≤ k) : consistent (clip k T) (clip k S) a = true := by
  rcases a with _ | ⟨x, y⟩
  · rfl
  · obtain ⟨h1, h2, h3, h4, -⟩ := h
    simp only [PsEarPurity.consistent, clip, Bool.and_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true, decide_eq_true_iff,
      beq_iff_eq]
    refine ⟨⟨⟨⟨⟨h1, by omega⟩, by omega⟩, ?_⟩, ?_⟩, fun v _ => ?_⟩
    · rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
      omega
    · rw [Bool.eq_iff_iff, Nat.ble_eq, Nat.ble_eq]
      omega
    · by_cases hx : v = x
      · exact Or.inl (Or.inl hx)
      · by_cases hy : v = y
        · exact Or.inl (Or.inr hy)
        · exact Or.inr (by rw [h4 v hx hy])

theorem newVars_eq {T : Fin m → ℕ} {Ts : List (Fin m → ℕ)} {s t : Fin m → Bool} {k : ℕ}
    (hk : 2 ≤ k) (h : ∀ v, 1 ≤ T v → ((∃ S ∈ Ts, dec T v ≤ S) ↔ s v = true ∨ t v = true)) :
    newVars T Ts = univ.filter fun v => rest (clip k T) s t v = true := by
  ext v
  simp only [newVars, mem_filter, mem_univ, true_and, rest, clip, Bool.and_eq_true, Nat.ble_eq,
    Bool.not_eq_true']
  have h1 : 1 ≤ min (T v) k ↔ 1 ≤ T v := by omega
  rw [h1]
  by_cases hv : 1 ≤ T v
  · have h2 := not_congr (h v hv)
    push Not at h2
    simp only [Bool.not_eq_true] at h2
    rw [h2]
    tauto
  · tauto

theorem card_newVars {T : Fin m → ℕ} {Ts : List (Fin m → ℕ)} {s t : Fin m → Bool} {k : ℕ}
    (hm : CountOK m) (hk : 2 ≤ k)
    (h : ∀ v, 1 ≤ T v → ((∃ S ∈ Ts, dec T v ≤ S) ↔ s v = true ∨ t v = true)) :
    #(newVars T Ts) = count (rest (clip k T) s t) := by
  rw [newVars_eq hk h, hm.1]

theorem pairCount_newVars {T : Fin m → ℕ} {Ts : List (Fin m → ℕ)} {s t : Fin m → Bool} {k : ℕ}
    (hm : CountOK m) (hk : 2 ≤ k)
    (h : ∀ v, 1 ≤ T v → ((∃ S ∈ Ts, dec T v ≤ S) ↔ s v = true ∨ t v = true)) :
    pairCount (newVars T Ts) T = pairs (clip k T) s t := by
  rw [newVars_eq hk h, pairs, ← hm.2, pairCount]
  congr 1
  ext p
  have h1 : 2 ≤ min (T p.1) k ↔ 2 ≤ T p.1 := by omega
  simp only [mem_filter, mem_univ, true_and, clip, Nat.ble_eq, h1]

theorem pairs_le (c : Fin m → ℕ) (s t : Fin m → Bool) :
    pairs c s t ≤ count (rest c s t) * (count (rest c s t) + 1) / 2 := by
  have h1 : ∀ {m : ℕ} (K R : Fin m → Bool), (count fun v => K v && R v) ≤ count K := by
    intro m
    induction m with
    | zero => intro K R; exact le_rfl
    | succ m ih =>
      intro K R
      simp only [count]
      refine Nat.add_le_add ?_ (ih _ _)
      cases K 0 <;> cases R 0 <;> decide
  have h2 := h1 (rest c s t) fun v => Nat.ble 2 (c v)
  rw [pairs, pairsB]
  generalize count (rest c s t) = n at h2 ⊢
  have h3 : n * (n + 1) = n * (n - 1) + n * 2 := by
    cases n with
    | zero => rfl
    | succ n =>
      change (n + 1) * (n + 2) = (n + 1) * n + (n + 1) * 2
      exact Nat.mul_add _ _ _
  rw [h3, Nat.add_mul_div_right _ _ (by decide)]
  omega

/-- The bound for the number of divisors two degrees below the top, for one order. -/
theorem order_le {A B C : Fin m → ℕ} {d k : ℕ} (hm : CountOK m) (hk : 2 ≤ k) (hA : deg A = d + 2)
    (hB : deg B = d + 2) (hC : deg C = d + 2) {s t u : Fin m → Bool}
    (h1 : ∀ v, 1 ≤ B v → (dec B v ≤ A ↔ s v = true))
    (h2 : ∀ v, 1 ≤ C v → ((dec C v ≤ A ∨ dec C v ≤ B) ↔ t v = true ∨ u v = true)) :
    #(level [C, B, A] d) ≤ pairs (clip k A) nov nov + pairs (clip k B) s nov +
      pairs (clip k C) t u := by
  have e1 := card_level_two (Ts := []) hA
  have e2 := card_level_two (Ts := [A]) hB
  have e3 := card_level_two (Ts := [B, A]) hC
  rw [pairCount_newVars hm hk (s := nov) (t := nov) (by simp [nov])] at e1
  rw [pairCount_newVars hm hk (s := s) (t := nov) (by simpa [nov] using h1)] at e2
  rw [pairCount_newVars hm hk (s := t) (t := u) (by simpa [or_comm] using h2)] at e3
  rw [level_nil, card_empty] at e1
  omega

/-- The result of the finite check for three different monomials of degree `d + 2` with the given
numbers of divisors, in the order of decreasing numbers of variables. -/
theorem concl_of_checkRow {N1 N2 k d : ℕ} {js : List ℕ} {N : ℕ → ℕ}
    {concl : (Fin m → ℕ) → (Fin m → ℕ) → (Fin m → ℕ) → Bool} {cls : List ((Fin m → ℕ) × List ℕ)}
    (hm : CountOK m) (hk : 2 ≤ k) (hc : ∀ x ∈ cls, checkRow N1 N2 (spec m js N) concl cls x = true)
    {T1 T2 T3 : Fin m → ℕ} (d1 : deg T1 = d + 2) (d2 : deg T2 = d + 2) (d3 : deg T3 = d + 2)
    (h12 : T1 ≠ T2) (h13 : T1 ≠ T3) (h23 : T2 ≠ T3)
    (c1 : (clip k T1, masks js T1) ∈ cls) (c2 : (clip k T2, masks js T2) ∈ cls)
    (c3 : (clip k T3, masks js T3) ∈ cls)
    (o12 : count (rest (clip k T2) nov nov) ≤ count (rest (clip k T1) nov nov))
    (o23 : count (rest (clip k T3) nov nov) ≤ count (rest (clip k T2) nov nov))
    (hN : ∀ j ∈ js, #(level [T1, T2, T3] j) = N j) (hN1 : #(level [T1, T2, T3] (d + 1)) = N1)
    (hN2 : #(level [T1, T2, T3] d) = N2) : concl (clip k T1) (clip k T2) (clip k T3) = true := by
  obtain ⟨a12, l12⟩ := exists_linked (d1.trans d2.symm) h12
  obtain ⟨a13, l13⟩ := exists_linked (d1.trans d3.symm) h13
  obtain ⟨a23, l23⟩ := exists_linked (d2.trans d3.symm) h23
  have hperm : ∀ Ts : List (Fin m → ℕ), (∀ T, T ∈ Ts ↔ T = T1 ∨ T = T2 ∨ T = T3) → ∀ j,
      level Ts j = level [T1, T2, T3] j := fun Ts h j => level_congr (fun T => by simp [h T]) j
  -- the number of divisors one degree below the top
  have e0 : count (rest (clip k T1) nov nov) + count (rest (clip k T2) (shR a12) nov) +
      count (rest (clip k T3) (shR a13) (shR a23)) = N1 := by
    have e1 := card_level_one (Ts := []) (d := d + 1) d1
    have e2 := card_level_one (Ts := [T1]) (d := d + 1) d2
    have e3 := card_level_one (Ts := [T2, T1]) (d := d + 1) d3
    rw [card_newVars hm hk (s := nov) (t := nov) (by simp [nov]), level_nil, card_empty] at e1
    rw [card_newVars hm hk (s := shR a12) (t := nov)
      (by simpa [nov] using fun v hv => l12.right hv)] at e2
    rw [card_newVars hm hk (s := shR a13) (t := shR a23) (by
      intro v hv
      simp only [List.mem_cons, List.not_mem_nil, or_false, exists_eq_or_imp, exists_eq_left]
      rw [l13.right hv, l23.right hv, or_comm]), hperm _ (by simp; tauto), hN1] at e3
    omega
  have e4 : orders N2 (clip k T1) (clip k T2) (clip k T3) a12 a13 a23 = true := by
    simp only [orders, Bool.and_eq_true, Nat.ble_eq]
    refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rw [← hN2, ← hperm [T3, T2, T1] (by simp; tauto)]
      exact order_le hm hk d1 d2 d3 (fun v hv => l12.right hv)
        fun v hv => by rw [l13.right hv, l23.right hv]
    · rw [← hN2, ← hperm [T3, T1, T2] (by simp; tauto)]
      exact order_le hm hk d2 d1 d3 (fun v hv => l12.left hv)
        fun v hv => by rw [l13.right hv, l23.right hv, or_comm]
    · rw [← hN2, ← hperm [T2, T3, T1] (by simp; tauto)]
      exact order_le hm hk d1 d3 d2 (fun v hv => l13.right hv)
        fun v hv => by rw [l12.right hv, l23.left hv]
    · rw [← hN2, ← hperm [T2, T1, T3] (by simp; tauto)]
      exact order_le hm hk d3 d1 d2 (fun v hv => l13.left hv)
        fun v hv => by rw [l12.right hv, l23.left hv, or_comm]
    · rw [← hN2, ← hperm [T1, T3, T2] (by simp; tauto)]
      exact order_le hm hk d2 d3 d1 (fun v hv => l23.right hv)
        fun v hv => by rw [l12.left hv, l13.left hv]
    · rw [← hN2, ← hperm [T1, T2, T3] (by simp)]
      exact order_le hm hk d3 d2 d1 (fun v hv => l23.left hv)
        fun v hv => by rw [l12.left hv, l13.left hv, or_comm]
  have b1 := List.all_eq_true.1 (hc _ c1) _ c2
  simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true',
    lowTwo_masks (Ts := [T1, T2, T3]) (T := T1) (S := T2) (by simp) (by simp) hN, not_lt.2 o12,
    Bool.true_eq_false, false_or, or_false] at b1
  have b2 := allLinks_spec b1 a12
  have e5 : ¬ N1 < count (rest (clip k T1) nov nov) + count (rest (clip k T2) (shR a12) nov) := by
    omega
  have e6 : N1 - (count (rest (clip k T1) nov nov) + count (rest (clip k T2) (shR a12) nov)) =
      count (rest (clip k T3) (shR a13) (shR a23)) := by omega
  have e7 := pairs_le (clip k T3) (shR a13) (shR a23)
  have e8 := e4
  simp only [orders, Bool.and_eq_true, Nat.ble_eq] at e8
  have e9 : ¬ pairs (clip k T1) nov nov + pairs (clip k T2) (shR a12) nov +
      count (rest (clip k T3) (shR a13) (shR a23)) *
        (count (rest (clip k T3) (shR a13) (shR a23)) + 1) / 2 < N2 := by omega
  simp only [l12.consistent hk, e6, Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', e5, e9,
    Bool.true_eq_false, false_or, or_false] at b2
  have b3 := List.all_eq_true.1 b2 _ c3
  simp only [Bool.or_eq_true, Nat.blt_eq, Bool.not_eq_true', lowThree_masks hN, not_lt.2 o23,
    Bool.true_eq_false, false_or, or_false] at b3
  have b4 := allLinks_spec b3 a13
  simp only [l13.consistent hk, Bool.or_eq_true, Bool.not_eq_true', Bool.true_eq_false,
    false_or] at b4
  have b5 := allLinks_spec b4 a23
  simpa [l23.consistent hk, e4, e0] using b5

/-! ### The two checks -/

/-- The exponents of a monomial in four variables, cut off at two, when some exponent is at least
two, with the set of its quadratic divisors. -/
def classesFour : List ((Fin 4 → ℕ) × List ℕ) := [
    (![0, 0, 0, 2], [1]), (![0, 0, 1, 2], [3]), (![0, 0, 2, 0], [4]), (![0, 0, 2, 1], [6]),
    (![0, 0, 2, 2], [7]), (![0, 1, 0, 2], [9]), (![0, 1, 1, 2], [27]), (![0, 1, 2, 0], [20]),
    (![0, 1, 2, 1], [30]), (![0, 1, 2, 2], [31]), (![0, 2, 0, 0], [32]), (![0, 2, 0, 1], [40]),
    (![0, 2, 0, 2], [41]), (![0, 2, 1, 0], [48]), (![0, 2, 1, 1], [58]), (![0, 2, 1, 2], [59]),
    (![0, 2, 2, 0], [52]), (![0, 2, 2, 1], [62]), (![0, 2, 2, 2], [63]), (![1, 0, 0, 2], [65]),
    (![1, 0, 1, 2], [195]), (![1, 0, 2, 0], [132]), (![1, 0, 2, 1], [198]), (![1, 0, 2, 2], [199]),
    (![1, 1, 0, 2], [329]), (![1, 1, 1, 2], [475]), (![1, 1, 2, 0], [404]), (![1, 1, 2, 1], [478]),
    (![1, 1, 2, 2], [479]), (![1, 2, 0, 0], [288]), (![1, 2, 0, 1], [360]), (![1, 2, 0, 2], [361]),
    (![1, 2, 1, 0], [432]), (![1, 2, 1, 1], [506]), (![1, 2, 1, 2], [507]), (![1, 2, 2, 0], [436]),
    (![1, 2, 2, 1], [510]), (![1, 2, 2, 2], [511]), (![2, 0, 0, 0], [512]), (![2, 0, 0, 1], [576]),
    (![2, 0, 0, 2], [577]), (![2, 0, 1, 0], [640]), (![2, 0, 1, 1], [706]), (![2, 0, 1, 2], [707]),
    (![2, 0, 2, 0], [644]), (![2, 0, 2, 1], [710]), (![2, 0, 2, 2], [711]), (![2, 1, 0, 0], [768]),
    (![2, 1, 0, 1], [840]), (![2, 1, 0, 2], [841]), (![2, 1, 1, 0], [912]), (![2, 1, 1, 1], [986]),
    (![2, 1, 1, 2], [987]), (![2, 1, 2, 0], [916]), (![2, 1, 2, 1], [990]), (![2, 1, 2, 2], [991]),
    (![2, 2, 0, 0], [800]), (![2, 2, 0, 1], [872]), (![2, 2, 0, 2], [873]), (![2, 2, 1, 0], [944]),
    (![2, 2, 1, 1], [1018]), (![2, 2, 1, 2], [1019]), (![2, 2, 2, 0], [948]),
    (![2, 2, 2, 1], [1022])]

/-- The exponents of a monomial of degree at least seven in three variables, cut off at four, with
the sets of its divisors of degrees two, three and four, when these have at most six, seven and
eight members. -/
def classesThree : List ((Fin 3 → ℕ) × List ℕ) := [
    (![0, 0, 4], [1, 1, 1]), (![0, 1, 4], [3, 3, 3]), (![0, 2, 4], [7, 7, 7]),
    (![0, 3, 4], [7, 15, 15]), (![0, 4, 0], [4, 8, 16]), (![0, 4, 1], [6, 12, 24]),
    (![0, 4, 2], [7, 14, 28]), (![0, 4, 3], [7, 15, 30]), (![0, 4, 4], [7, 15, 31]),
    (![1, 0, 4], [9, 17, 33]), (![1, 1, 4], [27, 51, 99]), (![1, 2, 4], [31, 119, 231]),
    (![1, 3, 3], [31, 127, 494]), (![1, 3, 4], [31, 127, 495]), (![1, 4, 0], [20, 72, 272]),
    (![1, 4, 1], [30, 108, 408]), (![1, 4, 2], [31, 126, 476]), (![1, 4, 3], [31, 127, 510]),
    (![2, 0, 4], [41, 145, 545]), (![2, 1, 4], [59, 435, 1635]), (![2, 4, 0], [52, 328, 2320]),
    (![2, 4, 1], [62, 492, 3480]), (![3, 0, 4], [41, 657, 4641]), (![3, 1, 3], [59, 947, 13922]),
    (![3, 1, 4], [59, 947, 13923]), (![3, 3, 1], [62, 1004, 15752]), (![3, 4, 0], [52, 840, 10512]),
    (![3, 4, 1], [62, 1004, 15768]), (![4, 0, 0], [32, 512, 16384]), (![4, 0, 1], [40, 640, 20480]),
    (![4, 0, 2], [41, 656, 20992]), (![4, 0, 3], [41, 657, 21024]), (![4, 0, 4], [41, 657, 21025]),
    (![4, 1, 0], [48, 768, 24576]), (![4, 1, 1], [58, 928, 29696]), (![4, 1, 2], [59, 946, 30272]),
    (![4, 1, 3], [59, 947, 30306]), (![4, 2, 0], [52, 832, 26624]), (![4, 2, 1], [62, 996, 31872]),
    (![4, 3, 0], [52, 840, 26880]), (![4, 3, 1], [62, 1004, 32136]), (![4, 4, 0], [52, 840, 26896])]

/-- The conclusion in four variables: the first monomial uses all variables, at least two of them
twice, and the others are, up to the cut off, `x^2` together with `y^2`, `x^2` or `x^2 y`. In the
last case, when exactly two variables occur twice in the first monomial, `x` occurs once. -/
def conclFour (c1 c2 c3 : Fin 4 → ℕ) : Bool :=
  decide (∀ v, 1 ≤ c1 v) && Nat.ble 2 (count fun v => Nat.ble 2 (c1 v)) &&
  (List.finRange 4).any fun x => decide (c3 = Pi.single x 2) &&
    (List.finRange 4).any fun y => decide (c2 = Pi.single y 2) ||
      (!decide (x = y) && decide (c2 = Pi.single x 2 + Pi.single y 1) &&
        (!(count (fun v => Nat.ble 2 (c1 v)) == 2) || c1 x == 1))

theorem countOK_three : CountOK 3 := by
  unfold CountOK
  decide +kernel

theorem countOK_four : CountOK 4 := by
  unfold CountOK
  decide +kernel

/-- The required numbers of divisors in low degrees, in three variables. -/
def lowNumbers : ℕ → ℕ
  | 2 => 6
  | 3 => 7
  | _ => 8

theorem masks_classesFour : ∀ x ∈ classesFour, x.2 = masks [2] x.1 := by decide +kernel

theorem masks_classesThree : ∀ x ∈ classesThree, x.2 = masks [2, 3, 4] x.1 := by decide +kernel

theorem mem_classesFour : ∀ c : Fin 4 → Fin 3, (∃ i, c i = 2) →
    lowTwo (spec 4 [2] fun _ => 9) (masks [2] fun i => (c i).1)
      (masks [2] fun i => (c i).1) = true →
    (fun i => (c i).1) ∈ classesFour.map Prod.fst := by decide +kernel

theorem mem_classesThree : ∀ c : Fin 3 → Fin 5, (∃ i, c i = 4) ∨ 7 ≤ ∑ i, (c i).1 →
    lowTwo (spec 3 [2, 3, 4] lowNumbers) (masks [2, 3, 4] fun i => (c i).1)
      (masks [2, 3, 4] fun i => (c i).1) = true →
    (fun i => (c i).1) ∈ classesThree.map Prod.fst := by decide +kernel

end PsEarPurity
