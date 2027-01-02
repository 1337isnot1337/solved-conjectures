import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Data.ZMod.Basic
import Conjectures.GyarfasNearlyBipartite.PartitionCheckB
import Mathlib.Tactic.Push
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# Ten boundary points of the five-by-five grid

The ten points are the top row from left to right followed by the bottom row from right to left.
Disjoint connected subgraphs of the grid join them in a noncrossing way (`grid_noncrossing`).
For a noncrossing partition of ten points on a circle, the graph obtained by joining opposite
points has one class whose removal leaves it bipartite (`exists_central_class`).
-/

namespace GyarfasNearlyBipartite

/-! ### Noncrossing partitions of ten points -/

theorem extendColoring_sound : ∀ (l : List (ℕ × ℕ)) (a b : ℕ), extendColoring l a b = true →
    (∀ i, a.testBit i = true → b.testBit i = false) →
    ∃ g : ℕ → Bool, (∀ i, a.testBit i = true → g i = false) ∧
      (∀ i, b.testBit i = true → g i = true) ∧ ∀ e ∈ l, g e.1 ≠ g e.2 := by
  intro l
  induction l with
  | nil =>
    intro a b _ hd
    refine ⟨b.testBit, hd, fun _ h => h, by simp⟩
  | cons e l ih =>
    obtain ⟨x, y⟩ := e
    intro a b h hd
    have h : (!(Nat.beq x y) &&
      ((!b.testBit x && !a.testBit y && extendColoring l (a ||| 2 ^ x) (b ||| 2 ^ y)) ||
        (!a.testBit x && !b.testBit y && extendColoring l (a ||| 2 ^ y) (b ||| 2 ^ x)))) =
      true := h
    rw [Bool.and_eq_true, Bool.not_eq_true', ← Bool.not_eq_true, Nat.beq_eq] at h
    obtain ⟨hxy, h⟩ := h
    simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true'] at h
    rcases h with ⟨⟨hx, hy⟩, h⟩ | ⟨⟨hx, hy⟩, h⟩
    · obtain ⟨g, h1, h2, h3⟩ := ih _ _ h (by
        intro i hi
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hi ⊢
        rcases hi with hi | rfl
        · exact ⟨hd i hi, by rintro rfl; simp [hi] at hy⟩
        · exact ⟨hx, fun h => hxy h.symm⟩)
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      refine ⟨g, fun i hi => h1 i (Or.inl hi), fun i hi => h2 i (Or.inl hi), ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp [h1 x (Or.inr rfl), h2 y (Or.inr rfl)]
      · exact h3 e he
    · obtain ⟨g, h1, h2, h3⟩ := ih _ _ h (by
        intro i hi
        simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq,
          Bool.or_eq_false_iff, decide_eq_false_iff_not] at hi ⊢
        rcases hi with hi | rfl
        · exact ⟨hd i hi, by rintro rfl; simp [hi] at hx⟩
        · exact ⟨hy, hxy⟩)
      simp only [Nat.testBit_or, Nat.testBit_two_pow, Bool.or_eq_true, decide_eq_true_eq] at h1 h2
      refine ⟨g, fun i hi => h1 i (Or.inl hi), fun i hi => h2 i (Or.inl hi), ?_⟩
      intro e he
      rcases List.mem_cons.1 he with rfl | he
      · simp [h1 y (Or.inr rfl), h2 x (Or.inr rfl)]
      · exact h3 e he

theorem allBelow_spec (f : ℕ → Bool) : ∀ n, allBelow f n = true → ∀ m < n, f m = true := by
  intro n
  induction n with
  | zero => intro _ m hm; omega
  | succ n ih =>
    intro h m hm
    have h : (f n && allBelow f n) = true := h
    rw [Bool.and_eq_true] at h
    rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | rfl
    · exact ih h.2 m h'
    · exact h.1

theorem tailOK_of (L r : ℕ) : ∀ m, (∀ i < m, r ≤ digit L (r + i)) → tailOK L r m = true := by
  intro m
  induction m with
  | zero => intro _; rfl
  | succ m ih =>
    intro h
    change (Nat.ble r (digit L (r + m)) && tailOK L r m) = true
    rw [Bool.and_eq_true]
    exact ⟨Nat.ble_eq_true_of_le (h m (by omega)), ih fun i hi => h i (by omega)⟩

/-- The first `k` values of `r`, written in base `16`. -/
def code (r : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => code r k + r k * 16 ^ k

theorem code_lt {r : ℕ → ℕ} (hr : ∀ i, r i ≤ i) : ∀ k ≤ 16, code r k < 16 ^ k := by
  intro k
  induction k with
  | zero => intro _; simp [code]
  | succ k ih =>
    intro hk
    have h1 := ih (by omega)
    have h2 : r k * 16 ^ k ≤ 15 * 16 ^ k := Nat.mul_le_mul_right _ (by have := hr k; omega)
    rw [code, pow_succ]
    omega

theorem digit_code {r : ℕ → ℕ} (hr : ∀ i, r i ≤ i) :
    ∀ k ≤ 16, ∀ i < k, digit (code r k) i = r i := by
  intro k
  induction k with
  | zero => intro _ i hi; omega
  | succ k ih =>
    intro hk i hi
    have hri := hr i
    have hpow : 2 ^ (4 * i) = 16 ^ i := by rw [pow_mul]; norm_num
    simp only [digit, Nat.shiftRight_eq_div_pow, hpow, code]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with h | rfl
    · have h1 := ih (by omega) i h
      simp only [digit, Nat.shiftRight_eq_div_pow, hpow] at h1
      obtain ⟨d, rfl⟩ : ∃ d, k = i + 1 + d := ⟨k - (i + 1), by omega⟩
      have e : r (i + 1 + d) * 16 ^ (i + 1 + d) = 16 ^ i * (16 * (r (i + 1 + d) * 16 ^ d)) := by
        ring
      rw [e, Nat.add_mul_div_left _ _ (by positivity), Nat.add_mul_mod_self_left]
      exact h1
    · rw [Nat.add_mul_div_right _ _ (by positivity),
        Nat.div_eq_of_lt (code_lt hr i (by omega)), zero_add, Nat.mod_eq_of_lt (by omega)]

/-- The search visits the partition given by the function `r`. -/
theorem walk_sound {leaf : ℕ → Bool} {r : ℕ → ℕ} (hr : ∀ i, r i ≤ i) (hrr : ∀ i, r (r i) = r i)
    (hnc : ∀ k < 10, ∀ i, r k ≤ i → i < k → r k ≤ r i) :
    ∀ n k, k + n ≤ 10 → walk leaf n k (code r k) = true → leaf (code r (k + n)) = true := by
  intro n
  induction n with
  | zero => intro k _ h; exact h
  | succ n ih =>
    intro k hk h
    have h : (walk leaf n (k + 1) (code r k + k * 16 ^ k) &&
      allBelow (fun s => !(Nat.beq (digit (code r k) s) s && tailOK (code r k) s (k - s)) ||
        walk leaf n (k + 1) (code r k + s * 16 ^ k)) k) = true := h
    rw [Bool.and_eq_true] at h
    have h' : walk leaf n (k + 1) (code r (k + 1)) = true := by
      rw [code]
      rcases (hr k).eq_or_lt with h1 | h1
      · rw [h1]; exact h.1
      · have h2 := allBelow_spec _ _ h.2 (r k) h1
        rw [Bool.or_eq_true, Bool.not_eq_true'] at h2
        refine h2.resolve_left ?_
        rw [digit_code hr k (by omega) _ h1, hrr, tailOK_of]
        · simp
        · intro i hi
          rw [digit_code hr k (by omega) _ (by omega)]
          exact hnc k (by omega) _ (by omega) (by omega)
    have := ih (k + 1) (by omega) h'
    rwa [show k + 1 + n = k + (n + 1) by omega] at this

theorem hasCentral_code {r : ℕ → ℕ} (hr : ∀ i, r i ≤ i) (hrr : ∀ i, r (r i) = r i)
    (hnc : ∀ k < 10, ∀ i, r k ≤ i → i < k → r k ≤ r i) : hasCentral (code r 10) = true := by
  have h1 := walk_sound hr hrr hnc 4 0 (by omega) walk_prefixes
  rw [List.contains_iff_mem] at h1
  exact walk_sound hr hrr hnc 6 4 (by omega) (central_of_mem _ h1)

theorem mem_edgesOff (L q : ℕ) : ∀ l : List ℕ, ∀ j ∈ l, digit L j ≠ q → digit L (j + 5) ≠ q →
    (digit L j, digit L (j + 5)) ∈ edgesOff L q l := by
  intro l
  induction l with
  | nil => simp
  | cons i l ih =>
    intro j hj h1 h2
    change _ ∈ bif Nat.beq (digit L i) q || Nat.beq (digit L (i + 5)) q then edgesOff L q l
      else (digit L i, digit L (i + 5)) :: edgesOff L q l
    rcases List.mem_cons.1 hj with rfl | hj
    · have e1 : Nat.beq (digit L j) q = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact h1
      have e2 : Nat.beq (digit L (j + 5)) q = false := by
        rw [← Bool.not_eq_true, Nat.beq_eq]; exact h2
      simp [e1, e2]
    · have := ih j hj h1 h2
      cases Nat.beq (digit L i) q || Nat.beq (digit L (i + 5)) q with
      | true => exact this
      | false => exact List.mem_cons_of_mem _ this

theorem exists_central_class {α : Type*} [DecidableEq α] (f : ℕ → α)
    (hf : ∀ a b c d, a < b → b < c → c < d → d < 10 → f a = f c → f b = f d → f a = f b) :
    ∃ p < 5, ∃ g : α → Bool, ∀ j < 5,
      f j = f p ∨ f (j + 5) = f p ∨ g (f j) ≠ g (f (j + 5)) := by
  classical
  have hex : ∀ i, ∃ k, f k = f i := fun i => ⟨i, rfl⟩
  let r : ℕ → ℕ := fun i => Nat.find (hex i)
  have r1 : ∀ i, f (r i) = f i := fun i => Nat.find_spec (hex i)
  have r2 : ∀ i k, f k = f i → r i ≤ k := fun i k h => Nat.find_min' (hex i) h
  have r3 : ∀ i j, f i = f j → r i = r j := fun i j h => by simp only [r, h]
  have hr : ∀ i, r i ≤ i := fun i => r2 i i rfl
  have h := hasCentral_code hr (fun i => r3 _ _ (r1 i)) (by
    intro k hk i h1 h2
    by_contra hlt
    push Not at hlt
    rcases h1.eq_or_lt with h1 | h1
    · rw [← h1, r3 _ _ (r1 k)] at hlt; omega
    have := hf (r i) (r k) i k hlt h1 h2 hk (r1 _) (r1 k)
    have h3 := r2 k _ (this.trans (r1 k))
    omega)
  have hget : ∀ i < 10, digit (code r 10) i = r i := digit_code hr 10 (by omega)
  have hp : ∃ p < 5, centralAt (code r 10) p = true := by
    simp only [hasCentral, Bool.or_eq_true] at h
    rcases h with h | h | h | h | h
    exacts [⟨0, by omega, h⟩, ⟨1, by omega, h⟩, ⟨2, by omega, h⟩, ⟨3, by omega, h⟩,
      ⟨4, by omega, h⟩]
  obtain ⟨p, hp, h⟩ := hp
  obtain ⟨g, -, -, hg⟩ := extendColoring_sound _ _ _ h (by simp)
  refine ⟨p, hp, fun a => if h : ∃ i, f i = a then g (r h.choose) else false, fun j hj => ?_⟩
  by_cases h1 : f j = f p
  · exact Or.inl h1
  by_cases h2 : f (j + 5) = f p
  · exact Or.inr (Or.inl h2)
  refine Or.inr (Or.inr ?_)
  have e1 : ∀ i, (if h : ∃ k, f k = f i then g (r h.choose) else false) = g (r i) := by
    intro i
    have hi : ∃ k, f k = f i := ⟨i, rfl⟩
    simp only [hi, dite_true]
    rw [r3 _ _ hi.choose_spec]
  beta_reduce
  rw [e1, e1]
  have := hg _ (mem_edgesOff (code r 10) (digit (code r 10) p) _ j (by
    simp only [List.mem_cons, List.not_mem_nil, or_false]; omega) ?_ ?_)
  · rwa [hget _ (by omega), hget _ (by omega)] at this
  · rw [hget _ (by omega), hget _ (by omega)]
    intro h; exact h1 (by rw [← r1 j, h, r1 p])
  · rw [hget _ (by omega), hget _ (by omega)]
    intro h; exact h2 (by rw [← r1 (j + 5), h, r1 p])

/-! ### Crossing paths in the grid -/

/-- Adjacency in the five-by-five grid, as a Boolean function. -/
def gridStep (u v : Fin 5 × Fin 5) : Bool :=
  (u.1 == v.1 && (u.2.val + 1 == v.2.val || v.2.val + 1 == u.2.val)) ||
  (u.2 == v.2 && (u.1.val + 1 == v.1.val || v.1.val + 1 == u.1.val))

/-- The ten boundary points: the top row from left to right, then the bottom row from right to
left. -/
def port (i : Fin 10) : Fin 5 × Fin 5 :=
  if h : i.val < 5 then (0, ⟨i.val, h⟩) else (4, ⟨9 - i.val, by omega⟩)

/-- Does the edge `uv` run from the row of `z` to the next row, to the left of `z`? -/
def crosses (u v z : Fin 5 × Fin 5) : ZMod 2 :=
  if u.2 = v.2 ∧ u.2 < z.2 ∧ ((u.1 = z.1 ∧ u.1.val + 1 = v.1.val) ∨
    (v.1 = z.1 ∧ v.1.val + 1 = u.1.val)) then 1 else 0

/-- Is `u` to the left of `z` in the same row? -/
def leftOf (u z : Fin 5 × Fin 5) : ZMod 2 := if u.1 = z.1 ∧ u.2 < z.2 then 1 else 0

set_option synthInstance.maxSize 1000 in
theorem crosses_horizontal : ∀ u v, gridStep u v = true → ∀ z z', gridStep z z' = true →
    z.1 = z'.1 → u ≠ z → u ≠ z' → v ≠ z → v ≠ z' → crosses u v z = crosses u v z' := by
  decide +kernel

set_option synthInstance.maxSize 1000 in
theorem crosses_vertical : ∀ u v, gridStep u v = true → ∀ z z', gridStep z z' = true →
    z.1 < z'.1 → u ≠ z → u ≠ z' → v ≠ z → v ≠ z' →
    crosses u v z + crosses u v z' = leftOf u z' + leftOf v z' := by
  decide +kernel

theorem crosses_top : ∀ u v, gridStep u v = true → ∀ z : Fin 5 × Fin 5, z.1 = 0 → u ≠ z → v ≠ z →
    crosses u v z = leftOf u z + leftOf v z := by
  decide +kernel

theorem crosses_bottom : ∀ u v : Fin 5 × Fin 5, ∀ z : Fin 5 × Fin 5, z.1 = 4 →
    crosses u v z = 0 := by
  decide +kernel

variable {Γ : SimpleGraph (Fin 5 × Fin 5)}

/-- The number of crossings of a walk, modulo two. -/
def walkCrosses : ∀ {a c : Fin 5 × Fin 5}, Γ.Walk a c → Fin 5 × Fin 5 → ZMod 2
  | _, _, .nil, _ => 0
  | u, _, .cons (v := v) _ p, z => crosses u v z + walkCrosses p z

theorem two_cancel (a b c : ZMod 2) : a + b + (b + c) = a + c := by
  revert a b c; decide

theorem walkCrosses_horizontal (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true)
    {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) {z z' : Fin 5 × Fin 5} (hz : gridStep z z' = true)
    (h : z.1 = z'.1) (h1 : z ∉ p.support) (h2 : z' ∉ p.support) :
    walkCrosses p z = walkCrosses p z' := by
  induction p with
  | nil => rfl
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h1 h2
    simp only [walkCrosses]
    rw [ih h1.2 h2.2, crosses_horizontal _ _ (hΓ _ _ h') z z' hz h (Ne.symm h1.1) (Ne.symm h2.1)
      (fun e => h1.2 (e ▸ p.start_mem_support)) (fun e => h2.2 (e ▸ p.start_mem_support))]

theorem walkCrosses_vertical (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true)
    {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) {z z' : Fin 5 × Fin 5} (hz : gridStep z z' = true)
    (h : z.1 < z'.1) (h1 : z ∉ p.support) (h2 : z' ∉ p.support) :
    walkCrosses p z + walkCrosses p z' = leftOf a z' + leftOf c z' := by
  induction p with
  | nil => simp [walkCrosses, CharTwo.add_self_eq_zero]
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h1 h2
    simp only [walkCrosses]
    rw [add_add_add_comm, ih h1.2 h2.2, crosses_vertical _ _ (hΓ _ _ h') z z' hz h
      (Ne.symm h1.1) (Ne.symm h2.1)
      (fun e => h1.2 (e ▸ p.start_mem_support)) (fun e => h2.2 (e ▸ p.start_mem_support)),
      two_cancel]

theorem walkCrosses_top (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true)
    {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) {z : Fin 5 × Fin 5}
    (h : z.1 = 0) (h1 : z ∉ p.support) : walkCrosses p z = leftOf a z + leftOf c z := by
  induction p with
  | nil => simp [walkCrosses, CharTwo.add_self_eq_zero]
  | cons h' p ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, not_or] at h1
    simp only [walkCrosses]
    rw [ih h1.2, crosses_top _ _ (hΓ _ _ h') z h (Ne.symm h1.1)
      (fun e => h1.2 (e ▸ p.start_mem_support)), two_cancel]

theorem walkCrosses_bottom {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) {z : Fin 5 × Fin 5}
    (h : z.1 = 4) : walkCrosses p z = 0 := by
  induction p with
  | nil => rfl
  | cons h' p ih => simp only [walkCrosses]; rw [ih, crosses_bottom _ _ z h, add_zero]

/-- The side of `z` with respect to a walk joining two boundary points. -/
def side {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) (z : Fin 5 × Fin 5) : ZMod 2 :=
  walkCrosses p z + if z.1 = 4 then leftOf a z + leftOf c z else 0

set_option synthInstance.maxSize 1000 in
theorem side_step (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true)
    {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) (ha : a.1 = 0 ∨ a.1 = 4) (hc : c.1 = 0 ∨ c.1 = 4)
    {z z' : Fin 5 × Fin 5} (hz : gridStep z z' = true) (h1 : z ∉ p.support) (h2 : z' ∉ p.support) :
    side p z = side p z' := by
  have hsymm : ∀ z z' : Fin 5 × Fin 5, gridStep z z' = true → gridStep z' z = true := by
    decide +kernel
  have hleft : ∀ e z z' : Fin 5 × Fin 5, gridStep z z' = true → z.1 = z'.1 → e ≠ z → e ≠ z' →
      leftOf e z = leftOf e z' := by decide +kernel
  have hzero : ∀ e z z' : Fin 5 × Fin 5, (e.1 = 0 ∨ e.1 = 4) → z.1 < z'.1 → z'.1 ≠ 4 →
      leftOf e z' = 0 := by decide +kernel
  have hlt : ∀ z z' : Fin 5 × Fin 5, z.1 < z'.1 → z.1 ≠ 4 := by decide +kernel
  have harith : ∀ x y t : ZMod 2, x + y = t → x = y + t := by decide
  have hv : ∀ z z' : Fin 5 × Fin 5, gridStep z z' = true → z ∉ p.support → z' ∉ p.support →
      z.1 < z'.1 → side p z = side p z' := by
    intro z z' hz h1 h2 h
    have := harith _ _ _ (walkCrosses_vertical hΓ p hz h h1 h2)
    simp only [side, hlt z z' h, ite_false, add_zero]
    rw [this]
    split_ifs with h4
    · rfl
    · rw [hzero a z z' ha h h4, hzero c z z' hc h h4, add_zero]
  rcases lt_trichotomy z.1 z'.1 with h | h | h
  · exact hv z z' hz h1 h2 h
  · simp only [side]
    rw [walkCrosses_horizontal hΓ p hz h h1 h2, h,
      hleft a z z' hz h (fun e => h1 (e ▸ p.start_mem_support))
        (fun e => h2 (e ▸ p.start_mem_support)),
      hleft c z z' hz h (fun e => h1 (e ▸ p.end_mem_support))
        (fun e => h2 (e ▸ p.end_mem_support))]
  · exact (hv z' z (hsymm _ _ hz) h2 h1 h).symm

theorem side_walk (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true)
    {a c : Fin 5 × Fin 5} (p : Γ.Walk a c) (ha : a.1 = 0 ∨ a.1 = 4) (hc : c.1 = 0 ∨ c.1 = 4)
    {b d : Fin 5 × Fin 5} (q : Γ.Walk b d) (hq : ∀ x ∈ q.support, x ∉ p.support) :
    side p b = side p d := by
  induction q with
  | nil => rfl
  | cons h q ih =>
    simp only [SimpleGraph.Walk.support_cons, List.mem_cons, forall_eq_or_imp] at hq
    rw [side_step hΓ p ha hc (hΓ _ _ h) hq.1 (hq.2 _ q.start_mem_support), ih hq.2]

theorem ports_alternate : ∀ i j k l : Fin 10, i < j → j < k → k < l →
    leftOf (port i) (port j) + leftOf (port k) (port j) ≠
      leftOf (port i) (port l) + leftOf (port k) (port l) := by
  decide +kernel

/-- Connected subgraphs of the grid joining boundary points in alternating order meet. -/
theorem grid_noncrossing (hΓ : ∀ u v, Γ.Adj u v → gridStep u v = true) {i j k l : Fin 10}
    (hij : i < j) (hjk : j < k) (hkl : k < l) (h1 : Γ.Reachable (port i) (port k))
    (h2 : Γ.Reachable (port j) (port l)) : Γ.Reachable (port i) (port j) := by
  obtain ⟨p⟩ := h1
  obtain ⟨q⟩ := h2
  by_contra hcon
  have hport : ∀ i, (port i).1 = 0 ∨ (port i).1 = 4 := by decide
  have hq : ∀ x ∈ q.support, x ∉ p.support := by
    classical
    intro x hx hx'
    exact hcon ((p.takeUntil x hx').reachable.trans (q.takeUntil x hx).reachable.symm)
  have hs := side_walk hΓ p (hport i) (hport k) q hq
  have hval : ∀ m, port m ∉ p.support →
      side p (port m) = leftOf (port i) (port m) + leftOf (port k) (port m) := by
    intro m hm
    rcases hport m with h | h
    · simp only [side, h]
      rw [walkCrosses_top hΓ p h hm]
      simp
    · simp only [side, h, ite_true]
      rw [walkCrosses_bottom p h, zero_add]
  rw [hval j (hq _ q.start_mem_support), hval l (hq _ q.end_mem_support)] at hs
  exact ports_alternate i j k l hij hjk hkl hs

end GyarfasNearlyBipartite
