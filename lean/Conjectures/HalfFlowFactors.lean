/-
The boundary criterion for a prescribed 2-factor, the pentagon and hexagon rules and smoothing
of even factor cycles, after `results/tutte-five-flow-short-cycle-factors/PROOF.md`.
-/
import Conjectures.PentagonHalfFlows
import Mathlib.Algebra.Group.End
import Mathlib.Data.Fintype.Sigma
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace HalfFlowFactors

open Finset

/-! ### The factor and its flows -/

/-- A cubic graph given by a 2-factor, whose cycle `p` has length `len p`, together with the
complementary matching. Vertex `(p, i)` is joined to `(p, i + 1)` on the factor and to
`mate (p, i)` by the matching. -/
structure Factor (ι : Type) where
  len : ι → ℕ
  pos : ∀ p, 0 < len p
  mate : (Σ p, Fin (len p)) → (Σ p, Fin (len p))
  invol : ∀ v, mate (mate v) = v
  free : ∀ v, mate v ≠ v

namespace Factor

variable {ι : Type} (G : Factor ι)

/-- The previous vertex on the factor cycle. -/
def pred (v : Σ p, Fin (G.len p)) : Σ p, Fin (G.len p) :=
  ⟨v.1, ⟨(v.2.val + (G.len v.1 - 1)) % G.len v.1, Nat.mod_lt _ (G.pos _)⟩⟩

/-- Values which can sit on the matching edges: `b v` flows out of `v`. -/
structure Heavy (b : (Σ p, Fin (G.len p)) → ℤ) : Prop where
  anti : ∀ v, b (G.mate v) = -b v
  low : ∀ v, 2 ≤ |b v|
  high : ∀ v, |b v| ≤ 3

/-- The 4-flow of a compatible half-flow pair: `y v` runs along the factor edge leaving `v`,
and every matching edge carries magnitude two or three. The accompanying 2-flow is the unit
circulation on each factor cycle. -/
structure Flow (b y : (Σ p, Fin (G.len p)) → ℤ) : Prop extends G.Heavy b where
  cycle : ∀ v, |y v| ≤ 3
  conserve : ∀ v, b v + y v - y (G.pred v) = 0

/-- The factor carries a compatible half-flow pair. -/
def Compatible : Prop := ∃ b y, G.Flow b y

end Factor

/-! ### One factor cycle -/

/-- The sum of the first `i` values. -/
def pre {n : ℕ} (b : Fin n → ℤ) (i : ℕ) : ℤ := ∑ j ∈ univ.filter (fun j : Fin n => j.val < i), b j

theorem pre_zero {n : ℕ} (b : Fin n → ℤ) : pre b 0 = 0 := by simp [pre]

theorem pre_succ {n : ℕ} (b : Fin n → ℤ) (i : Fin n) : pre b (i.val + 1) = pre b i.val + b i := by
  have : univ.filter (fun j : Fin n => j.val < i.val + 1)
      = insert i (univ.filter fun j : Fin n => j.val < i.val) := by
    ext j
    simp only [mem_filter, mem_univ, true_and, mem_insert, Fin.ext_iff]
    omega
  rw [pre, this, sum_insert (by simp), pre, add_comm]

theorem pre_all {n : ℕ} (b : Fin n → ℤ) : pre b n = ∑ j, b j := by
  rw [pre, filter_true_of_mem fun j _ => j.isLt]

/-- The exact local test: total zero and prefix sums in a window of width six. -/
def Fits {n : ℕ} (b : Fin n → ℤ) : Prop :=
  ∑ j, b j = 0 ∧ ∀ i j : Fin n, pre b i.val - pre b j.val ≤ 6

instance {n : ℕ} (b : Fin n → ℤ) : Decidable (Fits b) := by
  unfold Fits
  infer_instance

/-- Boundary values extend to a bounded flow round a cycle exactly when they fit. -/
theorem exists_cycle_flow {n : ℕ} (hn : 0 < n) (b : Fin n → ℤ) :
    (∃ y : Fin n → ℤ, (∀ i, |y i| ≤ 3) ∧ ∀ i : Fin n,
      b i + y i - y ⟨(i.val + (n - 1)) % n, Nat.mod_lt _ hn⟩ = 0) ↔ Fits b := by
  have predv : ∀ i : Fin n, (i.val + (n - 1)) % n = if i.val = 0 then n - 1 else i.val - 1 := by
    intro i
    split_ifs with h
    · rw [h, zero_add, Nat.mod_eq_of_lt (by omega)]
    · rw [show i.val + (n - 1) = (i.val - 1) + n by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
  constructor
  · rintro ⟨y, bound, eq⟩
    set last : Fin n := ⟨n - 1, by omega⟩ with hlast
    have run : ∀ i (hi : i < n), y ⟨i, hi⟩ = y last - pre b (i + 1) := by
      intro i
      induction i with
      | zero =>
        intro hi
        have h := eq ⟨0, hi⟩
        have e : (⟨(0 + (n - 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = last :=
          Fin.ext (by simp [hlast, Nat.mod_eq_of_lt (show n - 1 < n by omega)])
        rw [e] at h
        have p := pre_succ b ⟨0, hi⟩
        simp only [pre_zero, zero_add] at p
        rw [zero_add, p]
        linarith
      | succ i ih =>
        intro hi
        have h := eq ⟨i + 1, hi⟩
        have e : (⟨(i + 1 + (n - 1)) % n, Nat.mod_lt _ hn⟩ : Fin n) = ⟨i, by omega⟩ :=
          Fin.ext (by simpa using predv ⟨i + 1, hi⟩)
        rw [e, ih (by omega)] at h
        have p := pre_succ b ⟨i + 1, hi⟩
        simp only at p
        rw [p]
        linarith
    have total : ∑ j, b j = 0 := by
      have h := run (n - 1) (by omega)
      rw [show n - 1 + 1 = n by omega, pre_all] at h
      change y last = y last - ∑ j, b j at h
      linarith
    have val : ∀ i : Fin n, ∃ k : Fin n, pre b i.val = y last - y k := by
      intro i
      rcases Nat.eq_zero_or_pos i.val with h | h
      · exact ⟨last, by rw [h, pre_zero, sub_self]⟩
      · refine ⟨⟨i.val - 1, by omega⟩, ?_⟩
        have := run (i.val - 1) (by omega)
        rw [show i.val - 1 + 1 = i.val by omega] at this
        rw [this]
        ring
    refine ⟨total, fun i j => ?_⟩
    obtain ⟨a, ha⟩ := val i
    obtain ⟨c, hc⟩ := val j
    have x := abs_le.1 (bound a)
    have z := abs_le.1 (bound c)
    rw [ha, hc]
    linarith [x.1, z.2]
  · rintro ⟨total, window⟩
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨m, _, low⟩ := exists_min_image univ (fun i : Fin n => pre b i.val) univ_nonempty
    set C := pre b m.val + 3 with hC
    have inwin : ∀ i, i ≤ n → -3 ≤ C - pre b i ∧ C - pre b i ≤ 3 := by
      intro i hi
      have key : ∀ i : Fin n, -3 ≤ C - pre b i.val ∧ C - pre b i.val ≤ 3 := by
        intro i
        have a := window i m
        have c := low i (mem_univ _)
        exact ⟨by linarith, by linarith⟩
      rcases lt_or_eq_of_le hi with h | h
      · exact key ⟨i, h⟩
      · rw [h, pre_all, total, ← pre_zero b]
        exact key ⟨0, hn⟩
    refine ⟨fun i => C - pre b (i.val + 1), fun i => abs_le.2 (inwin _ i.isLt), fun i => ?_⟩
    have p := pre_succ b i
    simp only [predv]
    split_ifs with h
    · rw [show n - 1 + 1 = n by omega, pre_all, total, p, h, pre_zero]
      ring
    · rw [show i.val - 1 + 1 = i.val by omega, p]
      ring

namespace Factor

variable {ι : Type} (G : Factor ι)

/-- **Boundary criterion.** Matching values extend to a compatible pair exactly when they fit
on every factor cycle. -/
theorem compatible_iff : G.Compatible ↔
    ∃ b, G.Heavy b ∧ ∀ p, Fits fun i => b ⟨p, i⟩ := by
  constructor
  · rintro ⟨b, y, h⟩
    refine ⟨b, h.toHeavy, fun p => (exists_cycle_flow (G.pos p) _).1
      ⟨fun i => y ⟨p, i⟩, fun i => h.cycle _, fun i => h.conserve ⟨p, i⟩⟩⟩
  · rintro ⟨b, heavy, fits⟩
    choose y bound eq using fun p => (exists_cycle_flow (G.pos p) _).2 (fits p)
    exact ⟨b, fun v => y v.1 v.2, heavy, fun v => bound v.1 v.2, fun v => eq v.1 v.2⟩

end Factor

/-! ### Pentagons and hexagons -/

/-- The magnitudes allowed on a matching edge. -/
def value : Fin 4 → ℤ := ![-3, -2, 2, 3]

theorem exists_value {x : ℤ} (low : 2 ≤ |x|) (high : |x| ≤ 3) : ∃ a, value a = x := by
  have h := abs_le.1 high
  have : x ≤ -2 ∨ 2 ≤ x := by
    rcases le_abs.1 low with h | h
    exacts [.inr h, .inl (by omega)]
  have : x = -3 ∨ x = -2 ∨ x = 2 ∨ x = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl
  exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]

/-- The pentagon rule: two edges of magnitude three with one sign and three edges of
magnitude two with the other. -/
def PentagonRule (b : Fin 5 → ℤ) : Prop :=
  ∃ σ : Bool, (univ.filter fun i => b i = cond σ 3 (-3)).card = 2 ∧
    (univ.filter fun i => b i = cond σ (-2) 2).card = 3

instance (b : Fin 5 → ℤ) : Decidable (PentagonRule b) := by
  unfold PentagonRule
  infer_instance

/-- The hexagon rule: the signs balance within each magnitude, and if a magnitude three
occurs then the three positive positions are not cyclically consecutive. -/
def HexagonRule (b : Fin 6 → ℤ) : Prop :=
  (univ.filter fun i => b i = 2).card = (univ.filter fun i => b i = -2).card ∧
  (univ.filter fun i => b i = 3).card = (univ.filter fun i => b i = -3).card ∧
  ((∃ i, |b i| = 3) → ∀ i : Fin 6, ¬(0 < b i ∧ 0 < b (i + 1) ∧ 0 < b (i + 2)))

instance (b : Fin 6 → ℤ) : Decidable (HexagonRule b) := by
  unfold HexagonRule
  infer_instance

set_option maxRecDepth 4000 in
theorem pentagon_table : ∀ a : Fin 5 → Fin 4,
    Fits (fun i => value (a i)) ↔ PentagonRule fun i => value (a i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_00 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![0, 0, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![0, 0, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_01 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![0, 1, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![0, 1, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_02 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![0, 2, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![0, 2, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_03 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![0, 3, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![0, 3, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_10 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![1, 0, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![1, 0, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_11 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![1, 1, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![1, 1, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_12 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![1, 2, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![1, 2, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_13 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![1, 3, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![1, 3, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_20 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![2, 0, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![2, 0, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_21 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![2, 1, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![2, 1, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_22 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![2, 2, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![2, 2, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_23 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![2, 3, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![2, 3, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_30 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![3, 0, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![3, 0, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_31 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![3, 1, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![3, 1, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_32 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![3, 2, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![3, 2, c, d, e, f] i) := by
  decide +kernel

set_option maxRecDepth 20000 in
private theorem hex_33 : ∀ c d e f : Fin 4,
    Fits (fun i => value (![3, 3, c, d, e, f] i)) ↔
      HexagonRule fun i => value (![3, 3, c, d, e, f] i) := by
  decide +kernel

theorem hexagon_table (a : Fin 6 → Fin 4) :
    Fits (fun i => value (a i)) ↔ HexagonRule fun i => value (a i) := by
  have e : a = ![a 0, a 1, a 2, a 3, a 4, a 5] := by
    funext i
    fin_cases i <;> rfl
  rw [e]
  generalize a 0 = x, a 1 = y, a 2 = c, a 3 = d, a 4 = u, a 5 = v
  fin_cases x <;> fin_cases y
  · exact hex_00 c d u v
  · exact hex_01 c d u v
  · exact hex_02 c d u v
  · exact hex_03 c d u v
  · exact hex_10 c d u v
  · exact hex_11 c d u v
  · exact hex_12 c d u v
  · exact hex_13 c d u v
  · exact hex_20 c d u v
  · exact hex_21 c d u v
  · exact hex_22 c d u v
  · exact hex_23 c d u v
  · exact hex_30 c d u v
  · exact hex_31 c d u v
  · exact hex_32 c d u v
  · exact hex_33 c d u v

theorem fits_five {b : Fin 5 → ℤ} (low : ∀ i, 2 ≤ |b i|) (high : ∀ i, |b i| ≤ 3) :
    Fits b ↔ PentagonRule b := by
  choose a ha using fun i => exists_value (low i) (high i)
  rw [show b = fun i => value (a i) from funext fun i => (ha i).symm]
  exact pentagon_table a

theorem fits_six {b : Fin 6 → ℤ} (low : ∀ i, 2 ≤ |b i|) (high : ∀ i, |b i| ≤ 3) :
    Fits b ↔ HexagonRule b := by
  choose a ha using fun i => exists_value (low i) (high i)
  rw [show b = fun i => value (a i) from funext fun i => (ha i).symm]
  exact hexagon_table a

/-- The local rule on a factor cycle of length five or six. -/
def Rule : (n : ℕ) → (Fin n → ℤ) → Prop
  | 5, b => PentagonRule b
  | 6, b => HexagonRule b
  | _, _ => False

theorem fits_rule {n : ℕ} (hn : n = 5 ∨ n = 6) {b : Fin n → ℤ} (low : ∀ i, 2 ≤ |b i|)
    (high : ∀ i, |b i| ≤ 3) : Fits b ↔ Rule n b := by
  rcases hn with rfl | rfl
  exacts [fits_five low high, fits_six low high]

namespace Factor

variable {ι : Type} (G : Factor ι)

/-- **Pentagons and hexagons.** A compatible pair exists exactly when there are matching
values obeying the local rule on every factor cycle. -/
theorem compatible_iff_rule (hlen : ∀ p, G.len p = 5 ∨ G.len p = 6) :
    G.Compatible ↔ ∃ b, G.Heavy b ∧ ∀ p, Rule (G.len p) fun i => b ⟨p, i⟩ := by
  rw [G.compatible_iff]
  refine exists_congr fun b => and_congr_right fun heavy => forall_congr' fun p => ?_
  exact fits_rule (hlen p) (fun i => heavy.low _) fun i => heavy.high _

end Factor

/-! ### Strands through two partial matchings -/

section Strands

variable {V : Type} (m s : V → V)

/-- The letter `false` follows `m` and the letter `true` follows `s`. -/
def move (x : Bool) (v : V) : V := cond x (s v) (m v)

def act : List Bool → V → V
  | [], v => v
  | x :: L, v => act L (move m s x v)

/-- Every letter of the word really moves the current point. -/
def Walk : List Bool → V → Prop
  | [], _ => True
  | x :: L, v => move m s x v ≠ v ∧ Walk L (move m s x v)

/-- Two points on the same strand. -/
def Reach (u w : V) : Prop := ∃ L, Walk m s L u ∧ act m s L u = w

theorem act_append (A B : List Bool) (v : V) :
    act m s (A ++ B) v = act m s B (act m s A v) := by
  induction A generalizing v with
  | nil => rfl
  | cons x A ih => exact ih _

theorem walk_append (A B : List Bool) (v : V) :
    Walk m s (A ++ B) v ↔ Walk m s A v ∧ Walk m s B (act m s A v) := by
  induction A generalizing v with
  | nil => simp [Walk, act]
  | cons x A ih => simp only [List.cons_append, Walk, act, ih, and_assoc]

variable {m s} (hm : Function.Involutive m) (hs : Function.Involutive s)
include hm hs

theorem move_move (x : Bool) (v : V) : move m s x (move m s x v) = v := by
  cases x
  exacts [hm v, hs v]

theorem walk_reverse (L : List Bool) (v : V) (h : Walk m s L v) :
    Walk m s L.reverse (act m s L v) ∧ act m s L.reverse (act m s L v) = v := by
  induction L generalizing v with
  | nil => exact ⟨trivial, rfl⟩
  | cons x L ih =>
    obtain ⟨a, b⟩ := ih _ h.2
    rw [List.reverse_cons, walk_append, act_append]
    simp only [act, Walk, b, move_move hm hs, and_true]
    exact ⟨a, fun e => h.1 e.symm⟩

theorem act_reverse_act (L : List Bool) (v : V) : act m s L (act m s L.reverse v) = v := by
  induction L generalizing v with
  | nil => rfl
  | cons x L ih =>
    rw [List.reverse_cons, act_append]
    change act m s L (move m s x (move m s x (act m s L.reverse v))) = v
    rw [move_move hm hs, ih]

/-- A closed walk has even length. -/
theorem even_of_closed (L : List Bool) (v : V) (w : Walk m s L v) (c : act m s L v = v) :
    Even L.length := by
  induction hn : L.length using Nat.strong_induction_on generalizing L with
  | _ n ih =>
    subst hn
    by_cases back : ∃ i, ∃ h : i + 1 < L.length, L[i] = L[i + 1]
    · -- a letter used twice in a row can be removed
      obtain ⟨i, h, e⟩ := back
      have split : L = L.take i ++ L[i] :: L[i] :: L.drop (i + 2) := by
        conv_lhs => rw [← List.take_append_drop i L, List.drop_eq_getElem_cons (by omega),
          List.drop_eq_getElem_cons h, ← e]
      have len : (L.take i ++ L.drop (i + 2)).length + 2 = L.length := by
        simp only [List.length_append, List.length_take, List.length_drop]
        omega
      rw [split, walk_append] at w
      rw [split, act_append] at c
      obtain ⟨w1, -, -, w2⟩ := w
      rw [move_move hm hs] at w2
      change act m s (L.drop (i + 2)) (move m s L[i] (move m s L[i] (act m s (L.take i) v)))
        = v at c
      rw [move_move hm hs] at c
      have := ih _ (by omega) (L.take i ++ L.drop (i + 2))
        ((walk_append _ _ _ _ _).2 ⟨w1, w2⟩) (by rw [act_append]; exact c) rfl
      rw [← len]
      exact this.add even_two
    · -- an alternating word of odd length is a palindrome
      by_contra odd
      rw [Nat.not_even_iff_odd] at odd
      obtain ⟨k, hk⟩ := odd
      have alt : ∀ i (h : i < L.length), L[i] = xor (L[0]'(by omega)) (decide (i % 2 = 1)) := by
        intro i
        induction i with
        | zero => intro _; simp
        | succ i ih' =>
          intro h
          have ne : L[i] ≠ L[i + 1] := fun e => back ⟨i, h, e⟩
          rw [Bool.eq_not_of_ne ne.symm, ih' (by omega)]
          rcases Nat.mod_two_eq_zero_or_one i with p | p
          · have q : (i + 1) % 2 = 1 := by omega
            simp [p, q]
          · have q : (i + 1) % 2 = 0 := by omega
            simp [p, q]
      have pal : L.reverse = L := by
        refine List.ext_getElem (by simp) fun i h1 h2 => ?_
        rw [List.getElem_reverse, alt _ (by omega), alt i h2]
        congr 2
        exact propext (by omega)
      have kl : k < L.length := by omega
      have split : L = L.take k ++ L[k] :: (L.take k).reverse := by
        have tail : L.drop (k + 1) = (L.take k).reverse := by
          rw [List.reverse_take, pal]
          congr 1
          omega
        rw [← tail, ← List.drop_eq_getElem_cons kl, List.take_append_drop]
      rw [split, walk_append] at w
      rw [split, act_append] at c
      obtain ⟨w1, ne, -⟩ := w
      apply ne
      have back1 := (walk_reverse hm hs _ _ w1).2
      have inj : Function.Injective (act m s (L.take k).reverse) :=
        Function.LeftInverse.injective (g := act m s (L.take k))
          (act_reverse_act hm hs (L.take k))
      exact inj (c.trans back1.symm)

omit hm hs in
theorem Reach.refl (u : V) : Reach m s u u := ⟨[], trivial, rfl⟩

omit hm hs in
theorem Reach.trans {u v w : V} (a : Reach m s u v) (b : Reach m s v w) : Reach m s u w := by
  obtain ⟨A, wa, rfl⟩ := a
  obtain ⟨B, wb, rfl⟩ := b
  exact ⟨A ++ B, (walk_append _ _ _ _ _).2 ⟨wa, wb⟩, act_append _ _ _ _ _⟩

theorem Reach.symm {u v : V} (a : Reach m s u v) : Reach m s v u := by
  obtain ⟨L, w, rfl⟩ := a
  exact ⟨L.reverse, walk_reverse hm hs L u w⟩

/-- The strands can be two-coloured. -/
theorem exists_parity : ∃ ε : V → Bool, ∀ x v, move m s x v ≠ v → ε (move m s x v) = !ε v := by
  classical
  let S : Setoid V := ⟨Reach m s, ⟨Reach.refl, Reach.symm hm hs, Reach.trans⟩⟩
  let rep : V → V := fun v => (Quotient.mk S v).out
  have path : ∀ v, Reach m s (rep v) v := fun v => Quotient.mk_out (s := S) v
  choose L w e using path
  refine ⟨fun v => decide (Even (L v).length), fun x v ne => ?_⟩
  have one : Reach m s v (move m s x v) := ⟨[x], ⟨ne, trivial⟩, rfl⟩
  have same : rep (move m s x v) = rep v := by
    have : Quotient.mk S (move m s x v) = Quotient.mk S v :=
      Quotient.sound (Reach.symm hm hs one)
    exact congrArg Quotient.out this
  have walk1 : Walk m s (L v ++ [x]) (rep v) :=
    (walk_append _ _ _ _ _).2 ⟨w v, by rw [e v]; exact ⟨ne, trivial⟩⟩
  have end1 : act m s (L v ++ [x]) (rep v) = move m s x v := by
    rw [act_append, e v]
    rfl
  have w2 := w (move m s x v)
  have e2 := e (move m s x v)
  rw [same] at w2 e2
  obtain ⟨rw2, re2⟩ := walk_reverse hm hs _ _ w2
  rw [e2] at rw2 re2
  have closed := even_of_closed hm hs (L v ++ [x] ++ (L (move m s x v)).reverse) (rep v)
    ((walk_append _ _ _ _ _).2 ⟨walk1, by rw [end1]; exact rw2⟩)
    (by rw [act_append, end1, re2])
  simp only [List.length_append, List.length_cons, List.length_nil, List.length_reverse] at closed
  rw [Bool.eq_iff_iff]
  simp only [decide_eq_true_iff, Bool.not_eq_true', decide_eq_false_iff_not]
  rw [Nat.even_add, Nat.even_add_one] at closed
  tauto

/-- A strand starting at a fixed point of `s` ends at exactly one other fixed point. -/
theorem exists_end [Finite V] (free : ∀ v, m v ≠ v) {ε : V → Bool}
    (hε : ∀ x v, move m s x v ≠ v → ε (move m s x v) = !ε v) {u : V} (hu : s u = u) :
    ∃ w, s w = w ∧ ε w = !ε u ∧ Reach m s u w ∧
      ∀ z, Reach m s u z → s z = z → z = u ∨ z = w := by
  classical
  -- the points met by alternating `m` and `s`
  let p : ℕ → V := Nat.rec u fun k v => move m s (decide (k % 2 = 1)) v
  have p0 : p 0 = u := rfl
  have psucc : ∀ k, p (k + 1) = move m s (decide (k % 2 = 1)) (p k) := fun _ => rfl
  have even_step : ∀ k, k % 2 = 0 → p (k + 1) = m (p k) := by
    intro k h
    rw [psucc, h]
    rfl
  have odd_step : ∀ k, k % 2 = 1 → p (k + 1) = s (p k) := by
    intro k h
    rw [psucc, h]
    rfl
  have stop : ∃ k, k % 2 = 1 ∧ s (p k) = p k := by
    by_contra no
    rw [not_exists] at no
    set t : Equiv.Perm V := hm.toPerm.trans hs.toPerm with ht
    have two : ∀ j, p (2 * j) = (t ^ j) u := by
      intro j
      induction j with
      | zero => rfl
      | succ j ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, ← ih, show 2 * (j + 1) = 2 * j + 1 + 1 by omega,
          odd_step _ (by omega), even_step _ (by omega)]
        rfl
    have pos : 0 < orderOf t := orderOf_pos t
    have back : p (2 * orderOf t) = u := by rw [two, pow_orderOf_eq_one, Equiv.Perm.one_apply]
    have last : p (2 * orderOf t - 1) = u := by
      have h := odd_step (2 * orderOf t - 1) (by omega)
      rw [show 2 * orderOf t - 1 + 1 = 2 * orderOf t by omega, back] at h
      have := congrArg s h
      rw [hs, hu] at this
      exact this.symm
    exact no (2 * orderOf t - 1) ⟨by omega, by rw [last, hu]⟩
  obtain ⟨N, ⟨Nodd, Nfix⟩, least⟩ :
      ∃ N, (N % 2 = 1 ∧ s (p N) = p N) ∧ ∀ k < N, ¬(k % 2 = 1 ∧ s (p k) = p k) :=
    by
      classical
      exact ⟨_, Nat.find_spec stop, fun _ h => Nat.find_min stop h⟩
  have moving : ∀ k < N, k % 2 = 1 → s (p k) ≠ p k := fun k h o e => least k h ⟨o, e⟩
  have path : ∀ k ≤ N, ∃ L, Walk m s L u ∧ act m s L u = p k ∧ L.length = k := by
    intro k
    induction k with
    | zero => exact fun _ => ⟨[], trivial, rfl, rfl⟩
    | succ k ih =>
      intro h
      obtain ⟨L, w, e, len⟩ := ih (by omega)
      have ne : move m s (decide (k % 2 = 1)) (p k) ≠ p k := by
        rcases Nat.mod_two_eq_zero_or_one k with q | q
        · rw [q]
          exact free _
        · rw [q]
          exact moving k (by omega) q
      refine ⟨L ++ [decide (k % 2 = 1)], (walk_append _ _ _ _ _).2 ⟨w, ?_⟩, ?_, by simp [len]⟩
      · rw [e]
        exact ⟨ne, trivial⟩
      · rw [act_append, e]
        rfl
  have parity : ∀ (L : List Bool) (v : V), Walk m s L v →
      ε (act m s L v) = xor (ε v) (decide (L.length % 2 = 1)) := by
    intro L
    induction L with
    | nil => simp [act]
    | cons x L ih =>
      intro v w
      rw [act, ih _ w.2, hε x v w.1, List.length_cons]
      rcases Nat.mod_two_eq_zero_or_one L.length with q | q
      · have q' : (L.length + 1) % 2 = 1 := by omega
        cases ε v <;> simp [q, q']
      · have q' : (L.length + 1) % 2 = 0 := by omega
        cases ε v <;> simp [q, q']
  have closed : ∀ k ≤ N, ∀ x, move m s x (p k) ≠ p k → ∃ j ≤ N, move m s x (p k) = p j := by
    intro k hk x ne
    rcases Nat.mod_two_eq_zero_or_one k with q | q <;> cases x
    · exact ⟨k + 1, by omega, (even_step k q).symm⟩
    · change s (p k) ≠ p k at ne
      have k0 : k ≠ 0 := by
        rintro rfl
        exact ne hu
      have h := odd_step (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at h
      exact ⟨k - 1, by omega, show s (p k) = _ by rw [h, hs]⟩
    · have h := even_step (k - 1) (by omega)
      rw [show k - 1 + 1 = k by omega] at h
      exact ⟨k - 1, by omega, show m (p k) = _ by rw [h, hm]⟩
    · change s (p k) ≠ p k at ne
      have kN : k ≠ N := by
        rintro rfl
        exact ne Nfix
      exact ⟨k + 1, by omega, (odd_step k q).symm⟩
  have all : ∀ (L : List Bool) (v : V), (∃ k ≤ N, v = p k) → Walk m s L v →
      ∃ k ≤ N, act m s L v = p k := by
    intro L
    induction L with
    | nil => exact fun _ h _ => h
    | cons x L ih =>
      rintro v ⟨k, hk, rfl⟩ w
      exact ih _ (closed k hk x w.1) w.2
  obtain ⟨L, w, e, len⟩ := path N le_rfl
  refine ⟨p N, Nfix, ?_, ⟨L, w, e⟩, fun z hz zfix => ?_⟩
  · rw [← e, parity L u w, len, Nodd]
    cases ε u <;> rfl
  · obtain ⟨A, wa, rfl⟩ := hz
    obtain ⟨k, hk, ek⟩ := all A u ⟨0, by omega, rfl⟩ wa
    rw [ek] at zfix ⊢
    rcases Nat.eq_zero_or_pos k with rfl | k0
    · exact .inl rfl
    rcases lt_or_eq_of_le hk with h | rfl
    swap
    · exact .inr rfl
    rcases Nat.mod_two_eq_zero_or_one k with q | q
    swap
    · exact absurd zfix (moving k h q)
    have st := odd_step (k - 1) (by omega)
    rw [show k - 1 + 1 = k by omega] at st
    have : s (p k) = p (k - 1) := by rw [st, hs]
    rw [zfix] at this
    refine absurd ?_ (moving (k - 1) (by omega) (by omega))
    rw [← st, this]

/-- Values on the fixed points of `s`, opposite at the two ends of each strand, extend to
values which change sign along both matchings. -/
theorem exists_extension [Finite V] (free : ∀ v, m v ≠ v) (b0 : V → ℤ)
    (heavy : ∀ u, s u = u → 2 ≤ |b0 u| ∧ |b0 u| ≤ 3)
    (ends : ∀ u w, s u = u → s w = w → u ≠ w → Reach m s u w → b0 w = -b0 u) :
    ∃ b : V → ℤ, (∀ v, b (m v) = -b v) ∧ (∀ v, s v ≠ v → b (s v) = -b v) ∧
      (∀ v, 2 ≤ |b v| ∧ |b v| ≤ 3) ∧ ∀ u, s u = u → b u = b0 u := by
  classical
  obtain ⟨ε, hε⟩ := exists_parity hm hs
  let val : V → V → ℤ := fun u v => if ε v = ε u then b0 u else -b0 u
  have unique : ∀ v u u', s u = u → s u' = u' → Reach m s u v → Reach m s u' v →
      val u v = val u' v := by
    intro v u u' fu fu' r r'
    have uu : Reach m s u u' := r.trans (Reach.symm hm hs r')
    by_cases e : u = u'
    · rw [e]
    obtain ⟨w, fw, ew, -, only⟩ := exists_end hm hs free hε fu
    rcases only u' uu fu' with h | rfl
    · exact absurd h.symm e
    have b' := ends u u' fu fu' e uu
    simp only [val, ew, b']
    cases ε v <;> cases ε u <;> simp
  let b : V → ℤ := fun v =>
    if h : ∃ u, s u = u ∧ Reach m s u v then val h.choose v else cond (ε v) 2 (-2)
  have bval : ∀ v u, s u = u → Reach m s u v → b v = val u v := by
    intro v u fu r
    have h : ∃ u, s u = u ∧ Reach m s u v := ⟨u, fu, r⟩
    simp only [b, dite_eq_left h]
    exact unique v _ _ h.choose_spec.1 fu h.choose_spec.2 r
  have flip : ∀ x v, move m s x v ≠ v → b (move m s x v) = -b v := by
    intro x v ne
    have one : Reach m s v (move m s x v) := ⟨[x], ⟨ne, trivial⟩, rfl⟩
    by_cases h : ∃ u, s u = u ∧ Reach m s u v
    · obtain ⟨u, fu, r⟩ := h
      rw [bval v u fu r, bval _ u fu (r.trans one)]
      simp only [val, hε x v ne]
      cases ε v <;> cases ε u <;> simp
    · have h' : ¬∃ u, s u = u ∧ Reach m s u (move m s x v) := fun ⟨u, fu, r⟩ =>
        h ⟨u, fu, r.trans (Reach.symm hm hs one)⟩
      simp only [b, dite_eq_right h, dite_eq_right h', hε x v ne]
      cases ε v <;> rfl
  refine ⟨b, fun v => flip false v (free v), fun v h => flip true v h, fun v => ?_,
    fun u fu => ?_⟩
  · by_cases h : ∃ u, s u = u ∧ Reach m s u v
    · obtain ⟨u, fu, r⟩ := h
      rw [bval v u fu r]
      simp only [val]
      split_ifs
      · exact heavy u fu
      · rw [abs_neg]
        exact heavy u fu
    · simp only [b, dite_eq_right h]
      cases ε v <;> decide
  · rw [bval u u fu (Reach.refl u)]
    simp [val]

end Strands

/-! ### Smoothing the even cycles -/

/-- The partner of a position when consecutive positions are paired. -/
def partner {n : ℕ} (h : Even n) (i : Fin n) : Fin n :=
  ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
    have := Nat.even_iff.1 h
    have := i.isLt
    split_ifs <;> omega⟩

theorem partner_partner {n : ℕ} (h : Even n) (i : Fin n) : partner h (partner h i) = i := by
  ext
  simp only [partner]
  split_ifs <;> omega

theorem partner_ne {n : ℕ} (h : Even n) (i : Fin n) : partner h i ≠ i := by
  rw [Ne, Fin.ext_iff]
  simp only [partner]
  split_ifs <;> omega

/-- Values which cancel in consecutive pairs fit. -/
theorem fits_of_pairs {n : ℕ} (h : Even n) {b : Fin n → ℤ} (cancel : ∀ i, b (partner h i) = -b i)
    (high : ∀ i, |b i| ≤ 3) : Fits b := by
  have shape : ∀ i ≤ n, (i % 2 = 0 → pre b i = 0) ∧
      (i % 2 = 1 → ∃ j : Fin n, j.val + 1 = i ∧ pre b i = b j) := by
    intro i
    induction i with
    | zero => exact fun _ => ⟨fun _ => pre_zero b, by simp⟩
    | succ i ih =>
      intro hi
      have step := pre_succ b ⟨i, by omega⟩
      simp only at step
      obtain ⟨ev, od⟩ := ih (by omega)
      constructor
      · intro q
        obtain ⟨j, ej, pj⟩ := od (by omega)
        have : (⟨i, by omega⟩ : Fin n) = partner h j := by
          ext
          simp only [partner]
          split_ifs <;> omega
        rw [step, pj, this, cancel, add_neg_cancel]
      · intro q
        exact ⟨⟨i, by omega⟩, rfl, by rw [step, ev (by omega), zero_add]⟩
  have bound : ∀ i ≤ n, |pre b i| ≤ 3 := by
    intro i hi
    rcases Nat.mod_two_eq_zero_or_one i with q | q
    · rw [(shape i hi).1 q]
      decide
    · obtain ⟨j, -, e⟩ := (shape i hi).2 q
      rw [e]
      exact high j
  refine ⟨?_, fun i j => ?_⟩
  · rw [← pre_all]
    exact (shape n le_rfl).1 (Nat.even_iff.1 h)
  · have a := abs_le.1 (bound i.val i.isLt.le)
    have c := abs_le.1 (bound j.val j.isLt.le)
    linarith [a.2, c.1]

namespace Factor

variable {ι : Type} (G : Factor ι)

/-- Pairing consecutive ports of every even cycle; pentagon ports stay where they are. -/
def smooth (hlen : ∀ p, G.len p = 5 ∨ Even (G.len p)) (v : Σ p, Fin (G.len p)) :
    Σ p, Fin (G.len p) :=
  if h : G.len v.1 = 5 then v else ⟨v.1, partner ((hlen v.1).resolve_left h) v.2⟩

theorem smooth_of_five {hlen} {v : Σ p, Fin (G.len p)} (h : G.len v.1 = 5) :
    G.smooth hlen v = v := dite_eq_left h

theorem smooth_eq_self {hlen} (v : Σ p, Fin (G.len p)) :
    G.smooth hlen v = v ↔ G.len v.1 = 5 := by
  refine ⟨fun e => ?_, smooth_of_five G⟩
  by_contra h
  rw [smooth, dite_eq_right h] at e
  exact partner_ne _ _ (eq_of_heq (Sigma.mk.inj e).2)

theorem smooth_involutive {hlen} : Function.Involutive (G.smooth hlen) := by
  rintro ⟨p, i⟩
  by_cases h : G.len p = 5
  · have e : G.smooth hlen ⟨p, i⟩ = ⟨p, i⟩ := G.smooth_of_five h
    rw [e, e]
  · have e : ∀ j, G.smooth hlen ⟨p, j⟩ = ⟨p, partner ((hlen p).resolve_left h) j⟩ :=
      fun _ => dite_eq_right h
    rw [e, e, partner_partner]

/-- **Even-cycle smoothing.** Let every factor cycle be a pentagon or even. Join consecutive
ports of the even cycles, and follow the resulting strands from pentagon to pentagon. If the
pentagons can be two-coloured so that the ends of every strand differ, a compatible half-flow
pair exists. -/
theorem compatible_of_smoothing [Finite ι] (hlen : ∀ p, G.len p = 5 ∨ Even (G.len p))
    (col : ι → Bool)
    (hcol : ∀ u w : Σ p, Fin (G.len p), G.len u.1 = 5 → G.len w.1 = 5 → u ≠ w →
      Reach G.mate (G.smooth hlen) u w → col w.1 = !col u.1) : G.Compatible := by
  classical
  have : Fintype ι := Fintype.ofFinite ι
  set V := Σ p, Fin (G.len p)
  have hm : Function.Involutive G.mate := G.invol
  have hs : Function.Involutive (G.smooth hlen) := G.smooth_involutive
  obtain ⟨ε, hε⟩ := exists_parity hm hs
  have other := fun u (hu : G.smooth hlen u = u) => exists_end hm hs G.free hε hu
  choose far ffix fε freach fonly using other
  let C := {p : ι // G.len p = 5}
  let e : PentagonHalfFlows.Stub C → V := fun t => ⟨t.1.1, Fin.cast t.1.2.symm t.2⟩
  have efix : ∀ t, G.smooth hlen (e t) = e t := fun t => G.smooth_of_five t.1.2
  have einj : Function.Injective e := by
    rintro ⟨⟨p, hp⟩, i⟩ ⟨⟨q, hq⟩, j⟩ h
    obtain ⟨rfl, h2⟩ := Sigma.mk.inj h
    obtain rfl : i = j := by
      have := congrArg Fin.val (eq_of_heq h2)
      exact Fin.ext this
    rfl
  have esurj : ∀ v : V, G.smooth hlen v = v → ∃ t, e t = v := by
    intro v hv
    have five := (G.smooth_eq_self v).1 hv
    exact ⟨(⟨v.1, five⟩, Fin.cast five v.2), rfl⟩
  have lift : ∀ t, ∃ t', e t' = far (e t) (efix t) := fun t => esurj _ (ffix _ _)
  choose m' hm' using lift
  have farne : ∀ u hu, u ≠ far u hu := by
    intro u hu h
    have := fε u hu
    rw [← h] at this
    revert this
    cases ε u <;> simp
  have minv : Function.Involutive m' := by
    intro t
    apply einj
    rw [hm']
    set u := e t with hu
    have f1 : e (m' t) = far u (efix t) := hm' t
    have back : Reach G.mate (G.smooth hlen) (e (m' t)) u := by
      rw [f1]
      exact Reach.symm hm hs (freach _ _)
    rcases fonly _ (efix (m' t)) u back (efix t) with h | h
    · rw [f1] at h
      exact absurd h (farne _ _)
    · exact h.symm
  have bip : PentagonHalfFlows.QuotientBipartite m' := by
    refine ⟨fun c => col c.1, fun t => ?_⟩
    have := hcol (e t) (e (m' t)) t.1.2 (m' t).1.2
      (by rw [hm']; exact farne _ _) (by rw [hm']; exact freach _ _)
    exact this
  obtain ⟨H⟩ := PentagonHalfFlows.halfFlow_of_bipartite minv bip
  let b0 : V → ℤ := fun v => if h : ∃ t, e t = v then H.b h.choose else 0
  have b0e : ∀ t, b0 (e t) = H.b t := by
    intro t
    have h : ∃ t', e t' = e t := ⟨t, rfl⟩
    simp only [b0, dite_eq_left h, einj h.choose_spec]
  obtain ⟨b, bm, bs, bh, bb⟩ := exists_extension hm hs G.free b0
    (fun u hu => by
      obtain ⟨t, rfl⟩ := esurj u hu
      rw [b0e]
      exact H.heavy t)
    (fun u w hu hw ne r => by
      obtain ⟨t, rfl⟩ := esurj u hu
      have : w = e (m' t) := by
        rcases fonly _ (efix t) w r hw with h | h
        · exact absurd h.symm ne
        · rw [h, hm']
      rw [this, b0e, b0e, H.anti])
  refine G.compatible_iff.2 ⟨b, ⟨bm, fun v => (bh v).1, fun v => (bh v).2⟩, fun p => ?_⟩
  by_cases five : G.len p = 5
  · refine (exists_cycle_flow (G.pos p) _).1
      ⟨fun i => H.y (⟨p, five⟩, Fin.cast five i), fun i => H.small _, fun i => ?_⟩
    have bi : b ⟨p, i⟩ = H.b (⟨p, five⟩, Fin.cast five i) :=
      (bb _ (G.smooth_of_five five)).trans (b0e (⟨p, five⟩, Fin.cast five i))
    have prev : Fin.cast five ⟨(i.val + (G.len p - 1)) % G.len p, Nat.mod_lt _ (G.pos p)⟩
        = Fin.cast five i - 1 := by
      ext
      rw [Fin.val_sub]
      simp only [Fin.val_cast, Fin.val_one, five]
      congr 1
      omega
    have c := H.conserve ⟨p, five⟩ (Fin.cast five i)
    dsimp only
    rw [prev, bi]
    omega
  · have ev := (hlen p).resolve_left five
    refine fits_of_pairs ev (fun i => ?_) fun i => (bh _).2
    have e1 : G.smooth hlen ⟨p, i⟩ = ⟨p, partner ev i⟩ := dite_eq_right five
    rw [← e1]
    refine bs _ fun h => ?_
    exact five ((G.smooth_eq_self _).1 h)

end Factor

end HalfFlowFactors
