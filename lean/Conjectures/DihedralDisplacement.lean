import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.Enumerative.DoubleCounting
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Perm
import Mathlib.Order.Lattice.Nat
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Data.Nat.Dist
import Mathlib.Logic.Equiv.Fintype
import Mathlib.Order.ConditionallyCompleteLattice.Finset
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Rotation and reversal: where reversal does not help

The matching construction of
`results/erdos-linial-moran-dihedral-displacement/PROOF.md` (Section 8): for
`n` slightly above `k (k - 1)` the worst displacement is `n - k` both for rotations and
for rotations together with reversal. The definitions of the two radii are those of the
mission file for this problem.
-/

open Finset

namespace DihedralDisplacement

def displacement {n : ℕ} (π : Equiv.Perm (Fin n)) (order : Fin n → Fin n) : ℕ :=
  Finset.univ.sup fun i : Fin n => Nat.dist (π (order i)).val i.val

/-- `G n`: the worst case when only rotations are allowed. -/
noncomputable def cyclicRadius (n : ℕ) : ℕ :=
  Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    ⨅ s : Fin n, displacement π (fun i => s + i)

/-- `H n`: the worst case when reversal is also allowed. -/
noncomputable def dihedralRadius (n : ℕ) : ℕ :=
  Finset.univ.sup fun π : Equiv.Perm (Fin n) =>
    ⨅ s : Fin n, min (displacement π (fun i => s + i))
      (displacement π (fun i => s + i.rev))

theorem dihedralRadius_le_cyclicRadius (n : ℕ) : dihedralRadius n ≤ cyclicRadius n :=
  Finset.sup_mono_fun fun π _ => by
    rcases isEmpty_or_nonempty (Fin n) with h | h
    · simp [iInf_of_isEmpty]
    exact ciInf_mono (OrderBot.bddBelow _) fun _ => min_le_left _ _

/-! ### Markers on a circle -/

/-- Steps forward from vertex `p` to the edge `x`. -/
def fwd (n p x : ℕ) : ℕ := if p ≤ x then x - p else x + n - p

/-- Steps backward from vertex `p` to the edge `x`. -/
def bwd (n p x : ℕ) : ℕ := if x < p then p - x - 1 else p + n - x - 1

/-- The marker of colour `c` (`true` is A) and weight `w` at vertex `p` lies in the first
cover of edge `x`: right rays of A and left rays of B. -/
def Plus (n : ℕ) (c : Bool) (w p x : ℕ) : Prop :=
  if c then fwd n p x < w else bwd n p x < w

/-- The second cover: left rays of A and right rays of B. -/
def Minus (n : ℕ) (c : Bool) (w p x : ℕ) : Prop :=
  if c then bwd n p x < w else fwd n p x < w

/-- Both covers by all `2 k` markers at distinct vertices. The index `(c, i)` has weight
`i + 1`. -/
structure Placement (n k : ℕ) where
  site : Bool × Fin k → Fin n
  injective : Function.Injective site
  plus : ∀ x < n, ∃ m, Plus n m.1 (m.2 + 1) (site m) x
  minus : ∀ x < n, ∃ m, Minus n m.1 (m.2 + 1) (site m) x

/-- The letter carried by a marker: `k - w` for A and `n - k + w - 1` for B. -/
def letter {n k : ℕ} (h : 2 * k ≤ n) (m : Bool × Fin k) : Fin n :=
  if m.1 then ⟨k - 1 - m.2, by have := m.2.isLt; omega⟩
  else ⟨n - k + m.2, by have := m.2.isLt; omega⟩

theorem letter_injective {n k : ℕ} (h : 2 * k ≤ n) : Function.Injective (letter h) := by
  rintro ⟨c, i⟩ ⟨c', i'⟩ e
  have := i.isLt
  have := i'.isLt
  cases c <;> cases c' <;> simp [letter, Fin.ext_iff] at e ⊢ <;> omega

theorem sub_val {n : ℕ} (v s : Fin n) : (v - s).val = fwd n s v := by
  have := v.isLt
  have := s.isLt
  rw [Fin.val_sub]
  unfold fwd
  split_ifs with h
  · rw [show n - s.val + v.val = v.val - s.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]
    omega

theorem add_sub_self {n : ℕ} (s v : Fin n) : s + (v - s) = v := by
  apply Fin.ext
  have := v.isLt
  have := s.isLt
  rw [Fin.val_add, sub_val]
  unfold fwd
  split_ifs with h
  · rw [show s.val + (v.val - s.val) = v.val by omega, Nat.mod_eq_of_lt v.isLt]
  · rw [show s.val + (v.val + n - s.val) = v.val + n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt v.isLt]

theorem add_sub_left {n : ℕ} (s i : Fin n) : s + i - s = i := by
  apply Fin.ext
  have := i.isLt
  have := s.isLt
  rw [sub_val, Fin.val_add]
  unfold fwd
  rcases lt_or_ge (s.val + i.val) n with h | h
  · rw [Nat.mod_eq_of_lt h]
    split_ifs <;> omega
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    split_ifs <;> omega

/-- A placement forces displacement `n - k` for every rotation and reflection. -/
theorem le_dihedralRadius {n k : ℕ} (h : 2 * k ≤ n) (P : Placement n k) (hn : 0 < n) :
    n - k ≤ dihedralRadius n := by
  classical
  obtain ⟨π, hπ⟩ : ∃ π : Equiv.Perm (Fin n), ∀ m, π (P.site m) = letter h m := by
    let e : Set.range P.site ≃ Set.range (letter h) :=
      (Equiv.ofInjective _ P.injective).symm.trans (Equiv.ofInjective _ (letter_injective h))
    refine ⟨e.extendSubtype, fun m => ?_⟩
    rw [e.extendSubtype_apply_of_mem _ ⟨m, rfl⟩]
    simp only [e, Equiv.trans_apply, Equiv.ofInjective_symm_apply, Equiv.ofInjective_apply]
  refine le_trans ?_ (le_sup (mem_univ π))
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  refine le_ciInf fun s => ?_
  -- the cut lies on the edge just before `s`
  set x := if s.val = 0 then n - 1 else s.val - 1 with hx
  have xn : x < n := by
    have := s.isLt
    split_ifs at hx <;> omega
  have far : ∀ (order : Fin n → Fin n) (m : Bool × Fin k) (i : Fin n), order i = P.site m →
      n - k ≤ Nat.dist (letter h m).val i.val → n - k ≤ displacement π order := by
    intro order m i e d
    refine d.trans (le_trans ?_ (le_sup (mem_univ i)))
    rw [e, hπ]
  have key : ∀ (m : Bool × Fin k), let t := fwd n s (P.site m)
      (fwd n (P.site m) x < m.2 + 1 → n - (m.2 + 1) ≤ t) ∧
      (bwd n (P.site m) x < m.2 + 1 → t < m.2 + 1) := by
    intro m
    have := s.isLt
    have := (P.site m).isLt
    have := m.2.isLt
    simp only [fwd, bwd]
    split_ifs at hx ⊢ <;> constructor <;> intro <;> omega
  refine le_min ?_ ?_
  · obtain ⟨m, hm⟩ := P.plus x xn
    refine far _ m (P.site m - s) (add_sub_self _ _) ?_
    have := m.2.isLt
    have := (P.site m - s).isLt
    rw [sub_val] at this ⊢
    obtain ⟨c, i⟩ := m
    cases c
    · have := (key (false, i)).2 hm
      simp only [letter, Bool.false_eq_true, ite_false, Nat.dist] at this ⊢
      omega
    · have := (key (true, i)).1 hm
      simp only [letter, ite_true, Nat.dist] at this ⊢
      omega
  · obtain ⟨m, hm⟩ := P.minus x xn
    have e : s + (Fin.rev (Fin.rev (P.site m - s))) = P.site m := by
      rw [Fin.rev_rev, add_sub_self]
    refine far _ m (Fin.rev (P.site m - s)) e ?_
    have := m.2.isLt
    have := (P.site m - s).isLt
    rw [Fin.val_rev, sub_val] at *
    obtain ⟨c, i⟩ := m
    cases c
    · have := (key (false, i)).1 hm
      simp only [letter, Bool.false_eq_true, ite_false, Nat.dist] at this ⊢
      omega
    · have := (key (true, i)).2 hm
      simp only [letter, ite_true, Nat.dist] at this ⊢
      omega

/-! ### Deleting a vacant vertex -/

theorem Placement.delete {n k : ℕ} (h : 2 * k < n) (P : Placement n k) :
    Nonempty (Placement (n - 1) k) := by
  classical
  obtain ⟨v, hv⟩ : ∃ v : Fin n, ∀ m, P.site m ≠ v := by
    by_contra no
    push Not at no
    have := Fintype.card_le_of_surjective P.site no
    simp only [Fintype.card_fin, Fintype.card_prod, Fintype.card_bool] at this
    omega
  have vn := v.isLt
  have small : ∀ m, (if (P.site m).val < v.val then (P.site m).val
      else (P.site m).val - 1) < n - 1 := by
    intro m
    have := (P.site m).isLt
    have : (P.site m).val ≠ v.val := fun e => hv m (Fin.ext e)
    split_ifs <;> omega
  -- distances do not grow when a vacant vertex disappears
  have dist : ∀ (m) (x), x < n - 1 → ∀ w,
      (fwd n (P.site m) (if x < v.val then x else x + 1) < w →
        fwd (n - 1) (if (P.site m).val < v.val then (P.site m).val else (P.site m).val - 1) x < w) ∧
      (bwd n (P.site m) (if x < v.val then x else x + 1) < w →
        bwd (n - 1) (if (P.site m).val < v.val then (P.site m).val else (P.site m).val - 1) x < w) := by
    intro m x xn w
    have := (P.site m).isLt
    have : (P.site m).val ≠ v.val := fun e => hv m (Fin.ext e)
    simp only [fwd, bwd]
    constructor <;> intro <;> split_ifs at * <;> omega
  refine ⟨⟨fun m => ⟨_, small m⟩, ?_, fun x xn => ?_, fun x xn => ?_⟩⟩
  · intro a b e
    apply P.injective
    apply Fin.ext
    have e := Fin.mk.inj_iff.1 e
    have : (P.site a).val ≠ v.val := fun e => hv a (Fin.ext e)
    have : (P.site b).val ≠ v.val := fun e => hv b (Fin.ext e)
    split_ifs at e <;> omega
  · obtain ⟨m, hm⟩ := P.plus (if x < v.val then x else x + 1) (by split_ifs <;> omega)
    refine ⟨m, ?_⟩
    obtain ⟨c, i⟩ := m
    cases c
    · exact (dist _ x xn _).2 hm
    · exact (dist _ x xn _).1 hm
  · obtain ⟨m, hm⟩ := P.minus (if x < v.val then x else x + 1) (by split_ifs <;> omega)
    refine ⟨m, ?_⟩
    obtain ⟨c, i⟩ := m
    cases c
    · exact (dist _ x xn _).1 hm
    · exact (dist _ x xn _).2 hm

theorem Placement.delete_to {n k : ℕ} (P : Placement n k) :
    ∀ n', 2 * k ≤ n' → n' ≤ n → Nonempty (Placement n' k) := by
  intro n' low high
  induction d : n - n' generalizing n with
  | zero =>
    obtain rfl : n = n' := by omega
    exact ⟨P⟩
  | succ d ih =>
    obtain ⟨Q⟩ := P.delete (by omega)
    exact ih Q (by omega) (by omega)

/-! ### The cyclic radius -/

/-- One cover by the `2 k` rays of total length `k (k + 1) ≤ n` does not exist. -/
theorem not_single_cover {n k : ℕ} (hk : 0 < k) (long : k * (k + 1) ≤ n)
    (site : Bool × Fin k → Fin n) (inj : Function.Injective site)
    (cover : ∀ x < n, ∃ m, Plus n m.1 (m.2 + 1) (site m) x) : False := by
  classical
  have n0 : 0 < n := lt_of_lt_of_le (Nat.mul_pos hk (Nat.succ_pos _)) long
  set E : Bool × Fin k → Finset ℕ := fun m =>
    (range n).filter fun x => Plus n m.1 (m.2 + 1) (site m) x with hE
  have size : ∀ m, #(E m) ≤ m.2.val + 1 := by
    intro m
    have : E m ⊆ (range (m.2.val + 1)).image fun d =>
        if m.1 then (if (site m).val + d < n then (site m).val + d else (site m).val + d - n)
        else (if d < (site m).val then (site m).val - 1 - d else (site m).val + n - 1 - d) := by
      intro x hx
      obtain ⟨xn, hx⟩ := mem_filter.1 hx
      have xn := mem_range.1 xn
      have := (site m).isLt
      rw [mem_image]
      unfold Plus at hx
      split_ifs at hx with c
      · refine ⟨fwd n (site m) x, mem_range.2 hx, ?_⟩
        rw [ite_eq_left c]
        unfold fwd
        split_ifs <;> omega
      · refine ⟨bwd n (site m) x, mem_range.2 hx, ?_⟩
        rw [ite_eq_right c]
        unfold bwd
        split_ifs <;> omega
    exact (card_le_card this).trans (card_image_le.trans (card_range _).le)
  have total : ∑ m : Bool × Fin k, (m.2.val + 1) = k * (k + 1) := by
    have h : ∀ j, ∑ i ∈ range j, (i + 1) + ∑ i ∈ range j, (i + 1) = j * (j + 1) := by
      intro j
      induction j with
      | zero => simp
      | succ j ih =>
        rw [sum_range_succ]
        have e : (j + 1) * (j + 1 + 1) = j * (j + 1) + 2 * (j + 1) := by ring
        omega
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fin.sum_univ_eq_sum_range fun i => i + 1]
    exact h k
  -- every edge is covered exactly once
  have once : ∀ x < n, ∀ a b, x ∈ E a → x ∈ E b → a = b := by
    intro x xn a b ha hb
    by_contra ne
    have count : ∑ y ∈ range n, #(univ.filter fun m => y ∈ E m) = ∑ m, #(E m) := by
      have swap := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
        (s := range n) (t := (univ : Finset (Bool × Fin k))) fun y m => y ∈ E m
      refine swap.trans (sum_congr rfl fun m _ => congrArg card ?_)
      ext y
      simp only [bipartiteBelow, mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨(mem_filter.1 h).1, h⟩⟩
    have lower : ∑ y ∈ range n, 1 < ∑ y ∈ range n, #(univ.filter fun m => y ∈ E m) := by
      refine sum_lt_sum (fun y hy => ?_) ⟨x, mem_range.2 xn, ?_⟩
      · obtain ⟨m, hm⟩ := cover y (mem_range.1 hy)
        exact card_pos.2 ⟨m, mem_filter.2 ⟨mem_univ _, mem_filter.2 ⟨hy, hm⟩⟩⟩
      · exact one_lt_card.2 ⟨a, mem_filter.2 ⟨mem_univ _, ha⟩, b,
          mem_filter.2 ⟨mem_univ _, hb⟩, ne⟩
    have upper : ∑ m, #(E m) ≤ n :=
      (sum_le_sum fun m _ => size m).trans (total.le.trans long)
    rw [sum_const, card_range, smul_eq_mul, mul_one, count] at lower
    omega
  have inE : ∀ m x, x < n → Plus n m.1 (m.2 + 1) (site m) x → x ∈ E m := fun m x xn h =>
    mem_filter.2 ⟨mem_range.2 xn, h⟩
  -- after an edge of a B ray comes another edge of a B ray
  set next := fun x => if x + 1 < n then x + 1 else 0 with hnext
  have nextlt : ∀ x < n, next x < n := by
    intro x xn
    simp only [hnext]
    split_ifs <;> omega
  have step : ∀ x < n, (∃ i, x ∈ E (false, i)) → ∃ i, next x ∈ E (false, i) := by
    rintro x xn ⟨i, hi⟩
    have ray : bwd n (site (false, i)) x < i.val + 1 := (mem_filter.1 hi).2
    have qn := (site (false, i)).isLt
    by_cases more : 0 < bwd n (site (false, i)) x ∧ next x ≠ (site (false, i)).val
    · refine ⟨i, inE (false, i) _ (nextlt x xn) ?_⟩
      change bwd n (site (false, i)) (next x) < i.val + 1
      obtain ⟨pos, ne⟩ := more
      simp only [bwd, hnext] at ray pos ne ⊢
      split_ifs at ray pos ne ⊢ <;> omega
    have here : next x = (site (false, i)).val := by
      by_contra ne
      have zero : bwd n (site (false, i)) x = 0 :=
        Nat.eq_zero_of_not_pos fun pos => more ⟨pos, ne⟩
      simp only [bwd, hnext] at zero ne
      split_ifs at zero ne <;> omega
    obtain ⟨⟨c, j⟩, hm⟩ := cover (next x) (nextlt x xn)
    cases c
    · exact ⟨j, inE (false, j) _ (nextlt x xn) hm⟩
    exfalso
    have ray' : fwd n (site (true, j)) (next x) < j.val + 1 := hm
    have pn := (site (true, j)).isLt
    rcases Nat.eq_zero_or_pos (fwd n (site (true, j)) (next x)) with zero | pos
    · have same : site (true, j) = site (false, i) := by
        apply Fin.ext
        unfold fwd at zero
        have := nextlt x xn
        split_ifs at zero <;> omega
      exact Bool.noConfusion (Prod.mk.inj (inj same)).1
    · have also : x ∈ E (true, j) := by
        refine inE (true, j) x xn ?_
        change fwd n (site (true, j)) x < j.val + 1
        simp only [fwd, hnext] at ray' pos ⊢
        split_ifs at ray' pos ⊢ <;> omega
      exact Bool.noConfusion (Prod.mk.inj (once x xn _ _ also hi)).1
  have start : ∃ x < n, ∃ i, x ∈ E (false, i) := by
    set q := (site (false, ⟨0, hk⟩)).val with hq
    have qn : q < n := (site _).isLt
    refine ⟨if q = 0 then n - 1 else q - 1, by split_ifs <;> omega, ⟨0, hk⟩,
      inE (false, ⟨0, hk⟩) _ (by split_ifs <;> omega) ?_⟩
    change bwd n q _ < 0 + 1
    unfold bwd
    split_ifs <;> omega
  have all : ∀ y < n, ∃ i, y ∈ E (false, i) := by
    obtain ⟨x, xn, hx⟩ := start
    have walk : ∀ d, ∃ i, (x + d) % n ∈ E (false, i) := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt xn] using hx
      | succ d ih =>
        have lt := Nat.mod_lt (x + d) n0
        have e : next ((x + d) % n) = (x + (d + 1)) % n := by
          rw [← add_assoc, Nat.add_mod (x + d) 1]
          simp only [hnext]
          rcases Nat.lt_or_ge 1 n with big | small
          · rw [Nat.mod_eq_of_lt big]
            split_ifs with h
            · rw [Nat.mod_eq_of_lt h]
            · rw [show (x + d) % n + 1 = n by omega, Nat.mod_self]
          · obtain rfl : n = 1 := by omega
            simp [Nat.mod_one]
        exact e ▸ step _ lt ih
    intro y yn
    have := walk (n - x + y)
    rwa [show x + (n - x + y) = y + n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt yn] at this
  set p := (site (true, ⟨0, hk⟩)).val with hp
  have pn : p < n := (site _).isLt
  obtain ⟨i, hi⟩ := all p pn
  have also : p ∈ E (true, ⟨0, hk⟩) := by
    refine inE (true, ⟨0, hk⟩) p pn ?_
    change fwd n p p < 0 + 1
    simp [fwd]
  exact Bool.noConfusion (Prod.mk.inj (once p pn _ _ also hi)).1

/-- For `k (k - 1) ≤ n` some rotation has displacement at most `n - k`. -/
theorem cyclicRadius_le {n k : ℕ} (hk : 2 ≤ k) (low : k * (k - 1) ≤ n) :
    cyclicRadius n ≤ n - k := by
  classical
  obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
  rw [Nat.add_sub_cancel] at low
  have j0 : 0 < j := by omega
  have big : 2 * j ≤ n := by
    refine le_trans ?_ low
    exact Nat.mul_le_mul_right _ (by omega)
  have n0 : 0 < n := by omega
  have : Nonempty (Fin n) := ⟨⟨0, n0⟩⟩
  refine Finset.sup_le fun π _ => ?_
  by_contra no
  push Not at no
  have all : ∀ s : Fin n, n - j ≤ displacement π fun i => s + i := fun s => by
    have := lt_of_lt_of_le no (ciInf_le (OrderBot.bddBelow _) s)
    omega
  refine not_single_cover j0 (by rwa [mul_comm] at low) (fun m => π.symm (letter big m))
    (fun a b e => letter_injective big (π.symm.injective e)) fun x xn => ?_
  set s : Fin n := ⟨if x + 1 < n then x + 1 else 0, by split_ifs <;> omega⟩ with hs
  have : (univ : Finset (Fin n)).Nonempty := univ_nonempty
  obtain ⟨i, -, hi⟩ := exists_mem_eq_sup univ this fun i => Nat.dist (π (s + i)).val i.val
  have far : n - j ≤ Nat.dist (π (s + i)).val i.val := hi ▸ all s
  set a := (π (s + i)).val with ha
  have an : a < n := (π (s + i)).isLt
  have iv := i.isLt
  have pos : fwd n s (s + i).val = i.val := by
    rw [← sub_val, add_sub_left]
  have vn := (s + i).isLt
  have sv : s.val = if x + 1 < n then x + 1 else 0 := rfl
  unfold Nat.dist at far
  rcases lt_or_ge a j with small | large
  · refine ⟨(true, ⟨j - 1 - a, by omega⟩), ?_⟩
    have e : π.symm (letter big (true, ⟨j - 1 - a, by omega⟩)) = s + i := by
      rw [Equiv.symm_apply_eq]
      ext
      simp only [letter, ite_true]
      omega
    change fwd n (π.symm _).val x < j - 1 - a + 1
    rw [e]
    unfold fwd at pos ⊢
    split_ifs at pos sv ⊢ <;> omega
  · have high : n - j ≤ a := by omega
    refine ⟨(false, ⟨a - (n - j), by omega⟩), ?_⟩
    have e : π.symm (letter big (false, ⟨a - (n - j), by omega⟩)) = s + i := by
      rw [Equiv.symm_apply_eq]
      ext
      simp only [letter, Bool.false_eq_true, ite_false]
      omega
    change bwd n (π.symm _).val x < a - (n - j) + 1
    rw [e]
    unfold fwd at pos
    unfold bwd
    split_ifs at pos sv ⊢ <;> omega

/-! ### Markers along a path -/

structure Mark where
  col : Bool
  w : ℕ
  pos : ℤ

/-- First cover of the edge `[e, e + 1)`: right rays of A, left rays of B. -/
def LPlus (m : Mark) (e : ℤ) : Prop :=
  if m.col then m.pos ≤ e ∧ e < m.pos + m.w else m.pos - m.w ≤ e ∧ e < m.pos

/-- Second cover: left rays of A, right rays of B. -/
def LMinus (m : Mark) (e : ℤ) : Prop :=
  if m.col then m.pos - m.w ≤ e ∧ e < m.pos else m.pos ≤ e ∧ e < m.pos + m.w

def Cov (P : Mark → ℤ → Prop) (l : List Mark) (lo hi : ℤ) : Prop :=
  ∀ e, lo ≤ e → e < hi → ∃ m ∈ l, P m e

theorem Cov.mono {P l l' lo hi} (h : Cov P l lo hi) (sub : ∀ m ∈ l, m ∈ l') : Cov P l' lo hi :=
  fun e a b => (h e a b).imp fun m hm => ⟨sub m hm.1, hm.2⟩

theorem Cov.join {P l a b c} (h : Cov P l a b) (h' : Cov P l b c) : Cov P l a c := by
  intro e x y
  rcases lt_or_ge e b with z | z
  · exact h e x z
  · exact h' e z y

/-- Two principal markers and a helper. -/
structure Block where
  r : ℕ
  s : ℕ
  d : ℕ
  h : Bool

namespace Block

def Ok (b : Block) : Prop := 1 ≤ b.d ∧ b.d < b.r ∧ b.d < b.s

def len (b : Block) : ℕ := b.r + b.s + b.d

/-- The part of the block at its left end which its first cover misses. -/
def left (b : Block) : ℤ := b.r - b.s + b.d

def right (b : Block) : ℤ := b.s - b.r + b.d

def marks (b : Block) (a : ℤ) : List Mark :=
  [⟨true, b.r, a + b.r⟩, ⟨false, b.s, a + b.r + b.d⟩,
    if b.h then ⟨true, b.d + 1, a + b.r + b.d + 1⟩ else ⟨false, b.d + 1, a + b.r - 1⟩]

theorem minus (b : Block) (a : ℤ) : Cov LMinus (b.marks a) a (a + b.len) := by
  intro e x y
  simp only [len, Nat.cast_add] at y
  rcases lt_or_ge e (a + b.r) with z | z
  · refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [LMinus, ite_true]
    omega
  rcases lt_or_ge e (a + b.r + b.d) with z' | z'
  · refine ⟨_, List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self), ?_⟩
    cases b.h <;> simp only [LMinus, Bool.false_eq_true, ite_true, ite_false] <;>
      push_cast <;> omega
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [LMinus, Bool.false_eq_true, ite_false]
    omega

theorem plus (b : Block) (ok : b.Ok) (a : ℤ) :
    Cov LPlus (b.marks a) (a + b.left) (a + b.len - b.right) := by
  intro e x y
  obtain ⟨h1, h2, h3⟩ := ok
  simp only [len, left, right, Nat.cast_add] at x y
  rcases lt_or_ge e (a + b.r) with z | z
  · refine ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
    simp only [LPlus, Bool.false_eq_true, ite_false]
    omega
  · refine ⟨_, List.mem_cons_self, ?_⟩
    simp only [LPlus, ite_true]
    omega

theorem inside (b : Block) (ok : b.Ok) (a : ℤ) :
    ∀ m ∈ b.marks a, a < m.pos ∧ m.pos < a + b.len := by
  obtain ⟨h1, h2, h3⟩ := ok
  intro m hm
  simp only [marks, List.mem_cons, List.not_mem_nil, or_false] at hm
  simp only [len, Nat.cast_add]
  rcases hm with rfl | rfl | rfl
  · dsimp only
    omega
  · dsimp only
    omega
  · cases b.h <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

theorem nodup (b : Block) (ok : b.Ok) (a : ℤ) : ((b.marks a).map Mark.pos).Nodup := by
  obtain ⟨h1, h2, h3⟩ := ok
  cases hb : b.h <;>
    simp only [marks, hb, Bool.false_eq_true, ite_true, ite_false, List.map_cons, List.map_nil,
      List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or, not_false_eq_true,
      List.nodup_nil, and_true] <;> omega

end Block

/-- Blocks placed end to end. -/
def place : List Block → ℤ → List Mark
  | [], _ => []
  | b :: l, a => b.marks a ++ place l (a + b.len)

def total (l : List Block) : ℕ := (l.map Block.len).sum

theorem place_inside {l : List Block} (ok : ∀ b ∈ l, b.Ok) (a : ℤ) :
    (∀ m ∈ place l a, a < m.pos ∧ m.pos < a + total l) ∧ ((place l a).map Mark.pos).Nodup := by
  induction l generalizing a with
  | nil => simp [place]
  | cons b l ih =>
    have okb := ok b List.mem_cons_self
    obtain ⟨ins, nd⟩ := ih (fun c hc => ok c (List.mem_cons_of_mem _ hc)) (a + b.len)
    have tot : total (b :: l) = b.len + total l := by simp [total]
    refine ⟨fun m hm => ?_, ?_⟩
    · rw [tot, Nat.cast_add]
      rcases List.mem_append.1 hm with h | h
      · have := b.inside okb a m h
        omega
      · have := ins m h
        omega
    · rw [place, List.map_append, List.nodup_append]
      refine ⟨b.nodup okb a, nd, fun x hx y hy => ?_⟩
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hy
      have := b.inside okb a m hm
      have := ins m' hm'
      omega

theorem place_cover (b : Block) (l : List Block) (ok : ∀ c ∈ b :: l, c.Ok)
    (chain : (b :: l).IsChain fun x y => x.right + y.left ≤ 0) (a : ℤ) :
    Cov LMinus (place (b :: l) a) a (a + total (b :: l)) ∧
      Cov LPlus (place (b :: l) a) (a + b.left)
        (a + total (b :: l) - ((b :: l).getLast (List.cons_ne_nil _ _)).right) := by
  induction l generalizing a b with
  | nil =>
    simpa [place, total] using ⟨b.minus a, b.plus (ok b List.mem_cons_self) a⟩
  | cons c l ih =>
    rw [List.isChain_cons_cons] at chain
    obtain ⟨m, p⟩ := ih c (fun x hx => ok x (List.mem_cons_of_mem _ hx)) chain.2 (a + b.len)
    have tot : (total (b :: c :: l) : ℤ) = b.len + total (c :: l) := by simp [total]
    have sub1 : ∀ x ∈ b.marks a, x ∈ place (b :: c :: l) a := fun x hx =>
      List.mem_append_left _ hx
    have sub2 : ∀ x ∈ place (c :: l) (a + b.len), x ∈ place (b :: c :: l) a := fun x hx =>
      List.mem_append_right _ hx
    rw [tot, ← add_assoc, List.getLast_cons (List.cons_ne_nil _ _)]
    refine ⟨((b.minus a).mono sub1).join (m.mono sub2), ?_⟩
    have pb := (b.plus (ok b List.mem_cons_self) a).mono sub1
    have pc := p.mono sub2
    intro e x y
    rcases lt_or_ge e (a + b.len - b.right) with z | z
    · exact pb e x z
    · exact pc e (by omega) y

/-! ### Monotone chains -/

/-- A-markers going right from the marker at `p`, each at the distance of its weight. -/
def chainA : ℤ → List ℕ → List Mark
  | _, [] => []
  | p, a :: l => ⟨true, a, p + a⟩ :: chainA (p + a) l

/-- The mirror image for B, going left from `q`. -/
def chainB : ℤ → List ℕ → List Mark
  | _, [] => []
  | q, a :: l => ⟨false, a, q - a⟩ :: chainB (q - a) l

theorem chainA_spec {c : ℕ} (l : List ℕ) (p : ℤ) (w0 : ℕ) (sorted : (w0 :: l).Pairwise (· ≥ ·))
    (big : ∀ a ∈ w0 :: l, c ≤ a) (pos : ∀ a ∈ l, 0 < a) :
    let all := ⟨true, w0, p⟩ :: chainA p l
    Cov LPlus all p (p + l.sum) ∧ Cov LMinus all p (p + l.sum) ∧
      (∃ m ∈ all, m.col = true ∧ m.pos = p + l.sum ∧ c ≤ m.w) ∧
      (∀ m ∈ chainA p l, p < m.pos ∧ m.pos ≤ p + l.sum) ∧
      ((chainA p l).map Mark.pos).Nodup := by
  induction l generalizing p w0 with
  | nil =>
    refine ⟨fun e x y => ?_, fun e x y => ?_, ⟨_, List.mem_cons_self, rfl, by simp,
      big _ List.mem_cons_self⟩, by simp [chainA], by simp [chainA]⟩ <;>
    · simp at y
      omega
  | cons a l ih =>
    have a0 := pos a List.mem_cons_self
    have le : a ≤ w0 := (List.pairwise_cons.1 sorted).1 a List.mem_cons_self
    obtain ⟨p1, p2, p3, p4, p5⟩ := ih (p + a) a (List.pairwise_cons.1 sorted).2
      (fun x hx => big x (List.mem_cons_of_mem _ hx))
      (fun x hx => pos x (List.mem_cons_of_mem _ hx))
    have sum : (((a :: l).sum : ℕ) : ℤ) = a + l.sum := by simp
    have sub : ∀ m ∈ (⟨true, a, p + a⟩ : Mark) :: chainA (p + a) l,
        m ∈ (⟨true, w0, p⟩ : Mark) :: chainA p (a :: l) := fun m hm => List.mem_cons_of_mem _ hm
    intro all
    rw [sum, ← add_assoc]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · have first : Cov LPlus all p (p + a) := fun e x y =>
        ⟨_, List.mem_cons_self, by simp only [LPlus, ite_true]; omega⟩
      exact first.join (p1.mono sub)
    · have first : Cov LMinus all p (p + a) := fun e x y =>
        ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
          simp only [LMinus, ite_true]; omega⟩
      exact first.join (p2.mono sub)
    · obtain ⟨m, hm, h⟩ := p3
      exact ⟨m, sub m hm, h⟩
    · intro m hm
      rcases List.mem_cons.1 hm with rfl | hm
      · dsimp only
        omega
      · have := p4 m hm
        omega
    · rw [chainA, List.map_cons, List.nodup_cons]
      refine ⟨fun h => ?_, p5⟩
      obtain ⟨m, hm, e⟩ := List.mem_map.1 h
      have := p4 m hm
      dsimp only at e
      omega

/-- Reflection of a marker in the point `0`, exchanging colours. -/
def mirror (m : Mark) : Mark := ⟨!m.col, m.w, -m.pos⟩

theorem chainB_eq (l : List ℕ) (q : ℤ) : chainB q l = (chainA (-q) l).map mirror := by
  induction l generalizing q with
  | nil => rfl
  | cons a l ih =>
    simp only [chainB, chainA, List.map_cons, ih]
    congr 1
    · simp [mirror]
      omega
    · congr 2
      omega

theorem mirror_plus (m : Mark) (e : ℤ) : LPlus (mirror m) e ↔ LPlus m (-e - 1) := by
  obtain ⟨c, w, p⟩ := m
  cases c <;> simp [mirror, LPlus] <;> omega

theorem mirror_minus (m : Mark) (e : ℤ) : LMinus (mirror m) e ↔ LMinus m (-e - 1) := by
  obtain ⟨c, w, p⟩ := m
  cases c <;> simp [mirror, LMinus] <;> omega

theorem chainB_spec {c : ℕ} (l : List ℕ) (q : ℤ) (w0 : ℕ) (sorted : (w0 :: l).Pairwise (· ≥ ·))
    (big : ∀ a ∈ w0 :: l, c ≤ a) (pos : ∀ a ∈ l, 0 < a) :
    let all := ⟨false, w0, q⟩ :: chainB q l
    Cov LPlus all (q - l.sum) q ∧ Cov LMinus all (q - l.sum) q ∧
      (∃ m ∈ all, m.col = false ∧ m.pos = q - l.sum ∧ c ≤ m.w) ∧
      (∀ m ∈ chainB q l, q - l.sum ≤ m.pos ∧ m.pos < q) ∧
      ((chainB q l).map Mark.pos).Nodup := by
  obtain ⟨p1, p2, p3, p4, p5⟩ := chainA_spec l (-q) w0 sorted big pos
  have all : (⟨false, w0, q⟩ : Mark) :: chainB q l =
      ((⟨true, w0, -q⟩ : Mark) :: chainA (-q) l).map mirror := by
    simp [chainB_eq, mirror]
  have mem : ∀ m ∈ (⟨true, w0, -q⟩ : Mark) :: chainA (-q) l,
      mirror m ∈ (⟨false, w0, q⟩ : Mark) :: chainB q l := fun m hm => by
    rw [all]
    exact List.mem_map_of_mem hm
  intro _
  refine ⟨fun e x y => ?_, fun e x y => ?_, ?_, ?_, ?_⟩
  · obtain ⟨m, hm, h⟩ := p1 (-e - 1) (by omega) (by omega)
    exact ⟨mirror m, mem m hm, (mirror_plus _ _).2 h⟩
  · obtain ⟨m, hm, h⟩ := p2 (-e - 1) (by omega) (by omega)
    exact ⟨mirror m, mem m hm, (mirror_minus _ _).2 h⟩
  · obtain ⟨m, hm, h1, h2, h3⟩ := p3
    refine ⟨mirror m, mem m hm, by simp [mirror, h1], ?_, h3⟩
    simp only [mirror, h2]
    omega
  · intro m hm
    rw [chainB_eq] at hm
    obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
    have := p4 m' hm'
    simp only [mirror]
    omega
  · have e : (chainB q l).map Mark.pos = ((chainA (-q) l).map Mark.pos).map fun x => -x := by
      rw [chainB_eq, List.map_map, List.map_map]
      rfl
    rw [e]
    exact p5.map fun x y h => neg_injective h

/-! ### From markers to a placement -/

theorem placement_of_marks {n k : ℕ} (big : 2 * k ≤ n) (L : List Mark)
    (lab : (L.map fun m => (m.col, m.w)).Nodup) (place : (L.map Mark.pos).Nodup)
    (size : ∀ m ∈ L, 1 ≤ m.w ∧ m.w ≤ k) (inside : ∀ m ∈ L, 0 ≤ m.pos ∧ m.pos < n)
    (plus : ∀ e : ℤ, 0 ≤ e → e < n → ∃ m ∈ L, LPlus m e ∨ LPlus m (e - n))
    (minus : ∀ e : ℤ, 0 ≤ e → e < n → ∃ m ∈ L, LMinus m e ∨ LMinus m (e - n)) :
    Nonempty (Placement n k) := by
  classical
  let S : Finset (Bool × Fin k) := univ.filter fun x => ∃ m ∈ L, m.col = x.1 ∧ m.w = x.2.val + 1
  have pick : ∀ x : S, ∃ m ∈ L, m.col = x.1.1 ∧ m.w = x.1.2.val + 1 := fun x =>
    (mem_filter.1 x.2).2
  choose g gL gc gw using pick
  have lt : ∀ x, (g x).pos.toNat < n := fun x => by
    have := inside _ (gL x)
    omega
  let f : S → Fin n := fun x => ⟨(g x).pos.toNat, lt x⟩
  have finj : Function.Injective f := by
    intro x y e
    have e := Fin.mk.inj_iff.1 e
    have := inside _ (gL x)
    have := inside _ (gL y)
    have same : g x = g y := List.inj_on_of_nodup_map place (gL x) (gL y) (by omega)
    apply Subtype.ext
    refine Prod.ext (by rw [← gc x, ← gc y, same]) (Fin.ext ?_)
    have h1 := gw x
    have h2 := gw y
    rw [same] at h1
    omega
  obtain ⟨e⟩ : Nonempty ((↥Sᶜ) ↪ ↥(univ.image f)ᶜ) := by
    apply Function.Embedding.nonempty_of_card_le
    rw [Fintype.card_coe, Fintype.card_coe, card_compl, card_compl,
      card_image_of_injective _ finj, card_univ, Fintype.card_coe]
    simp only [Fintype.card_prod, Fintype.card_bool, Fintype.card_fin]
    omega
  set site : Bool × Fin k → Fin n := fun x =>
    if h : x ∈ S then f ⟨x, h⟩ else (e ⟨x, mem_compl.2 h⟩).1 with hsite
  have inj : Function.Injective site := by
    intro x y h
    simp only [hsite] at h
    have apart : ∀ (a : S) (b : ↥(univ.image f)ᶜ), f a ≠ b.1 := fun a b h =>
      mem_compl.1 b.2 (mem_image.2 ⟨a, mem_univ _, h⟩)
    split_ifs at h with hx hy hy
    · exact Subtype.mk.inj (finj h)
    · exact absurd h (apart _ _)
    · exact absurd h.symm (apart _ _)
    · exact Subtype.mk.inj (e.injective (Subtype.ext h))
  have found : ∀ m ∈ L, ∃ x : Bool × Fin k,
      x.1 = m.col ∧ x.2.val + 1 = m.w ∧ (site x).val = m.pos.toNat := by
    intro m hm
    obtain ⟨one, le⟩ := size m hm
    have mem : (m.col, (⟨m.w - 1, by omega⟩ : Fin k)) ∈ S :=
      mem_filter.2 ⟨mem_univ _, m, hm, rfl, by dsimp only; omega⟩
    refine ⟨(m.col, ⟨m.w - 1, by omega⟩), rfl, by dsimp only; omega, ?_⟩
    have same : g ⟨_, mem⟩ = m := by
      refine List.inj_on_of_nodup_map lab (gL _) hm ?_
      refine Prod.ext (gc _) ?_
      have := gw ⟨_, mem⟩
      dsimp only at this ⊢
      omega
    simp only [hsite, dite_eq_left mem, f, same]
  refine ⟨⟨site, inj, fun x hx => ?_, fun x hx => ?_⟩⟩
  · obtain ⟨m, hm, h⟩ := plus x (by omega) (by omega)
    obtain ⟨y, yc, yw, ys⟩ := found m hm
    refine ⟨y, ?_⟩
    have := inside m hm
    have := size m hm
    rw [yc, yw, ys]
    unfold Plus
    unfold LPlus at h
    cases hc : m.col <;>
      simp only [hc, Bool.false_eq_true, ite_true, ite_false, fwd, bwd] at h ⊢ <;>
      split_ifs <;> omega
  · obtain ⟨m, hm, h⟩ := minus x (by omega) (by omega)
    obtain ⟨y, yc, yw, ys⟩ := found m hm
    refine ⟨y, ?_⟩
    have := inside m hm
    have := size m hm
    rw [yc, yw, ys]
    unfold Minus
    unfold LMinus at h
    cases hc : m.col <;>
      simp only [hc, Bool.false_eq_true, ite_true, ite_false, fwd, bwd] at h ⊢ <;>
      split_ifs <;> omega

/-! ### The two paths of Section 8 -/

/-- The triangular numbers. -/
def tri : ℕ → ℕ
  | 0 => 0
  | n + 1 => tri n + (n + 1)

theorem tri_mono : Monotone tri :=
  monotone_nat_of_le_succ fun _ => Nat.le_add_right _ _

theorem two_mul_tri (n : ℕ) : 2 * tri n = n * (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have e : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    simp only [tri]
    omega

section Build

variable (t k : ℕ)

/-- The largest offset `W = t (t + 1) / 2 - 1`. -/
def span : ℕ := tri t - 1

/-- The number `M = W + 2 t` of top weights of each colour. -/
def reach : ℕ := span t + 2 * t

/-- The offset of the middle block with index `i + 1`. -/
def off (i : ℕ) : ℕ := tri (i + 1) - 1

/-- The intermediate weight of the side block with index `j + 1`. -/
def inter (j : ℕ) : ℕ := reach t + 1 - t + (j + 1) * (j + 1 + 2 * t)

def topA : Finset ℕ := Icc (k - reach t + 1) k \
  ((range t).image (fun i => k - off i) ∪ (range t).image (fun i => k - off i - 1))

def topB : Finset ℕ := Icc (k - reach t + 1) k \
  ((range t).image (fun i => k - (span t - off i)) ∪
    (range t).image (fun i => k - (span t - off i) - 1))

/-- The weights used by the two chains. -/
def rest : List ℕ :=
  (Icc (span t + t + 2) (k - reach t - 1) \ (range (span t)).image (inter t)).sort (· ≥ ·)

def mid (c : ℕ) (h : Bool) : List Block :=
  (List.range t).map fun i => ⟨k - off i - c, k - (span t - off i) - c, i + 1, h⟩

def side1 : List Block :=
  (List.range (span t)).map fun j =>
    ⟨((topA t k).sort (· ≥ ·)).getD j 0, inter t j, t + (j + 1), true⟩

def side2 : List Block :=
  (List.range (span t)).reverse.map fun j =>
    ⟨inter t j, ((topB t k).sort (· ≥ ·)).getD j 0, t + (j + 1), false⟩

def path1 : List Block := side1 t k ++ mid t k 0 true ++ side2 t k

variable {t k}

theorem off_lt {i j : ℕ} (h : i < j) : off i + 2 ≤ off j := by
  have h1 : tri (i + 1 + 1) ≤ tri (j + 1) := tri_mono (by omega)
  have h2 : tri (i + 1 + 1) = tri (i + 1) + (i + 1 + 1) := rfl
  have h3 : 1 ≤ tri (i + 1) := tri_mono (show 1 ≤ i + 1 by omega)
  unfold off
  omega

theorem off_le {i : ℕ} (h : i < t) : off i ≤ span t := by
  have := tri_mono (show i + 1 ≤ t by omega)
  unfold off span
  omega

theorem off_zero : off 0 = 0 := rfl

theorem off_succ (i : ℕ) : off (i + 1) = off i + (i + 2) := by
  have h2 : tri (i + 1 + 1) = tri (i + 1) + (i + 1 + 1) := rfl
  have h3 : 1 ≤ tri (i + 1) := tri_mono (show 1 ≤ i + 1 by omega)
  unfold off
  omega

theorem off_last (ht : 1 ≤ t) : off (t - 1) = span t := by
  unfold off span
  rw [Nat.sub_add_cancel ht]

theorem two_le_span (ht : 2 ≤ t) : 2 ≤ span t := by
  have h := tri_mono ht
  have : tri 2 = 3 := rfl
  unfold span
  omega

/-- The size assumption of the construction. -/
structure Big (t k : ℕ) : Prop where
  two : 2 ≤ t
  sq : reach t ^ 2 ≤ k

namespace Big

variable (B : Big t k)
include B

theorem span2 : 2 ≤ span t := two_le_span B.two

theorem room : span t * reach t + 4 * reach t ≤ k := by
  have h := B.sq
  have e : reach t ^ 2 = span t * reach t + 2 * t * reach t := by
    unfold reach
    ring
  have : 4 * reach t ≤ 2 * t * reach t := Nat.mul_le_mul_right _ (by have := B.two; omega)
  omega

theorem far : 2 * reach t + 2 * span t + t + 2 ≤ k := by
  have h := B.room
  have : 2 * reach t ≤ span t * reach t := Nat.mul_le_mul_right _ B.span2
  have := B.two
  have e : reach t = span t + 2 * t := rfl
  omega

theorem inter_le {j : ℕ} (h : j < span t) :
    inter t j + 2 * span t + 2 * t + reach t ≤ k + 1 ∧ reach t + t + 2 ≤ inter t j := by
  have room := B.room
  have two := B.two
  have sp := B.span2
  have e : reach t = span t + 2 * t := rfl
  have top : (j + 1) * (j + 1 + 2 * t) ≤ span t * reach t :=
    Nat.mul_le_mul (by omega) (by omega)
  have bot : 1 + 2 * t ≤ (j + 1) * (j + 1 + 2 * t) :=
    (show 1 + 2 * t ≤ 1 * (j + 1 + 2 * t) by omega).trans
      (Nat.mul_le_mul_right _ (by omega))
  unfold inter
  omega

theorem card_top (f : ℕ → ℕ) (le : ∀ i < t, f i ≤ span t)
    (sep : ∀ i < t, ∀ j < t, i ≠ j → f i + 2 ≤ f j ∨ f j + 2 ≤ f i) :
    #(Icc (k - reach t + 1) k \
      ((range t).image (fun i => k - f i) ∪ (range t).image (fun i => k - f i - 1))) =
        span t := by
  have far := B.far
  have e : reach t = span t + 2 * t := rfl
  have injective : ∀ c ≤ 1, Set.InjOn (fun i => k - f i - c) (range t) := by
    intro c hc i hi j hj h
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    have := le i hi
    have := le j hj
    by_contra ne
    have := sep i hi j hj ne
    dsimp only at h
    omega
  have dis : Disjoint ((range t).image fun i => k - f i) ((range t).image fun i => k - f i - 1) := by
    rw [disjoint_left]
    intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := mem_image.1 h1
    obtain ⟨j, hj, h⟩ := mem_image.1 h2
    have hi := mem_range.1 hi
    have hj := mem_range.1 hj
    have := le i hi
    have := le j hj
    rcases eq_or_ne i j with rfl | ne
    · omega
    · have := sep i hi j hj ne
      omega
  have sub : (range t).image (fun i => k - f i) ∪ (range t).image (fun i => k - f i - 1) ⊆
      Icc (k - reach t + 1) k := by
    intro x hx
    rcases mem_union.1 hx with h | h <;>
    · obtain ⟨i, hi, rfl⟩ := mem_image.1 h
      have := le i (mem_range.1 hi)
      have := B.two
      exact mem_Icc.2 (by omega)
  have c0 : #((range t).image fun i => k - f i) = t := by
    rw [card_image_of_injOn (by simpa using injective 0 (by omega)), card_range]
  have c1 : #((range t).image fun i => k - f i - 1) = t := by
    rw [card_image_of_injOn (injective 1 le_rfl), card_range]
  rw [card_sdiff_of_subset sub, card_union_of_disjoint dis, c0, c1, Nat.card_Icc]
  omega

theorem card_topA : #(topA t k) = span t := by
  refine B.card_top off (fun i hi => off_le hi) fun i _ j _ ne => ?_
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · exact .inl (off_lt h)
  · exact .inr (off_lt h)

theorem card_topB : #(topB t k) = span t := by
  refine B.card_top (fun i => span t - off i) (fun i _ => Nat.sub_le _ _) fun i hi j hj ne => ?_
  have := off_le hi
  have := off_le hj
  rcases Nat.lt_or_gt_of_ne ne with h | h
  · have := off_lt h
    omega
  · have := off_lt h
    omega

theorem length_rest : (rest t k).length + 3 * span t + 3 * t + 2 = k := by
  have far := B.far
  have e : reach t = span t + 2 * t := rfl
  have inj : Set.InjOn (inter t) (range (span t)) := by
    intro i _ j _ h
    have mono : StrictMono (inter t) := by
      intro a b hab
      unfold inter
      have : (a + 1) * (a + 1 + 2 * t) < (b + 1) * (b + 1 + 2 * t) :=
        Nat.mul_lt_mul_of_lt_of_le (by omega) (by omega) (by omega)
      omega
    exact mono.injective h
  have sub : (range (span t)).image (inter t) ⊆ Icc (span t + t + 2) (k - reach t - 1) := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
    have := B.inter_le (mem_range.1 hj)
    have := B.two
    have := B.span2
    exact mem_Icc.2 (by omega)
  rw [rest, length_sort, card_sdiff_of_subset sub, card_image_of_injOn inj, card_range,
    Nat.card_Icc]
  omega

end Big

end Build

/-! ### The circle -/

/-- A marker of the second path, placed on the circle by reading that path backwards. -/
def turn (n : ℕ) (m : Mark) : Mark := ⟨m.col, m.w, n - m.pos⟩

theorem turn_plus (n : ℕ) (m : Mark) (e : ℤ) : LPlus (turn n m) e ↔ LMinus m (n - 1 - e) := by
  obtain ⟨c, w, p⟩ := m
  cases c <;> simp [turn, LPlus, LMinus] <;> omega

theorem turn_minus (n : ℕ) (m : Mark) (e : ℤ) : LMinus (turn n m) e ↔ LPlus m (n - 1 - e) := by
  obtain ⟨c, w, p⟩ := m
  cases c <;> simp [turn, LPlus, LMinus] <;> omega

theorem sum_place (l : List Block) (a : ℤ) :
    ((place l a).map Mark.w).sum = total l + l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [place, List.map_append, List.sum_append, ih]
    cases h : b.h <;> simp [Block.marks, h, total, Block.len] <;> omega

theorem length_place (l : List Block) (a : ℤ) : (place l a).length = 3 * l.length := by
  induction l generalizing a with
  | nil => rfl
  | cons b l ih =>
    rw [place, List.length_append, ih]
    simp [Block.marks]
    omega

theorem mem_place {l : List Block} {b : Block} (h : b ∈ l) (a : ℤ) :
    ∃ x : ℤ, ∀ m ∈ b.marks x, m ∈ place l a := by
  induction l generalizing a with
  | nil => simp at h
  | cons c l ih =>
    rcases List.mem_cons.1 h with rfl | h
    · exact ⟨a, fun m hm => List.mem_append_left _ hm⟩
    · obtain ⟨x, hx⟩ := ih h (a + c.len)
      exact ⟨x, fun m hm => List.mem_append_right _ (hx m hm)⟩

theorem chainA_map (l : List ℕ) (p : ℤ) :
    (chainA p l).map (fun m => (m.col, m.w)) = l.map fun a => (true, a) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [chainA, ih]

theorem chainB_map (l : List ℕ) (p : ℤ) :
    (chainB p l).map (fun m => (m.col, m.w)) = l.map fun a => (false, a) := by
  induction l generalizing p with
  | nil => rfl
  | cons a l ih => simp [chainB, ih]

section Build

variable (t k : ℕ)

def len1 : ℕ := total (path1 t k)

def lenA : ℕ := (rest t k).sum

def len2 : ℕ := lenA t k + total (mid t k 1 false) + lenA t k

def size : ℕ := len1 t k + len2 t k

/-- The second path in its own coordinates, without the two shared endpoints. -/
def path2 : List Mark :=
  chainA 0 (rest t k) ++ place (mid t k 1 false) (lenA t k) ++ chainB (len2 t k) (rest t k)

/-- All markers except the two of weight one. -/
def circle : List Mark :=
  ⟨true, k - reach t, 0⟩ :: ⟨false, k - reach t, len1 t k⟩ ::
    (place (path1 t k) 0 ++ (path2 t k).map (turn (size t k)))

variable {t k}

theorem mem_mid {c h i} (hi : i < t) :
    (⟨k - off i - c, k - (span t - off i) - c, i + 1, h⟩ : Block) ∈ mid t k c h :=
  List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩

theorem mem_side1 {j} (hj : j < span t) :
    (⟨((topA t k).sort (· ≥ ·)).getD j 0, inter t j, t + (j + 1), true⟩ : Block) ∈ side1 t k :=
  List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩

theorem mem_side2 {j} (hj : j < span t) :
    (⟨inter t j, ((topB t k).sort (· ≥ ·)).getD j 0, t + (j + 1), false⟩ : Block) ∈ side2 t k :=
  List.mem_map.2 ⟨j, List.mem_reverse.2 (List.mem_range.2 hj), rfl⟩

theorem sorted_get (s : Finset ℕ) {j : ℕ} (h : j < #s) :
    (s.sort (· ≥ ·)).getD j 0 ∈ s := by
  have h' : j < (s.sort (· ≥ ·)).length := by rwa [length_sort]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h', Option.getD_some]
  exact (mem_sort _).1 (List.getElem_mem h')

theorem sorted_lt (s : Finset ℕ) {i j : ℕ} (h : i < j) (hj : j < #s) :
    (s.sort (· ≥ ·)).getD j 0 < (s.sort (· ≥ ·)).getD i 0 := by
  have hj' : j < (s.sort (· ≥ ·)).length := by rwa [length_sort]
  have hi' : i < (s.sort (· ≥ ·)).length := h.trans hj'
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj',
    List.getElem?_eq_getElem hi', Option.getD_some, Option.getD_some]
  have ge : (s.sort (· ≥ ·))[j] ≤ (s.sort (· ≥ ·))[i] :=
    List.pairwise_iff_getElem.1 (s.pairwise_sort (· ≥ ·)) i j hi' hj' h
  refine lt_of_le_of_ne ge fun e => ?_
  have := (s.sort_nodup (· ≥ ·)).getElem_inj_iff.1 e
  omega

namespace Big

variable (B : Big t k)
include B

omit B in
theorem top_range {x} (h : x ∈ topA t k ∨ x ∈ topB t k) : k - reach t + 1 ≤ x ∧ x ≤ k :=
  mem_Icc.1 (h.elim (fun h => (mem_sdiff.1 h).1) fun h => (mem_sdiff.1 h).1)

theorem getA {j} (h : j < span t) : ((topA t k).sort (· ≥ ·)).getD j 0 ∈ topA t k :=
  sorted_get _ (by rwa [B.card_topA])

theorem getB {j} (h : j < span t) : ((topB t k).sort (· ≥ ·)).getD j 0 ∈ topB t k :=
  sorted_get _ (by rwa [B.card_topB])

theorem ok_mid {c h} (hc : c ≤ 1) : ∀ b ∈ mid t k c h, b.Ok := by
  intro b hb
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hb
  have hi := List.mem_range.1 hi
  have := off_le hi
  have := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

theorem ok1 : ∀ b ∈ path1 t k, b.Ok := by
  intro b hb
  have far := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  rcases List.mem_append.1 hb with h | h
  rcases List.mem_append.1 h with h | h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have hj := List.mem_range.1 hj
    have := top_range (.inl (B.getA hj))
    have := B.inter_le hj
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega
  · exact B.ok_mid (by omega) b h
  · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 h
    have hj := List.mem_range.1 (List.mem_reverse.1 hj)
    have := top_range (.inr (B.getB hj))
    have := B.inter_le hj
    refine ⟨?_, ?_, ?_⟩ <;> dsimp only <;> omega

/-- The drop needed between consecutive side blocks. -/
theorem step (j : ℕ) :
    inter t (j + 1) = inter t j + (t + (j + 1)) + (t + (j + 1 + 1)) := by
  have two := B.two
  have e : (j + 1 + 1) * (j + 1 + 1 + 2 * t) = (j + 1) * (j + 1 + 2 * t) + (2 * j + 3 + 2 * t) := by
    ring
  unfold inter
  omega

theorem chain_mid (c : ℕ) (h : Bool) (hc : c ≤ 1) :
    (mid t k c h).IsChain fun x y => x.right + y.left ≤ 0 := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [mid, List.length_map, List.length_range] at hi
  simp only [mid, List.getElem_map, List.getElem_range, Block.right, Block.left]
  have := off_succ i
  have := off_le hi
  have := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  omega

theorem chain_side1 : (side1 t k).IsChain fun x y => x.right + y.left ≤ 0 := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [side1, List.length_map, List.length_range] at hi
  simp only [side1, List.getElem_map, List.getElem_range, Block.right, Block.left]
  have := sorted_lt (topA t k) (Nat.lt_succ_self i) (by rwa [B.card_topA])
  have := B.step i
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem chain_side2 : (side2 t k).IsChain fun x y => x.right + y.left ≤ 0 := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp only [side2, List.length_map, List.length_reverse, List.length_range] at hi
  simp only [side2, List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    Block.right, Block.left]
  obtain ⟨j, hj⟩ : ∃ j, span t - 1 - (i + 1) = j := ⟨_, rfl⟩
  have e : span t - 1 - i = j + 1 := by omega
  rw [hj, e]
  have := sorted_lt (topB t k) (Nat.lt_succ_self j) (by rw [B.card_topB]; omega)
  have := B.step j
  simp only [Nat.succ_eq_add_one] at *
  omega

theorem chain1 : (path1 t k).IsChain fun x y => x.right + y.left ≤ 0 := by
  have far := B.far
  have two := B.two
  have sp := B.span2
  have e : reach t = span t + 2 * t := rfl
  have z := off_zero
  have l := off_last (t := t) (by omega)
  have head : (mid t k 0 true).head? = some ⟨k - off 0 - 0, k - (span t - off 0) - 0, 0 + 1, true⟩ := by
    rw [mid, List.head?_map, List.head?_range]
    simp [show t ≠ 0 by omega]
  have last : (mid t k 0 true).getLast? =
      some ⟨k - off (t - 1) - 0, k - (span t - off (t - 1)) - 0, t - 1 + 1, true⟩ := by
    rw [mid, List.getLast?_map, List.getLast?_range]
    simp [show t ≠ 0 by omega]
  have j1 : span t - 1 < span t := by omega
  refine List.isChain_append.2 ⟨List.isChain_append.2 ⟨B.chain_side1, B.chain_mid 0 true
    (by omega), ?_⟩, B.chain_side2, ?_⟩
  · intro x hx y hy
    rw [head, Option.mem_some_iff] at hy
    rw [side1, List.getLast?_map, List.getLast?_range] at hx
    simp only [show span t ≠ 0 by omega, ite_false, Option.map_some, Option.mem_some_iff] at hx
    subst hx hy
    have := top_range (.inl (B.getA j1))
    have := B.inter_le j1
    simp only [Block.right, Block.left]
    omega
  · intro x hx y hy
    have ne : mid t k 0 true ≠ [] := by
      intro h
      rw [h] at head
      simp at head
    rw [List.getLast?_append_of_ne_nil _ ne, last, Option.mem_some_iff] at hx
    rw [side2, List.head?_map, List.head?_reverse, List.getLast?_range] at hy
    simp only [show span t ≠ 0 by omega, ite_false, Option.map_some, Option.mem_some_iff] at hy
    subst hx hy
    have := top_range (.inr (B.getB j1))
    have := B.inter_le j1
    simp only [Block.right, Block.left]
    omega

theorem cover1 :
    Cov LPlus (circle t k) 0 (len1 t k) ∧ Cov LMinus (circle t k) 0 (len1 t k) := by
  have far := B.far
  have two := B.two
  have sp := B.span2
  have e : reach t = span t + 2 * t := rfl
  have j0 : 0 < span t := by omega
  obtain ⟨b, l, hbl⟩ : ∃ b l, path1 t k = b :: l := by
    cases h : path1 t k with
    | nil =>
      have := mem_side1 (k := k) j0
      have : side1 t k = [] := by
        unfold path1 at h
        simp only [List.append_eq_nil_iff] at h
        exact h.1.1
      simp_all
    | cons b l => exact ⟨b, l, rfl⟩
  have first : b.left ≤ (k - reach t : ℕ) := by
    have h : (path1 t k).head? = some b := by rw [hbl]; rfl
    rw [path1, side1, List.head?_append, List.head?_append, List.head?_map, List.head?_range] at h
    simp only [show span t ≠ 0 by omega, ite_false, Option.map_some, Option.some_or,
      Option.some.injEq] at h
    subst h
    have := top_range (.inl (B.getA j0))
    have : inter t 0 = reach t + t + 2 := by
      unfold inter
      omega
    simp only [Block.left]
    omega
  have final : ((b :: l).getLast (List.cons_ne_nil _ _)).right ≤ (k - reach t : ℕ) := by
    have h : (path1 t k).getLast? = some ((b :: l).getLast (List.cons_ne_nil _ _)) := by
      rw [hbl]
      exact List.getLast?_eq_some_getLast _
    have ne : side2 t k ≠ [] := by
      have := mem_side2 (k := k) j0
      intro h
      simp [h] at this
    rw [path1, List.getLast?_append_of_ne_nil _ ne, side2, List.getLast?_map,
      List.getLast?_reverse, List.head?_range] at h
    simp only [show span t ≠ 0 by omega, ite_false, Option.map_some, Option.some.injEq] at h
    rw [← h]
    have := top_range (.inr (B.getB j0))
    have : inter t 0 = reach t + t + 2 := by
      unfold inter
      omega
    simp only [Block.right]
    omega
  obtain ⟨m, p⟩ := place_cover b l (hbl ▸ B.ok1) (hbl ▸ B.chain1) 0
  have tot : total (b :: l) = len1 t k := by rw [len1, hbl]
  simp only [zero_add, tot] at p m
  have sub : ∀ x ∈ place (b :: l) 0, x ∈ circle t k := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (hbl ▸ hx)))
  refine ⟨fun x h0 h1 => ?_, m.mono sub⟩
  rcases lt_or_ge x b.left with z | z
  · exact ⟨_, List.mem_cons_self, by simp only [LPlus, ite_true]; omega⟩
  rcases lt_or_ge x (len1 t k - ((b :: l).getLast (List.cons_ne_nil _ _)).right) with z' | z'
  · exact (p.mono sub) x z z'
  · exact ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, by
      simp only [LPlus, Bool.false_eq_true, ite_false]; omega⟩

theorem chain_hyps :
    ((k - reach t) :: rest t k).Pairwise (· ≥ ·) ∧
      (∀ a ∈ (k - reach t) :: rest t k, span t + t + 2 ≤ a) ∧ ∀ a ∈ rest t k, 0 < a := by
  have far := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  have range : ∀ a ∈ rest t k, span t + t + 2 ≤ a ∧ a ≤ k - reach t - 1 := fun a ha =>
    mem_Icc.1 (mem_sdiff.1 ((mem_sort _).1 ha)).1
  refine ⟨List.pairwise_cons.2 ⟨fun a ha => ?_, pairwise_sort _ _⟩, fun a ha => ?_, fun a ha => ?_⟩
  · have := range a ha
    omega
  · rcases List.mem_cons.1 ha with rfl | ha
    · omega
    · exact (range a ha).1
  · have := range a ha
    omega

/-- Both covers on the second path, and where its markers lie. -/
theorem cover2 :
    let all := ⟨true, k - reach t, 0⟩ :: ⟨false, k - reach t, len2 t k⟩ :: path2 t k
    Cov LPlus all 0 (len2 t k) ∧ Cov LMinus all 0 (len2 t k) ∧
      (∀ m ∈ path2 t k, 0 < m.pos ∧ m.pos < len2 t k) ∧ ((path2 t k).map Mark.pos).Nodup := by
  have far := B.far
  have two := B.two
  have sp := B.span2
  have e : reach t = span t + 2 * t := rfl
  have z := off_zero
  have l := off_last (t := t) (by omega)
  obtain ⟨sorted, big, pos⟩ := B.chain_hyps
  obtain ⟨a1, a2, ⟨ma, mam, mac, map, maw⟩, a4, a5⟩ :=
    chainA_spec (c := span t + t + 2) (rest t k) 0 (k - reach t) sorted big pos
  obtain ⟨b1, b2, ⟨mb, mbm, mbc, mbp, mbw⟩, b4, b5⟩ :=
    chainB_spec (c := span t + t + 2) (rest t k) (len2 t k) (k - reach t) sorted big pos
  obtain ⟨b, l', hbl⟩ : ∃ b l', mid t k 1 false = b :: l' := by
    cases h : mid t k 1 false with
    | nil =>
      have := mem_mid (k := k) (c := 1) (h := false) (show 0 < t by omega)
      simp [h] at this
    | cons b l' => exact ⟨b, l', rfl⟩
  have first : b.left = span t + 1 := by
    have h : (mid t k 1 false).head? = some b := by rw [hbl]; rfl
    rw [mid, List.head?_map, List.head?_range] at h
    simp only [show t ≠ 0 by omega, ite_false, Option.map_some, Option.some.injEq] at h
    subst h
    simp only [Block.left]
    omega
  have final : ((b :: l').getLast (List.cons_ne_nil _ _)).right = span t + t := by
    have h : (mid t k 1 false).getLast? = some ((b :: l').getLast (List.cons_ne_nil _ _)) := by
      rw [hbl]
      exact List.getLast?_eq_some_getLast _
    rw [mid, List.getLast?_map, List.getLast?_range] at h
    simp only [show t ≠ 0 by omega, ite_false, Option.map_some, Option.some.injEq] at h
    rw [← h]
    simp only [Block.right]
    omega
  obtain ⟨m, p⟩ := place_cover b l' (hbl ▸ B.ok_mid le_rfl) (hbl ▸ B.chain_mid 1 false le_rfl)
    (lenA t k)
  obtain ⟨ins, nd⟩ := place_inside (B.ok_mid (c := 1) (h := false) le_rfl) (lenA t k)
  have tot : total (b :: l') = total (mid t k 1 false) := by rw [hbl]
  rw [tot] at p m
  have split : (len2 t k : ℤ) = lenA t k + total (mid t k 1 false) + lenA t k := by
    simp [len2]
  have la : ((rest t k).sum : ℤ) = lenA t k := rfl
  rw [zero_add, la] at a1 a2 map
  rw [zero_add] at a4
  rw [la] at a4 b1 b2 mbp b4
  have pos2 : 0 < total (mid t k 1 false) := by
    have := (B.ok_mid (c := 1) (h := false) le_rfl b (by rw [hbl]; exact List.mem_cons_self)).1
    rw [← tot]
    simp [total, Block.len]
    omega
  intro all
  have subA : ∀ x ∈ (⟨true, k - reach t, 0⟩ : Mark) :: chainA 0 (rest t k), x ∈ all := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
        (List.mem_append_left _ (List.mem_append_left _ hx)))
  have subM : ∀ x ∈ place (b :: l') (lenA t k), x ∈ all := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_left _ (List.mem_append_right _ (hbl ▸ hx))))
  have subB : ∀ x ∈ (⟨false, k - reach t, len2 t k⟩ : Mark) :: chainB (len2 t k) (rest t k),
      x ∈ all := by
    intro x hx
    rcases List.mem_cons.1 hx with rfl | hx
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ hx))
  have mid_end : (len2 t k : ℤ) - lenA t k = lenA t k + total (mid t k 1 false) := by omega
  rw [mid_end] at b1 b2 mbp
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x h0 h1
    rcases lt_or_ge x (lenA t k) with c1 | c1
    · exact (a1.mono subA) x h0 c1
    rcases lt_or_ge x (lenA t k + b.left) with c2 | c2
    · refine ⟨ma, subA _ mam, ?_⟩
      simp only [LPlus, mac, ite_true]
      omega
    rcases lt_or_ge x (lenA t k + total (mid t k 1 false) -
        ((b :: l').getLast (List.cons_ne_nil _ _)).right) with c3 | c3
    · exact (p.mono subM) x c2 c3
    rcases lt_or_ge x (lenA t k + total (mid t k 1 false)) with c4 | c4
    · refine ⟨mb, subB _ mbm, ?_⟩
      simp only [LPlus, mbc, Bool.false_eq_true, ite_false]
      omega
    · exact (b1.mono subB) x c4 h1
  · have b3 := b2.mono subB
    rw [split] at b3 ⊢
    exact ((a2.mono subA).join (m.mono subM)).join b3
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    rcases List.mem_append.1 h with h | h
    · have := a4 x h
      omega
    · have := ins x h
      omega
    · have := b4 x h
      omega
  · rw [path2, List.map_append, List.map_append, List.nodup_append, List.nodup_append]
    refine ⟨⟨a5, nd, ?_⟩, b5, ?_⟩
    · intro x hx y hy
      obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      have := a4 u hu
      have := ins v hv
      omega
    · intro x hx y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      have := b4 v hv
      rcases List.mem_append.1 hx with h | h
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
        have := a4 u hu
        omega
      · obtain ⟨u, hu, rfl⟩ := List.mem_map.1 h
        have := ins u hu
        omega

end Big

end Build

namespace Big

variable {t k : ℕ} (B : Big t k)
include B

/-- Each colour uses every weight from `2` to `k`. -/
theorem uses (c : Bool) {w : ℕ} (low : 2 ≤ w) (high : w ≤ k) :
    (c, w) ∈ (circle t k).map fun m => (m.col, m.w) := by
  have far := B.far
  have two := B.two
  have sp := B.span2
  have e : reach t = span t + 2 * t := rfl
  have on1 : ∀ x ∈ place (path1 t k) 0, x ∈ circle t k := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hx))
  have on2 : ∀ x ∈ path2 t k, turn (size t k) x ∈ circle t k := fun x hx =>
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hx)))
  have block1 : ∀ b ∈ path1 t k, ∀ x : ℤ → Mark, (∀ a, x a ∈ b.marks a) →
      (∀ a, ((x a).col, (x a).w) = (c, w)) → (c, w) ∈ (circle t k).map fun m => (m.col, m.w) := by
    intro b hb x hx lab
    obtain ⟨a, ha⟩ := mem_place hb 0
    exact List.mem_map.2 ⟨x a, on1 _ (ha _ (hx a)), lab a⟩
  have block2 : ∀ b ∈ mid t k 1 false, ∀ x : ℤ → Mark, (∀ a, x a ∈ b.marks a) →
      (∀ a, ((x a).col, (x a).w) = (c, w)) → (c, w) ∈ (circle t k).map fun m => (m.col, m.w) := by
    intro b hb x hx lab
    obtain ⟨a, ha⟩ := mem_place hb (lenA t k)
    refine List.mem_map.2 ⟨turn (size t k) (x a), on2 _ ?_, lab a⟩
    exact List.mem_append_left _ (List.mem_append_right _ (ha _ (hx a)))
  have in1 : ∀ b, b ∈ side1 t k ∨ b ∈ mid t k 0 true ∨ b ∈ side2 t k → b ∈ path1 t k := by
    intro b hb
    simp only [path1, List.mem_append]
    tauto
  -- the shared endpoints
  by_cases top : w = k - reach t
  · subst top
    cases c
    · exact List.mem_map.2 ⟨_, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩
    · exact List.mem_map.2 ⟨_, List.mem_cons_self, rfl⟩
  -- the chains
  by_cases chain : w ∈ rest t k
  · cases c
    · have : (false, w) ∈ (chainB (len2 t k) (rest t k)).map fun m => (m.col, m.w) := by
        rw [chainB_map]
        exact List.mem_map_of_mem chain
      obtain ⟨m, hm, h⟩ := List.mem_map.1 this
      exact List.mem_map.2 ⟨_, on2 m (List.mem_append_right _ hm), h⟩
    · have : (true, w) ∈ (chainA 0 (rest t k)).map fun m => (m.col, m.w) := by
        rw [chainA_map]
        exact List.mem_map_of_mem chain
      obtain ⟨m, hm, h⟩ := List.mem_map.1 this
      exact List.mem_map.2
        ⟨_, on2 m (List.mem_append_left _ (List.mem_append_left _ hm)), h⟩
  -- the intermediate weights
  by_cases between : ∃ j < span t, inter t j = w
  · obtain ⟨j, hj, rfl⟩ := between
    cases c
    · exact block1 _ (in1 _ (.inl (mem_side1 hj)))
        (fun a => ⟨false, inter t j, _⟩) (fun a => List.mem_cons_of_mem _ List.mem_cons_self)
        fun _ => rfl
    · exact block1 _ (in1 _ (.inr (.inr (mem_side2 hj))))
        (fun a => ⟨true, inter t j, _⟩) (fun a => List.mem_cons_self) fun _ => rfl
  -- helpers of the middle blocks
  by_cases small : w ≤ t + 1
  · have hi : w - 2 < t := by omega
    have ew : w - 2 + 1 + 1 = w := by omega
    cases c
    · exact block2 _ (mem_mid hi) (fun a => ⟨false, w - 2 + 1 + 1, _⟩)
        (fun a => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ => by rw [ew]
    · exact block1 _ (in1 _ (.inr (.inl (mem_mid hi)))) (fun a => ⟨true, w - 2 + 1 + 1, _⟩)
        (fun a => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ => by rw [ew]
  -- helpers of the side blocks
  by_cases mids : w ≤ span t + t + 1
  · have hj : w - t - 2 < span t := by omega
    have ew : t + (w - t - 2 + 1) + 1 = w := by omega
    cases c
    · exact block1 _ (in1 _ (.inr (.inr (mem_side2 hj))))
        (fun a => ⟨false, t + (w - t - 2 + 1) + 1, _⟩)
        (fun a => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ => by rw [ew]
    · exact block1 _ (in1 _ (.inl (mem_side1 hj))) (fun a => ⟨true, t + (w - t - 2 + 1) + 1, _⟩)
        (fun a => List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self))
        fun _ => by rw [ew]
  -- what remains is one of the top weights
  have upper : k - reach t + 1 ≤ w := by
    by_contra h
    refine chain ((mem_sort _).2 (mem_sdiff.2 ⟨mem_Icc.2 (by omega), fun h' => ?_⟩))
    obtain ⟨j, hj, h⟩ := mem_image.1 h'
    exact between ⟨j, mem_range.1 hj, h⟩
  have mem : w ∈ Icc (k - reach t + 1) k := mem_Icc.2 ⟨upper, high⟩
  have index : ∀ (s : Finset ℕ), #s = span t → w ∈ s →
      ∃ j < span t, (s.sort (· ≥ ·)).getD j 0 = w := by
    intro s hs h
    obtain ⟨j, hj, h⟩ := List.mem_iff_getElem.1 ((mem_sort (· ≥ ·)).2 h)
    refine ⟨j, by rwa [length_sort, hs] at hj, ?_⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj, Option.getD_some, h]
  cases c
  · by_cases h : w ∈ topB t k
    · obtain ⟨j, hj, ew⟩ := index _ B.card_topB h
      exact block1 _ (in1 _ (.inr (.inr (mem_side2 hj))))
        (fun a => ⟨false, ((topB t k).sort (· ≥ ·)).getD j 0, _⟩)
        (fun a => List.mem_cons_of_mem _ List.mem_cons_self) fun _ => by rw [ew]
    · have h' := not_not.1 fun h' => h (mem_sdiff.2 ⟨mem, h'⟩)
      rcases mem_union.1 h' with h' | h' <;> obtain ⟨i, hi, ew⟩ := mem_image.1 h' <;>
        have hi := mem_range.1 hi
      · exact block1 _ (in1 _ (.inr (.inl (mem_mid hi))))
          (fun a => ⟨false, k - (span t - off i) - 0, _⟩)
          (fun a => List.mem_cons_of_mem _ List.mem_cons_self) fun _ => by rw [← ew]; rfl
      · exact block2 _ (mem_mid hi) (fun a => ⟨false, k - (span t - off i) - 1, _⟩)
          (fun a => List.mem_cons_of_mem _ List.mem_cons_self) fun _ => by rw [← ew]
  · by_cases h : w ∈ topA t k
    · obtain ⟨j, hj, ew⟩ := index _ B.card_topA h
      exact block1 _ (in1 _ (.inl (mem_side1 hj)))
        (fun a => ⟨true, ((topA t k).sort (· ≥ ·)).getD j 0, _⟩)
        (fun a => List.mem_cons_self) fun _ => by rw [ew]
    · have h' := not_not.1 fun h' => h (mem_sdiff.2 ⟨mem, h'⟩)
      rcases mem_union.1 h' with h' | h' <;> obtain ⟨i, hi, ew⟩ := mem_image.1 h' <;>
        have hi := mem_range.1 hi
      · exact block1 _ (in1 _ (.inr (.inl (mem_mid hi)))) (fun a => ⟨true, k - off i - 0, _⟩)
          (fun a => List.mem_cons_self) fun _ => by rw [← ew]; rfl
      · exact block2 _ (mem_mid hi) (fun a => ⟨true, k - off i - 1, _⟩)
          (fun a => List.mem_cons_self) fun _ => by rw [← ew]

theorem length_circle : (circle t k).length + 2 = 2 * k := by
  have h := B.length_rest
  have cA : ∀ (l : List ℕ) (p : ℤ), (chainA p l).length = l.length := fun l p => by
    simpa using congrArg List.length (chainA_map l p)
  have cB : ∀ (l : List ℕ) (p : ℤ), (chainB p l).length = l.length := fun l p => by
    simpa using congrArg List.length (chainB_map l p)
  simp only [circle, path2, List.length_cons, List.length_append, List.length_map, length_place,
    cA, cB, path1, side1, side2, mid, List.length_range, List.length_reverse]
  omega

/-- Every label occurs exactly once. -/
theorem labels :
    ((circle t k).map fun m => (m.col, m.w)).Nodup ∧
      ((circle t k).map fun m => (m.col, m.w)).toFinset = (univ : Finset Bool) ×ˢ Icc 2 k := by
  set L := (circle t k).map fun m => (m.col, m.w) with hL
  set P : Finset (Bool × ℕ) := univ ×ˢ Icc 2 k
  have sub : P ⊆ L.toFinset := by
    intro x hx
    have := mem_Icc.1 (mem_product.1 hx).2
    exact List.mem_toFinset.2 (B.uses x.1 this.1 this.2)
  have card : #P + 2 = 2 * k := by
    have := B.far
    simp only [P, card_product, card_univ, Fintype.card_bool, Nat.card_Icc]
    omega
  have len : L.length + 2 = 2 * k := by rw [hL, List.length_map]; exact B.length_circle
  have le := L.toFinset_card_le
  have ge := card_le_card sub
  refine ⟨?_, (eq_of_subset_of_card_le sub (by omega)).symm⟩
  exact Multiset.toFinset_card_eq_card_iff_nodup.1 (show #L.toFinset = L.length by omega)

theorem sum_circle : ((circle t k).map Mark.w).sum + 2 = k * (k + 1) := by
  obtain ⟨nd, eq⟩ := B.labels
  have far := B.far
  have e : ((circle t k).map Mark.w).sum =
      (((circle t k).map fun m => (m.col, m.w)).map Prod.snd).sum := by
    rw [List.map_map]
    rfl
  have gauss : ∀ n, 1 ≤ n → 2 * ∑ w ∈ Icc 2 n, w + 2 = n * (n + 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      rw [Finset.sum_Icc_succ_top (by omega)]
      have : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
      omega
  rw [e, ← List.sum_toFinset Prod.snd nd, eq, sum_product, Fintype.sum_bool]
  dsimp only
  have := gauss k (by omega)
  omega

/-- The circumference is `k (k - 1) + 2 t - 2`. -/
theorem size_eq : size t k + k + 2 = k * k + 2 * t := by
  have h := B.sum_circle
  have far := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  have cA : ∀ (l : List ℕ) (p : ℤ), (chainA p l).map Mark.w = l := fun l p => by
    simpa [Function.comp_def] using congrArg (List.map Prod.snd) (chainA_map l p)
  have cB : ∀ (l : List ℕ) (p : ℤ), (chainB p l).map Mark.w = l := fun l p => by
    simpa [Function.comp_def] using congrArg (List.map Prod.snd) (chainB_map l p)
  have turned : ∀ n, (Mark.w ∘ turn n) = Mark.w := fun _ => rfl
  simp only [circle, path2, List.map_cons, List.map_append, List.map_map, turned, sum_place, cA,
    cB, List.sum_cons, List.sum_append] at h
  have l1 : (path1 t k).length = 2 * span t + t := by
    simp [path1, side1, side2, mid]
    omega
  have l2 : (mid t k 1 false).length = t := by simp [mid]
  have sq : k * (k + 1) = k * k + k := by ring
  unfold size len2 lenA len1
  omega

theorem placement : Nonempty (Placement (size t k) k) := by
  have far := B.far
  have two := B.two
  have e : reach t = span t + 2 * t := rfl
  obtain ⟨nd, eq⟩ := B.labels
  obtain ⟨p1, m1⟩ := B.cover1
  obtain ⟨p2, m2, ins2, nd2⟩ := B.cover2
  obtain ⟨ins1, nd1⟩ := place_inside B.ok1 0
  simp only [zero_add] at ins1
  have big : 2 * k ≤ size t k := by
    have h := B.size_eq
    have : 4 * k ≤ k * k := Nat.mul_le_mul_right _ (by omega)
    omega
  have n : (size t k : ℤ) = len1 t k + len2 t k := by simp [size]
  have pos1 : 0 < len1 t k := by
    have h := B.ok1
    have : ∃ b, b ∈ path1 t k := ⟨_, List.mem_append_left _ (List.mem_append_left _
      (mem_side1 (show 0 < span t by have := B.span2; omega)))⟩
    obtain ⟨b, hb⟩ := this
    have : b.len ≤ len1 t k := List.le_sum_of_mem (List.mem_map_of_mem hb)
    have := (h b hb).1
    unfold Block.len at *
    omega
  have pos2 : 0 < len2 t k := by
    have : ∃ b, b ∈ mid t k 1 false := ⟨_, mem_mid (show 0 < t by omega)⟩
    obtain ⟨b, hb⟩ := this
    have : b.len ≤ total (mid t k 1 false) := List.le_sum_of_mem (List.mem_map_of_mem hb)
    have := (B.ok_mid (c := 1) (h := false) le_rfl b hb).1
    unfold Block.len at *
    unfold len2
    omega
  refine placement_of_marks big (circle t k) nd ?_ ?_ ?_ ?_ ?_
  · -- distinct sites
    have turned : (path2 t k |>.map (turn (size t k))).map Mark.pos =
        ((path2 t k).map Mark.pos).map fun y => (size t k : ℤ) - y := by
      rw [List.map_map, List.map_map]
      rfl
    have r1 : ∀ x ∈ (place (path1 t k) 0).map Mark.pos, 0 < x ∧ x < (len1 t k : ℤ) := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      exact ins1 m hm
    have r2 : ∀ x ∈ ((path2 t k).map (turn (size t k))).map Mark.pos,
        (len1 t k : ℤ) < x ∧ x < size t k := by
      intro x hx
      obtain ⟨m, hm, rfl⟩ := List.mem_map.1 hx
      obtain ⟨m', hm', rfl⟩ := List.mem_map.1 hm
      have := ins2 m' hm'
      simp only [turn]
      omega
    have nd2' : (((path2 t k).map (turn (size t k))).map Mark.pos).Nodup := by
      rw [turned]
      exact nd2.map fun x y h => by omega
    rw [circle, List.map_cons, List.map_cons, List.map_append, List.nodup_cons, List.nodup_cons,
      List.nodup_append]
    refine ⟨?_, ?_, nd1, nd2', fun x hx y hy => ?_⟩
    · rw [List.mem_cons, List.mem_append]
      rintro (h | h | h)
      · dsimp only at h
        omega
      · have := r1 _ h
        dsimp only at this
        omega
      · have := r2 _ h
        dsimp only at this
        omega
    · rw [List.mem_append]
      rintro (h | h)
      · have := r1 _ h
        dsimp only at this
        omega
      · have := r2 _ h
        dsimp only at this
        omega
    · have := r1 x hx
      have := r2 y hy
      omega
  · intro m hm
    have : (m.col, m.w) ∈ (univ : Finset Bool) ×ˢ Icc 2 k :=
      eq ▸ List.mem_toFinset.2 (List.mem_map_of_mem (f := fun m => (m.col, m.w)) hm)
    have := mem_Icc.1 (mem_product.1 this).2
    omega
  · intro m hm
    rcases List.mem_cons.1 hm with rfl | hm
    · dsimp only
      omega
    rcases List.mem_cons.1 hm with rfl | hm
    · dsimp only
      omega
    rcases List.mem_append.1 hm with h | h
    · have : 0 < m.pos ∧ m.pos < (len1 t k : ℤ) := ins1 m h
      omega
    · obtain ⟨m', hm', rfl⟩ := List.mem_map.1 h
      have := ins2 m' hm'
      simp only [turn]
      omega
  all_goals
    intro x h0 h1
    rcases lt_or_ge x (len1 t k) with c | c
  · obtain ⟨m, hm, h⟩ := p1 x h0 c
    exact ⟨m, hm, .inl h⟩
  · obtain ⟨m, hm, h⟩ := m2 (size t k - 1 - x) (by omega) (by omega)
    rcases List.mem_cons.1 hm with rfl | hm
    · simp only [LMinus, ite_true] at h
      omega
    rcases List.mem_cons.1 hm with rfl | hm
    · refine ⟨⟨false, k - reach t, len1 t k⟩, List.mem_cons_of_mem _ List.mem_cons_self, ?_⟩
      simp only [LMinus, Bool.false_eq_true, ite_false] at h
      omega
    exact ⟨turn (size t k) m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hm))), .inl ((turn_plus _ _ _).2 h)⟩
  · obtain ⟨m, hm, h⟩ := m1 x h0 c
    exact ⟨m, hm, .inl h⟩
  · obtain ⟨m, hm, h⟩ := p2 (size t k - 1 - x) (by omega) (by omega)
    rcases List.mem_cons.1 hm with rfl | hm
    · -- this ray wraps around the circle
      refine ⟨⟨true, k - reach t, 0⟩, List.mem_cons_self, .inr ?_⟩
      simp only [LPlus, LMinus, ite_true] at h ⊢
      omega
    rcases List.mem_cons.1 hm with rfl | hm
    · refine ⟨⟨false, k - reach t, len1 t k⟩, List.mem_cons_of_mem _ List.mem_cons_self, .inl ?_⟩
      simp only [LPlus, LMinus, Bool.false_eq_true, ite_false] at h ⊢
      omega
    exact ⟨turn (size t k) m, List.mem_cons_of_mem _ (List.mem_cons_of_mem _
      (List.mem_append_right _ (List.mem_map_of_mem hm))), .inl ((turn_minus _ _ _).2 h)⟩

end Big

/-- **The lower bound of Section 8.** If `t ≥ 2`, `M = t (t + 1) / 2 - 1 + 2 t` and `k ≥ M²`,
then for `k (k - 1) ≤ n ≤ k (k - 1) + 2 t - 2` the worst displacement is `n - k`, with or
without reversal. -/
theorem radius_eq {t k n : ℕ} (ht : 2 ≤ t) (hk : (tri t - 1 + 2 * t) ^ 2 ≤ k)
    (low : k * (k - 1) ≤ n) (high : n ≤ k * (k - 1) + 2 * t - 2) :
    dihedralRadius n = n - k ∧ cyclicRadius n = n - k := by
  have B : Big t k := ⟨ht, hk⟩
  have far := B.far
  have e : reach t = span t + 2 * t := rfl
  have sq : k * (k - 1) + k = k * k := by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    rw [Nat.add_sub_cancel]
    ring
  have four : 4 * k ≤ k * k := Nat.mul_le_mul_right _ (by omega)
  have big : 2 * k ≤ n := by omega
  obtain ⟨P⟩ := B.placement
  have N := B.size_eq
  obtain ⟨Q⟩ := P.delete_to n big (by omega)
  have lower := le_dihedralRadius big Q (by omega)
  have upper := cyclicRadius_le (by omega : 2 ≤ k) low
  have := dihedralRadius_le_cyclicRadius n
  omega

end DihedralDisplacement
