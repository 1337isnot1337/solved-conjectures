import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Group.Subgroup.Finite
import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.QuotientGroup.Finite
import Mathlib.GroupTheory.Index
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.QuotientGroup
import Mathlib.Data.SetLike.Fintype
import Mathlib.Data.Nat.Dist
import Mathlib.Algebra.Group.TypeTags.Finite

/-!
# Alternating endpoint lifts

The transfer theorems of `results/lovasz-alternating-endpoint-lifts/PROOF.md`: a finite group acts
semiregularly on a graph whose orbit graph has a spanning path, and Hamilton paths and cycles of the
graph are read off from alternating walks in the group, coloured by the two terminal orbits.
-/

namespace EndpointLifts

variable {A : Type*} [Group A]

/-- The two colour classes of right steps, each closed under inverses. -/
structure Colours (A : Type*) [Group A] where
  set : Bool → Set A
  inv : ∀ c s, s ∈ set c → s⁻¹ ∈ set c

variable (S : Colours A)

/-- A step of colour `c` from `x` to `y`. -/
def Step (c : Bool) (x y : A) : Prop := x⁻¹ * y ∈ S.set c

theorem Step.symm {c x y} (h : Step S c x y) : Step S c y x := by
  have := S.inv c _ h
  rwa [mul_inv_rev, inv_inv] at this

theorem step_mul {c x y} (g : A) : Step S c (g * x) (g * y) ↔ Step S c x y := by
  simp [Step, mul_assoc]

/-- Consecutive steps alternate in colour, starting with `c`. -/
def Alt : Bool → List A → Prop
  | _, [] => True
  | _, [_] => True
  | c, x :: y :: l => Step S c x y ∧ Alt (!c) (y :: l)

theorem alt_map (g : A) (c : Bool) (l : List A) : Alt S c (l.map (g * ·)) ↔ Alt S c l := by
  induction l generalizing c with
  | nil => simp [Alt]
  | cons x l ih =>
    cases l with
    | nil => simp [Alt]
    | cons y l =>
      have := ih (!c)
      simp only [List.map_cons] at this ⊢
      simp only [Alt, step_mul, this]

/-- The colour of the step which follows the last entry of a list of length `n`. -/
def after (c : Bool) : ℕ → Bool
  | 0 => c
  | n + 1 => !(after c n)

theorem after_not (c : Bool) (n : ℕ) : after (!c) n = !(after c n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [after, ih]

theorem after_even (c : Bool) {n : ℕ} (h : Even n) : after c n = c := by
  obtain ⟨k, rfl⟩ := h
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [show k + 1 + (k + 1) = k + k + 1 + 1 by omega]
    simp [after, ih]

theorem alt_append (c : Bool) (l₁ l₂ : List A) (h₁ : l₁ ≠ []) (h₂ : l₂ ≠ []) :
    Alt S c (l₁ ++ l₂) ↔ Alt S c l₁ ∧ Step S (after c (l₁.length - 1)) (l₁.getLast h₁)
      (l₂.head h₂) ∧ Alt S (after c l₁.length) l₂ := by
  induction l₁ generalizing c with
  | nil => exact absurd rfl h₁
  | cons x l ih =>
    cases l with
    | nil =>
      cases l₂ with
      | nil => exact absurd rfl h₂
      | cons y l₂ => simp [Alt, after]
    | cons y l =>
      have shift : ∀ n, after (!c) n = after c (n + 1) := fun n => after_not c n
      have := ih (!c) (List.cons_ne_nil _ _)
      simp only [List.cons_append] at this ⊢
      simp only [Alt, this, shift, List.length_cons, Nat.add_sub_cancel,
        List.getLast_cons (List.cons_ne_nil y l), and_assoc]

/-- A nonempty alternating path with an even number of entries, starting with colour `c`. -/
structure Block (c : Bool) (l : List A) : Prop where
  ne : l ≠ []
  even : Even l.length
  alt : Alt S c l

theorem Block.append {c l₁ l₂} (h₁ : Block S c l₁) (h₂ : Block S c l₂)
    (join : Step S (!c) (l₁.getLast h₁.ne) (l₂.head h₂.ne)) : Block S c (l₁ ++ l₂) := by
  refine ⟨by simp [h₁.ne], by simpa using h₁.even.add h₂.even, ?_⟩
  have pos := List.length_pos_iff.2 h₁.ne
  have odd : after c (l₁.length - 1) = !c := by
    obtain ⟨k, hk⟩ := h₁.even
    rw [show l₁.length - 1 = (k - 1) + (k - 1) + 1 by omega, after,
      after_even c ⟨k - 1, rfl⟩]
  rw [alt_append S c l₁ l₂ h₁.ne h₂.ne, odd, after_even c h₁.even]
  exact ⟨h₁.alt, join, h₂.alt⟩

theorem alt_reverse (c : Bool) (l : List A) (h : Alt S c l) (ne : l ≠ []) :
    Alt S (after c l.length) l.reverse := by
  induction l generalizing c with
  | nil => exact absurd rfl ne
  | cons x l ih =>
    cases l with
    | nil => simp [Alt]
    | cons y l =>
      have r := ih (!c) h.2 (List.cons_ne_nil _ _)
      have e : after c (x :: y :: l).length = after (!c) (y :: l).length := by
        rw [after_not]
        rfl
      rw [e, List.reverse_cons, alt_append S _ _ [x] (by simp) (by simp)]
      refine ⟨r, ?_, trivial⟩
      have colour : after (after (!c) (y :: l).length) ((y :: l).reverse.length - 1) = c := by
        have two : ∀ (b : Bool) (n : ℕ), after (after b (n + 1)) n = !b := by
          intro b n
          induction n generalizing b with
          | zero => rfl
          | succ n ih =>
            have s : ∀ (d : Bool) (m : ℕ), after d (m + 1) = after (!d) m := fun d m =>
              (after_not d m).symm
            rw [s _ n, s b (n + 1), ← after_not, ih (!(!b)) ]
            simp
        rw [List.length_reverse, List.length_cons, Nat.add_sub_cancel, two]
        simp
      rw [colour]
      simpa using h.1.symm

theorem Block.reverse {c l} (h : Block S c l) : Block S c l.reverse := by
  refine ⟨by simp [h.ne], by simpa using h.even, ?_⟩
  have := alt_reverse S c l h.alt h.ne
  rwa [after_even c h.even] at this

theorem Block.map {c l} (h : Block S c l) (g : A) : Block S c (l.map (g * ·)) :=
  ⟨by simp [h.ne], by simpa using h.even, (alt_map S g c l).2 h.alt⟩

/-! ### Alternating Hamilton cycles of subgroups -/

/-- An alternating Hamilton cycle of the set `H`, written so that the closing step has colour
`δ`. -/
structure Cycle (δ : Bool) (H : Set A) (l : List A) : Prop where
  block : Block S (!δ) l
  close : Step S δ (l.getLast block.ne) (l.head block.ne)
  nodup : l.Nodup
  mem : ∀ x, x ∈ l ↔ x ∈ H

/-- Reading the cycle from its second entry exchanges the colour of the closing step. -/
theorem Cycle.swap {δ H l} (h : Cycle S δ H l) : ∃ l', Cycle S (!δ) H l' ∧ l'.length = l.length := by
  match l, h with
  | [], h => exact absurd rfl h.block.ne
  | [x], h => exact absurd h.block.even (by simp)
  | x :: y :: l, h =>
    have first : Step S (!δ) x y := h.block.alt.1
    have rest : Alt S (!(!δ)) (y :: l) := h.block.alt.2
    have alt : Alt S (!(!δ)) (y :: l ++ [x]) := by
      rw [alt_append S _ _ [x] (by simp) (by simp)]
      refine ⟨rest, ?_, trivial⟩
      have colour : after (!(!δ)) ((y :: l).length - 1) = δ := by
        obtain ⟨k, hk⟩ := h.block.even
        simp only [List.length_cons] at hk
        rw [Bool.not_not, List.length_cons, Nat.add_sub_cancel, after_even δ ⟨k - 1, by omega⟩]
      rw [colour]
      simpa [List.getLast_cons] using h.close
    refine ⟨y :: l ++ [x], ⟨⟨by simp, by simpa using h.block.even, alt⟩, ?_, ?_, fun z => ?_⟩,
      by simp⟩
    · simpa using first
    · have p : (y :: l ++ [x]).Perm (x :: y :: l) := List.perm_append_singleton x (y :: l)
      exact p.nodup_iff.2 h.nodup
    · rw [← h.mem]
      exact (List.perm_append_singleton x (y :: l)).mem_iff

/-- A cycle with either closing colour. -/
theorem Cycle.recolour {δ H l} (h : Cycle S δ H l) (ε : Bool) :
    ∃ l', Cycle S ε H l' ∧ l'.length = l.length := by
  by_cases e : ε = δ
  · exact ⟨l, e ▸ h, rfl⟩
  · obtain rfl : ε = !δ := by cases ε <;> cases δ <;> simp_all
    exact h.swap

/-! ### Extension of a cycle along cosets -/

/-- The path through the cosets `H, gH, …, gⁿH`, which cuts the two paths `P` and `Q` of the base
cycle alternately. -/
def snake (g : A) : ℕ → List A → List A → List A
  | 0, P, Q => P ++ Q
  | n + 1, P, Q => P ++ (snake g n (Q.map (g * ·)) (P.map (g * ·))).reverse ++ Q

theorem snake_perm (g : A) (n : ℕ) (P Q : List A) :
    (snake g n P Q).Perm ((List.range (n + 1)).flatMap fun j => (P ++ Q).map (g ^ j * ·)) := by
  induction n generalizing P Q with
  | zero => simp [snake]
  | succ n ih =>
    have inner : (snake g n (Q.map (g * ·)) (P.map (g * ·))).Perm
        ((List.range (n + 1)).flatMap fun j => (P ++ Q).map (g ^ (j + 1) * ·)) := by
      refine (ih _ _).trans (List.Perm.flatMap_left _ fun j _ => ?_)
      rw [← List.map_append, List.map_map]
      have e : ((fun x => g ^ j * x) ∘ fun x => g * x) = fun x => g ^ (j + 1) * x := by
        funext x
        simp [pow_succ, mul_assoc]
      rw [e]
      exact List.Perm.map _ List.perm_append_comm
    have split : ((List.range (n + 2)).flatMap fun j => (P ++ Q).map (g ^ j * ·)) =
        (P ++ Q) ++ (List.range (n + 1)).flatMap fun j => (P ++ Q).map (g ^ (j + 1) * ·) := by
      rw [List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map]
      simp
    rw [split, snake]
    refine (((List.reverse_perm _).trans inner).append_left P |>.append_right Q).trans ?_
    rw [List.append_assoc, List.append_assoc]
    exact List.Perm.append_left P List.perm_append_comm

theorem snake_block {δ : Bool} (g : A) (n : ℕ) (P Q : List A) (hP : Block S (!δ) P)
    (hQ : Block S (!δ) Q) (mid : Step S δ (P.getLast hP.ne) (Q.head hQ.ne))
    (close : Step S δ (Q.getLast hQ.ne) (P.head hP.ne))
    (jump : ∀ x ∈ P ++ Q, Step S δ x (g * x)) :
    ∃ h : Block S (!δ) (snake g n P Q), (snake g n P Q).head h.ne = P.head hP.ne ∧
      (snake g n P Q).getLast h.ne = Q.getLast hQ.ne := by
  have nn : (!(!δ)) = δ := Bool.not_not δ
  induction n generalizing P Q with
  | zero =>
    refine ⟨hP.append S hQ (by rwa [nn]), ?_, ?_⟩
    · exact List.head_append_left hP.ne
    · exact List.getLast_append_of_ne_nil _ hQ.ne
  | succ n ih =>
    have jump' : ∀ x ∈ Q.map (g * ·) ++ P.map (g * ·), Step S δ x (g * x) := by
      intro x hx
      rw [← List.map_append, List.mem_map] at hx
      obtain ⟨y, hy, rfl⟩ := hx
      rw [step_mul]
      exact jump y (by
        rw [List.mem_append] at hy ⊢
        exact hy.symm)
    obtain ⟨inner, ih1, ih2⟩ := ih (Q.map (g * ·)) (P.map (g * ·)) (hQ.map S g) (hP.map S g)
      (by simpa [step_mul] using close) (by simpa [step_mul] using mid) jump'
    have rev := inner.reverse S
    have h1 : Block S (!δ) (P ++ (snake g n (Q.map (g * ·)) (P.map (g * ·))).reverse) := by
      refine hP.append S rev ?_
      rw [nn, List.head_reverse, ih2, List.getLast_map]
      exact jump _ (List.mem_append_left _ (List.getLast_mem _))
    have h2 : Block S (!δ) (snake g (n + 1) P Q) := by
      refine h1.append S hQ ?_
      rw [nn, List.getLast_append_of_ne_nil _ rev.ne, List.getLast_reverse, ih1, List.head_map]
      exact (jump _ (List.mem_append_right _ (List.head_mem _))).symm
    refine ⟨h2, ?_, ?_⟩
    · simp only [snake, List.append_assoc]
      exact List.head_append_left hP.ne
    · exact List.getLast_append_of_ne_nil _ hQ.ne

/-- **Colour-preserving subgroup extension.** If `g` normalizes `H` and every conjugate
`h⁻¹ g h` has colour `δ`, then an alternating Hamilton cycle of `H` of length at least four gives
one of the subgroup generated by `H` and `g`. -/
theorem extend [Finite A] (H : Subgroup A) (g : A) (normal : ∀ h ∈ H, g * h * g⁻¹ ∈ H)
    {δ ε : Bool} {l : List A} (hl : Cycle S ε (H : Set A) l) (four : 4 ≤ l.length)
    (conj : ∀ h ∈ H, h⁻¹ * g * h ∈ S.set δ) :
    ∃ l', Cycle S δ (Subgroup.closure (insert g (H : Set A)) : Set A) l' ∧ 4 ≤ l'.length := by
  classical
  obtain ⟨c, hc, len⟩ := hl.recolour S δ
  -- cut the cycle after its second entry
  obtain ⟨x, y, z, w, t, rfl⟩ : ∃ x y z w t, c = x :: y :: z :: w :: t := by
    match c, len ▸ four with
    | x :: y :: z :: w :: t, _ => exact ⟨x, y, z, w, t, rfl⟩
  have alt := hc.block.alt
  have hP : Block S (!δ) [x, y] := ⟨by simp, ⟨1, rfl⟩, alt.1, trivial⟩
  have mid : Step S δ y z := by simpa using alt.2.1
  have hQ : Block S (!δ) (z :: w :: t) := by
    refine ⟨by simp, ?_, by simpa using alt.2.2⟩
    have := hc.block.even
    simp only [List.length_cons] at this ⊢
    rw [Nat.even_add_one, Nat.even_add_one, not_not] at this
    exact this
  have close : Step S δ ((z :: w :: t).getLast hQ.ne) x := by
    simpa [List.getLast_cons] using hc.close
  have split : [x, y] ++ (z :: w :: t) = x :: y :: z :: w :: t := rfl
  -- the first power of `g` in `H`
  have ex : ∃ m, 0 < m ∧ g ^ m ∈ H :=
    ⟨orderOf g, orderOf_pos g, by rw [pow_orderOf_eq_one]; exact H.one_mem⟩
  obtain ⟨n, hn⟩ : ∃ n, Nat.find ex = n + 1 :=
    ⟨Nat.find ex - 1, by have := (Nat.find_spec ex).1; omega⟩
  have power : g ^ (n + 1) ∈ H := hn ▸ (Nat.find_spec ex).2
  have least : ∀ j, 0 < j → j < n + 1 → g ^ j ∉ H := fun j pos lt h =>
    Nat.find_min ex (hn.symm ▸ lt) ⟨pos, h⟩
  have jump : ∀ a ∈ [x, y] ++ (z :: w :: t), Step S δ a (g * a) := by
    intro a ha
    rw [split, hc.mem] at ha
    unfold Step
    rw [← mul_assoc]
    exact conj a ha
  obtain ⟨block, first, last⟩ := snake_block S (δ := δ) g n [x, y] (z :: w :: t) hP hQ mid close jump
  have perm := snake_perm g n [x, y] (z :: w :: t)
  rw [split] at perm
  have mem : ∀ a, a ∈ snake g n [x, y] (z :: w :: t) ↔ ∃ j < n + 1, ∃ h ∈ H, g ^ j * h = a := by
    intro a
    rw [perm.mem_iff, List.mem_flatMap]
    constructor
    · rintro ⟨j, hj, ha⟩
      obtain ⟨h, hh, rfl⟩ := List.mem_map.1 ha
      exact ⟨j, List.mem_range.1 hj, h, (hc.mem h).1 hh, rfl⟩
    · rintro ⟨j, hj, h, hh, rfl⟩
      exact ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨h, (hc.mem h).2 hh, rfl⟩⟩
  -- the cosets `g ^ j H` with `j ≤ n` form the generated subgroup
  have conj_pow : ∀ j, ∀ h ∈ H, g ^ j * h * (g ^ j)⁻¹ ∈ H := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro h hh
      have := normal _ (ih h hh)
      simpa [pow_succ', mul_assoc] using this
  have reduce : ∀ j, ∀ h ∈ H, ∃ i < n + 1, ∃ h' ∈ H, g ^ j * h = g ^ i * h' := by
    intro j h hh
    refine ⟨j % (n + 1), Nat.mod_lt _ (by omega), (g ^ (n + 1)) ^ (j / (n + 1)) * h,
      H.mul_mem (H.pow_mem power _) hh, ?_⟩
    rw [← mul_assoc, ← pow_mul, ← pow_add, Nat.mod_add_div]
  have closure : ∀ a, a ∈ Subgroup.closure (insert g (H : Set A)) ↔
      ∃ j < n + 1, ∃ h ∈ H, g ^ j * h = a := by
    intro a
    have gmem : g ∈ Subgroup.closure (insert g (H : Set A)) :=
      Subgroup.subset_closure (Set.mem_insert _ _)
    constructor
    · intro ha
      have key : ∃ j, ∃ h ∈ H, g ^ j * h = a := by
        induction ha using Subgroup.closure_induction_right with
        | one => exact ⟨0, 1, H.one_mem, by simp⟩
        | mul_right b _ s hs ih =>
          obtain ⟨j, h, hh, rfl⟩ := ih
          rcases hs with rfl | hs
          · refine ⟨j + 1, s⁻¹ * h * s, ?_, by simp [pow_succ, mul_assoc]⟩
            have back : ∀ h ∈ H, s⁻¹ * h * s ∈ H := by
              intro h hh
              have e : s⁻¹ = s ^ (orderOf s - 1) := by
                rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos s),
                  pow_orderOf_eq_one]
              have := conj_pow (orderOf s - 1) h hh
              rwa [← e, inv_inv] at this
            exact back h hh
          · exact ⟨j, h * s, H.mul_mem hh hs, by rw [mul_assoc]⟩
        | mul_inv_cancel b _ s hs ih =>
          obtain ⟨j, h, hh, rfl⟩ := ih
          rcases hs with rfl | hs
          · have e : s⁻¹ = s ^ (orderOf s - 1) := by
              rw [inv_eq_iff_mul_eq_one, ← pow_succ', Nat.sub_add_cancel (orderOf_pos s),
                pow_orderOf_eq_one]
            refine ⟨j + (orderOf s - 1), s * h * s⁻¹, normal h hh, ?_⟩
            rw [pow_add, ← e]
            simp only [mul_assoc, inv_mul_cancel_left]
          · exact ⟨j, h * s⁻¹, H.mul_mem hh (H.inv_mem hs), by rw [mul_assoc]⟩
      obtain ⟨j, h, hh, rfl⟩ := key
      obtain ⟨i, hi, h', hh', e⟩ := reduce j h hh
      exact ⟨i, hi, h', hh', e.symm⟩
    · rintro ⟨j, -, h, hh, rfl⟩
      exact Subgroup.mul_mem _ (Subgroup.pow_mem _ gmem _)
        (Subgroup.subset_closure (Set.mem_insert_of_mem _ hh))
  have nodup : (snake g n [x, y] (z :: w :: t)).Nodup := by
    rw [perm.nodup_iff, List.nodup_flatMap]
    refine ⟨fun j _ => hc.nodup.map (mul_right_injective _), ?_⟩
    refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt => ?_
    have hj := List.mem_range.1 hj
    refine List.disjoint_left.2 fun a ha hb => ?_
    obtain ⟨u, hu, rfl⟩ := List.mem_map.1 ha
    obtain ⟨v, hv, e⟩ := List.mem_map.1 hb
    refine least (j - i) (by omega) (by omega) ?_
    have : g ^ (j - i) = u * v⁻¹ := by
      rw [eq_mul_inv_iff_mul_eq]
      apply mul_left_cancel (a := g ^ i)
      rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' lt.le]
      exact e
    rw [this]
    exact H.mul_mem ((hc.mem u).1 hu) (H.inv_mem ((hc.mem v).1 hv))
  refine ⟨_, ⟨block, ?_, nodup, fun a => ?_⟩, ?_⟩
  · rw [first, last]
    exact close
  · rw [mem, SetLike.mem_coe, closure]
  · rw [perm.length_eq, List.length_flatMap]
    have : 4 ≤ ((x :: y :: z :: w :: t).map (g ^ 0 * ·)).length := by simp
    refine this.trans (List.le_sum_of_mem (List.mem_map.2 ⟨0, by simp, rfl⟩))

/-! ### Seeds -/

/-- Alternating the right steps `a` and `b` runs through the subgroup they generate. -/
theorem seed [Finite A] {a b : A} (ha : a ∈ S.set true) (hb : b ∈ S.set false)
    (outside : a ∉ Subgroup.zpowers (a * b))
    (two : ∀ x ∈ Subgroup.closure {a, b},
      x ∈ Subgroup.zpowers (a * b) ∨ x * a⁻¹ ∈ Subgroup.zpowers (a * b))
    (inside : ∀ x ∈ Subgroup.zpowers (a * b), x * a ∈ Subgroup.closure {a, b}) :
    ∃ l, Cycle S false (Subgroup.closure {a, b} : Set A) l := by
  set c := a * b with hc
  set l := (List.range (orderOf c)).flatMap fun j => [c ^ j, c ^ j * a] with hl
  have pos := orderOf_pos c
  have la : ∀ x : A, Step S true x (x * a) := fun x => by simpa [Step] using ha
  have lb : ∀ x : A, Step S false (x * a) (x * c) := fun x => by
    simpa [Step, hc, mul_assoc] using hb
  have build : ∀ n, 0 < n → ∃ h : Block S true ((List.range n).flatMap fun j => [c ^ j, c ^ j * a]),
      ((List.range n).flatMap fun j => [c ^ j, c ^ j * a]).head h.ne = 1 ∧
      ((List.range n).flatMap fun j => [c ^ j, c ^ j * a]).getLast h.ne = c ^ (n - 1) * a := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      refine ⟨⟨by simp, ⟨1, rfl⟩, ?_, trivial⟩, by simp, by simp⟩
      simpa using la 1
    | succ n hn ih =>
      obtain ⟨h, first, last⟩ := ih
      have pair : Block S true [c ^ n, c ^ n * a] := ⟨by simp, ⟨1, rfl⟩, la _, trivial⟩
      have join : Block S true
          (((List.range n).flatMap fun j => [c ^ j, c ^ j * a]) ++ [c ^ n, c ^ n * a]) := by
        refine h.append S pair ?_
        rw [last]
        have e : c ^ (n - 1) * c = c ^ n := by
          rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
        have := lb (c ^ (n - 1))
        rw [e] at this
        simpa using this
      have eq : ((List.range (n + 1)).flatMap fun j => [c ^ j, c ^ j * a]) =
          ((List.range n).flatMap fun j => [c ^ j, c ^ j * a]) ++ [c ^ n, c ^ n * a] := by
        simp [List.range_succ]
      refine ⟨eq ▸ join, ?_, ?_⟩
      · simp only [eq]
        rw [List.head_append_left h.ne]
        exact first
      · simp [eq]
  obtain ⟨block, first, last⟩ := build _ pos
  have mem : ∀ x, x ∈ l ↔ ∃ j < orderOf c, x = c ^ j ∨ x = c ^ j * a := by
    intro x
    simp [hl]
  have powers : ∀ x ∈ Subgroup.zpowers c, ∃ j < orderOf c, c ^ j = x := by
    intro x hx
    obtain ⟨j, rfl⟩ := (isOfFinOrder_of_finite c).mem_powers_iff_mem_zpowers.2 hx
    exact ⟨j % orderOf c, Nat.mod_lt _ pos, pow_mod_orderOf c j⟩
  have nodup : l.Nodup := by
    rw [hl, List.nodup_flatMap]
    refine ⟨fun j _ => ?_, ?_⟩
    · have : c ^ j ≠ c ^ j * a := fun h => by
        have : a = 1 := by simpa using h.symm
        exact outside (this ▸ Subgroup.one_mem _)
      simpa using this
    · refine List.pairwise_lt_range.imp_of_mem fun {i j} hi hj lt => ?_
      have hi := List.mem_range.1 hi
      have hj := List.mem_range.1 hj
      have ne : c ^ i ≠ c ^ j := fun h => by
        have := pow_injOn_Iio_orderOf (x := c) hi hj h
        omega
      have cross : ∀ p q : ℕ, c ^ p ≠ c ^ q * a := fun p q h => by
        have : a = (c ^ q)⁻¹ * c ^ p := by simp [h]
        refine outside (this ▸ ?_)
        exact Subgroup.mul_mem _ (Subgroup.inv_mem _ (Subgroup.npow_mem_zpowers _ _))
          (Subgroup.npow_mem_zpowers _ _)
      refine List.disjoint_left.2 fun x hx hy => ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with h | h
      · exact ne h
      · exact cross _ _ h
      · exact cross _ _ h.symm
      · exact ne (mul_right_cancel h)
  refine ⟨l, ⟨block, ?_, nodup, fun x => ?_⟩⟩
  · rw [first, last]
    have e : c ^ (orderOf c - 1) * c = 1 := by
      rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ orderOf c by omega), pow_orderOf_eq_one]
    have := lb (c ^ (orderOf c - 1))
    rwa [e] at this
  · rw [mem]
    constructor
    · rintro ⟨j, -, rfl | rfl⟩
      · exact Subgroup.pow_mem _ (Subgroup.mul_mem _ (Subgroup.subset_closure (by simp))
          (Subgroup.subset_closure (by simp))) _
      · exact inside _ (Subgroup.npow_mem_zpowers _ _)
    · intro hx
      rcases two x hx with h | h
      · obtain ⟨j, hj, e⟩ := powers _ h
        exact ⟨j, hj, .inl e.symm⟩
      · obtain ⟨j, hj, e⟩ := powers _ h
        exact ⟨j, hj, .inr (by simp [e])⟩

/-- Two different involutions, one of each colour, generate a subgroup with an alternating
Hamilton cycle. -/
theorem involution_seed [Finite A] {a b : A} (ha : a ∈ S.set true) (hb : b ∈ S.set false)
    (a2 : a * a = 1) (b2 : b * b = 1) (a1 : a ≠ 1) (b1 : b ≠ 1) (ne : a ≠ b) :
    ∃ l, Cycle S false (Subgroup.closure {a, b} : Set A) l ∧ 4 ≤ l.length := by
  classical
  have ainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right a2
  have binv : b⁻¹ = b := inv_eq_of_mul_eq_one_right b2
  set c := a * b with hc
  set Z := Subgroup.zpowers c
  have flip : a * c * a⁻¹ = c⁻¹ := by
    rw [hc, mul_inv_rev, ainv, binv, ← mul_assoc, a2, one_mul]
  have conj : ∀ x ∈ Z, a * x * a⁻¹ ∈ Z := by
    intro x hx
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
    rw [← conj_zpow, flip, inv_zpow]
    exact Z.inv_mem (Subgroup.zpow_mem_zpowers _ _)
  have outside : a ∉ Z := by
    intro h
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 h
    have comm : a * c = c * a := by
      rw [← hn]
      exact (Commute.self_zpow c n).symm.eq
    have : c⁻¹ = c := by rw [← flip, comm, mul_inv_cancel_right]
    have square : c * c = 1 := by
      nth_rewrite 1 [← this]
      exact inv_mul_cancel c
    have even : ∀ m : ℤ, c ^ m = 1 ∨ c ^ m = c := by
      intro m
      have z2 : c ^ (2 : ℤ) = 1 := by rw [zpow_two, square]
      rcases Int.even_or_odd m with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · left
        rw [← two_mul, zpow_mul, z2, one_zpow]
      · right
        rw [zpow_add, zpow_mul, z2, one_zpow, one_mul, zpow_one]
    rcases even n with h | h
    · exact a1 (by rw [← hn, h])
    · refine b1 ?_
      have : a = a * b := by rw [← hc, ← h, hn]
      simpa using this.symm
  have two : ∀ x ∈ Subgroup.closure {a, b}, x ∈ Z ∨ x * a⁻¹ ∈ Z := by
    intro x hx
    have cm : c ∈ Z := Subgroup.mem_zpowers c
    have beq : b = a * c := by rw [hc, ← mul_assoc, a2, one_mul]
    induction hx using Subgroup.closure_induction_right with
    | one => exact .inl Z.one_mem
    | mul_right y _ s hs ih =>
      have step_a : y * a ∈ Z ∨ y * a * a⁻¹ ∈ Z := by
        rcases ih with h | h
        · right
          simpa using h
        · left
          rwa [ainv] at h
      rcases hs with rfl | rfl
      · exact step_a
      · rcases step_a with h | h
        · left
          rw [beq, ← mul_assoc]
          exact Z.mul_mem h cm
        · right
          rw [mul_inv_cancel_right] at h
          have e : y * s * a⁻¹ = y * (a * c * a⁻¹) := by rw [beq]; simp [mul_assoc]
          rw [e, flip]
          exact Z.mul_mem h (Z.inv_mem cm)
    | mul_inv_cancel y _ s hs ih =>
      have inv : s⁻¹ = s := by
        rcases hs with rfl | rfl
        · exact ainv
        · exact binv
      rw [inv]
      have step_a : y * a ∈ Z ∨ y * a * a⁻¹ ∈ Z := by
        rcases ih with h | h
        · right
          simpa using h
        · left
          rwa [ainv] at h
      rcases hs with rfl | rfl
      · exact step_a
      · rcases step_a with h | h
        · left
          rw [beq, ← mul_assoc]
          exact Z.mul_mem h cm
        · right
          rw [mul_inv_cancel_right] at h
          have e : y * s * a⁻¹ = y * (a * c * a⁻¹) := by rw [beq]; simp [mul_assoc]
          rw [e, flip]
          exact Z.mul_mem h (Z.inv_mem cm)
  have inside : ∀ x ∈ Z, x * a ∈ Subgroup.closure {a, b} := by
    intro x hx
    have am : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
    refine Subgroup.mul_mem _ ?_ am
    refine (Subgroup.zpowers_le.2 ?_ : Z ≤ Subgroup.closure {a, b}) hx
    exact Subgroup.mul_mem _ am (Subgroup.subset_closure (by simp))
  obtain ⟨l, hl⟩ := seed S ha hb outside two inside
  refine ⟨l, hl, ?_⟩
  have sub : [1, a, b, a * b].Nodup := by
    have ab1 : a * b ≠ 1 := fun h => ne (by rw [← binv]; exact eq_inv_of_mul_eq_one_left h)
    have aab : a ≠ a * b := fun h => b1 (by simpa using h.symm)
    have bab : b ≠ a * b := fun h => a1 (by simpa using h.symm)
    simp [List.nodup_cons, a1.symm, b1.symm, ab1.symm, ne, aab, bab]
  refine (sub.subperm fun x hx => ?_).length_le
  have am : a ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  have bm : b ∈ Subgroup.closure {a, b} := Subgroup.subset_closure (by simp)
  rw [hl.mem]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
  rcases hx with rfl | rfl | rfl | rfl
  exacts [Subgroup.one_mem _, am, bm, Subgroup.mul_mem _ am bm]

/-! ### Lifting to the graph -/

section Lift

variable {V : Type*} [MulAction A V]

/-- A semiregular action whose orbit graph has the spanning path through `v 0, …, v (k + 1)`.
Bijectivity says that the action is free and that the representatives meet each orbit once. -/
structure SpanningPath (A : Type*) [Group A] [MulAction A V] (G : SimpleGraph V) (k : ℕ) where
  adj : ∀ (a : A) x y, G.Adj x y → G.Adj (a • x) (a • y)
  v : Fin (k + 2) → V
  bij : Function.Bijective fun p : A × Fin (k + 2) => p.1 • v p.2
  path : ∀ i : Fin (k + 1), G.Adj (v i.castSucc) (v i.succ)

variable {G : SimpleGraph V} {k : ℕ} (P : SpanningPath A G k)

/-- The left (`true`) or right (`false`) terminal representative. -/
def SpanningPath.terminal (c : Bool) : V := if c then P.v 0 else P.v (Fin.last (k + 1))

/-- A step is coloured by the terminal orbit in which it is an edge. -/
def SpanningPath.colours : Colours A where
  set c := {s | G.Adj (P.terminal c) (s • P.terminal c)}
  inv c s h := by
    have := P.adj s⁻¹ _ _ h
    rw [inv_smul_smul] at this
    exact this.symm

theorem SpanningPath.one_notMem (c : Bool) : (1 : A) ∉ P.colours.set c := fun h => by
  simp [SpanningPath.colours] at h

theorem SpanningPath.step_adj {c : Bool} {g h : A} (s : Step P.colours c g h) :
    G.Adj (g • P.terminal c) (h • P.terminal c) := by
  have := P.adj g _ _ s
  rwa [smul_smul, mul_inv_cancel_left] at this

/-- The translate of the spanning path by `g`. -/
def SpanningPath.fibre (g : A) : List V := (List.finRange (k + 2)).map fun i => g • P.v i

/-- The translate, read towards the terminal of colour `c`. -/
def SpanningPath.towards (c : Bool) (g : A) : List V :=
  if c then (P.fibre g).reverse else P.fibre g

/-- The vertex sequence read off from an alternating walk in the group. -/
def SpanningPath.lift : Bool → List A → List V
  | _, [] => []
  | c, g :: l => P.towards c g ++ SpanningPath.lift (!c) l

theorem SpanningPath.fibre_ne (g : A) : P.fibre g ≠ [] := by simp [SpanningPath.fibre]

theorem SpanningPath.towards_ne (c : Bool) (g : A) : P.towards c g ≠ [] := by
  cases c <;> simp [SpanningPath.towards, P.fibre_ne]

theorem SpanningPath.fibre_head (g : A) :
    (P.fibre g).head (P.fibre_ne g) = g • P.v 0 := by
  simp [SpanningPath.fibre, List.finRange_succ]

theorem SpanningPath.fibre_getLast (g : A) :
    (P.fibre g).getLast (P.fibre_ne g) = g • P.v (Fin.last (k + 1)) := by
  simp only [SpanningPath.fibre, List.getLast_map]
  congr 2
  simp [List.getLast_eq_getElem, Fin.ext_iff]

theorem SpanningPath.towards_head (c : Bool) (g : A) :
    (P.towards c g).head (P.towards_ne c g) = g • P.terminal (!c) := by
  cases c <;>
    simp [SpanningPath.towards, SpanningPath.terminal, P.fibre_head, P.fibre_getLast]

theorem SpanningPath.towards_getLast (c : Bool) (g : A) :
    (P.towards c g).getLast (P.towards_ne c g) = g • P.terminal c := by
  cases c <;>
    simp [SpanningPath.towards, SpanningPath.terminal, P.fibre_head, P.fibre_getLast]

theorem SpanningPath.towards_chain (c : Bool) (g : A) : (P.towards c g).IsChain G.Adj := by
  have fibre : (P.fibre g).IsChain G.Adj := by
    rw [List.isChain_iff_getElem]
    intro i hi
    simp only [SpanningPath.fibre, List.length_map, List.length_finRange] at hi
    simp only [SpanningPath.fibre, List.getElem_map, List.getElem_finRange]
    exact P.adj g _ _ (P.path ⟨i, by omega⟩)
  cases c
  · exact fibre
  · exact List.isChain_reverse.2 (fibre.imp fun _ _ h => h.symm)

theorem SpanningPath.towards_perm (c : Bool) (g : A) : (P.towards c g).Perm (P.fibre g) := by
  cases c
  · exact List.Perm.refl _
  · exact List.reverse_perm _

theorem SpanningPath.lift_perm (c : Bool) (l : List A) :
    (P.lift c l).Perm (l.flatMap P.fibre) := by
  induction l generalizing c with
  | nil => exact List.Perm.refl _
  | cons g l ih => exact (P.towards_perm c g).append (ih (!c))

theorem SpanningPath.lift_ne {c : Bool} {l : List A} (h : l ≠ []) : P.lift c l ≠ [] := by
  cases l with
  | nil => exact absurd rfl h
  | cons g l => simp [SpanningPath.lift, P.towards_ne]

theorem SpanningPath.lift_head (c : Bool) (g : A) (l : List A) :
    (P.lift c (g :: l)).head (P.lift_ne (List.cons_ne_nil _ _)) = g • P.terminal (!c) := by
  simp only [SpanningPath.lift]
  rw [List.head_append_left (P.towards_ne c g), P.towards_head]

theorem SpanningPath.lift_getLast (c : Bool) (l : List A) (h : l ≠ []) :
    (P.lift c l).getLast (P.lift_ne h) = l.getLast h • P.terminal (after c (l.length - 1)) := by
  induction l generalizing c with
  | nil => exact absurd rfl h
  | cons g l ih =>
    cases l with
    | nil => simp [SpanningPath.lift, P.towards_getLast, after]
    | cons g' l =>
      have ne : g' :: l ≠ [] := List.cons_ne_nil _ _
      have := ih (!c) ne
      simp only [SpanningPath.lift] at this ⊢
      rw [List.getLast_append_of_ne_nil _ (by simp [P.towards_ne]), this,
        List.getLast_cons ne, after_not]
      rfl

theorem SpanningPath.lift_chain (c : Bool) (l : List A) (h : Alt P.colours c l) :
    (P.lift c l).IsChain G.Adj := by
  induction l generalizing c with
  | nil => exact .nil
  | cons g l ih =>
    cases l with
    | nil => simpa [SpanningPath.lift] using P.towards_chain c g
    | cons g' l =>
      refine List.IsChain.append (P.towards_chain c g) (ih (!c) h.2) fun x hx y hy => ?_
      rw [List.getLast?_eq_some_getLast (P.towards_ne c g), Option.mem_some_iff,
        P.towards_getLast] at hx
      rw [List.head?_eq_some_head (P.lift_ne (List.cons_ne_nil _ _)), Option.mem_some_iff,
        P.lift_head, Bool.not_not] at hy
      subst hx hy
      exact P.step_adj h.1

theorem SpanningPath.lift_nodup (c : Bool) {l : List A} (h : l.Nodup) : (P.lift c l).Nodup := by
  rw [(P.lift_perm c l).nodup_iff, List.nodup_flatMap]
  refine ⟨fun g _ => ?_, h.imp fun {g g'} ne => ?_⟩
  · refine (List.nodup_finRange _).map fun i j e => ?_
    exact (Prod.mk.inj (P.bij.injective (a₁ := (g, i)) (a₂ := (g, j)) e)).2
  · refine List.disjoint_left.2 fun x hx hy => ?_
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    obtain ⟨j, -, e⟩ := List.mem_map.1 hy
    exact ne (Prod.mk.inj (P.bij.injective (a₁ := (g', j)) (a₂ := (g, i)) e)).1.symm

theorem SpanningPath.mem_lift (c : Bool) {l : List A} (h : ∀ g, g ∈ l) (x : V) :
    x ∈ P.lift c l := by
  rw [(P.lift_perm c l).mem_iff, List.mem_flatMap]
  obtain ⟨⟨g, i⟩, rfl⟩ := P.bij.surjective x
  exact ⟨g, h g, List.mem_map.2 ⟨i, List.mem_finRange _, rfl⟩⟩

/-- **Endpoint transfer for paths.** An alternating Hamilton path of the group gives a Hamilton
path of the graph. -/
theorem SpanningPath.hamiltonian_path [DecidableEq V] {c : Bool} {l : List A} (ne : l ≠ [])
    (alt : Alt P.colours c l) (nodup : l.Nodup) (all : ∀ g, g ∈ l) :
    ∃ (x y : V) (p : G.Walk x y), p.IsHamiltonian := by
  refine ⟨_, _, SimpleGraph.Walk.ofSupport (P.lift c l) (P.lift_ne ne) (P.lift_chain c l alt),
    fun x => ?_⟩
  rw [SimpleGraph.Walk.support_ofSupport]
  exact List.count_eq_one_of_mem (P.lift_nodup c nodup) (P.mem_lift c all x)

/-- **Endpoint transfer for cycles.** An alternating Hamilton cycle of the group gives a Hamilton
cycle of the graph. -/
theorem SpanningPath.hamiltonian_cycle [DecidableEq V] {δ : Bool} {l : List A}
    (h : Cycle P.colours δ Set.univ l) : ∃ (x : V) (p : G.Walk x x), p.IsHamiltonianCycle := by
  have ne := h.block.ne
  set w := P.lift (!δ) l with hw
  have wne : w ≠ [] := P.lift_ne ne
  have chain : w.IsChain G.Adj := P.lift_chain _ _ h.block.alt
  have nodup : w.Nodup := P.lift_nodup _ h.nodup
  have all : ∀ x, x ∈ w := P.mem_lift _ fun g => (h.mem g).2 trivial
  have close : G.Adj (w.getLast wne) (w.head wne) := by
    have last : after (!δ) (l.length - 1) = δ := by
      obtain ⟨m, hm⟩ := h.block.even
      have := List.length_pos_iff.2 ne
      rw [show l.length - 1 = (m - 1) + (m - 1) + 1 by omega, after,
        after_even _ ⟨m - 1, rfl⟩, Bool.not_not]
    have e1 : w.getLast wne = l.getLast ne • P.terminal δ := by
      simp only [hw]
      rw [P.lift_getLast _ _ ne, last]
    have e2 : w.head wne = l.head ne • P.terminal δ := by
      obtain ⟨g, t, e⟩ := List.exists_cons_of_ne_nil ne
      subst e
      simp only [hw]
      rw [P.lift_head, Bool.not_not]
      rfl
    rw [e1, e2]
    exact P.step_adj h.close
  have long : 3 ≤ w.length := by
    have two : 2 ≤ l.length := by
      obtain ⟨m, hm⟩ := h.block.even
      have := List.length_pos_iff.2 ne
      omega
    have : (l.flatMap P.fibre).length = l.length * (k + 2) := by
      simp [List.length_flatMap, SpanningPath.fibre]
    rw [(P.lift_perm _ _).length_eq, this]
    have : 2 * 2 ≤ l.length * (k + 2) := Nat.mul_le_mul two (by omega)
    omega
  set q := SimpleGraph.Walk.ofSupport w wne chain with hq
  have support : q.support = w := SimpleGraph.Walk.support_ofSupport _ _
  have ham : q.IsHamiltonian := fun x => by
    rw [support]
    exact List.count_eq_one_of_mem nodup (all x)
  refine ⟨_, .cons close q, ?_⟩
  have length : q.length + 1 = w.length := by
    have := q.length_support
    rw [support] at this
    omega
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_forall_mem_support,
    SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
  refine ⟨⟨?_, ?_⟩, fun x => ?_⟩
  · have : q.IsPath := ham.isPath
    simpa using this
  · simp only [SimpleGraph.Walk.length_cons]
    omega
  · rw [SimpleGraph.Walk.support_cons]
    refine List.mem_cons_of_mem _ ?_
    rw [support]
    exact all x

end Lift

/-! ### Hamilton paths in finite abelian Cayley digraphs -/

/-- A finite abelian group with generators `T` has a directed Hamilton path from `1` using only
steps in `T` (Holsztyński–Strube). -/
theorem directed_path {G : Type*} [CommGroup G] [Finite G] (T : Set G)
    (gen : Subgroup.closure T = ⊤) :
    ∃ l : List G, l.head? = some 1 ∧ l.Nodup ∧ (∀ x, x ∈ l) ∧
      l.IsChain fun x y => x⁻¹ * y ∈ T := by
  classical
  let Good : Set (Subgroup G) := {K | ∃ l : List G, l.head? = some 1 ∧ l.Nodup ∧
    (∀ x, x ∈ l ↔ x ∈ K) ∧ l.IsChain fun x y => x⁻¹ * y ∈ T}
  have bot : ⊥ ∈ Good := ⟨[1], rfl, by simp, by simp, .singleton _⟩
  obtain ⟨K, -, ⟨l, head, nodup, mem, chain⟩, max⟩ :=
    Good.toFinite.exists_le_maximal bot
  have full : T ⊆ K := by
    intro d hd
    by_contra out
    have ne : l ≠ [] := by
      rintro rfl
      simp at head
    set u := l.getLast ne with hu
    have uK : u ∈ K := (mem u).1 (List.getLast_mem ne)
    have ex : ∃ m, 0 < m ∧ d ^ m ∈ K :=
      ⟨orderOf d, orderOf_pos d, by rw [pow_orderOf_eq_one]; exact K.one_mem⟩
    set m := Nat.find ex with hm
    have mpos : 0 < m := (Nat.find_spec ex).1
    have mK : d ^ m ∈ K := (Nat.find_spec ex).2
    set c := u * d with hc
    set L := (List.range m).flatMap fun j => l.map (c ^ j * ·) with hL
    have coset : ∀ j, ∀ x ∈ K, ∃ y ∈ K, d ^ j * x = c ^ j * y := by
      intro j x hx
      refine ⟨(u ^ j)⁻¹ * x, K.mul_mem (K.inv_mem (K.pow_mem uK _)) hx, ?_⟩
      rw [hc, mul_pow, mul_comm (u ^ j), mul_assoc, mul_inv_cancel_left]
    have build : ∀ n, 0 < n → ∃ h : (List.range n).flatMap (fun j => l.map (c ^ j * ·)) ≠ [],
        ((List.range n).flatMap fun j => l.map (c ^ j * ·)).head? = some 1 ∧
        ((List.range n).flatMap fun j => l.map (c ^ j * ·)).getLast h = c ^ (n - 1) * u ∧
        ((List.range n).flatMap fun j => l.map (c ^ j * ·)).IsChain fun x y => x⁻¹ * y ∈ T := by
      intro n hn
      induction n, hn using Nat.le_induction with
      | base =>
        have e : (List.range 1).flatMap (fun j => l.map (c ^ j * ·)) = l := by simp
        refine ⟨by rwa [e], by rw [e]; exact head, ?_, by rwa [e]⟩
        simp [← hu]
      | succ n hn ih =>
        obtain ⟨h, h1, h2, h3⟩ := ih
        have eq : (List.range (n + 1)).flatMap (fun j => l.map (c ^ j * ·)) =
            (List.range n).flatMap (fun j => l.map (c ^ j * ·)) ++ l.map (c ^ n * ·) := by
          simp [List.range_succ]
        have mne : l.map (c ^ n * ·) ≠ [] := by simpa using ne
        refine ⟨by rw [eq]; simp [ne], ?_, ?_, ?_⟩
        · rw [eq, List.head?_append, h1]
          rfl
        · simp only [eq]
          rw [List.getLast_append_of_ne_nil _ mne, List.getLast_map]
          simp [← hu]
        · rw [eq]
          refine h3.append ?_ fun x hx y hy => ?_
          · rw [List.isChain_map]
            exact chain.imp fun x y h => by simpa [mul_assoc] using h
          · rw [List.getLast?_eq_some_getLast h, Option.mem_some_iff, h2] at hx
            rw [List.head?_map, head, Option.map_some, Option.mem_some_iff] at hy
            subst hx hy
            have e : c ^ n = c ^ (n - 1) * c := by
              rw [← pow_succ, Nat.sub_add_cancel (show 1 ≤ n by omega)]
            have : (c ^ (n - 1) * u)⁻¹ * (c ^ n * 1) = d := by
              rw [mul_one, e, mul_inv_rev, mul_assoc, inv_mul_cancel_left, hc,
                inv_mul_cancel_left]
            rwa [this]
    obtain ⟨-, h1, -, h3⟩ := build m mpos
    set K' := K ⊔ Subgroup.zpowers d with hK'
    have dK' : d ∈ K' := le_sup_right (a := K) (Subgroup.mem_zpowers d)
    have memL : ∀ x, x ∈ L ↔ x ∈ K' := by
      intro x
      rw [hL, List.mem_flatMap]
      constructor
      · rintro ⟨j, -, hx⟩
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        refine K'.mul_mem (K'.pow_mem (K'.mul_mem ?_ dK') _) ?_
        · exact le_sup_left (b := Subgroup.zpowers d) uK
        · exact le_sup_left (b := Subgroup.zpowers d) ((mem y).1 hy)
      · intro hx
        obtain ⟨y, hy, z, hz, rfl⟩ := Subgroup.mem_sup.1 hx
        obtain ⟨n, rfl⟩ := (isOfFinOrder_of_finite d).mem_powers_iff_mem_zpowers.2 hz
        have split : y * d ^ n = d ^ (n % m) * (y * (d ^ m) ^ (n / m)) := by
          rw [mul_left_comm, ← pow_mul, ← pow_add, Nat.mod_add_div]
        obtain ⟨w, hw, e⟩ := coset (n % m) _ (K.mul_mem hy (K.pow_mem mK (n / m)))
        refine ⟨n % m, List.mem_range.2 (Nat.mod_lt _ mpos), List.mem_map.2 ⟨w, (mem w).2 hw, ?_⟩⟩
        rw [← e, ← split]
    have nodupL : L.Nodup := by
      rw [hL, List.nodup_flatMap]
      refine ⟨fun j _ => nodup.map (mul_right_injective _), ?_⟩
      refine List.pairwise_lt_range.imp_of_mem fun {i j} _ hj lt => ?_
      have hj := List.mem_range.1 hj
      refine List.disjoint_left.2 fun x hx hy => ?_
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hx
      obtain ⟨q, hq, e⟩ := List.mem_map.1 hy
      have cpow : c ^ (j - i) = p * q⁻¹ := by
        rw [eq_mul_inv_iff_mul_eq]
        apply mul_left_cancel (a := c ^ i)
        rw [← mul_assoc, ← pow_add, Nat.add_sub_cancel' lt.le]
        exact e
      have inK : c ^ (j - i) ∈ K := by
        rw [cpow]
        exact K.mul_mem ((mem p).1 hp) (K.inv_mem ((mem q).1 hq))
      have : d ^ (j - i) ∈ K := by
        have e : d ^ (j - i) = c ^ (j - i) * (u ^ (j - i))⁻¹ := by
          rw [hc, mul_pow, mul_comm (u ^ (j - i)), mul_inv_cancel_right]
        rw [e]
        exact K.mul_mem inK (K.inv_mem (K.pow_mem uK _))
      exact Nat.find_min ex (show j - i < Nat.find ex by omega) ⟨by omega, this⟩
    have good : K' ∈ Good := ⟨L, h1, nodupL, memL, h3⟩
    exact out (max good le_sup_left dK')
  have top : K = ⊤ := top_unique (gen ▸ (Subgroup.closure_le K).2 full)
  exact ⟨l, head, nodup, fun x => (mem x).2 (top ▸ Subgroup.mem_top x), chain⟩

/-! ### Path transfers -/

/-- Pairs `x, x a` joined by right steps of the other colour form an alternating path. -/
theorem alt_pairs {a : A} (ha : a ∈ S.set true) (p : List A)
    (chain : p.IsChain fun x y => (x * a)⁻¹ * y ∈ S.set false) :
    Alt S true (p.flatMap fun x => [x, x * a]) := by
  induction p with
  | nil => trivial
  | cons x p ih =>
    have step : Step S true x (x * a) := by simpa [Step] using ha
    cases p with
    | nil => exact ⟨step, trivial⟩
    | cons y p =>
      rw [List.isChain_cons_cons] at chain
      exact ⟨step, chain.1, ih chain.2⟩

theorem pairs_nodup {a : A} (p : List A) (ne : a ≠ 1)
    (apart : p.Pairwise fun x y => x ≠ y ∧ x ≠ y * a ∧ x * a ≠ y) :
    (p.flatMap fun x => [x, x * a]).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun x _ => by simpa using ne, apart.imp fun {x y} h => ?_⟩
  refine List.disjoint_left.2 fun z hz hz' => ?_
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hz hz'
  rcases hz with rfl | rfl <;> rcases hz' with e | e
  · exact h.1 e
  · exact h.2.1 e
  · exact h.2.2 e
  · exact h.1 (mul_right_cancel e)

/-- An alternating Hamilton path of the group, starting with a step of colour `c`. -/
def HasPath (c : Bool) : Prop := ∃ l : List A, l ≠ [] ∧ Alt S c l ∧ l.Nodup ∧ ∀ g, g ∈ l

/-- **Common steps.** If the steps available in both colours generate a finite abelian group,
there is an alternating Hamilton path. -/
theorem common_steps {A : Type*} [CommGroup A] [Finite A] (S : Colours A)
    (gen : Subgroup.closure (S.set true ∩ S.set false) = ⊤) : HasPath S true := by
  obtain ⟨l, head, nodup, all, chain⟩ := directed_path _ gen
  refine ⟨l, fun h => by simp [h] at head, ?_, nodup, all⟩
  have alt : ∀ (l : List A) (c : Bool),
      (l.IsChain fun x y => x⁻¹ * y ∈ S.set true ∩ S.set false) → Alt S c l := by
    intro l
    induction l with
    | nil => exact fun _ _ => trivial
    | cons x l ih =>
      intro c h
      cases l with
      | nil => trivial
      | cons y l =>
        rw [List.isChain_cons_cons] at h
        refine ⟨?_, ih (!c) h.2⟩
        cases c
        · exact h.1.2
        · exact h.1.1
  exact alt l true chain

/-- **One available involution.** In a finite abelian group, a left involution `a` and right steps
which generate the quotient by `a` give an alternating Hamilton path. -/
theorem one_involution {A : Type*} [CommGroup A] [Finite A] (S : Colours A) {a : A}
    (ha : a ∈ S.set true) (a2 : a * a = 1) (a1 : a ≠ 1)
    (gen : Subgroup.closure (QuotientGroup.mk' (Subgroup.zpowers a) '' S.set false) = ⊤) :
    HasPath S true := by
  classical
  set Z := Subgroup.zpowers a
  set π := QuotientGroup.mk' Z
  have ainv : a⁻¹ = a := inv_eq_of_mul_eq_one_right a2
  have πa : π a = 1 := (QuotientGroup.eq_one_iff a).2 (Subgroup.mem_zpowers a)
  have inZ : ∀ z ∈ Z, z = 1 ∨ z = a := by
    intro z hz
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hz
    have z2 : a ^ (2 : ℤ) = 1 := by rw [zpow_two, a2]
    rcases Int.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · left
      rw [← two_mul, zpow_mul, z2, one_zpow]
    · right
      rw [zpow_add, zpow_mul, z2, one_zpow, one_mul, zpow_one]
  have fibre : ∀ x y : A, π x = π y → y = x ∨ y = x * a := by
    intro x y h
    have : x⁻¹ * y ∈ Z := QuotientGroup.eq.1 h
    rcases inZ _ this with e | e
    · left
      rw [← mul_inv_cancel_left x y, e, mul_one]
    · right
      rw [← mul_inv_cancel_left x y, e]
  obtain ⟨q, head, nodup, all, chain⟩ := directed_path _ gen
  have lift : ∀ (q : List (A ⧸ Z)) (x : A), q.head? = some (π x) →
      (q.IsChain fun u w => u⁻¹ * w ∈ π '' S.set false) →
      ∃ p : List A, p.map π = q ∧ p.head? = some x ∧
        p.IsChain fun u w => (u * a)⁻¹ * w ∈ S.set false := by
    intro q
    induction q with
    | nil => exact fun x h => by simp at h
    | cons u q ih =>
      intro x h hc
      obtain rfl : u = π x := by simpa using h
      cases q with
      | nil => exact ⟨[x], rfl, rfl, .singleton _⟩
      | cons w q =>
        rw [List.isChain_cons_cons] at hc
        obtain ⟨t, ht, e⟩ := hc.1
        have next : w = π (x * a * t) := by
          rw [map_mul, map_mul, πa, mul_one, e, mul_inv_cancel_left]
        obtain ⟨p, pm, ph, pc⟩ := ih (x * a * t) (by rw [next]; rfl) hc.2
        refine ⟨x :: p, by rw [List.map_cons, pm], rfl, ?_⟩
        refine pc.cons fun y hy => ?_
        rw [ph, Option.mem_some_iff] at hy
        rwa [← hy, inv_mul_cancel_left]
  obtain ⟨p, pm, -, pc⟩ := lift q 1 (by rw [head, map_one]) chain
  refine ⟨p.flatMap fun x => [x, x * a], ?_, alt_pairs S ha p pc, ?_, fun g => ?_⟩
  · have : p ≠ [] := by
      rintro rfl
      rw [← pm] at head
      simp at head
    obtain ⟨y, t, rfl⟩ := List.exists_cons_of_ne_nil this
    simp
  · refine pairs_nodup p a1 ?_
    have : (p.map π).Pairwise (· ≠ ·) := pm ▸ nodup
    rw [List.pairwise_map] at this
    refine this.imp fun {x y} h => ⟨fun e => h (e ▸ rfl), fun e => h ?_, fun e => h ?_⟩
    · rw [e, map_mul, πa, mul_one]
    · rw [← e, map_mul, πa, mul_one]
  · have : π g ∈ p.map π := pm ▸ all _
    obtain ⟨x, hx, e⟩ := List.mem_map.1 this
    refine List.mem_flatMap.2 ⟨x, hx, ?_⟩
    rcases fibre x g e with rfl | rfl <;> simp

/-- **Index-two transfer.** `H` is an abelian subgroup of index two, `a` a left step outside it,
and the products `a b`, over right steps `b` outside `H`, generate `H`. -/
theorem index_two [Finite A] (H : Subgroup A) (two : H.index = 2)
    (comm : ∀ x ∈ H, ∀ y ∈ H, x * y = y * x) {a : A} (ha : a ∈ S.set true) (out : a ∉ H)
    (gen : Subgroup.closure {h | ∃ b ∈ S.set false, b ∉ H ∧ h = a * b} = H) : HasPath S true := by
  classical
  let _ : CommGroup H := { (inferInstance : Group H) with
    mul_comm := fun x y => Subtype.ext (comm x x.2 y y.2) }
  set T : Set H := {h | ∃ b ∈ S.set false, b ∉ H ∧ (h : A) = a * b}
  have genT : Subgroup.closure T = ⊤ := by
    have image : H.subtype '' T = {h | ∃ b ∈ S.set false, b ∉ H ∧ h = a * b} := by
      ext h
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact hx
      · rintro ⟨b, hb, bo, rfl⟩
        have : a * b ∈ H := (Subgroup.mul_mem_iff_of_index_two two).2
          ⟨fun h => absurd h out, fun h => absurd h bo⟩
        exact ⟨⟨_, this⟩, ⟨b, hb, bo, rfl⟩, rfl⟩
    apply Subgroup.map_injective H.subtype_injective
    rw [MonoidHom.map_closure, image, gen, ← MonoidHom.range_eq_map, Subgroup.range_subtype]
  obtain ⟨q, head, nodup, all, chain⟩ := directed_path _ genT
  set p : List A := q.map Subtype.val with hp
  have pH : ∀ x ∈ p, x ∈ H := fun x hx => by
    obtain ⟨y, -, rfl⟩ := List.mem_map.1 hx
    exact y.2
  have pc : p.IsChain fun x y => (x * a)⁻¹ * y ∈ S.set false := by
    rw [hp, List.isChain_map]
    refine chain.imp fun x y ⟨b, hb, _, e⟩ => ?_
    have e : (x : A)⁻¹ * y = a * b := e
    rwa [mul_inv_rev, mul_assoc, e, inv_mul_cancel_left]
  have a1 : a ≠ 1 := fun h => out (h ▸ H.one_mem)
  refine ⟨p.flatMap fun x => [x, x * a], ?_, alt_pairs S ha p pc, ?_, fun g => ?_⟩
  · have : q ≠ [] := by
      rintro rfl
      simp at head
    obtain ⟨y, t, e⟩ := List.exists_cons_of_ne_nil this
    simp [hp, e]
  · refine pairs_nodup p a1 ?_
    have np : p.Nodup := nodup.map Subtype.val_injective
    refine List.Pairwise.imp_of_mem (fun {x y} hx hy (h : x ≠ y) => ?_) np
    have out' : ∀ z ∈ H, z * a ∉ H := fun z hz h => out ((H.mul_mem_cancel_left hz).1 h)
    exact ⟨h, fun e => out' y (pH y hy) (e ▸ pH x hx), fun e => out' x (pH x hx) (e ▸ pH y hy)⟩
  · have inp : ∀ z ∈ H, z ∈ p := fun z hz => List.mem_map.2 ⟨⟨z, hz⟩, all _, rfl⟩
    rw [List.mem_flatMap]
    by_cases hg : g ∈ H
    · exact ⟨g, inp g hg, by simp⟩
    · have : g * a⁻¹ ∈ H := (Subgroup.mul_mem_iff_of_index_two two).2
        ⟨fun h => absurd h hg, fun h => absurd (H.inv_mem_iff.1 h) out⟩
      exact ⟨_, inp _ this, by simp⟩

/-- **Two generators with a parity character.** -/
theorem two_generators {A : Type*} [CommGroup A] [Finite A] (S : Colours A) {a b : A}
    (ha : a ∈ S.set true) (hb : b ∈ S.set false) (gen : Subgroup.closure {a, b} = ⊤)
    (χ : A →* ℤˣ) (χa : χ a = -1) (χb : χ b = -1) : HasPath S true := by
  have two : χ.ker.index = 2 := by
    have surj : Function.Surjective χ := fun u => by
      rcases Int.units_eq_one_or u with rfl | rfl
      exacts [⟨1, map_one _⟩, ⟨a, χa⟩]
    rw [Subgroup.index_ker, MonoidHom.range_eq_top.2 surj, Subgroup.card_top,
      Nat.card_eq_fintype_card]
    rfl
  have out : ∀ x, χ x = -1 → x ∉ χ.ker := fun x h m => by
    rw [MonoidHom.mem_ker, h] at m
    exact absurd m (by decide)
  refine index_two S χ.ker two (fun x _ y _ => mul_comm x y) ha (out a χa) (le_antisymm ?_ ?_)
  · rw [Subgroup.closure_le]
    rintro h ⟨c, -, co, rfl⟩
    have : χ c = -1 := (Int.units_eq_one_or (χ c)).resolve_left co
    rw [SetLike.mem_coe, MonoidHom.mem_ker, map_mul, χa, this]
    decide
  · intro x hx
    obtain ⟨m, n, rfl⟩ := Subgroup.mem_closure_pair.1 (gen ▸ Subgroup.mem_top x)
    have even : Even (m + n) := by
      rw [MonoidHom.mem_ker, map_mul, map_zpow, map_zpow, χa, χb, ← zpow_add] at hx
      rcases Int.even_or_odd (m + n) with h | h
      · exact h
      · rw [h.neg_one_zpow] at hx
        exact absurd hx (by decide)
    obtain ⟨u, hu⟩ := even
    have mem1 : a * b ∈ Subgroup.closure {h | ∃ c ∈ S.set false, c ∉ χ.ker ∧ h = a * c} :=
      Subgroup.subset_closure ⟨b, hb, out b χb, rfl⟩
    have mem2 : a * b⁻¹ ∈ Subgroup.closure {h | ∃ c ∈ S.set false, c ∉ χ.ker ∧ h = a * c} :=
      Subgroup.subset_closure ⟨b⁻¹, S.inv _ _ hb,
        out _ (by rw [map_inv, χb]; decide), rfl⟩
    have e : a ^ m * b ^ n = (a * b) ^ u * (a * b⁻¹) ^ (m - u) := by
      have en : n = u - (m - u) := by omega
      rw [en, mul_zpow, mul_zpow, inv_zpow, mul_mul_mul_comm, ← zpow_add, add_sub_cancel,
        zpow_sub b u]
    rw [e]
    exact Subgroup.mul_mem _ (Subgroup.zpow_mem _ mem1 _) (Subgroup.zpow_mem _ mem2 _)

/-! ### Abelian cycle transfers -/

/-- In a finite abelian group, a different involution of each colour and generation by the two
colour classes give an alternating Hamilton cycle. -/
theorem abelian_cycle {A : Type*} [CommGroup A] [Finite A] (S : Colours A) {a b : A}
    (ha : a ∈ S.set true) (hb : b ∈ S.set false) (a2 : a * a = 1) (b2 : b * b = 1)
    (a1 : a ≠ 1) (b1 : b ≠ 1) (ne : a ≠ b)
    (gen : Subgroup.closure (S.set true ∪ S.set false) = ⊤) :
    ∃ l, Cycle S false Set.univ l := by
  classical
  let Good : Set (Subgroup A) := {K | ∃ l, Cycle S false (K : Set A) l ∧ 4 ≤ l.length}
  have seed : Subgroup.closure {a, b} ∈ Good := involution_seed S ha hb a2 b2 a1 b1 ne
  obtain ⟨K, -, ⟨l, hl, four⟩, max⟩ := Good.toFinite.exists_le_maximal seed
  have full : S.set true ∪ S.set false ⊆ K := by
    intro s hs
    by_contra out
    obtain ⟨δ, hδ⟩ : ∃ δ, s ∈ S.set δ := by
      rcases hs with h | h
      exacts [⟨true, h⟩, ⟨false, h⟩]
    have conj : ∀ h ∈ K, h⁻¹ * s * h ∈ S.set δ := fun h _ => by
      rwa [mul_comm h⁻¹, inv_mul_cancel_right]
    obtain ⟨l', hl', four'⟩ := extend S K s
      (fun h hh => by rwa [mul_comm s, mul_inv_cancel_right]) hl four conj
    obtain ⟨l'', hl'', len⟩ := hl'.recolour S false
    have good : Subgroup.closure (insert s (K : Set A)) ∈ Good := ⟨l'', hl'', len ▸ four'⟩
    have le : K ≤ Subgroup.closure (insert s (K : Set A)) := fun x hx =>
      Subgroup.subset_closure (Set.mem_insert_of_mem _ hx)
    exact out (max good le (Subgroup.subset_closure (Set.mem_insert _ _)))
  have top : K = ⊤ := top_unique (gen ▸ (Subgroup.closure_le K).2 full)
  rw [top, Subgroup.coe_top] at hl
  exact ⟨l, hl⟩

/-- In an elementary abelian `2`-group with more than two elements it suffices that both colours
occur and that together they generate the group. -/
theorem elementary_cycle {A : Type*} [CommGroup A] [Finite A] (S : Colours A)
    (exp : ∀ x : A, x * x = 1) (big : 2 < Nat.card A) (one : ∀ c, (1 : A) ∉ S.set c)
    (hl : (S.set true).Nonempty) (hr : (S.set false).Nonempty)
    (gen : Subgroup.closure (S.set true ∪ S.set false) = ⊤) :
    ∃ l, Cycle S false Set.univ l := by
  obtain ⟨a, ha, b, hb, ne⟩ : ∃ a ∈ S.set true, ∃ b ∈ S.set false, a ≠ b := by
    by_contra h
    push Not at h
    obtain ⟨a, ha⟩ := hl
    obtain ⟨b, hb⟩ := hr
    have : Subgroup.closure (S.set true ∪ S.set false) ≤ Subgroup.zpowers a := by
      rw [Subgroup.closure_le]
      rintro x (hx | hx)
      · rw [h x hx b hb, ← h a ha b hb]
        exact Subgroup.mem_zpowers a
      · rw [← h a ha x hx]
        exact Subgroup.mem_zpowers a
    rw [gen, top_le_iff] at this
    have card : Nat.card (Subgroup.zpowers a) = Nat.card A := by
      rw [this, Subgroup.card_top]
    rw [Nat.card_zpowers] at card
    have : orderOf a ≤ 2 :=
      orderOf_le_of_pow_eq_one (by omega) (by rw [pow_two, exp])
    omega
  exact abelian_cycle S ha hb (exp a) (exp b) (fun h => one true (h ▸ ha))
    (fun h => one false (h ▸ hb)) ne gen

/-! ### The cyclic obstruction -/

section Cyclic

/-- The colouring of the cyclic group of order `M` with steps `±a` in one colour and `±b` in the
other. -/
def unitColours (M a b : ℕ) : Colours (Multiplicative (ZMod M)) where
  set c := {s | s.toAdd = (if c then (a : ZMod M) else b) ∨
    s.toAdd = -(if c then (a : ZMod M) else b)}
  inv c s h := by
    rcases h with h | h
    · exact .inr (by rw [toAdd_inv, h])
    · exact .inl (by rw [toAdd_inv, h, neg_neg])

theorem alt_getElem {A : Type*} [Group A] (S : Colours A) (c : Bool) (l : List A) (h : Alt S c l)
    (i : ℕ) (hi : i + 1 < l.length) : Step S (after c i) l[i] l[i + 1] := by
  induction l generalizing c i with
  | nil => simp at hi
  | cons x l ih =>
    cases l with
    | nil => simp at hi
    | cons y l =>
      cases i with
      | zero => exact h.1
      | succ i =>
        have := ih (!c) h.2 i (by simpa using hi)
        rwa [after_not] at this

variable {M : ℕ}

/-- A perfect matching of the cycle with step `±u` shifts all even vertices in one direction. -/
theorem matching [NeZero M] (two : 2 ∣ M) (four : 4 ≤ M) (π : ZMod M →+* ZMod 2)
    (even : ∀ x, π x = 0 → ∃ m, x = 2 * m) (u : ZMod M) (unit : IsUnit u)
    (f : ZMod M → ZMod M) (inv : ∀ x, f (f x) = x) (step : ∀ x, f x = x + u ∨ f x = x - u) :
    ∃ ε, (ε = u ∨ ε = -u) ∧ (∀ x, π x = 0 → f x = x + ε) ∧ (∀ x, π x = 1 → f x = x - ε) := by
  have key : ∀ ε : ZMod M, IsUnit ε → (∀ x, f x = x + ε ∨ f x = x - ε) → f 0 = ε →
      ∀ x, π x = 0 → f x = x + ε := by
    intro ε eu st zero x hx
    have nz : (2 : ZMod M) * ε ≠ 0 := fun h => by
      have : (2 : ZMod M) = 0 := eu.mul_left_eq_zero.1 h
      have d : M ∣ 2 := (ZMod.natCast_eq_zero_iff 2 M).1 (by exact_mod_cast this)
      have := Nat.le_of_dvd (by omega) d
      omega
    have run : ∀ k : ℕ, f (k * (2 * ε)) = k * (2 * ε) + ε := by
      intro k
      induction k with
      | zero => simpa using zero
      | succ k ih =>
        rcases st ((k + 1 : ℕ) * (2 * ε)) with h | h
        · exact h
        · refine absurd ?_ nz
          have e : f ((k + 1 : ℕ) * (2 * ε)) = f (k * (2 * ε)) := by
            rw [h, ih]
            push_cast
            ring
          have := congrArg f e
          rw [inv, inv] at this
          push_cast at this
          linear_combination this
    obtain ⟨m, rfl⟩ := even x hx
    obtain ⟨w, rfl⟩ := eu
    have e : (((w⁻¹ : (ZMod M)ˣ) * m).val : ZMod M) * (2 * (w : ZMod M)) = 2 * m := by
      rw [ZMod.natCast_zmod_val]
      have : ((w⁻¹ : (ZMod M)ˣ) : ZMod M) * w = 1 := w.inv_mul
      linear_combination (2 * m) * this
    rw [← e]
    exact run _
  obtain ⟨ε, eq, eu, st, zero⟩ : ∃ ε, (ε = u ∨ ε = -u) ∧ IsUnit ε ∧
      (∀ x, f x = x + ε ∨ f x = x - ε) ∧ f 0 = ε := by
    rcases step 0 with h | h
    · exact ⟨u, .inl rfl, unit, step, by simpa using h⟩
    · refine ⟨-u, .inr rfl, unit.neg, fun x => ?_, by simpa using h⟩
      rcases step x with h | h
      · exact .inr (by rw [h, sub_neg_eq_add])
      · exact .inl (by rw [h, ← sub_eq_add_neg])
  have evens := key ε eu st zero
  refine ⟨ε, eq, evens, fun x hx => ?_⟩
  have pε : π ε = 1 := by
    have h := eu.map π
    have : ∀ z : ZMod 2, IsUnit z → z = 1 := by decide
    exact this _ h
  have := evens (x - ε) (by rw [map_sub, hx, pε, sub_self])
  rw [sub_add_cancel] at this
  have := congrArg f this
  rw [inv] at this
  exact this.symm

/-- **Cyclic obstruction.** With steps `±a` and `±b`, for units `a, b` of a cyclic group of even
order `M ≥ 4`, an alternating Hamilton cycle exists exactly when `a + b` or `a - b` generates the
even subgroup. -/
theorem cyclic_criterion (a b : ℕ) (hM : Even M) (four : 4 ≤ M) (ha : a.Coprime M)
    (hb : b.Coprime M) :
    (∃ δ l, Cycle (unitColours M a b) δ Set.univ l) ↔
      M.gcd (a + b) = 2 ∨ M.gcd (a.dist b) = 2 := by
  have : NeZero M := ⟨by omega⟩
  have two : 2 ∣ M := even_iff_two_dvd.1 hM
  set π : ZMod M →+* ZMod 2 := ZMod.castHom two (ZMod 2)
  have even : ∀ x : ZMod M, π x = 0 → ∃ m, x = 2 * m := by
    intro x hx
    have : (x.val : ZMod 2) = 0 := by
      rw [← map_natCast π, ZMod.natCast_zmod_val]
      exact hx
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ 2).1 this
    refine ⟨m, ?_⟩
    rw [← ZMod.natCast_zmod_val x, hm]
    push_cast
    rfl
  have ua : IsUnit (a : ZMod M) := (ZMod.isUnit_iff_coprime a M).2 ha
  have ub : IsUnit (b : ZMod M) := (ZMod.isUnit_iff_coprime b M).2 hb
  have units : ∀ z : ZMod 2, IsUnit z → z = 1 := by decide
  have pa : π a = 1 := units _ (ua.map π)
  have pb : π b = 1 := units _ (ub.map π)
  -- the order of an even element is `M / 2` exactly when its gcd with `M` is two
  have gcd_two : ∀ n : ℕ, addOrderOf (n : ZMod M) = M / 2 ↔ M.gcd n = 2 := by
    intro n
    rw [ZMod.addOrderOf_coe n (by omega)]
    constructor
    · intro h
      have h1 := Nat.div_mul_cancel (Nat.gcd_dvd_left M n)
      have h2 := Nat.div_mul_cancel two
      rw [h] at h1
      exact Nat.eq_of_mul_eq_mul_left (show 0 < M / 2 by omega) (h1.trans h2.symm)
    · intro h
      rw [h]
  have dist : ((a.dist b : ℕ) : ZMod M) = a - b ∨ ((a.dist b : ℕ) : ZMod M) = -(a - b) := by
    rcases le_total b a with h | h
    · rw [Nat.dist_eq_sub_of_le_right h, Nat.cast_sub h]
      exact .inl rfl
    · rw [Nat.dist_eq_sub_of_le h, Nat.cast_sub h, neg_sub]
      exact .inr rfl
  have order : ∀ s : ZMod M, (s = a + b ∨ s = -(a + b) ∨ s = a - b ∨ s = -(a - b)) →
      addOrderOf s = M / 2 → M.gcd (a + b) = 2 ∨ M.gcd (a.dist b) = 2 := by
    intro s hs h
    rcases hs with rfl | rfl | rfl | rfl
    · exact .inl ((gcd_two _).1 (by rw [Nat.cast_add]; exact h))
    · exact .inl ((gcd_two _).1 (by rw [Nat.cast_add, ← addOrderOf_neg]; exact h))
    all_goals
      right
      refine (gcd_two _).1 ?_
      have key : addOrderOf (a - b : ZMod M) = M / 2 := by
        first
          | exact h
          | rwa [addOrderOf_neg] at h
      rcases dist with e | e
      · rw [e]
        exact key
      · rw [e, addOrderOf_neg]
        exact key
  constructor
  · rintro ⟨δ, l, hl⟩
    obtain ⟨l, hl, -⟩ := hl.recolour _ false
    have len : l.length = M := by
      have h := List.toFinset_card_of_nodup hl.nodup
      have e : l.toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.2 fun x => List.mem_toFinset.2 ((hl.mem x).2 trivial)
      rw [e, Finset.card_univ] at h
      rw [← h, Fintype.card_multiplicative, ZMod.card]
    let y : Fin M → ZMod M := fun i => (l[i.val]'(by omega)).toAdd
    have inj : Function.Injective y := fun i j h => by
      have := (hl.nodup.getElem_inj_iff (hi := by omega) (hj := by omega)).1
        (Multiplicative.toAdd.injective h)
      exact Fin.ext this
    have bij : Function.Bijective y :=
      (Fintype.bijective_iff_injective_and_card y).2 ⟨inj, by simp⟩
    let e := Equiv.ofBijective y bij
    have steps : ∀ (c : Bool) (s t : Multiplicative (ZMod M)), Step (unitColours M a b) c s t →
        t.toAdd = s.toAdd + (if c then (a : ZMod M) else b) ∨
          t.toAdd = s.toAdd - (if c then (a : ZMod M) else b) := by
      intro c s t h
      have h' : (s⁻¹ * t).toAdd = t.toAdd - s.toAdd := by
        rw [toAdd_mul, toAdd_inv, neg_add_eq_sub]
      rcases h with h | h <;> rw [h'] at h
      · exact .inl (by rw [← h, add_sub_cancel])
      · exact .inr (by rw [sub_eq_add_neg _ (ite _ _ _), ← h, add_sub_cancel])
    obtain ⟨σ, σv⟩ : ∃ σ : Fin M → Fin M,
        ∀ i, (σ i).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 :=
      ⟨fun i => ⟨if i.val % 2 = 0 then i.val + 1 else i.val - 1, by
        obtain ⟨k, hk⟩ := two
        have := i.isLt
        split <;> omega⟩, fun _ => rfl⟩
    obtain ⟨τ, τv⟩ : ∃ τ : Fin M → Fin M, ∀ i, (τ i).val =
        if i.val % 2 = 1 then (if i.val + 1 = M then 0 else i.val + 1)
        else (if i.val = 0 then M - 1 else i.val - 1) :=
      ⟨fun i => ⟨_, by
        have := i.isLt
        show (if i.val % 2 = 1 then (if i.val + 1 = M then 0 else i.val + 1)
          else (if i.val = 0 then M - 1 else i.val - 1)) < M
        split <;> split <;> omega⟩, fun _ => rfl⟩
    have σσ : ∀ i, σ (σ i) = i := fun i => by
      refine Fin.ext ?_
      rw [σv, σv]
      split <;> split <;> omega
    have ττ : ∀ i, τ (τ i) = i := fun i => by
      obtain ⟨k, hk⟩ := two
      have := i.isLt
      refine Fin.ext ?_
      rw [τv, τv]
      split_ifs <;> first | contradiction | omega
    have adj : ∀ i : Fin M, i.val % 2 = 0 → y (σ i) = y i + a ∨ y (σ i) = y i - a := by
      intro i hi
      have h := alt_getElem _ _ l hl.block.alt i.val (by
        obtain ⟨k, hk⟩ := two
        have := i.isLt
        omega)
      rw [after_even _ (Nat.even_iff.2 hi)] at h
      have := steps _ _ _ h
      have e : (σ i).val = i.val + 1 := by rw [σv, ite_eq_left hi]
      simpa [y, e] using this
    have adj' : ∀ i : Fin M, i.val % 2 = 1 → y (τ i) = y i + b ∨ y (τ i) = y i - b := by
      intro i hi
      have colour : after (!false) i.val = false := by
        obtain ⟨k, hk⟩ : ∃ k, i.val = k + k + 1 := ⟨i.val / 2, by omega⟩
        rw [hk, after, after_even _ ⟨k, rfl⟩]
        rfl
      by_cases last : i.val + 1 = M
      · have h : Step (unitColours M a b) false (l[i.val]'(by omega)) (l[0]'(by omega)) := by
          have h := hl.close
          have e : i.val = l.length - 1 := by omega
          simpa only [List.getLast_eq_getElem, List.head_eq_getElem, ← e] using h
        have := steps _ _ _ h
        have e : (τ i).val = 0 := by rw [τv, ite_eq_left hi, ite_eq_left last]
        simpa [y, e] using this
      · have h := alt_getElem _ _ l hl.block.alt i.val (by
          have := i.isLt
          omega)
        rw [colour] at h
        have := steps _ _ _ h
        have e : (τ i).val = i.val + 1 := by rw [τv, ite_eq_left hi, ite_eq_right last]
        simpa [y, e] using this
    set f : ZMod M → ZMod M := fun x => y (σ (e.symm x))
    set g : ZMod M → ZMod M := fun x => y (τ (e.symm x))
    have ey : ∀ i, e.symm (y i) = i := fun i => e.symm_apply_apply i
    have ye : ∀ x, y (e.symm x) = x := fun x => e.apply_symm_apply x
    have ff : ∀ x, f (f x) = x := fun x => by simp only [f, ey, σσ, ye]
    have gg : ∀ x, g (g x) = x := fun x => by simp only [g, ey, ττ, ye]
    have fstep : ∀ x, f x = x + a ∨ f x = x - a := by
      intro x
      obtain ⟨i, rfl⟩ := bij.surjective x
      simp only [f, ey]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
      · exact adj i hi
      · have j0 : (σ i).val % 2 = 0 := by
          rw [σv, ite_eq_right (by omega)]
          omega
        rcases adj _ j0 with h | h <;> rw [σσ] at h
        · exact .inr (by rw [h, add_sub_cancel_right])
        · exact .inl (by rw [h, sub_add_cancel])
    have gstep : ∀ x, g x = x + b ∨ g x = x - b := by
      intro x
      obtain ⟨i, rfl⟩ := bij.surjective x
      simp only [g, ey]
      rcases Nat.mod_two_eq_zero_or_one i.val with hi | hi
      · have j1 : (τ i).val % 2 = 1 := by
          obtain ⟨k, hk⟩ := two
          have := i.isLt
          rw [τv, ite_eq_right (by omega)]
          split <;> omega
        rcases adj' _ j1 with h | h <;> rw [ττ] at h
        · exact .inr (by rw [h, add_sub_cancel_right])
        · exact .inl (by rw [h, sub_add_cancel])
      · exact adj' i hi
    obtain ⟨ε, εa, f0, f1⟩ := matching two four π even _ ua f ff fstep
    obtain ⟨η, ηb, g0, g1⟩ := matching two four π even _ ub g gg gstep
    have pε : π ε = 1 := by
      rcases εa with rfl | rfl
      exacts [pa, units _ (ua.neg.map π)]
    have pη : π η = 1 := by
      rcases ηb with rfl | rfl
      exacts [pb, units _ (ub.neg.map π)]
    set x0 := y ⟨0, by omega⟩ with hx0
    obtain ⟨s, sval, sπ, next⟩ : ∃ s : ZMod M, (s = (a : ZMod M) + b ∨ s = -((a : ZMod M) + b) ∨
        s = (a : ZMod M) - b ∨ s = -((a : ZMod M) - b)) ∧
        π s = 0 ∧ ∀ x, π x = π x0 → g (f x) = x + s := by
      have d : (1 : ZMod 2) - 1 = 0 := sub_self _
      have vals : ε - η = (a : ZMod M) + b ∨ ε - η = -((a : ZMod M) + b) ∨
          ε - η = (a : ZMod M) - b ∨ ε - η = -((a : ZMod M) - b) := by
        rcases εa with rfl | rfl <;> rcases ηb with rfl | rfl
        · exact .inr (.inr (.inl rfl))
        · exact .inl (by ring)
        · exact .inr (.inl (by ring))
        · exact .inr (.inr (.inr (by ring)))
      have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
      rcases cases2 (π x0) with h | h
      · refine ⟨ε - η, vals, by rw [map_sub, pε, pη, d], fun x hx => ?_⟩
        rw [h] at hx
        have odd : π (x + ε) = 1 := by rw [map_add, hx, pε, zero_add]
        rw [f0 x hx, g1 _ odd]
        ring
      · refine ⟨-(ε - η), ?_, by rw [map_neg, map_sub, pε, pη, d, neg_zero], fun x hx => ?_⟩
        · rcases vals with v | v | v | v <;> rw [v]
          · exact .inr (.inl rfl)
          · exact .inl (neg_neg _)
          · exact .inr (.inr (.inr rfl))
          · exact .inr (.inr (.inl (neg_neg _)))
        · rw [h] at hx
          have ev : π (x - ε) = 0 := by rw [map_sub, hx, pε, d]
          rw [f1 x hx, g0 _ ev]
          ring
    have walk : ∀ k, (hk : 2 * k < M) → y ⟨2 * k, hk⟩ = x0 + k * s := by
      intro k
      induction k with
      | zero => simp [hx0]
      | succ k ih =>
        intro hk
        have prev := ih (by omega)
        have px : π (y ⟨2 * k, by omega⟩) = π x0 := by
          rw [prev, map_add, map_mul, sπ, mul_zero, add_zero]
        have s1 : σ ⟨2 * k, by omega⟩ = ⟨2 * k + 1, by omega⟩ := by
          refine Fin.ext ?_
          rw [σv]
          simp
        have s2 : τ ⟨2 * k + 1, by omega⟩ = ⟨2 * (k + 1), hk⟩ := by
          refine Fin.ext ?_
          rw [τv]
          simp only
          rw [ite_eq_left (by omega), ite_eq_right (by omega)]
          omega
        have gf : g (f (y ⟨2 * k, by omega⟩)) = y ⟨2 * (k + 1), hk⟩ := by
          simp only [f, g, ey, s1, s2]
        rw [← gf, next _ px, prev]
        push_cast
        ring
    have half : M / 2 * 2 = M := Nat.div_mul_cancel two
    have zero : (M / 2) • s = 0 := by
      obtain ⟨m, hm⟩ := even s sπ
      have : ((M / 2 : ℕ) : ZMod M) * 2 = 0 := by
        have h : ((M / 2 * 2 : ℕ) : ZMod M) = 0 := by rw [half, ZMod.natCast_self]
        exact_mod_cast h
      rw [nsmul_eq_mul, hm, ← mul_assoc, this, zero_mul]
    have fin : IsOfFinAddOrder s := isOfFinAddOrder_of_finite s
    have le : addOrderOf s ≤ M / 2 := addOrderOf_le_of_nsmul_eq_zero (by omega) zero
    have ge : M / 2 ≤ addOrderOf s := by
      by_contra lt
      have pos := fin.addOrderOf_pos
      have h := walk (addOrderOf s) (by omega)
      rw [← nsmul_eq_mul, addOrderOf_nsmul_eq_zero, add_zero, hx0] at h
      have := congrArg Fin.val (inj h)
      simp only at this
      omega
    exact order s sval (le_antisymm le ge)
  · intro h
    obtain ⟨b', hb', k, hk⟩ : ∃ b' : ZMod M, (b' = b ∨ b' = -b) ∧ ∃ k : ZMod M,
        k * (a + b') = 2 := by
      have bez : ∀ n, M.gcd n = 2 → ∃ k : ZMod M, k * n = 2 := by
        intro n hn
        have e := congrArg (fun z : ℤ => (z : ZMod M)) (Nat.gcd_eq_gcd_ab M n)
        simp only [hn, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
          zero_add] at e
        exact ⟨(Nat.gcdB M n : ZMod M), by rw [mul_comm, ← e, Nat.cast_ofNat]⟩
      rcases h with h | h
      · obtain ⟨k, hk⟩ := bez _ h
        exact ⟨b, .inl rfl, k, by rwa [Nat.cast_add] at hk⟩
      · obtain ⟨k, hk⟩ := bez _ h
        rcases dist with e | e <;> rw [e] at hk
        · exact ⟨-b, .inr rfl, k, by rwa [← sub_eq_add_neg]⟩
        · exact ⟨-b, .inr rfl, -k, by rw [← sub_eq_add_neg, neg_mul, ← mul_neg]; exact hk⟩
    have pb' : π b' = 1 := by
      rcases hb' with rfl | rfl
      exacts [pb, units _ (ub.neg.map π)]
    set α := Multiplicative.ofAdd (a : ZMod M) with hα
    set β := Multiplicative.ofAdd b'
    have αS : α ∈ (unitColours M a b).set true := .inl rfl
    have βS : β ∈ (unitColours M a b).set false := by
      rcases hb' with e | e
      exacts [.inl e, .inr e]
    have pc : π ((a : ZMod M) + b') = 0 := by
      rw [map_add, pa, pb']
      decide
    have inz : ∀ x : Multiplicative (ZMod M), π x.toAdd = 0 → x ∈ Subgroup.zpowers (α * β) := by
      intro x hx
      obtain ⟨m, hm⟩ := even _ hx
      obtain ⟨n, hn⟩ := ZMod.intCast_surjective (m * k)
      refine Subgroup.mem_zpowers_iff.2 ⟨n, Multiplicative.toAdd.injective ?_⟩
      rw [toAdd_zpow, zsmul_eq_mul, hn, toAdd_mul, hm, mul_assoc]
      change m * (k * (a + b')) = 2 * m
      rw [hk, mul_comm]
    have zin : ∀ x ∈ Subgroup.zpowers (α * β), π x.toAdd = 0 := by
      intro x hx
      obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.1 hx
      rw [toAdd_zpow, map_zsmul, toAdd_mul]
      change n • π (a + b') = 0
      rw [pc, smul_zero]
    have cases2 : ∀ z : ZMod 2, z = 0 ∨ z = 1 := by decide
    have all : ∀ x, x ∈ Subgroup.closure {α, β} := by
      intro x
      have am : α ∈ Subgroup.closure {α, β} := Subgroup.subset_closure (by simp)
      obtain ⟨w, hw⟩ := ua
      have : x = α ^ (x.toAdd * ((w⁻¹ : (ZMod M)ˣ) : ZMod M)).val := by
        refine Multiplicative.toAdd.injective ?_
        rw [toAdd_pow, nsmul_eq_mul, ZMod.natCast_zmod_val, hα, toAdd_ofAdd, ← hw, mul_assoc,
          Units.inv_mul, mul_one]
      rw [this]
      exact Subgroup.pow_mem _ am _
    have outside : α ∉ Subgroup.zpowers (α * β) := fun h => by
      have := zin _ h
      rw [hα, toAdd_ofAdd, pa] at this
      exact one_ne_zero this
    have two' : ∀ x ∈ Subgroup.closure {α, β},
        x ∈ Subgroup.zpowers (α * β) ∨ x * α⁻¹ ∈ Subgroup.zpowers (α * β) := by
      intro x _
      rcases cases2 (π x.toAdd) with h | h
      · exact .inl (inz _ h)
      · refine .inr (inz _ ?_)
        rw [toAdd_mul, toAdd_inv, map_add, map_neg, h, hα, toAdd_ofAdd, pa]
        decide
    obtain ⟨l, hl⟩ := seed (unitColours M a b) αS βS outside two' fun x _ => all _
    have univ : (Subgroup.closure {α, β} : Set (Multiplicative (ZMod M))) = Set.univ :=
      Set.eq_univ_of_forall all
    rw [univ] at hl
    exact ⟨false, l, hl⟩

end Cyclic

end EndpointLifts
