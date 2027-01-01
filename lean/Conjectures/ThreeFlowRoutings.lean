import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Int.Sum
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Sum
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.Ring.Parity
import Mathlib.Data.Int.ModEq
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith

/-!
# Nowhere-zero 3-flows from two routings of the same pairing

Theorems of `results/tutte-three-flow/PROOF.md` on a finite multigraph, given by the two ends
`ends e` of each edge `e`; the order of the ends is the reference orientation.
-/

namespace ThreeFlowRoutings

open Finset

variable {V E : Type*} [DecidableEq V] [DecidableEq E] (ends : E → V × V)

/-- The signed incidence of `e` at `v`. -/
def inc (e : E) (v : V) : ℤ :=
  (if (ends e).1 = v then 1 else 0) - (if (ends e).2 = v then 1 else 0)

/-- The divergence at `v` of the flow `f` on the edges of `A`. -/
def div (A : Finset E) (f : E → ℤ) (v : V) : ℤ := ∑ e ∈ A, f e * inc ends e v

/-- The degree of `v` in the edge set `A`; a loop counts twice. -/
def deg (A : Finset E) (v : V) : ℕ :=
  ∑ e ∈ A, ((if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0))

/-- The edges of `A` with exactly one end in `S`. -/
def cut (A : Finset E) (S : Finset V) : Finset E :=
  A.filter fun e => ¬((ends e).1 ∈ S ↔ (ends e).2 ∈ S)

/-- The tail of `e` when it is directed along `f`. -/
def tail (f : E → ℤ) (e : E) : V := if 0 < f e then (ends e).1 else (ends e).2

/-- The head of `e` when it is directed along `f`. -/
def head (f : E → ℤ) (e : E) : V := if 0 < f e then (ends e).2 else (ends e).1

omit [DecidableEq E] in
theorem sum_inc (e : E) (S : Finset V) :
    ∑ v ∈ S, inc ends e v =
      (if (ends e).1 ∈ S then 1 else 0) - (if (ends e).2 ∈ S then 1 else 0) := by
  simp only [inc, sum_sub_distrib, sum_ite_eq]

omit [DecidableEq E] in
theorem sum_div (A : Finset E) (f : E → ℤ) (S : Finset V) :
    ∑ v ∈ S, div ends A f v = ∑ e ∈ A, f e *
      ((if (ends e).1 ∈ S then 1 else 0) - (if (ends e).2 ∈ S then 1 else 0)) := by
  unfold div
  rw [sum_comm]
  exact sum_congr rfl fun e _ => by rw [← mul_sum, sum_inc]

omit [DecidableEq E] in
theorem sum_div_univ [Fintype V] (A : Finset E) (f : E → ℤ) : ∑ v, div ends A f v = 0 := by
  simp [sum_div]

omit [DecidableEq E] in
theorem sign_mul_inc (f : E → ℤ) {e : E} (h : f e ≠ 0) (v : V) :
    (f e).sign * inc ends e v =
      (if tail ends f e = v then 1 else 0) - (if head ends f e = v then 1 else 0) := by
  unfold inc tail head
  rcases lt_or_gt_of_ne h with h | h
  · rw [Int.sign_eq_neg_one_of_neg h, ite_eq_right (not_lt.2 h.le), ite_eq_right (not_lt.2 h.le)]
    ring
  · rw [Int.sign_eq_one_of_pos h, ite_eq_left h, ite_eq_left h, one_mul]

/-- From a vertex `v`, every vertex which is reached along `f` is the end of an edge set carrying
one unit from `v`. -/
theorem unit_paths [Fintype V] (A : Finset E) (f : E → ℤ) (ne : ∀ e ∈ A, f e ≠ 0) (v : V) :
    ∃ S : Finset V, v ∈ S ∧ (∀ e ∈ A, tail ends f e ∈ S → head ends f e ∈ S) ∧
      ∀ w ∈ S, ∃ F ⊆ A, ∀ u, ∑ e ∈ F, (f e).sign * inc ends e u =
        (if v = u then 1 else 0) - (if w = u then 1 else 0) := by
  classical
  -- the vertices reached in at most `n` steps
  let step : Finset V → Finset V := fun B =>
    B ∪ (A.filter fun e => tail ends f e ∈ B).image (head ends f)
  let B : ℕ → Finset V := fun n => step^[n] {v}
  have Bsucc : ∀ n, B (n + 1) = step (B n) := fun n => Function.iterate_succ_apply' _ _ _
  have mono : Monotone B := monotone_nat_of_le_succ fun n => by
    rw [Bsucc]
    exact subset_union_left
  have paths : ∀ n, ∀ w ∈ B n, ∃ F ⊆ A, (∀ e ∈ F, head ends f e ∈ B n) ∧
      ∀ u, ∑ e ∈ F, (f e).sign * inc ends e u =
        (if v = u then 1 else 0) - (if w = u then 1 else 0) := by
    intro n
    induction n with
    | zero =>
      intro w hw
      obtain rfl : w = v := by simpa [B] using hw
      exact ⟨∅, empty_subset _, by simp, by simp⟩
    | succ n ih =>
      intro w hw
      by_cases old : w ∈ B n
      · obtain ⟨F, FA, heads, h⟩ := ih w old
        exact ⟨F, FA, fun e he => mono n.le_succ (heads e he), h⟩
      rw [Bsucc] at hw
      obtain ⟨e, he, rfl⟩ := mem_image.1 ((mem_union.1 hw).resolve_left old)
      obtain ⟨eA, et⟩ := mem_filter.1 he
      obtain ⟨F, FA, heads, h⟩ := ih _ et
      have new : e ∉ F := fun m => old (heads e m)
      refine ⟨insert e F, insert_subset eA FA, fun e' he' => ?_, fun u => ?_⟩
      · rcases mem_insert.1 he' with rfl | he'
        · rw [Bsucc]
          exact mem_union_right _ (mem_image_of_mem _ he)
        · exact mono n.le_succ (heads e' he')
      · rw [sum_insert new, h, sign_mul_inc ends f (ne e eA)]
        ring
  refine ⟨univ.filter fun w => ∃ n, w ∈ B n, ?_, fun e eA ht => ?_, fun w hw => ?_⟩
  · exact mem_filter.2 ⟨mem_univ _, 0, by simp [B]⟩
  · obtain ⟨n, hn⟩ := (mem_filter.1 ht).2
    refine mem_filter.2 ⟨mem_univ _, n + 1, ?_⟩
    rw [Bsucc]
    exact mem_union_right _ (mem_image_of_mem _ (mem_filter.2 ⟨eA, hn⟩))
  · obtain ⟨n, hn⟩ := (mem_filter.1 hw).2
    obtain ⟨F, FA, -, h⟩ := paths n w hn
    exact ⟨F, FA, h⟩

/-- **Augmentation.** Values which stay allowed when they are moved by `k` towards the other sign
can be chosen with any divergence `b` that is consistent modulo `k` and respects every set which no
arc leaves. -/
theorem augment [Fintype V] (A : Finset E) (b : V → ℤ) (k : ℕ) (Val : ℤ → Prop)
    (ne : ∀ x, Val x → x ≠ 0) (flip : ∀ x, Val x → Val (x - k * x.sign))
    (balance : ∑ v, b v = 0)
    (closed : ∀ f : E → ℤ, (∀ e ∈ A, Val (f e)) → ∀ S : Finset V,
      (∀ e ∈ A, tail ends f e ∈ S → head ends f e ∈ S) →
        ∑ v ∈ S, div ends A f v ≤ ∑ v ∈ S, b v)
    (f0 : E → ℤ) (val0 : ∀ e ∈ A, Val (f0 e)) (mod0 : ∀ v, (k : ℤ) ∣ div ends A f0 v - b v) :
    ∃ f : E → ℤ, (∀ e ∈ A, Val (f e)) ∧ ∀ v, div ends A f v = b v := by
  classical
  let cost : (E → ℤ) → ℕ := fun f => ∑ v, (div ends A f v - b v).natAbs
  have main : ∀ n f, cost f = n → (∀ e ∈ A, Val (f e)) →
      (∀ v, (k : ℤ) ∣ div ends A f v - b v) →
        ∃ f : E → ℤ, (∀ e ∈ A, Val (f e)) ∧ ∀ v, div ends A f v = b v := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      intro f hn val mod
      by_cases over : ∃ v, b v < div ends A f v
      swap
      · refine ⟨f, val, fun v => ?_⟩
        push Not at over
        have total : ∑ v, (b v - div ends A f v) = 0 := by
          rw [sum_sub_distrib, balance, sum_div_univ, sub_zero]
        have := (sum_eq_zero_iff_of_nonneg fun v _ => sub_nonneg.2 (over v)).1 total v
          (mem_univ _)
        omega
      obtain ⟨v, hv⟩ := over
      obtain ⟨S, vS, out, paths⟩ := unit_paths ends A f (fun e he => ne _ (val e he)) v
      obtain ⟨w, wS, hw⟩ : ∃ w ∈ S, div ends A f w < b w := by
        by_contra none
        push Not at none
        exact absurd (closed f val S out) (not_le.2 (sum_lt_sum none ⟨v, vS, hv⟩))
      obtain ⟨F, FA, unit⟩ := paths w wS
      have vw : v ≠ w := by
        rintro rfl
        omega
      set g : E → ℤ := fun e => if e ∈ F then f e - k * (f e).sign else f e with hg
      have gdiv : ∀ u, div ends A g u = div ends A f u -
          k * ((if v = u then 1 else 0) - (if w = u then 1 else 0)) := by
        intro u
        have e1 : ∀ e, g e * inc ends e u =
            f e * inc ends e u - if e ∈ F then k * ((f e).sign * inc ends e u) else 0 := by
          intro e
          simp only [hg]
          split <;> ring
        unfold div
        simp only [e1]
        rw [sum_sub_distrib, sum_ite_mem, inter_eq_right.2 FA, ← mul_sum, unit]
      have vk : (k : ℤ) ≤ div ends A f v - b v := Int.le_of_dvd (by omega) (mod v)
      have wk : (k : ℤ) ≤ b w - div ends A f w :=
        Int.le_of_dvd (by omega) ((dvd_neg.2 (mod w)).trans (by rw [neg_sub]))
      have kpos : 0 < k := by
        rcases Nat.eq_zero_or_pos k with rfl | h
        · have := mod v
          rw [Nat.cast_zero, zero_dvd_iff] at this
          omega
        · exact h
      refine ih (cost g) ?_ g rfl (fun e he => ?_) (fun u => ?_)
      · rw [← hn]
        refine sum_lt_sum (fun u _ => ?_) ⟨v, mem_univ _, ?_⟩
        · rw [gdiv u]
          by_cases h1 : v = u
          · subst h1
            rw [ite_eq_left rfl, ite_eq_right vw.symm]
            omega
          by_cases h2 : w = u
          · subst h2
            rw [ite_eq_right h1, ite_eq_left rfl]
            omega
          rw [ite_eq_right h1, ite_eq_right h2]
          simp
        · rw [gdiv v, ite_eq_left rfl, ite_eq_right vw.symm]
          omega
      · simp only [hg]
        split
        · exact flip _ (val e he)
        · exact val e he
      · rw [gdiv u, sub_right_comm]
        exact dvd_sub (mod u) (dvd_mul_right _ _)
  exact main _ f0 rfl val0 mod0

/-- An orientation: every edge of `A` carries `1` or `-1`. -/
def IsOrientation (A : Finset E) (f : E → ℤ) : Prop := ∀ e ∈ A, f e = 1 ∨ f e = -1

theorem ite_sub_ite_modEq (p q : Prop) [Decidable p] [Decidable q] (x : ℤ) (hx : x = 1 ∨ x = -1) :
    x * ((if p then 1 else 0) - (if q then 1 else 0)) ≡
      (if p then 1 else 0) + (if q then 1 else 0) [ZMOD 2] := by
  rcases hx with rfl | rfl <;> split_ifs <;> decide

omit [DecidableEq E] in
theorem div_modEq_deg (A : Finset E) (f : E → ℤ) (h : IsOrientation A f) (v : V) :
    div ends A f v ≡ deg ends A v [ZMOD 2] := by
  unfold div deg
  push_cast
  exact Int.ModEq.sum fun e he => ite_sub_ite_modEq _ _ _ (h e he)

/-- **Orientations with prescribed divergence.** An orientation with divergence `b` exists exactly
when `b` has the parity of the degrees and obeys every cut bound. -/
theorem orientation_iff [Fintype V] (A : Finset E) (b : V → ℤ) :
    (∃ f, IsOrientation A f ∧ ∀ v, div ends A f v = b v) ↔
      (∀ v, b v ≡ deg ends A v [ZMOD 2]) ∧ (∑ v, b v = 0) ∧
        ∀ S : Finset V, |∑ v ∈ S, b v| ≤ (cut ends A S).card := by
  have term : ∀ (f : E → ℤ), IsOrientation A f → ∀ (S : Finset V), ∀ e ∈ A,
      |f e * ((if (ends e).1 ∈ S then 1 else 0) - (if (ends e).2 ∈ S then 1 else 0))| =
        if e ∈ cut ends A S then 1 else 0 := by
    intro f hf S e he
    simp only [cut, mem_filter, he, true_and]
    rcases hf e he with h | h <;> rw [h] <;> by_cases h1 : (ends e).1 ∈ S <;>
      by_cases h2 : (ends e).2 ∈ S <;> simp [h1, h2]
  have count : ∀ S : Finset V, (∑ e ∈ A, if e ∈ cut ends A S then (1 : ℤ) else 0) =
      (cut ends A S).card := by
    intro S
    rw [sum_ite_mem, inter_eq_right.2 (show cut ends A S ⊆ A from filter_subset _ _)]
    simp
  constructor
  · rintro ⟨f, hf, h⟩
    refine ⟨fun v => h v ▸ div_modEq_deg ends A f hf v, ?_, fun S => ?_⟩
    · simp only [← h, sum_div_univ]
    · simp only [← h, sum_div]
      refine (abs_sum_le_sum_abs _ _).trans (le_of_eq ?_)
      rw [sum_congr rfl (term f hf S), count]
  · rintro ⟨parity, balance, cuts⟩
    refine augment ends A b 2 (fun x => x = 1 ∨ x = -1) (fun x h => by omega)
      (fun x h => by rcases h with rfl | rfl <;> decide) balance (fun f hf S out => ?_)
      (fun _ => 1) (fun _ _ => .inl rfl) (fun v => ?_)
    · have e1 : ∀ e ∈ A, f e * ((if (ends e).1 ∈ S then 1 else 0) -
          (if (ends e).2 ∈ S then 1 else 0)) = -(if e ∈ cut ends A S then 1 else 0) := by
        intro e he
        have := out e he
        unfold tail head at this
        simp only [cut, mem_filter, he, true_and]
        rcases hf e he with h | h <;> rw [h] at this ⊢ <;> by_cases h1 : (ends e).1 ∈ S <;>
          by_cases h2 : (ends e).2 ∈ S <;> simp [h1, h2] at this ⊢
      rw [sum_div, sum_congr rfl e1, sum_neg_distrib, count]
      exact (abs_le.1 (cuts S)).1
    · exact Int.ModEq.dvd ((parity v).trans
        (div_modEq_deg ends A (fun _ => 1) (fun _ _ => .inl rfl) v).symm)

/-- **Euler orientation.** A multigraph with even degrees has a balanced orientation. -/
theorem euler_orientation [Fintype V] (A : Finset E) (even : ∀ v, Even (deg ends A v)) :
    ∃ f, IsOrientation A f ∧ ∀ v, div ends A f v = 0 := by
  refine (orientation_iff ends A fun _ => 0).2 ⟨fun v => ?_, by simp, by simp⟩
  obtain ⟨m, hm⟩ := even v
  unfold Int.ModEq
  omega

/-- A nowhere-zero `3`-flow. -/
def IsThreeFlow [Fintype E] (f : E → ℤ) : Prop :=
  (∀ e, f e ≠ 0 ∧ |f e| ≤ 2) ∧ ∀ v, div ends univ f v = 0

/-- An orientation whose divergences vanish modulo three gives a nowhere-zero `3`-flow. -/
theorem threeFlow_of_modThree [Fintype V] [Fintype E] (f : E → ℤ) (h : IsOrientation univ f)
    (three : ∀ v, (3 : ℤ) ∣ div ends univ f v) : ∃ g, IsThreeFlow ends g := by
  obtain ⟨g, val, zero⟩ := augment ends univ (fun _ => 0) 3 (fun x => x ≠ 0 ∧ |x| ≤ 2)
    (fun x h => h.1) (fun x h => by
      obtain ⟨h0, h2⟩ := h
      rw [abs_le] at h2
      rcases lt_or_gt_of_ne h0 with s | s
      · rw [Int.sign_eq_neg_one_of_neg s]
        refine ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩
      · rw [Int.sign_eq_one_of_pos s]
        refine ⟨by omega, abs_le.2 ⟨by omega, by omega⟩⟩)
    (by simp) (fun g hg S out => by
      rw [sum_div, sum_const_zero]
      refine sum_nonpos fun e _ => ?_
      have := out e (mem_univ _)
      unfold tail head at this
      rcases lt_or_gt_of_ne (hg e (mem_univ _)).1 with s | s
      · rw [ite_eq_right (not_lt.2 s.le), ite_eq_right (not_lt.2 s.le)] at this
        by_cases h1 : (ends e).1 ∈ S <;> by_cases h2 : (ends e).2 ∈ S <;> simp [h1, h2] at this ⊢
        omega
      · rw [ite_eq_left s, ite_eq_left s] at this
        by_cases h1 : (ends e).1 ∈ S <;> by_cases h2 : (ends e).2 ∈ S <;> simp [h1, h2] at this ⊢
        omega)
    f (fun e _ => by rcases h e (mem_univ _) with e1 | e1 <;> rw [e1] <;> decide)
    (fun v => by simpa using three v)
  exact ⟨g, fun e => val e (mem_univ _), zero⟩

/-! ### Two routings -/

/-- Two edge-disjoint systems of paths for the pairing `{p i, q i}` of the odd vertices. A path is
an edge set with an orientation carrying one unit from `p i` to `q i`. -/
structure Routings [Fintype E] (ι : Type*) where
  p : ι → V
  q : ι → V
  inj : Function.Injective fun x : ι × Bool => if x.2 then p x.1 else q x.1
  odd : ∀ v, Odd (deg ends univ v) ↔ ∃ i, v = p i ∨ v = q i
  path : ι → Bool → Finset E
  τ : ι → Bool → E → ℤ
  unit : ∀ i c, IsOrientation (path i c) (τ i c)
  flow : ∀ i c v, div ends (path i c) (τ i c) v =
    (if p i = v then 1 else 0) - (if q i = v then 1 else 0)
  disjoint : ∀ x y : ι × Bool, x ≠ y → Disjoint (path x.1 x.2) (path y.1 y.2)

variable {ends}

section

variable [Fintype E] {ι : Type*} [Fintype ι] [DecidableEq ι] (R : Routings ends ι)

/-- The edges used by neither system. -/
def Routings.residual : Finset E := univ \ univ.biUnion fun x : ι × Bool => R.path x.1 x.2

omit [DecidableEq E] [DecidableEq ι] in
theorem Routings.pairwise : (↑(univ : Finset (ι × Bool)) : Set (ι × Bool)).PairwiseDisjoint
    fun x => R.path x.1 x.2 := fun x _ y _ h => R.disjoint x y h

omit [DecidableEq ι] in
theorem Routings.sum_split {M : Type*} [AddCommMonoid M] (g : E → M) :
    ∑ e, g e = ∑ e ∈ R.residual, g e + ∑ i, ∑ c, ∑ e ∈ R.path i c, g e := by
  rw [Routings.residual, ← sum_sdiff (subset_univ (univ.biUnion fun x : ι × Bool =>
    R.path x.1 x.2)), sum_biUnion R.pairwise, Fintype.sum_prod_type]

omit [DecidableEq E] [Fintype ι] [DecidableEq ι] in
theorem Routings.p_ne_q (i : ι) : R.p i ≠ R.q i := fun h => by
  have := R.inj (a₁ := (i, true)) (a₂ := (i, false)) h
  simp at this

omit [DecidableEq E] [DecidableEq ι] in
theorem Routings.ends_count (v : V) :
    ∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0) : ℕ) =
      if Odd (deg ends univ v) then 1 else 0 := by
  have h : ∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0) : ℕ) =
      (univ.filter fun x : ι × Bool => (if x.2 then R.p x.1 else R.q x.1) = v).card := by
    rw [card_filter, Fintype.sum_prod_type]
    refine sum_congr rfl fun i _ => ?_
    rw [Fintype.sum_bool]
    rfl
  rw [h]
  split_ifs with odd
  · obtain ⟨i, hi⟩ := (R.odd v).1 odd
    obtain ⟨x, hx⟩ : ∃ x : ι × Bool, (if x.2 then R.p x.1 else R.q x.1) = v := by
      rcases hi with rfl | rfl
      exacts [⟨(i, true), rfl⟩, ⟨(i, false), rfl⟩]
    refine card_eq_one.2 ⟨x, ?_⟩
    ext y
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    exact ⟨fun h => R.inj (h.trans hx.symm), fun h => h ▸ hx⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    rintro ⟨i, c⟩ - h
    refine odd ((R.odd v).2 ⟨i, ?_⟩)
    cases c
    exacts [.inr h.symm, .inl h.symm]

omit [DecidableEq ι] in
/-- The residual degree has the parity of the degree. -/
theorem Routings.residual_parity (v : V) : deg ends R.residual v % 2 = deg ends univ v % 2 := by
  have split : deg ends univ v =
      deg ends R.residual v + ∑ i, ∑ c, deg ends (R.path i c) v := R.sum_split _
  have even : Even (∑ i, ∑ c, deg ends (R.path i c) v) := by
    rw [even_iff_two_dvd]
    refine dvd_sum fun i _ => ?_
    rw [Fintype.sum_bool, ← even_iff_two_dvd]
    have h : ∀ c, (deg ends (R.path i c) v : ℤ) ≡
        (if R.p i = v then 1 else 0) - (if R.q i = v then 1 else 0) [ZMOD 2] := fun c =>
      R.flow i c v ▸ (div_modEq_deg ends _ _ (R.unit i c) v).symm
    have := (h true).trans (h false).symm
    unfold Int.ModEq at this
    rw [Nat.even_iff]
    omega
  rw [split, Nat.even_iff] at *
  omega

/-- **Common pairing.** Two edge-disjoint routings of the same pairing of the odd vertices give a
nowhere-zero `3`-flow, with no condition on the remaining edges. -/
theorem common_pairing [Fintype V] (R : Routings ends ι) : ∃ f, IsThreeFlow ends f := by
  classical
  -- the residual edges together with one virtual edge for each pair
  set ends' : E ⊕ ι → V × V := Sum.elim ends fun i => (R.p i, R.q i)
  set A : Finset (E ⊕ ι) := R.residual.disjSum univ
  have even : ∀ v, Even (deg ends' A v) := by
    intro v
    have h : deg ends' A v = deg ends R.residual v +
        ∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0) : ℕ) := by
      unfold deg
      rw [sum_disjSum]
      rfl
    have := R.residual_parity v
    rw [h, R.ends_count, Nat.even_iff]
    simp only [Nat.odd_iff]
    split_ifs <;> omega
  obtain ⟨θ, hθ, zero⟩ := euler_orientation ends' A even
  have virt : ∀ i, θ (.inr i) = 1 ∨ θ (.inr i) = -1 := fun i =>
    hθ _ (inr_mem_disjSum.2 (mem_univ _))
  -- each path is directed against its virtual edge
  have choose : ∀ e, ∃ z : ℤ, (e ∈ R.residual → z = θ (.inl e)) ∧
      (∀ i c, e ∈ R.path i c → z = -θ (.inr i) * R.τ i c e) ∧ (z = 1 ∨ z = -1) := by
    intro e
    by_cases h : e ∈ R.residual
    · refine ⟨θ (.inl e), fun _ => rfl, fun i c he => ?_, hθ _ (inl_mem_disjSum.2 h)⟩
      exact absurd (mem_biUnion.2 ⟨(i, c), mem_univ _, he⟩) (mem_sdiff.1 h).2
    · obtain ⟨⟨i, c⟩, -, he⟩ := mem_biUnion.1
        (not_not.1 fun n => h (mem_sdiff.2 ⟨mem_univ _, n⟩))
      refine ⟨-θ (.inr i) * R.τ i c e, fun h' => absurd h' h, fun j d hj => ?_, ?_⟩
      · have : (j, d) = (i, c) := by
          by_contra ne
          exact disjoint_left.1 (R.disjoint _ _ ne) hj he
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj this
        rfl
      · rcases virt i with a | a <;> rcases R.unit i c e he with b | b <;> simp [a, b]
  choose f res onpath unit using choose
  refine threeFlow_of_modThree ends f (fun e _ => unit e) fun v => ?_
  set t : ι → ℤ := fun i => (if R.p i = v then 1 else 0) - (if R.q i = v then 1 else 0)
  have h0 : div ends R.residual f v + ∑ i, θ (.inr i) * t i = 0 := by
    rw [← zero v]
    unfold div
    rw [sum_disjSum]
    congr 1
    exact sum_congr rfl fun e he => by
      rw [res e he]
      rfl
  have hp : ∀ i c, ∑ e ∈ R.path i c, f e * inc ends e v = -θ (.inr i) * t i := by
    intro i c
    have : ∀ e ∈ R.path i c, f e * inc ends e v = -θ (.inr i) * (R.τ i c e * inc ends e v) :=
      fun e he => by rw [onpath e i c he, mul_assoc]
    rw [sum_congr rfl this, ← mul_sum]
    exact congrArg _ (R.flow i c v)
  have total : div ends univ f v = -3 * ∑ i, θ (.inr i) * t i := by
    have : div ends univ f v = div ends R.residual f v + ∑ i, -2 * (θ (.inr i) * t i) := by
      unfold div
      rw [R.sum_split]
      congr 1
      exact sum_congr rfl fun i _ => by
        rw [Fintype.sum_bool, hp, hp]
        ring
    rw [this, ← mul_sum]
    linear_combination h0
  rw [total]
  exact ⟨-∑ i, θ (.inr i) * t i, by ring⟩

omit [DecidableEq ι] in
/-- **Aligned completion.** For a choice `s` of terminal signs, the residual edges supply a third
unit of divergence at each terminal exactly when every cut bound holds. -/
theorem aligned_iff [Fintype V] (R : Routings ends ι) (s : ι → ℤ) (hs : ∀ i, s i = 1 ∨ s i = -1) :
    let b := fun v => ∑ i, s i * ((if R.p i = v then 1 else 0) - (if R.q i = v then 1 else 0))
    (∃ f, IsOrientation R.residual f ∧ ∀ v, div ends R.residual f v = b v) ↔
      ∀ S : Finset V, |∑ v ∈ S, b v| ≤ (cut ends R.residual S).card := by
  intro b
  have parity : ∀ v, b v ≡ deg ends R.residual v [ZMOD 2] := by
    intro v
    have h : b v ≡ ∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0)) [ZMOD 2] :=
      Int.ModEq.sum fun i _ => ite_sub_ite_modEq _ _ _ (hs i)
    have count := R.ends_count v
    have res := R.residual_parity v
    have cast : (∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0) : ℤ)) =
        ((∑ i, ((if R.p i = v then 1 else 0) + (if R.q i = v then 1 else 0) : ℕ) : ℕ) : ℤ) := by
      push_cast
      rfl
    rw [cast, count] at h
    unfold Int.ModEq at h ⊢
    simp only [Nat.odd_iff] at h
    split_ifs at h <;> omega
  have balance : ∑ v, b v = 0 := by
    simp only [b]
    rw [sum_comm]
    refine sum_eq_zero fun i _ => ?_
    rw [← mul_sum, sum_sub_distrib, sum_ite_eq, sum_ite_eq]
    simp
  rw [orientation_iff]
  exact ⟨fun h => h.2.2, fun h => ⟨parity, balance, h⟩⟩

omit [DecidableEq ι] in
/-- **Girth obstruction.** If every nonempty edge set with even degrees has at least `g` edges,
two routings of one pairing need `g` times the number of odd vertices to be at most twice the
number of edges. -/
theorem girth_bound [Fintype V] (R : Routings ends ι) (g : ℕ)
    (girth : ∀ A : Finset E, A.Nonempty → (∀ v, Even (deg ends A v)) → g ≤ A.card) :
    g * (univ.filter fun v => Odd (deg ends univ v)).card ≤ 2 * Fintype.card E := by
  have each : ∀ i, g ≤ ∑ c, (R.path i c).card := by
    intro i
    have dis : Disjoint (R.path i true) (R.path i false) :=
      R.disjoint (i, true) (i, false) (by simp)
    have card : (R.path i true ∪ R.path i false).card = ∑ c, (R.path i c).card := by
      rw [card_union_of_disjoint dis, Fintype.sum_bool]
    rw [← card]
    refine girth _ ?_ fun v => ?_
    · refine nonempty_of_ne_empty fun h => ?_
      have := R.flow i true (R.p i)
      rw [(union_eq_empty.1 h).1] at this
      simp [div, (R.p_ne_q i).symm] at this
    · have h : ∀ c, (deg ends (R.path i c) v : ℤ) ≡
          (if R.p i = v then 1 else 0) - (if R.q i = v then 1 else 0) [ZMOD 2] := fun c =>
        R.flow i c v ▸ (div_modEq_deg ends _ _ (R.unit i c) v).symm
      have := (h true).trans (h false).symm
      have split : deg ends (R.path i true ∪ R.path i false) v =
          deg ends (R.path i true) v + deg ends (R.path i false) v := sum_union dis
      unfold Int.ModEq at this
      rw [split, Nat.even_iff]
      omega
  have odd : (univ.filter fun v => Odd (deg ends univ v)).card = Fintype.card ι * 2 := by
    have : (univ.filter fun v => Odd (deg ends univ v)) =
        univ.image fun x : ι × Bool => if x.2 then R.p x.1 else R.q x.1 := by
      ext v
      simp only [mem_filter, mem_univ, true_and, mem_image, R.odd]
      constructor
      · rintro ⟨i, rfl | rfl⟩
        exacts [⟨(i, true), rfl⟩, ⟨(i, false), rfl⟩]
      · rintro ⟨⟨i, c⟩, rfl⟩
        exact ⟨i, by cases c <;> simp⟩
    rw [this, card_image_of_injective _ R.inj, card_univ, Fintype.card_prod, Fintype.card_bool]
  have total : ∑ i, ∑ c, (R.path i c).card ≤ Fintype.card E := by
    have := R.sum_split (fun _ => 1)
    simp only [← card_eq_sum_ones] at this
    rw [card_univ] at this
    omega
  have sum : Fintype.card ι * g ≤ Fintype.card E := by
    refine le_trans ?_ total
    simpa using card_nsmul_le_sum univ (fun i => ∑ c, (R.path i c).card) g fun i _ => each i
  rw [odd]
  linarith

end

/-! ### Paths of load two in a forest -/

/-- **Load-two routing in a forest.** Paths for matched pairs, running inside a forest in which
each edge lies on at most two of them, can be directed so that two paths sharing an edge cross it in
opposite directions. The forest is given by the property that every edge is the only one leaving
some vertex set. -/
theorem forest_load_two [Fintype V] [Fintype E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (F : Finset E) (forest : ∀ e ∈ F, ∃ S : Finset V, cut ends F S = {e})
    (p q : ι → V)
    (path : ι → Finset E) (sub : ∀ i, path i ⊆ F) (τ : ι → E → ℤ)
    (unit : ∀ i, IsOrientation (path i) (τ i))
    (flow : ∀ i v, div ends (path i) (τ i) v =
      (if p i = v then 1 else 0) - (if q i = v then 1 else 0))
    (load : ∀ e, (univ.filter fun i => e ∈ path i).card ≤ 2) :
    ∃ ε : ι → ℤ, (∀ i, ε i = 1 ∨ ε i = -1) ∧ ∀ i j, i ≠ j → ∀ e, e ∈ path i → e ∈ path j →
      ε i * τ i e = -(ε j * τ j e) := by
  classical
  -- virtual edges together with the forest edges used by exactly one path
  set once := F.filter fun e => (univ.filter fun i => e ∈ path i).card = 1
  set ends' : E ⊕ ι → V × V := Sum.elim ends fun i => (p i, q i)
  set A : Finset (E ⊕ ι) := once.disjSum univ
  have even : ∀ v, Even (deg ends' A v) := by
    intro v
    have h : deg ends' A v = deg ends once v +
        ∑ i, ((if p i = v then 1 else 0) + (if q i = v then 1 else 0) : ℕ) := by
      unfold deg
      rw [sum_disjSum]
      rfl
    have each : ∀ i, (deg ends (path i) v : ℤ) ≡
        ((if p i = v then 1 else 0) + (if q i = v then 1 else 0) : ℕ) [ZMOD 2] := by
      intro i
      refine (flow i v ▸ (div_modEq_deg ends _ _ (unit i) v).symm).trans ?_
      push_cast
      unfold Int.ModEq
      split_ifs <;> omega
    have swap : ∑ i, deg ends (path i) v = ∑ e ∈ F, (univ.filter fun i => e ∈ path i).card *
        ((if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0)) := by
      have inner : ∀ i, deg ends (path i) v = ∑ e ∈ F, if e ∈ path i then
          (if (ends e).1 = v then 1 else 0) + (if (ends e).2 = v then 1 else 0) else 0 := by
        intro i
        rw [sum_ite_mem, inter_eq_right.2 (sub i)]
        rfl
      simp only [inner]
      rw [sum_comm]
      refine sum_congr rfl fun e _ => ?_
      rw [sum_ite, sum_const_zero, add_zero, sum_const, smul_eq_mul]
    have same : (∑ i, deg ends (path i) v) % 2 = deg ends once v % 2 := by
      rw [swap]
      unfold deg
      rw [sum_filter, sum_nat_mod]
      conv_rhs => rw [sum_nat_mod]
      refine congrArg (· % 2) (sum_congr rfl fun e _ => ?_)
      have := load e
      rcases Nat.le_succ_iff.1 this with h | h
      · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h with h | h <;> simp [h]
      · simp [h, Nat.mul_mod_right]
    have both : ((∑ i, deg ends (path i) v : ℕ) : ℤ) ≡
        ((∑ i, ((if p i = v then 1 else 0) + (if q i = v then 1 else 0) : ℕ) : ℕ) : ℤ)
          [ZMOD 2] := by
      rw [Nat.cast_sum, Nat.cast_sum]
      exact Int.ModEq.sum fun i _ => each i
    unfold Int.ModEq at both
    rw [h, Nat.even_iff]
    omega
  obtain ⟨θ, hθ, zero⟩ := euler_orientation ends' A even
  have virt : ∀ i, θ (.inr i) = 1 ∨ θ (.inr i) = -1 := fun i =>
    hθ _ (inr_mem_disjSum.2 (mem_univ _))
  refine ⟨fun i => -θ (.inr i), fun i => by rcases virt i with h | h <;> simp [h],
    fun i j ij e ei ej => ?_⟩
  have eF := sub i ei
  obtain ⟨S, hS⟩ := forest e eF
  set d : ℤ := (if (ends e).1 ∈ S then 1 else 0) - (if (ends e).2 ∈ S then 1 else 0) with hd
  -- only `e` crosses `S` inside the forest
  have only : ∀ B ⊆ F, ∀ f : E → ℤ, ∑ v ∈ S, div ends B f v = if e ∈ B then f e * d else 0 := by
    intro B BF f
    rw [sum_div]
    have : ∀ x ∈ B, f x * ((if (ends x).1 ∈ S then 1 else 0) -
        (if (ends x).2 ∈ S then 1 else 0)) = if x = e then f e * d else 0 := by
      intro x hx
      by_cases h : x = e
      · subst h
        rw [ite_eq_left rfl]
      · have same : (ends x).1 ∈ S ↔ (ends x).2 ∈ S := by
          by_contra hc
          have : x ∈ cut ends F S := mem_filter.2 ⟨BF hx, hc⟩
          rw [hS, mem_singleton] at this
          exact h this
        rw [ite_eq_right h]
        simp [same]
    rw [sum_congr rfl this, sum_ite_eq']
  have dne : d ≠ 0 := by
    have : e ∈ cut ends F S := by rw [hS]; exact mem_singleton_self _
    have := (mem_filter.1 this).2
    rw [hd]
    by_cases h1 : (ends e).1 ∈ S <;> by_cases h2 : (ends e).2 ∈ S <;> simp [h1, h2] at this ⊢
  set t : ι → ℤ := fun k => ∑ v ∈ S, ((if p k = v then 1 else 0) - (if q k = v then 1 else 0))
  have through : ∀ k, (if e ∈ path k then τ k e * d else 0) = t k := by
    intro k
    rw [← only _ (sub k)]
    exact sum_congr rfl fun v _ => flow k v
  have two : (univ.filter fun k => e ∈ path k) = {i, j} := by
    refine (eq_of_subset_of_card_le (fun k hk => ?_) ?_).symm
    · rcases mem_insert.1 hk with rfl | hk
      · exact mem_filter.2 ⟨mem_univ _, ei⟩
      · rw [mem_singleton.1 hk]
        exact mem_filter.2 ⟨mem_univ _, ej⟩
    · rw [card_pair ij]
      exact load e
  have noonce : e ∉ once := fun h => by
    have := (mem_filter.1 h).2
    rw [two, card_pair ij] at this
    omega
  -- conservation of the balanced orientation across `S`
  have cons : θ (.inr i) * t i + θ (.inr j) * t j = 0 := by
    have total : ∑ v ∈ S, div ends' A θ v = 0 := sum_eq_zero fun v _ => zero v
    have split : ∀ v, div ends' A θ v = div ends once (fun x => θ (.inl x)) v +
        ∑ k, θ (.inr k) * ((if p k = v then 1 else 0) - (if q k = v then 1 else 0)) := by
      intro v
      unfold div
      rw [sum_disjSum]
      rfl
    simp only [split, sum_add_distrib] at total
    rw [only once (filter_subset _ _), ite_eq_right noonce, zero_add, sum_comm] at total
    simp only [← mul_sum] at total
    have rest : ∑ k, θ (.inr k) * t k = ∑ k ∈ {i, j}, θ (.inr k) * t k := by
      refine (sum_subset (subset_univ _) fun k _ hk => ?_).symm
      have : e ∉ path k := fun h => hk (two ▸ mem_filter.2 ⟨mem_univ _, h⟩)
      rw [← through k, ite_eq_right this, mul_zero]
    rw [rest, sum_pair ij] at total
    exact total
  rw [← through i, ← through j, ite_eq_left ei, ite_eq_left ej] at cons
  have : (θ (.inr i) * τ i e + θ (.inr j) * τ j e) * d = 0 := by linear_combination cons
  have := (mul_eq_zero.1 this).resolve_right dne
  linear_combination -this

end ThreeFlowRoutings
