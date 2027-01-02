import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Combinatorics.SimpleGraph.Walk.Maps
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Local search with a bounded radius

Balls in a graph, averages over shared choices, and a general local search. A state assigns a value
to every index. A move at an index changes the state in a ball about it, keeps the local constraints
and raises a potential that is a sum of local terms. The moves at indices of one color are made at
once. After a random number of steps with random colors, few indices still have a move. The state at
an index depends only on the data in a ball of bounded radius.
-/

namespace StrongColorability

open Finset
open scoped Classical
noncomputable section

/-! ### Balls -/

section Ball
variable {ι : Type}

/-- The indices that can be reached by at most `r` steps in `P`. -/
def ball (P : SimpleGraph ι) (r : ℕ) (i : ι) : Set ι := {j | ∃ p : P.Walk i j, p.length ≤ r}

variable {P Q : SimpleGraph ι} {r t : ℕ} {i j k : ι}

lemma self_mem_ball : i ∈ ball P r i := ⟨.nil, Nat.zero_le _⟩

lemma ball_mono (h : P ≤ Q) (hr : r ≤ t) : ball P r i ⊆ ball Q t i := by
  rintro j ⟨p, hp⟩
  exact ⟨p.mapLe h, by simpa using hp.trans hr⟩

lemma ball_symm (h : j ∈ ball P r i) : i ∈ ball P r j := by
  obtain ⟨p, hp⟩ := h
  exact ⟨p.reverse, by simpa using hp⟩

lemma ball_trans (h : j ∈ ball P r i) (h' : k ∈ ball P t j) : k ∈ ball P (r + t) i := by
  obtain ⟨p, hp⟩ := h
  obtain ⟨q, hq⟩ := h'
  exact ⟨p.append q, by rw [SimpleGraph.Walk.length_append]; omega⟩

lemma adj_mem_ball (h : P.Adj i j) (hr : 1 ≤ r) : j ∈ ball P r i := ⟨h.toWalk, by simpa using hr⟩

lemma mem_ball_zero : j ∈ ball P 0 i ↔ j = i := by
  constructor
  · rintro ⟨p, hp⟩
    exact (SimpleGraph.Walk.eq_of_length_eq_zero (Nat.le_zero.1 hp)).symm
  · rintro rfl; exact self_mem_ball

lemma mem_ball_succ : j ∈ ball P (r + 1) i ↔ j = i ∨ ∃ k, P.Adj i k ∧ j ∈ ball P r k := by
  constructor
  · rintro ⟨p, hp⟩
    cases p with
    | nil => exact .inl rfl
    | cons h p => exact .inr ⟨_, h, p, by simpa using hp⟩
  · rintro (rfl | ⟨k, h, p, hp⟩)
    · exact self_mem_ball
    · exact ⟨.cons h p, by simpa using hp⟩

lemma ball_eq_self (h : ∀ k, ¬ P.Adj i k) (hj : j ∈ ball P r i) : j = i := by
  cases r with
  | zero => exact mem_ball_zero.1 hj
  | succ r =>
    rcases mem_ball_succ.1 hj with h' | ⟨k, hk, -⟩
    · exact h'
    · exact absurd hk (h k)

/-- The ball of radius `r` is determined by the edges in the ball of radius `r` about its center. -/
lemma ball_congr {P' : SimpleGraph ι} (hP' : P' ≤ Q)
    (h : ∀ j ∈ ball Q r i, P.Adj j = P'.Adj j) : ball P r i = ball P' r i := by
  induction r generalizing i with
  | zero => ext j; rw [mem_ball_zero, mem_ball_zero]
  | succ r ih =>
    have h0 := h i self_mem_ball
    ext j
    rw [mem_ball_succ, mem_ball_succ, h0]
    refine or_congr Iff.rfl (exists_congr fun k => and_congr_right fun hk => ?_)
    rw [ih fun l hl => h l ?_]
    exact mem_ball_succ.2 (.inr ⟨k, hP' hk, hl⟩)

variable [Fintype ι]

/-- The ball as a finite set. -/
def ballF (P : SimpleGraph ι) (r : ℕ) (i : ι) : Finset ι := univ.filter (· ∈ ball P r i)

lemma mem_ballF : j ∈ ballF P r i ↔ j ∈ ball P r i := by simp [ballF]

lemma card_ballF_le (D : ℕ) (h : ∀ i, (univ.filter (P.Adj i)).card ≤ D) (r : ℕ) (i : ι) :
    (ballF P r i).card ≤ (D + 1) ^ r := by
  induction r generalizing i with
  | zero =>
    rw [pow_zero, card_le_one]
    intro a ha b hb
    rw [mem_ballF, mem_ball_zero] at ha hb
    rw [ha, hb]
  | succ r ih =>
    have sub : ballF P (r + 1) i ⊆ insert i ((univ.filter (P.Adj i)).biUnion (ballF P r)) := by
      intro j hj
      rw [mem_ballF, mem_ball_succ] at hj
      rw [mem_insert, mem_biUnion]
      refine hj.imp id ?_
      rintro ⟨k, hk, hj⟩
      exact ⟨k, by simpa using hk, mem_ballF.2 hj⟩
    refine (card_le_card sub).trans ((card_insert_le _ _).trans ?_)
    have h1 : ((univ.filter (P.Adj i)).biUnion (ballF P r)).card ≤ D * (D + 1) ^ r :=
      (card_biUnion_le_card_mul _ _ _ fun k _ => ih k).trans (Nat.mul_le_mul_right _ (h i))
    have h2 : 1 ≤ (D + 1) ^ r := Nat.one_le_pow _ _ (Nat.succ_pos _)
    rw [pow_succ]
    nlinarith

end Ball

/-! ### Averages over shared choices -/

section Average
variable {T U : Type} [Fintype T] [Fintype U]

/-- The average of a function on a finite type. -/
def av (f : T → ℝ) : ℝ := (∑ t, f t) / Fintype.card T

lemma av_mono {f g : T → ℝ} (h : ∀ t, f t ≤ g t) : av f ≤ av g :=
  div_le_div_of_nonneg_right (sum_le_sum fun t _ => h t) (Nat.cast_nonneg _)

lemma av_add (f g : T → ℝ) : av (fun t => f t + g t) = av f + av g := by
  simp only [av, sum_add_distrib, add_div]

lemma av_sub (f g : T → ℝ) : av (fun t => f t - g t) = av f - av g := by
  simp only [av, sum_sub_distrib, sub_div]

lemma av_mul (c : ℝ) (f : T → ℝ) : av (fun t => c * f t) = c * av f := by
  simp only [av, ← mul_sum, mul_div_assoc]

lemma av_const [Nonempty T] (c : ℝ) : av (fun _ : T => c) = c := by
  have : (Fintype.card T : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp only [av, sum_const, card_univ, nsmul_eq_mul]
  field_simp

lemma av_nonneg {f : T → ℝ} (h : ∀ t, 0 ≤ f t) : 0 ≤ av f :=
  div_nonneg (sum_nonneg fun t _ => h t) (Nat.cast_nonneg _)

lemma av_sum {κ : Type*} (S : Finset κ) (f : κ → T → ℝ) :
    av (fun t => ∑ k ∈ S, f k t) = ∑ k ∈ S, av (f k) := by
  simp only [av, sum_comm (s := univ), sum_div]

lemma av_prod (f : T × U → ℝ) : av f = av fun t => av fun u => f (t, u) := by
  simp only [av, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div, mul_comm]

lemma av_prod' (f : T × U → ℝ) : av f = av fun u => av fun t => f (t, u) := by
  simp only [av, Fintype.sum_prod_type_right, Fintype.card_prod, Nat.cast_mul, ← sum_div]
  rw [div_div]

/-- Sequences of `n` shared choices. -/
def Sq (T : Type) : ℕ → Type
  | 0 => Unit
  | n + 1 => T × Sq T n

instance instFintypeSq : ∀ n, Fintype (Sq T n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => letI := instFintypeSq n; inferInstanceAs (Fintype (T × Sq T n))

instance instNonemptySq [Nonempty T] : ∀ n, Nonempty (Sq T n)
  | 0 => inferInstanceAs (Nonempty Unit)
  | n + 1 => letI := instNonemptySq n; inferInstanceAs (Nonempty (T × Sq T n))

lemma av_sq_succ {n : ℕ} (f : Sq T (n + 1) → ℝ) :
    av f = av fun t => av fun u : Sq T n => f (t, u) := av_prod (U := Sq T n) f

end Average

/-! ### The search -/

/-- The data of a local search: a graph, the places where a move may start, the constraints, the
terms of the potential and a coloring of the indices. -/
structure Opt (ι σ C : Type) where
  P : SimpleGraph ι
  anc : ι → Prop
  ok : ι → (ι → σ) → Prop
  pot : ι → (ι → σ) → ℤ
  col : ι → C

namespace Opt
variable {ι σ C : Type} [Fintype ι]

/-- Two sets of data agree at an index. -/
def Same (D D' : Opt ι σ C) (j : ι) : Prop :=
  D.P.Adj j = D'.P.Adj j ∧ D.anc j = D'.anc j ∧ D.ok j = D'.ok j ∧ D.pot j = D'.pot j ∧
    D.col j = D'.col j

/-- Constraints and potential terms read the state within distance one. -/
def Reads (D : Opt ι σ C) : Prop :=
  ∀ i S S', (∀ j ∈ ball D.P 1 i, S j = S' j) → (D.ok i S ↔ D.ok i S') ∧ D.pot i S = D.pot i S'

/-- Replace a state within distance two of `v`. -/
def patch (D : Opt ι σ C) (v : ι) (p S : ι → σ) : ι → σ :=
  fun j => if j ∈ ball D.P 2 v then p j else S j

/-- A move at `v`. -/
def Move (D : Opt ι σ C) (S : ι → σ) (v : ι) (p : ι → σ) : Prop :=
  D.anc v ∧ (∀ i ∈ ballF D.P 3 v, D.ok i (D.patch v p S)) ∧
    ∑ i ∈ ballF D.P 3 v, D.pot i S < ∑ i ∈ ballF D.P 3 v, D.pot i (D.patch v p S)

/-- The indices that have a move. -/
def enabled (D : Opt ι σ C) (S : ι → σ) : Finset ι := univ.filter fun v => ∃ p, D.Move S v p

lemma mem_enabled {D : Opt ι σ C} {S : ι → σ} {v : ι} :
    v ∈ D.enabled S ↔ ∃ p, D.Move S v p := by simp [enabled]

/-- The move chosen at `v`, if there is one. -/
def choice (D : Opt ι σ C) (S : ι → σ) (v : ι) : Option (ι → σ) :=
  if h : ∃ p, D.Move S v p then some h.choose else none

/-- A new value at `i` from a chosen move at an index of color `q`. -/
def New (D : Opt ι σ C) (S : ι → σ) (q : C) (i : ι) (z : σ) : Prop :=
  ∃ v p, D.col v = q ∧ i ∈ ball D.P 2 v ∧ D.choice S v = some p ∧ z = p i

/-- Make the chosen moves at all indices of color `q`. -/
def step (D : Opt ι σ C) (S : ι → σ) (q : C) : ι → σ :=
  fun i => if h : ∃ z, D.New S q i z then h.choose else S i

/-- The state after some of the steps. -/
def run (D : Opt ι σ C) : ∀ {n : ℕ}, (ι → σ) → Sq C n → ℕ → (ι → σ)
  | 0, S, _, _ => S
  | _ + 1, S, _, 0 => S
  | _ + 1, S, q, t + 1 => run D (D.step S q.1) q.2 t

variable {D D' : Opt ι σ C} {S S' : ι → σ} {Q : SimpleGraph ι} {i v : ι} {q : C}

omit [Fintype ι] in
lemma patch_apply_of_eq (hB : ball D.P 2 v = ball D'.P 2 v) {p : ι → σ} {j : ι}
    (h : S j = S' j) : D.patch v p S j = D'.patch v p S' j := by
  simp only [patch, hB, h]

lemma move_congr (hr : D'.Reads) (hP' : D'.P ≤ Q)
    (hD : ∀ j ∈ ball Q 3 v, D.Same D' j) (hS : ∀ j ∈ ball Q 4 v, S j = S' j) :
    D.Move S v = D'.Move S' v := by
  have b2 : ball D.P 2 v = ball D'.P 2 v :=
    ball_congr hP' fun j hj => (hD j (ball_mono le_rfl (by norm_num) hj)).1
  have b3 : ballF D.P 3 v = ballF D'.P 3 v := by
    unfold ballF
    rw [ball_congr hP' fun j hj => (hD j hj).1]
  have near : ∀ i ∈ ballF D'.P 3 v, ∀ j ∈ ball D'.P 1 i, S j = S' j := fun i hi j hj =>
    hS j (ball_mono hP' le_rfl (ball_trans (mem_ballF.1 hi) hj))
  have loc : ∀ i ∈ ballF D'.P 3 v, D.Same D' i := fun i hi =>
    hD i (ball_mono hP' le_rfl (mem_ballF.1 hi))
  funext p
  have e1 : ∀ i ∈ ballF D'.P 3 v, D.ok i (D.patch v p S) ↔ D'.ok i (D'.patch v p S') := by
    intro i hi
    rw [(loc i hi).2.2.1]
    exact (hr i _ _ fun j hj => patch_apply_of_eq b2 (near i hi j hj)).1
  have e2 : ∑ i ∈ ballF D'.P 3 v, D.pot i S = ∑ i ∈ ballF D'.P 3 v, D'.pot i S' :=
    sum_congr rfl fun i hi => by
      rw [(loc i hi).2.2.2.1]
      exact (hr i _ _ (near i hi)).2
  have e3 : ∑ i ∈ ballF D'.P 3 v, D.pot i (D.patch v p S) =
      ∑ i ∈ ballF D'.P 3 v, D'.pot i (D'.patch v p S') :=
    sum_congr rfl fun i hi => by
      rw [(loc i hi).2.2.2.1]
      exact (hr i _ _ fun j hj => patch_apply_of_eq b2 (near i hi j hj)).2
  unfold Move
  rw [b3, e2, e3, (hD v self_mem_ball).2.1, forall₂_congr e1]

lemma choice_congr (h : D.Move S v = D'.Move S' v) : D.choice S v = D'.choice S' v := by
  unfold choice
  rw [h]

/-- One step reads a ball of radius six. -/
lemma step_congr (hr : D'.Reads) (hP : D.P ≤ Q) (hP' : D'.P ≤ Q)
    (hD : ∀ j ∈ ball Q 6 i, D.Same D' j) (hS : ∀ j ∈ ball Q 6 i, S j = S' j) :
    D.step S q i = D'.step S' q i := by
  have far : ∀ v ∈ ball Q 2 i, D.col v = D'.col v ∧ D.choice S v = D'.choice S' v ∧
      (i ∈ ball D.P 2 v ↔ i ∈ ball D'.P 2 v) := by
    intro v hv
    have sub : ∀ {r}, r ≤ 4 → ∀ j ∈ ball Q r v, j ∈ ball Q 6 i := fun hr j hj =>
      ball_mono le_rfl (by omega) (ball_trans hv hj)
    refine ⟨(hD v (sub (Nat.zero_le _) v self_mem_ball)).2.2.2.2,
      choice_congr (move_congr hr hP' (fun j hj => hD j (sub (by norm_num) j hj))
        fun j hj => hS j (sub le_rfl j hj)), ?_⟩
    rw [ball_congr hP' fun j hj => (hD j (sub (by norm_num) j hj)).1]
  have e : D.New S q i = D'.New S' q i := by
    funext z
    refine propext (exists_congr fun v => exists_congr fun p => ?_)
    constructor
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨a, b, c⟩ := far v (ball_symm (ball_mono hP le_rfl h2))
      exact ⟨a ▸ h1, c.1 h2, b ▸ h3, h4⟩
    · rintro ⟨h1, h2, h3, h4⟩
      obtain ⟨a, b, c⟩ := far v (ball_symm (ball_mono hP' le_rfl h2))
      exact ⟨a ▸ h1, c.2 h2, b ▸ h3, h4⟩
  unfold step
  rw [e, hS i self_mem_ball]

/-- The whole search reads a ball whose radius depends only on the number of steps. -/
theorem run_congr (hr : D'.Reads) (hP : D.P ≤ Q) (hP' : D'.P ≤ Q) {n : ℕ} (q : Sq C n) (t : ℕ)
    (hD : ∀ j ∈ ball Q (6 * n) i, D.Same D' j) (hS : ∀ j ∈ ball Q (6 * n) i, S j = S' j) :
    D.run S q t i = D'.run S' q t i := by
  induction n generalizing S S' t with
  | zero => exact hS i self_mem_ball
  | succ n ih =>
    cases t with
    | zero => exact hS i self_mem_ball
    | succ t =>
      refine ih q.2 t (fun j hj => hD j (ball_mono le_rfl (by omega) hj)) fun j hj => ?_
      have sub : ∀ k ∈ ball Q 6 j, k ∈ ball Q (6 * (n + 1)) i := fun k hk =>
        ball_mono le_rfl (by omega) (ball_trans hj hk)
      exact step_congr hr hP hP' (fun k hk => hD k (sub k hk)) fun k hk => hS k (sub k hk)

/-- Equal colors are far apart. -/
def Apart (D : Opt ι σ C) : Prop :=
  ∀ u v, D.col u = D.col v → v ∈ ball D.P 6 u → u = v

lemma move_of_choice {p : ι → σ} (h : D.choice S v = some p) : D.Move S v p := by
  unfold choice at h
  split_ifs at h with h'
  rw [← Option.some.inj h]
  exact h'.choose_spec

lemma exists_choice (h : v ∈ D.enabled S) : ∃ p, D.choice S v = some p :=
  ⟨_, dite_eq_left (mem_filter.1 h).2⟩

/-- Near a chosen move, a step is the patch of this move. -/
lemma step_eq_patch (ha : D.Apart) {p : ι → σ} (hq : D.col v = q) (hp : D.choice S v = some p)
    (hi : i ∈ ball D.P 3 v) {j : ι} (hj : j ∈ ball D.P 1 i) :
    D.step S q j = D.patch v p S j := by
  have uniq : ∀ v', D.col v' = q → j ∈ ball D.P 2 v' → v = v' := fun v' h h' =>
    ha v v' (hq.trans h.symm) (ball_trans (ball_trans hi hj) (ball_symm h'))
  unfold step patch
  by_cases hB : j ∈ ball D.P 2 v
  · have h : ∃ z, D.New S q j z := ⟨_, v, p, hq, hB, hp, rfl⟩
    rw [dite_eq_left h, ite_eq_left hB]
    obtain ⟨v', p', h1, h2, h3, h4⟩ := h.choose_spec
    obtain rfl := uniq v' h1 h2
    rw [hp] at h3
    rw [h4, Option.some.inj h3]
  · rw [ite_eq_right hB, dite_eq_right]
    rintro ⟨z, v', p', h1, h2, -⟩
    obtain rfl := uniq v' h1 h2
    exact hB h2

lemma step_eq_self (h : ∀ v, D.col v = q → v ∈ D.enabled S → i ∉ ball D.P 3 v)
    {j : ι} (hj : j ∈ ball D.P 1 i) : D.step S q j = S j := by
  unfold step
  rw [dite_eq_right]
  rintro ⟨z, v, p, h1, h2, h3, -⟩
  refine h v h1 (mem_filter.2 ⟨mem_univ _, p, move_of_choice h3⟩) ?_
  exact ball_trans h2 (ball_symm hj)

/-- A step keeps the constraints, and every move made raises the potential. -/
lemma step_good (ha : D.Apart) (hr : D.Reads) (hS : ∀ i, D.ok i S) (q : C) :
    (∀ i, D.ok i (D.step S q)) ∧
      ((D.enabled S).filter (D.col · = q)).card ≤
        ∑ i, D.pot i (D.step S q) - ∑ i, D.pot i S := by
  set M := (D.enabled S).filter (D.col · = q) with hM
  have hc : ∀ v : ι, ∃ p, v ∈ M → D.choice S v = some p := fun v => by
    by_cases h : v ∈ M
    · obtain ⟨p, hp⟩ := exists_choice (mem_filter.1 h).1
      exact ⟨p, fun _ => hp⟩
    · exact ⟨S, fun h' => absurd h' h⟩
  choose p hp using hc
  have near : ∀ v ∈ M, ∀ i ∈ ballF D.P 3 v, (D.ok i (D.step S q) ↔ D.ok i (D.patch v (p v) S)) ∧
      D.pot i (D.step S q) = D.pot i (D.patch v (p v) S) := fun v hv i hi =>
    hr i _ _ fun j hj => step_eq_patch ha (mem_filter.1 hv).2 (hp v hv) (mem_ballF.1 hi) hj
  have off : ∀ i, (∀ v ∈ M, i ∉ ballF D.P 3 v) → (D.ok i (D.step S q) ↔ D.ok i S) ∧
      D.pot i (D.step S q) = D.pot i S := fun i hi =>
    hr i _ _ fun j hj => step_eq_self (fun v h h' h'' =>
      hi v (mem_filter.2 ⟨h', h⟩) (mem_ballF.2 h'')) hj
  constructor
  · intro i
    by_cases h : ∃ v ∈ M, i ∈ ballF D.P 3 v
    · obtain ⟨v, hv, hi⟩ := h
      exact (near v hv i hi).1.2 ((move_of_choice (hp v hv)).2.1 i hi)
    · push Not at h
      exact (off i h).1.2 (hS i)
  · let g : ι → ι → ℤ := fun v i =>
      if i ∈ ballF D.P 3 v then D.pot i (D.patch v (p v) S) - D.pot i S else 0
    have e : ∀ i, D.pot i (D.step S q) - D.pot i S = ∑ v ∈ M, g v i := by
      intro i
      by_cases h : ∃ v ∈ M, i ∈ ballF D.P 3 v
      · obtain ⟨v, hv, hi⟩ := h
        rw [sum_eq_single_of_mem v hv]
        · simp only [g, ite_eq_left hi, (near v hv i hi).2]
        · intro u hu hne
          refine ite_eq_right fun hiu => hne (ha u v ?_ ?_)
          · rw [(mem_filter.1 hu).2, (mem_filter.1 hv).2]
          · exact ball_trans (mem_ballF.1 hiu) (ball_symm (mem_ballF.1 hi))
      · push Not at h
        rw [(off i h).2, sub_self, sum_eq_zero]
        exact fun v hv => ite_eq_right (h v hv)
    rw [← sum_sub_distrib, sum_congr rfl fun i _ => e i, sum_comm, card_eq_sum_ones, Nat.cast_sum]
    refine sum_le_sum fun v hv => ?_
    have := (move_of_choice (hp v hv)).2.2
    simp only [g]
    rw [← sum_filter, filter_mem_eq_inter, univ_inter, sum_sub_distrib]
    push_cast
    omega

lemma run_ok (ha : D.Apart) (hr : D.Reads) {n : ℕ} (q : Sq C n) (t : ℕ) (hS : ∀ i, D.ok i S) :
    ∀ i, D.ok i (D.run S q t) := by
  induction n generalizing S t with
  | zero => exact hS
  | succ n ih =>
    cases t with
    | zero => exact hS
    | succ t => exact ih q.2 t (step_good ha hr hS q.1).1

variable [Fintype C] [Nonempty C]

lemma run_sum (ha : D.Apart) (hr : D.Reads) {hi : ℝ}
    (bd : ∀ S, (∀ i, D.ok i S) → ((∑ i, D.pot i S : ℤ) : ℝ) ≤ hi) (n : ℕ)
    (hS : ∀ i, D.ok i S) :
    av (fun q : Sq C n => ∑ t ∈ range n, ((D.enabled (D.run S q t)).card : ℝ)) ≤
      Fintype.card C * (hi - (∑ i, D.pot i S : ℤ)) := by
  have hC : (0 : ℝ) < Fintype.card C := Nat.cast_pos.2 Fintype.card_pos
  induction n generalizing S with
  | zero =>
    simp only [range_zero, sum_empty, av_const]
    exact mul_nonneg hC.le (sub_nonneg.2 (bd S hS))
  | succ n ih =>
    rw [av_sq_succ]
    have e : ∀ (c : C) (u : Sq C n), ∑ t ∈ range (n + 1),
        ((D.enabled (D.run S (n := n + 1) (c, u) t)).card : ℝ) =
        (∑ t ∈ range n, ((D.enabled (D.run (D.step S c) u t)).card : ℝ)) + (D.enabled S).card :=
      fun c u => sum_range_succ' _ _
    simp only [e, av_add, av_const]
    have h1 : av (fun c : C => av fun u : Sq C n =>
        ∑ t ∈ range n, ((D.enabled (D.run (D.step S c) u t)).card : ℝ)) ≤
        av fun c : C => Fintype.card C * (hi - (∑ i, D.pot i (D.step S c) : ℤ)) :=
      av_mono fun c => ih (step_good ha hr hS c).1
    have h2 : ∑ c : C, (((D.enabled S).filter (D.col · = c)).card : ℝ) = (D.enabled S).card := by
      rw [← Nat.cast_sum, card_eq_sum_card_fiberwise (f := D.col) (t := univ)
        fun _ _ => mem_coe.2 (mem_univ _)]
    have h3 : ∑ c : C, (((D.enabled S).filter (D.col · = c)).card : ℝ) ≤
        ∑ c : C, (((∑ i, D.pot i (D.step S c) : ℤ) : ℝ) - (∑ i, D.pot i S : ℤ)) :=
      sum_le_sum fun c _ => by exact_mod_cast (step_good ha hr hS c).2
    have h4 : Fintype.card C * av (fun c => ((∑ i, D.pot i (D.step S c) : ℤ) : ℝ)) =
        ∑ c : C, ((∑ i, D.pot i (D.step S c) : ℤ) : ℝ) := mul_div_cancel₀ _ hC.ne'
    rw [av_mul, av_sub, av_const, mul_sub, h4] at h1
    rw [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul] at h3
    linarith

/-- **Local search.** After a random number of steps, few indices have a move. -/
theorem search (ha : D.Apart) (hr : D.Reads) {hi : ℝ}
    (bd : ∀ S, (∀ i, D.ok i S) → ((∑ i, D.pot i S : ℤ) : ℝ) ≤ hi) (n : ℕ)
    (hS : ∀ i, D.ok i S) :
    av (fun c : Sq C n × Fin n => ((D.enabled (D.run S c.1 c.2)).card : ℝ)) ≤
      Fintype.card C * (hi - (∑ i, D.pot i S : ℤ)) / n := by
  rw [av_prod]
  have e : ∀ q : Sq C n, av (fun t : Fin n => ((D.enabled (D.run S q t)).card : ℝ)) =
      (1 / n : ℝ) * ∑ t ∈ range n, ((D.enabled (D.run S q t)).card : ℝ) := fun q => by
    rw [av, Fintype.card_fin, Fin.sum_univ_eq_sum_range
      (fun t => ((D.enabled (D.run S q t)).card : ℝ)), one_div, inv_mul_eq_div]
  simp only [e, av_mul]
  rw [one_div, inv_mul_eq_div]
  exact div_le_div_of_nonneg_right (run_sum ha hr bd n hS) (Nat.cast_nonneg _)

end Opt
end
end StrongColorability
