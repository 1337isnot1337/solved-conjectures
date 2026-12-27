import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.FieldTheory.Finite.Basic

/-!
# Residue-length lemma for base-`k` digit automata (partial component of Shallit's problem)

Formalizes the residue-length lemma of `results/shallit-divisibility/residue-length.md`.
A deterministic partial base-`k` digit automaton on a finite state type `Q` is a map
`δ : Q → Fin k → Option Q`; a path from `s` to `t` is a word `w` with `run δ s w = some t`, and
the value of a word is its numerical value `val k w` read most significant digit first.

Main statements (see the end of the file):
* `ShallitResidueLength.residue_length_fintype`: for `k ≥ 2`, a finite state type `Q` with `N`
  states, a modulus `M > 1` coprime to `k` and a path from `s0` to `t0`, there is a path between
  the same states of length at most `D N k * orderOf (k : ZMod M)` with the same residue modulo
  `M`; the constant `D N k` depends only on the number of states and on `k`.
* `ShallitResidueLength.shallit_residue_length`: the same statement quantified over all
  automata on `Fin N`, with `D` chosen before the automaton.

This is a bounded component only; it does not address Shallit's divisibility problem itself.
-/

open scoped Classical

namespace ShallitResidueLength

/-- Numerical value of a base-`k` digit word, most significant digit first. -/
def val (k : ℕ) (w : List (Fin k)) : ℕ := w.foldl (fun (x : ℕ) (c : Fin k) => k * x + (c : ℕ)) 0

theorem foldl_eq (k : ℕ) (w : List (Fin k)) (x : ℕ) :
    w.foldl (fun (x : ℕ) (c : Fin k) => k * x + (c : ℕ)) x = x * k ^ w.length + val k w := by
  induction w generalizing x with
  | nil => simp [val]
  | cons c w ih =>
    have h1 : val k (c :: w) = c * k ^ w.length + val k w := by
      have := ih c
      simpa [val] using this
    rw [List.foldl_cons, ih, h1]
    simp only [List.length_cons, pow_succ]
    ring

theorem val_nil (k : ℕ) : val k [] = 0 := rfl

theorem val_cons (k : ℕ) (c : Fin k) (w : List (Fin k)) :
    val k (c :: w) = c * k ^ w.length + val k w := by
  have := foldl_eq k w c
  simpa [val] using this

theorem val_append (k : ℕ) (u v : List (Fin k)) :
    val k (u ++ v) = val k u * k ^ v.length + val k v := by
  induction u with
  | nil => simp [val_nil]
  | cons c u ih =>
    rw [List.cons_append, val_cons, val_cons, ih]
    simp only [List.length_append, pow_add]
    ring

theorem val_lt (k : ℕ) (w : List (Fin k)) : val k w < k ^ w.length := by
  induction w with
  | nil => simp [val_nil]
  | cons c w ih =>
    rw [val_cons, List.length_cons, pow_succ]
    have hc : (c : ℕ) + 1 ≤ k := c.isLt
    have : (c : ℕ) * k ^ w.length + k ^ w.length ≤ k * k ^ w.length := by
      nlinarith [Nat.zero_le (k ^ w.length)]
    nlinarith

theorem val_lt_of_head (k : ℕ) {c₁ c₂ : Fin k} (h : c₁ < c₂) {u v : List (Fin k)}
    (hl : u.length = v.length) : val k (c₁ :: u) < val k (c₂ :: v) := by
  rw [val_cons, val_cons, ← hl]
  have h1 := val_lt k u
  have h2 : (c₁ : ℕ) + 1 ≤ c₂ := h
  nlinarith [Nat.zero_le (k ^ u.length), Nat.zero_le (val k v)]

/-- Run of a deterministic partial digit automaton. -/
def run {X : Type*} {k : ℕ} (δ : X → Fin k → Option X) : X → List (Fin k) → Option X
  | q, [] => some q
  | q, c :: w => (δ q c).bind fun q' => run δ q' w

section Run
variable {X : Type*} {k : ℕ} (δ : X → Fin k → Option X)

theorem run_nil (q : X) : run δ q [] = some q := rfl

theorem run_cons (q : X) (c : Fin k) (w : List (Fin k)) :
    run δ q (c :: w) = (δ q c).bind fun q' => run δ q' w := rfl

theorem run_append (q : X) (u v : List (Fin k)) :
    run δ q (u ++ v) = (run δ q u).bind fun q' => run δ q' v := by
  induction u generalizing q with
  | nil => simp [run_nil]
  | cons c u ih =>
    rw [List.cons_append, run_cons, run_cons]
    cases δ q c <;> simp [ih]

theorem run_prefix {q y : X} {u v : List (Fin k)} (h : run δ q (u ++ v) = some y) :
    ∃ z, run δ q u = some z ∧ run δ z v = some y := by
  rw [run_append] at h
  cases hu : run δ q u with
  | none => simp [hu] at h
  | some z => exact ⟨z, rfl, by simpa [hu] using h⟩

theorem run_append_of {q z y : X} {u v : List (Fin k)} (h1 : run δ q u = some z)
    (h2 : run δ z v = some y) : run δ q (u ++ v) = some y := by
  rw [run_append, h1]; exact h2

/-- Repeated state along a long path. -/
theorem exists_repeat [Fintype X] {x y : X} {w : List (Fin k)} (h : run δ x w = some y)
    (_hc : Fintype.card X ≤ w.length) :
    ∃ i j z, i < j ∧ j ≤ Fintype.card X ∧ run δ x (w.take i) = some z ∧
      run δ x (w.take j) = some z := by
  have hex : ∀ m, ∃ z, run δ x (w.take m) = some z := by
    intro m
    have := h
    rw [← List.take_append_drop m w] at this
    obtain ⟨z, hz, -⟩ := run_prefix δ this
    exact ⟨z, hz⟩
  let f : Fin (Fintype.card X + 1) → X := fun i => (run δ x (w.take i)).getD x
  obtain ⟨i, j, hij, hf⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  have key : ∀ i j : Fin (Fintype.card X + 1), i < j → f i = f j →
      ∃ i j z, i < j ∧ j ≤ Fintype.card X ∧ run δ x (w.take i) = some z ∧
        run δ x (w.take j) = some z := by
    intro i j hlt hfij
    obtain ⟨zi, hzi⟩ := hex i
    obtain ⟨zj, hzj⟩ := hex j
    have e1 : f i = zi := by simp [f, hzi]
    have e2 : f j = zj := by simp [f, hzj]
    have : zi = zj := by rw [← e1, ← e2]; exact hfij
    subst this
    exact ⟨i, j, zi, hlt, by omega, hzi, hzj⟩
  rcases lt_or_gt_of_ne hij with hlt | hlt
  · exact key i j hlt hf
  · exact key j i hlt hf.symm

/-- A path in a finite transition system can be shortened to length below the number of states. -/
theorem shorten [Fintype X] {x y : X} :
    ∀ (n : ℕ) (w : List (Fin k)), w.length = n → run δ x w = some y →
      ∃ w', w'.length < Fintype.card X ∧ run δ x w' = some y := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro w hn h
    by_cases hlt : w.length < Fintype.card X
    · exact ⟨w, hlt, h⟩
    · have hc : Fintype.card X ≤ w.length := not_lt.1 hlt
      obtain ⟨i, j, z, hij, hj, hi, hj'⟩ := exists_repeat δ h hc
      have hw : w = w.take j ++ w.drop j := (List.take_append_drop j w).symm
      rw [hw] at h
      obtain ⟨z', hz', hrest⟩ := run_prefix δ h
      rw [hj'] at hz'
      cases hz'
      have h' : run δ x (w.take i ++ w.drop j) = some y := run_append_of δ hi hrest
      refine ih (w.take i ++ w.drop j).length ?_ _ rfl h'
      simp only [List.length_append, List.length_take, List.length_drop]
      omega

end Run


section Arith
variable {k : ℕ}

/-- Two words are equivalent when they have the same length modulo `r` and the same
numerical residue modulo `M`. -/
def Sim (k r M : ℕ) (u v : List (Fin k)) : Prop :=
  u.length % r = v.length % r ∧ ((val k u : ℕ) : ZMod M) = ((val k v : ℕ) : ZMod M)

theorem Sim.refl (r M : ℕ) (u : List (Fin k)) : Sim k r M u u := ⟨rfl, rfl⟩

theorem Sim.trans {r M : ℕ} {u v w : List (Fin k)} (h1 : Sim k r M u v) (h2 : Sim k r M v w) :
    Sim k r M u w := ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

theorem pow_mod_eq {R : Type*} [Monoid R] {r : ℕ} (a : R) (hr : a ^ r = 1) (m : ℕ) :
    a ^ m = a ^ (m % r) := by
  conv_lhs => rw [← Nat.div_add_mod m r, pow_add, pow_mul, hr, one_pow, one_mul]

theorem cast_val_append (M : ℕ) (u v : List (Fin k)) :
    ((val k (u ++ v) : ℕ) : ZMod M) =
      (val k u : ZMod M) * (k : ZMod M) ^ v.length + (val k v : ZMod M) := by
  rw [val_append]; push_cast; ring

theorem Sim.append {r M : ℕ} (hk : (k : ZMod M) ^ r = 1) {u u' v v' : List (Fin k)}
    (h1 : Sim k r M u u') (h2 : Sim k r M v v') : Sim k r M (u ++ v) (u' ++ v') := by
  refine ⟨?_, ?_⟩
  · simp only [List.length_append]
    rw [Nat.add_mod, h1.1, h2.1, ← Nat.add_mod]
  · rw [cast_val_append, cast_val_append, h1.2, h2.2, pow_mod_eq _ hk v.length,
      pow_mod_eq _ hk v'.length, h2.1]

theorem geom_block {R : Type*} [CommRing R] (x : R) (r : ℕ) (hx : x ^ r = 1) (e : ℕ) :
    ∑ j ∈ Finset.range (r * e), x ^ j = (∑ j ∈ Finset.range r, x ^ j) * e := by
  induction e with
  | zero => simp
  | succ e ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih]
    have : ∀ j, x ^ (r * e + j) = x ^ j := by
      intro j; rw [pow_add, pow_mul, hx, one_pow, one_mul]
    simp only [this]; push_cast; ring

theorem geom_zero {R : Type*} [CommRing R] (x : R) (r : ℕ) (hx : x ^ r = 1) (t : ℕ) (e : ℕ)
    (he : (e : R) = (x - 1) * t) : ∑ j ∈ Finset.range (r * e), x ^ j = 0 := by
  rw [geom_block x r hx, he]
  calc (∑ j ∈ Finset.range r, x ^ j) * ((x - 1) * t)
      = ((∑ j ∈ Finset.range r, x ^ j) * (x - 1)) * t := by ring
    _ = 0 := by rw [geom_sum_mul, hx]; simp

/-- `c` consecutive copies of `u`. -/
def rep (u : List (Fin k)) (c : ℕ) : List (Fin k) := (List.replicate c u).flatten

theorem rep_zero (u : List (Fin k)) : rep u 0 = [] := by simp [rep]

theorem rep_succ (u : List (Fin k)) (c : ℕ) : rep u (c + 1) = u ++ rep u c := by
  simp [rep, List.replicate_succ]

theorem rep_length (u : List (Fin k)) (c : ℕ) : (rep u c).length = c * u.length := by
  induction c with
  | zero => simp [rep_zero]
  | succ c ih => rw [rep_succ, List.length_append, ih]; ring

theorem cast_val_rep (M : ℕ) (u : List (Fin k)) (c : ℕ) :
    ((val k (rep u c) : ℕ) : ZMod M) =
      (val k u : ZMod M) * ∑ j ∈ Finset.range c, ((k : ZMod M) ^ u.length) ^ j := by
  induction c with
  | zero => simp [rep_zero, val_nil]
  | succ c ih =>
    rw [rep_succ, cast_val_append, ih, rep_length, Finset.sum_range_succ, mul_add,
      ← pow_mul, mul_comm c]
    ring

theorem sim_pump {r M : ℕ} (hk : (k : ZMod M) ^ r = 1) (hk0 : 0 < k) (u A B : List (Fin k))
    (t : ℕ) :
    Sim k r M (A ++ rep u (r * ((k ^ u.length - 1) * t)) ++ B) (A ++ B) := by
  set K : ℕ := k ^ u.length with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ hk0
  refine ⟨?_, ?_⟩
  · have : (A ++ rep u (r * ((K - 1) * t)) ++ B).length
        = (A ++ B).length + r * ((K - 1) * t * u.length) := by
      simp only [List.length_append, rep_length]; ring
    rw [this, Nat.add_mul_mod_self_left]
  · have hKr : ((K : ZMod M)) ^ r = 1 := by
      rw [hK]; push_cast; rw [← pow_mul, mul_comm, pow_mul, hk, one_pow]
    have hsum : ∑ j ∈ Finset.range (r * ((K - 1) * t)), ((k : ZMod M) ^ u.length) ^ j = 0 := by
      have := geom_zero ((K : ZMod M)) r hKr t ((K - 1) * t) (by
        push_cast [Nat.cast_sub hK1]; ring)
      simpa [hK] using this
    have hpow : (k : ZMod M) ^ (rep u (r * ((K - 1) * t))).length = 1 := by
      have : (k : ZMod M) ^ u.length = (K : ZMod M) := by rw [hK]; push_cast; rfl
      rw [rep_length, mul_comm, pow_mul, this, pow_mul, hKr, one_pow]
    rw [cast_val_append, cast_val_append, cast_val_append, cast_val_rep, hsum, hpow]
    simp

end Arith


section Graph
variable {Q : Type*} {k : ℕ} (δ : Q → Fin k → Option Q)

/-- `q` is reachable from `p`. -/
def Reach (p q : Q) : Prop := ∃ w, run δ p w = some q

theorem Reach.refl (p : Q) : Reach δ p p := ⟨[], rfl⟩

theorem Reach.trans {p q s : Q} (h1 : Reach δ p q) (h2 : Reach δ q s) : Reach δ p s := by
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  exact ⟨u ++ v, run_append_of δ hu hv⟩

theorem Reach.step {p q : Q} {c : Fin k} (h : δ p c = some q) : Reach δ p q :=
  ⟨[c], by simp [run_cons, h, run_nil]⟩

/-- A state is branching when two differently labelled outgoing edges stay in its strongly
connected component, that is, both lead back to it. -/
def Branching (p : Q) : Prop :=
  ∃ c c' q q', c ≠ c' ∧ δ p c = some q ∧ δ p c' = some q' ∧ Reach δ q p ∧ Reach δ q' p

/-- A walk each of whose steps stays in the strongly connected component of its source, taken
from non-branching states. -/
def RetWalk : Q → List (Fin k) → Prop
  | _, [] => True
  | p, c :: w => ¬ Branching δ p ∧ ∃ q', δ p c = some q' ∧ Reach δ q' p ∧ RetWalk q' w

/-- A path all of whose states are non-branching. -/
def NBPath : Q → List (Fin k) → Prop
  | p, [] => ¬ Branching δ p
  | p, c :: w => ¬ Branching δ p ∧ ∀ q', δ p c = some q' → NBPath q' w

theorem retWalk_run : ∀ (w : List (Fin k)) (p : Q), RetWalk δ p w → ∃ q, run δ p w = some q := by
  intro w
  induction w with
  | nil => intro p _; exact ⟨p, rfl⟩
  | cons c w ih =>
    intro p h
    obtain ⟨-, q', h1, -, h3⟩ := h
    obtain ⟨q, hq⟩ := ih q' h3
    exact ⟨q, by simp [run_cons, h1, hq]⟩

theorem retWalk_unique : ∀ (w1 w2 : List (Fin k)) (p : Q), RetWalk δ p w1 → RetWalk δ p w2 →
    w1.length = w2.length → w1 = w2 := by
  intro w1
  induction w1 with
  | nil => intro w2 p _ _ hl; cases w2 with
    | nil => rfl
    | cons => simp at hl
  | cons c w1 ih =>
    intro w2 p h1 h2 hl
    cases w2 with
    | nil => simp at hl
    | cons c' w2 =>
      obtain ⟨hnb, q1, e1, r1, rw1⟩ := h1
      obtain ⟨-, q2, e2, r2, rw2⟩ := h2
      have hc : c = c' := by
        by_contra hne
        exact hnb ⟨c, c', q1, q2, hne, e1, e2, r1, r2⟩
      subst hc
      have hq : q1 = q2 := Option.some.inj (e1.symm.trans e2)
      subst hq
      rw [ih w2 q1 rw1 rw2 (by simpa using hl)]

theorem retWalk_append : ∀ (u v : List (Fin k)) (p q : Q), RetWalk δ p u → run δ p u = some q →
    RetWalk δ q v → RetWalk δ p (u ++ v) := by
  intro u
  induction u with
  | nil =>
    intro v p q _ h hv
    have : p = q := Option.some.inj h
    subst this; simpa using hv
  | cons c u ih =>
    intro v p q h hr hv
    obtain ⟨hnb, q', e, r, rw⟩ := h
    have hr' : run δ q' u = some q := by simpa [run_cons, e] using hr
    exact ⟨hnb, q', e, r, ih v q' q rw hr' hv⟩

theorem retWalk_split : ∀ (u v : List (Fin k)) (p q : Q), RetWalk δ p (u ++ v) →
    run δ p u = some q → RetWalk δ p u ∧ RetWalk δ q v := by
  intro u
  induction u with
  | nil =>
    intro v p q h hr
    have : p = q := Option.some.inj hr
    subst this; exact ⟨trivial, by simpa using h⟩
  | cons c u ih =>
    intro v p q h hr
    obtain ⟨hnb, q', e, r, rw⟩ := h
    have hr' : run δ q' u = some q := by simpa [run_cons, e] using hr
    obtain ⟨a, b⟩ := ih v q' q rw hr'
    exact ⟨⟨hnb, q', e, r, a⟩, b⟩

theorem retWalk_rep (u : List (Fin k)) (x : Q) (hu : RetWalk δ x u) (hr : run δ x u = some x) :
    ∀ c, RetWalk δ x (rep u c) ∧ run δ x (rep u c) = some x := by
  intro c
  induction c with
  | zero => exact ⟨trivial, by simp [rep_zero, run_nil]⟩
  | succ c ih =>
    rw [rep_succ]
    exact ⟨retWalk_append δ u _ x x hu hr ih.1, run_append_of δ hr ih.2⟩

section Rank
variable [Fintype Q]

/-- Number of states reachable from `p`. -/
noncomputable def rank (p : Q) : ℕ := (Finset.univ.filter (fun q => Reach δ p q)).card

theorem rank_pos (p : Q) : 1 ≤ rank δ p :=
  Finset.card_pos.2 ⟨p, by simp [Reach.refl]⟩

theorem rank_le {p q : Q} (h : Reach δ p q) : rank δ q ≤ rank δ p := by
  apply Finset.card_le_card
  intro x hx
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
  exact Reach.trans δ h hx

theorem rank_lt {p q : Q} (h : Reach δ p q) (hn : ¬ Reach δ q p) : rank δ q < rank δ p := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨p, by simp [Reach.refl], by simpa using hn⟩
  · intro x hx
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact Reach.trans δ h hx

end Rank

end Graph


section CaseA
variable {Q : Type*} [Fintype Q] {k : ℕ} (δ : Q → Fin k → Option Q) {r M : ℕ}

/-- Length bound for a walk inside one strongly connected component. -/
def segBound (N k r : ℕ) : ℕ := N + N * (r * k ^ N)

theorem segment (hk : (k : ZMod M) ^ r = 1) (hr : 0 < r) (hk2 : 2 ≤ k) (p t : Q) :
    ∀ (n : ℕ) (w : List (Fin k)), w.length = n → RetWalk δ p w → run δ p w = some t →
      ∃ w', w'.length ≤ segBound (Fintype.card Q) k r ∧ run δ p w' = some t ∧
        Sim k r M w w' := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro w hn hw h
  by_cases hle : w.length ≤ segBound (Fintype.card Q) k r
  · exact ⟨w, hle, h, Sim.refl _ _ _⟩
  rw [not_le] at hle
  have hN : Fintype.card Q ≤ w.length := by unfold segBound at hle; omega
  obtain ⟨i, j, z, hij, hjN, hi, hj⟩ := exists_repeat δ h hN
  have hjw : j ≤ w.length := le_trans hjN hN
  have h1 : (w.take j).take i = w.take i := by
    rw [List.take_take]; congr 1; omega
  have hAu : w.take i ++ (w.take j).drop i = w.take j := by
    have := List.take_append_drop i (w.take j)
    rwa [h1] at this
  set A := w.take i with hA
  set u := (w.take j).drop i with hu
  set R := w.drop j with hR
  have hsplit : w = A ++ u ++ R := by
    rw [hAu, hR, List.take_append_drop]
  have hlu : u.length = j - i := by
    simp only [hu, List.length_drop, List.length_take]; omega
  have hd1 : 1 ≤ u.length := by omega
  have hdN : u.length ≤ Fintype.card Q := by omega
  -- the cycle
  have hrunAu : run δ p (A ++ u) = some z := by rw [hAu]; exact hj
  have hrunu : run δ z u = some z := by
    obtain ⟨z', hz', hz''⟩ := run_prefix δ hrunAu
    rw [hi] at hz'; cases hz'; exact hz''
  have hrunR : run δ z R = some t := by
    rw [hsplit] at h
    obtain ⟨z', hz', hz''⟩ := run_prefix δ h
    rw [hrunAu] at hz'; cases hz'; exact hz''
  have hwal : RetWalk δ p (A ++ u ++ R) := hsplit ▸ hw
  obtain ⟨hwAu, hwR⟩ := retWalk_split δ (A ++ u) R p z hwal hrunAu
  obtain ⟨hwA, hwu⟩ := retWalk_split δ A u p z hwAu hi
  -- number of copies
  have hKd : 2 ≤ k ^ u.length := by
    calc 2 ≤ k := hk2
      _ = k ^ 1 := (pow_one k).symm
      _ ≤ k ^ u.length := Nat.pow_le_pow_right (by omega) hd1
  have hKN : k ^ u.length ≤ k ^ Fintype.card Q := Nat.pow_le_pow_right (by omega) hdN
  obtain ⟨c', hc'⟩ : ∃ c', r * ((k ^ u.length - 1) * 1) = c' + 1 := by
    refine ⟨r * ((k ^ u.length - 1) * 1) - 1, ?_⟩
    have : 0 < r * ((k ^ u.length - 1) * 1) := Nat.mul_pos hr (by omega)
    omega
  have hcle : r * ((k ^ u.length - 1) * 1) ≤ r * k ^ Fintype.card Q := by
    apply Nat.mul_le_mul_left; omega
  have hdc : u.length * (c' + 1) ≤ Fintype.card Q * (r * k ^ Fintype.card Q) := by
    rw [← hc']
    exact Nat.mul_le_mul hdN hcle
  have hRlen : R.length = w.length - j := by simp [hR]
  have hbound : u.length * c' ≤ R.length := by
    unfold segBound at hle
    have : u.length * c' ≤ u.length * (c' + 1) := Nat.mul_le_mul_left _ (by omega)
    omega
  set R1 := R.take (u.length * c') with hR1
  set R2 := R.drop (u.length * c') with hR2
  have hRsplit : R = R1 ++ R2 := (List.take_append_drop _ _).symm
  rw [hRsplit] at hrunR hwR
  obtain ⟨y, hy1, hy2⟩ := run_prefix δ hrunR
  obtain ⟨hwR1, hwR2⟩ := retWalk_split δ R1 R2 z y hwR hy1
  obtain ⟨hU1, hU2⟩ := retWalk_rep δ u z hwu hrunu c'
  have hR1len : R1.length = u.length * c' := by
    simp only [hR1, List.length_take]; omega
  have hUlen : (rep u c').length = u.length * c' := by rw [rep_length]; ring
  have hR1U : R1 = rep u c' := retWalk_unique δ R1 (rep u c') z hwR1 hU1 (by rw [hR1len, hUlen])
  have hyz : y = z := by
    rw [hR1U] at hy1; rw [hU2] at hy1; exact (Option.some.inj hy1).symm
  subst hyz
  -- the shorter path
  have hrun' : run δ p (A ++ R2) = some t := run_append_of δ hi hy2
  have hwal' : RetWalk δ p (A ++ R2) := retWalk_append δ A R2 p y hwA hi hwR2
  have hw_eq : w = A ++ rep u (r * ((k ^ u.length - 1) * 1)) ++ R2 := by
    rw [hc', rep_succ, hsplit, hRsplit, hR1U]
    simp
  have hsim : Sim k r M w (A ++ R2) := by
    rw [hw_eq]
    exact sim_pump hk (by omega) u A R2 1
  have hlt : (A ++ R2).length < n := by
    rw [← hn]
    have e : w.length = (A ++ rep u (r * ((k ^ u.length - 1) * 1)) ++ R2).length := by
      rw [← hw_eq]
    rw [e]
    simp only [List.length_append, rep_length, hc']
    have : 0 < (c' + 1) * u.length := Nat.mul_pos (by omega) hd1
    omega
  obtain ⟨w'', hw1, hw2, hw3⟩ := ih _ hlt (A ++ R2) rfl hwal' hrun'
  exact ⟨w'', hw1, hw2, hsim.trans hw3⟩


omit [Fintype Q] in
theorem decomp : ∀ (w : List (Fin k)) (p t : Q), NBPath δ p w → run δ p w = some t →
    RetWalk δ p w ∨ ∃ w1 c w2 p1 p2, w = w1 ++ c :: w2 ∧ RetWalk δ p w1 ∧ run δ p w1 = some p1 ∧
      δ p1 c = some p2 ∧ ¬ Reach δ p2 p1 ∧ NBPath δ p2 w2 ∧ run δ p2 w2 = some t := by
  intro w
  induction w with
  | nil => intro p t _ _; exact Or.inl trivial
  | cons c w ih =>
    intro p t hnb hrun
    obtain ⟨hb, hall⟩ := hnb
    cases hq : δ p c with
    | none => simp [run_cons, hq] at hrun
    | some q' =>
      have hrun' : run δ q' w = some t := by simpa [run_cons, hq] using hrun
      by_cases hr : Reach δ q' p
      · rcases ih q' t (hall q' hq) hrun' with h | ⟨w1, c', w2, p1, p2, e, h1, h2, h3, h4, h5, h6⟩
        · exact Or.inl ⟨hb, q', hq, hr, h⟩
        · refine Or.inr ⟨c :: w1, c', w2, p1, p2, by rw [e]; rfl, ⟨hb, q', hq, hr, h1⟩, ?_,
            h3, h4, h5, h6⟩
          simpa [run_cons, hq] using h2
      · exact Or.inr ⟨[], c, w, p, q', rfl, trivial, rfl, hq, hr, hall q' hq, hrun'⟩

omit [Fintype Q] in
theorem nbPath_of_visits : ∀ (w : List (Fin k)) (p : Q),
    (∀ X Y s, w = X ++ Y → run δ p X = some s → ¬ Branching δ s) → NBPath δ p w := by
  intro w
  induction w with
  | nil => intro p h; exact h [] [] p rfl rfl
  | cons c w ih =>
    intro p h
    refine ⟨h [] (c :: w) p rfl rfl, ?_⟩
    intro q' hq
    apply ih
    intro X Y s hXY hs
    exact h (c :: X) Y s (by rw [hXY]; rfl) (by simpa [run_cons, hq] using hs)

theorem caseA (hk : (k : ZMod M) ^ r = 1) (hr : 0 < r) (hk2 : 2 ≤ k) :
    ∀ (n : ℕ) (p t : Q) (w : List (Fin k)), rank δ p ≤ n → NBPath δ p w → run δ p w = some t →
      ∃ w', w'.length ≤ n * (segBound (Fintype.card Q) k r + 1) ∧ run δ p w' = some t ∧
        Sim k r M w w' := by
  intro n
  induction n with
  | zero => intro p t w h; exact absurd h (by have := rank_pos δ p; omega)
  | succ n ih =>
    intro p t w hrank hnb hrun
    rcases decomp δ w p t hnb hrun with h | ⟨w1, c, w2, p1, p2, e, h1, h2, h3, h4, h5, h6⟩
    · obtain ⟨w', a, b, c⟩ := segment δ hk hr hk2 p t _ w rfl h hrun
      exact ⟨w', by nlinarith [Nat.zero_le (n * (segBound (Fintype.card Q) k r + 1))], b, c⟩
    · have hnb2 : NBPath δ p2 w2 := h5
      have hreach : Reach δ p p1 := ⟨w1, h2⟩
      have hrk : rank δ p2 ≤ n := by
        have := rank_lt δ (Reach.step δ h3) h4
        have := rank_le δ hreach
        omega
      obtain ⟨w1', a1, b1, c1⟩ := segment δ hk hr hk2 p p1 _ w1 rfl h1 h2
      obtain ⟨w2', a2, b2, c2⟩ := ih p2 t w2 hrk hnb2 h6
      refine ⟨w1' ++ c :: w2', ?_, ?_, ?_⟩
      · simp only [List.length_append, List.length_cons]
        nlinarith
      · exact run_append_of δ b1 (by simpa [run_cons, h3] using b2)
      · rw [e]
        exact Sim.append hk c1 (Sim.append hk (Sim.refl r M [c]) c2 : Sim k r M ([c] ++ w2) ([c] ++ w2'))

end CaseA


section Blocks
variable {k : ℕ}

/-- Concatenation of blocks `Ba`/`Bb` selected by the flags. -/
def blocks (Ba Bb : List (Fin k)) (l : List Bool) : List (Fin k) :=
  (l.map (fun b => if b then Bb else Ba)).flatten

/-- Weight of a flag list: a set flag contributes `K` to the power of the number of flags
following it. -/
def wt (K : ℕ) : List Bool → ℕ
  | [] => 0
  | b :: l => (if b then K ^ l.length else 0) + wt K l

theorem blocks_cons (Ba Bb : List (Fin k)) (b : Bool) (l : List Bool) :
    blocks Ba Bb (b :: l) = (if b then Bb else Ba) ++ blocks Ba Bb l := by
  simp [blocks]

theorem blocks_length {Ba Bb : List (Fin k)} {d : ℕ} (ha : Ba.length = d) (hb : Bb.length = d)
    (l : List Bool) : (blocks Ba Bb l).length = d * l.length := by
  induction l with
  | nil => simp [blocks]
  | cons b l ih =>
    rw [blocks_cons, List.length_append, ih, List.length_cons]
    cases b <;> simp [ha, hb] <;> ring

theorem val_blocks {Ba Bb : List (Fin k)} {d C : ℕ} (ha : Ba.length = d) (hb : Bb.length = d)
    (hv : val k Bb = val k Ba + C) (l : List Bool) :
    val k (blocks Ba Bb l) =
      val k Ba * ∑ j ∈ Finset.range l.length, (k ^ d) ^ j + C * wt (k ^ d) l := by
  induction l with
  | nil => simp [blocks, val_nil, wt]
  | cons b l ih =>
    rw [blocks_cons, val_append, ih, blocks_length ha hb, pow_mul, List.length_cons,
      Finset.sum_range_succ]
    cases b
    · simp [wt]; ring
    · simp [wt, hv]; ring

theorem run_blocks {X : Type*} (δ : X → Fin k → Option X) {s : X} {Ba Bb : List (Fin k)}
    (ha : run δ s Ba = some s) (hb : run δ s Bb = some s) (l : List Bool) :
    run δ s (blocks Ba Bb l) = some s := by
  induction l with
  | nil => simp [blocks, run_nil]
  | cons b l ih =>
    rw [blocks_cons]
    apply run_append_of δ _ ih
    cases b <;> simp [ha, hb]

theorem wt_append (K : ℕ) (l1 l2 : List Bool) :
    wt K (l1 ++ l2) = wt K l1 * K ^ l2.length + wt K l2 := by
  induction l1 with
  | nil => simp [wt]
  | cons b l1 ih =>
    rw [List.cons_append, wt, ih, wt, List.length_append]
    cases b
    · simp
    · simp [pow_add]; ring

theorem digits_exists (K : ℕ) (hK : 0 < K) :
    ∀ r w : ℕ, w < K ^ r → ∃ f : ℕ → ℕ, (∀ i, f i < K) ∧
      ∑ i ∈ Finset.range r, f i * K ^ i = w := by
  intro r
  induction r with
  | zero => intro w hw; exact ⟨fun _ => 0, fun _ => hK, by simp at hw ⊢; omega⟩
  | succ r ih =>
    intro w hw
    have hdiv : w / K < K ^ r := by
      rw [Nat.div_lt_iff_lt_mul hK]; simpa [pow_succ] using hw
    obtain ⟨g, hg, hsum⟩ := ih (w / K) hdiv
    refine ⟨fun i => if i = 0 then w % K else g (i - 1), ?_, ?_⟩
    · intro i; by_cases h : i = 0
      · simp [h, Nat.mod_lt _ hK]
      · simp [h, hg]
    · rw [Finset.sum_range_succ']
      simp only [pow_zero, mul_one, pow_succ, Nat.add_one_ne_zero, ite_false, Nat.add_sub_cancel, ite_true]
      have : ∑ i ∈ Finset.range r, g i * (K ^ i * K) = (∑ i ∈ Finset.range r, g i * K ^ i) * K := by
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl (fun i _ => by ring)
      rw [this, hsum]
      have := Nat.div_add_mod w K
      nlinarith

/-- One pass of `r` flags: flag `i` is `g i`, most significant first. -/
def pass (g : ℕ → Bool) : ℕ → List Bool
  | 0 => []
  | i + 1 => g i :: pass g i

theorem pass_length (g : ℕ → Bool) (n : ℕ) : (pass g n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [pass, ih]

theorem cast_wt_pass (M K : ℕ) (g : ℕ → Bool) (n : ℕ) :
    ((wt K (pass g n) : ℕ) : ZMod M) =
      ∑ i ∈ Finset.range n, if g i then (K : ZMod M) ^ i else 0 := by
  induction n with
  | zero => simp [pass, wt]
  | succ n ih =>
    rw [pass, wt, Finset.sum_range_succ, ← ih, pass_length]
    push_cast
    cases g n <;> simp [add_comm]

/-- `q` passes; in pass `p`, position `i` is set iff `p < f i`. -/
def passes (f : ℕ → ℕ) (r : ℕ) : ℕ → List Bool
  | 0 => []
  | q + 1 => passes f r q ++ pass (fun i => decide (q < f i)) r

theorem passes_length (f : ℕ → ℕ) (r q : ℕ) : (passes f r q).length = q * r := by
  induction q with
  | zero => simp [passes]
  | succ q ih => simp [passes, ih, pass_length, Nat.succ_mul]

theorem cast_wt_passes {M K r : ℕ} (hK : (K : ZMod M) ^ r = 1) (f : ℕ → ℕ) (q : ℕ) :
    ((wt K (passes f r q) : ℕ) : ZMod M) =
      ∑ i ∈ Finset.range r, ((min q (f i) : ℕ) : ZMod M) * (K : ZMod M) ^ i := by
  induction q with
  | zero => simp [passes, wt]
  | succ q ih =>
    rw [passes, wt_append, pass_length]
    push_cast
    rw [ih, hK, cast_wt_pass]
    simp only [mul_one]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    by_cases h : q < f i
    · have : min (q + 1) (f i) = min q (f i) + 1 := by omega
      rw [this]; simp [h]; ring
    · have : min (q + 1) (f i) = min q (f i) := by omega
      simp [h, this]

theorem exists_flags {M r K : ℕ} (hK : (K : ZMod M) ^ r = 1) (hr : 0 < r) (w : ℕ)
    (hw : w < K ^ r) :
    ∃ l : List Bool, l.length = r * (K - 1) ∧ ((wt K l : ℕ) : ZMod M) = (w : ZMod M) := by
  have hK0 : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · subst h; simp [zero_pow hr.ne'] at hw
    · exact h
  obtain ⟨f, hf, hsum⟩ := digits_exists K hK0 r w hw
  refine ⟨passes f r (K - 1), ?_, ?_⟩
  · rw [passes_length]; ring
  · rw [cast_wt_passes hK, ← hsum]
    push_cast
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have : min (K - 1) (f i) = f i := by have := hf i; omega
    rw [this]


theorem core {M r : ℕ} (hM : 1 < M) (hr : 0 < r) (hk : (k : ZMod M) ^ r = 1) (hk2 : 2 ≤ k)
    {Ba Bb : List (Fin k)} {d C : ℕ} (hd : 1 ≤ d) (ha : Ba.length = d) (hb : Bb.length = d)
    (hv : val k Bb = val k Ba + C) (X Y : List (Fin k)) (V : ℕ) (z : ℤ)
    (hz : (val k (X ++ Y) : ℤ) = V + C * z) :
    ∃ l : List Bool, l.length = r * (k ^ d - 1) ∧
      ((val k (X ++ blocks Ba Bb l ++ Y) : ℕ) : ZMod M) = (V : ZMod M) := by
  have : NeZero M := ⟨by omega⟩
  set K : ℕ := k ^ d with hK
  have hK1 : 1 ≤ K := Nat.one_le_pow _ _ (by omega)
  set x : ZMod M := (k : ZMod M) ^ d with hx
  have hxK : (K : ZMod M) = x := by rw [hK, hx]; push_cast; rfl
  have hxr : x ^ r = 1 := by rw [hx, ← pow_mul, mul_comm, pow_mul, hk, one_pow]
  have hKr : (K : ZMod M) ^ r = 1 := by rw [hxK]; exact hxr
  -- `M < K ^ r`
  have hMlt : M < K ^ r := by
    have h1 : ((k ^ r : ℕ) : ZMod M) = ((1 : ℕ) : ZMod M) := by push_cast; exact hk
    have h2 : k ^ r ≡ 1 [MOD M] := (ZMod.natCast_eq_natCast_iff _ _ _).1 h1
    have h3 : 1 < k ^ r := Nat.one_lt_pow hr.ne' (by omega)
    have h4 : M ∣ k ^ r - 1 := (Nat.modEq_iff_dvd' (by omega)).1 h2.symm
    have h5 : M ≤ k ^ r - 1 := Nat.le_of_dvd (by omega) h4
    have h6 : k ≤ K := Nat.le_self_pow (by omega) k
    have h7 : k ^ r ≤ K ^ r := Nat.pow_le_pow_left h6 r
    omega
  set Yl := Y.length with hYl
  set w : ℕ := ((-(z : ZMod M)) * (k : ZMod M) ^ ((r - 1) * Yl)).val with hw
  have hwlt : w < M := ZMod.val_lt _
  have hwc : (w : ZMod M) = (-(z : ZMod M)) * (k : ZMod M) ^ ((r - 1) * Yl) := by
    rw [hw, ZMod.natCast_zmod_val]
  obtain ⟨l, hl, hwt⟩ := exists_flags hKr hr w (lt_trans hwlt hMlt)
  refine ⟨l, hl, ?_⟩
  have hsum : ∑ j ∈ Finset.range l.length, x ^ j = 0 := by
    rw [hl]
    apply geom_zero x r hxr 1
    rw [Nat.cast_sub hK1, hxK]; simp
  have hI : ((val k (blocks Ba Bb l) : ℕ) : ZMod M) = C * w := by
    rw [val_blocks ha hb hv l]
    push_cast
    rw [← hx, hsum, hwt]; ring
  have hpow : (k : ZMod M) ^ (blocks Ba Bb l).length = 1 := by
    rw [blocks_length ha hb, hl]
    have : d * (r * (K - 1)) = r * (d * (K - 1)) := by ring
    rw [this, pow_mul, hk, one_pow]
  have hwu : (w : ZMod M) * (k : ZMod M) ^ Yl = -(z : ZMod M) := by
    rw [hwc, mul_assoc, ← pow_add]
    have : (r - 1) * Yl + Yl = r * Yl := by
      obtain ⟨r', rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by omega⟩
      simp [Nat.succ_mul]
    rw [this, pow_mul, hk, one_pow, mul_one]
  have hz' := congrArg (Int.cast : ℤ → ZMod M) hz
  push_cast at hz'
  rw [cast_val_append] at hz'
  rw [cast_val_append M (X ++ blocks Ba Bb l) Y, cast_val_append M X (blocks Ba Bb l), hI, hpow]
  linear_combination hz' + (C : ZMod M) * hwu

end Blocks


section Product
variable {Q : Type*} {k : ℕ} (δ : Q → Fin k → Option Q) (s : Q) (C : ℕ) (hC : 0 < C)

/-- Product of the automaton with the residue modulo `C` of the word read so far and a bit
recording whether the state `s` has been visited. -/
noncomputable def prodδ : Q × Fin C × Bool → Fin k → Option (Q × Fin C × Bool) :=
  fun st c => (δ st.1 c).map fun q' =>
    (q', ⟨(k * st.2.1 + c) % C, Nat.mod_lt _ hC⟩, st.2.2 || decide (q' = s))

theorem prod_sound : ∀ (w : List (Fin k)) (q q' : Q) (x x' : Fin C) (b b' : Bool),
    run (prodδ δ s C hC) (q, x, b) w = some (q', x', b') →
      run δ q w = some q' ∧ (x' : ℕ) = (k ^ w.length * x + val k w) % C ∧
        (b' = true → b = true ∨ ∃ u v, w = u ++ v ∧ run δ q u = some s) := by
  intro w
  induction w with
  | nil =>
    intro q q' x x' b b' h
    simp only [run_nil, Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨rfl, by simp [val_nil, Nat.mod_eq_of_lt x.isLt], fun hb => Or.inl hb⟩
  | cons c w ih =>
    intro q q' x x' b b' h
    cases hq : δ q c with
    | none => simp [run_cons, prodδ, hq] at h
    | some q1 =>
      have h1 : run (prodδ δ s C hC) (q1, ⟨(k * x + c) % C, Nat.mod_lt _ hC⟩,
          b || decide (q1 = s)) w = some (q', x', b') := by
        simpa [run_cons, prodδ, hq] using h
      obtain ⟨a1, a2, a3⟩ := ih q1 q' _ x' _ b' h1
      refine ⟨by simpa [run_cons, hq] using a1, ?_, ?_⟩
      · rw [a2, val_cons]
        simp only [List.length_cons]
        have hm : (k ^ w.length * ((k * x + c) % C) + val k w) ≡
            (k ^ w.length * (k * x + c) + val k w) [MOD C] :=
          ((Nat.mod_modEq _ _).mul_left _).add_right _
        have e : k ^ (w.length + 1) * (x : ℕ) + ((c : ℕ) * k ^ w.length + val k w) =
            k ^ w.length * (k * x + c) + val k w := by ring
        rw [e]
        exact hm
      · intro hb'
        rcases a3 hb' with h2 | ⟨u, v, e, hu⟩
        · simp only [Bool.or_eq_true, decide_eq_true_eq] at h2
          rcases h2 with h2 | h2
          · exact Or.inl h2
          · exact Or.inr ⟨[c], w, rfl, by simp [run_cons, hq, run_nil, h2]⟩
        · exact Or.inr ⟨c :: u, v, by rw [e]; rfl, by simpa [run_cons, hq] using hu⟩


theorem prod_lift : ∀ (w : List (Fin k)) (q q' : Q) (x : Fin C) (b : Bool),
    run δ q w = some q' → (q = s → b = true) →
      ∃ x' b', run (prodδ δ s C hC) (q, x, b) w = some (q', x', b') ∧ (b = true → b' = true) ∧
        (q' = s → b' = true) := by
  intro w
  induction w with
  | nil =>
    intro q q' x b h hs
    have : q = q' := Option.some.inj h
    subst this
    exact ⟨x, b, rfl, id, hs⟩
  | cons c w ih =>
    intro q q' x b h hs
    cases hq : δ q c with
    | none => simp [run_cons, hq] at h
    | some q1 =>
      have h1 : run δ q1 w = some q' := by simpa [run_cons, hq] using h
      obtain ⟨x', b', e, f, g⟩ := ih q1 q' ⟨(k * x + c) % C, Nat.mod_lt _ hC⟩
        (b || decide (q1 = s)) h1 (by intro hq1; simp [hq1])
      refine ⟨x', b', ?_, fun hb => f (by simp [hb]), g⟩
      simpa [run_cons, prodδ, hq] using e

variable [Fintype Q]

/-- Shortening a path that visits `s` while keeping the residue modulo `C`. -/
theorem shorten_visit (hC : 0 < C) {s0 t0 : Q} {w : List (Fin k)} (h : run δ s0 w = some t0)
    (hvis : ∃ X Y, w = X ++ Y ∧ run δ s0 X = some s) :
    ∃ X' Y', run δ s0 X' = some s ∧ run δ s Y' = some t0 ∧
      (X' ++ Y').length < Fintype.card Q * (C * 2) ∧ val k (X' ++ Y') ≡ val k w [MOD C] := by
  obtain ⟨X, Y, rfl, hX⟩ := hvis
  obtain ⟨z, hz, hY⟩ := run_prefix δ h
  rw [hX] at hz; cases hz
  let init : Q × Fin C × Bool := (s0, ⟨0, hC⟩, decide (s0 = s))
  obtain ⟨x1, b1, e1, f1, g1⟩ := prod_lift δ s C hC X s0 s ⟨0, hC⟩ (decide (s0 = s)) hX
    (by intro h; simp [h])
  obtain ⟨x2, b2, e2, f2, g2⟩ := prod_lift δ s C hC Y s t0 x1 b1 hY (by intro; exact g1 rfl)
  have hall : run (prodδ δ s C hC) init (X ++ Y) = some (t0, x2, b2) := by
    apply run_append_of _ e1 e2
  have hb2 : b2 = true := f2 (g1 rfl)
  obtain ⟨w', hw'len, hw'⟩ := shorten (prodδ δ s C hC) _ (X ++ Y) rfl hall
  have hcard : Fintype.card (Q × Fin C × Bool) = Fintype.card Q * (C * 2) := by
    simp [Fintype.card_prod]
  obtain ⟨a1, a2, a3⟩ := prod_sound δ s C hC w' s0 t0 ⟨0, hC⟩ x2 (decide (s0 = s)) true
    (by simpa [hb2] using hw')
  obtain ⟨a1', a2', -⟩ := prod_sound δ s C hC (X ++ Y) s0 t0 ⟨0, hC⟩ x2 (decide (s0 = s)) b2 hall
  rcases a3 rfl with h3 | ⟨u, v, e, hu⟩
  · have hs : s0 = s := by simpa using h3
    subst hs
    refine ⟨[], w', rfl, a1, by rw [← hcard]; simpa using hw'len, ?_⟩
    simp at a2 a2'
    exact (a2.symm.trans a2')
  · obtain ⟨z', hz', hz''⟩ := run_prefix δ (e ▸ a1 : run δ s0 (u ++ v) = some t0)
    rw [hu] at hz'; cases hz'
    refine ⟨u, v, hu, hz'', by rw [← e, ← hcard]; exact hw'len, ?_⟩
    rw [← e]
    simp at a2 a2'
    exact (a2.symm.trans a2')

theorem branch_words_aux {s : Q} (h : Branching δ s) :
    ∃ (c1 c2 : Fin k) (x y : List (Fin k)), c1 < c2 ∧ run δ s (c1 :: x) = some s ∧
      run δ s (c2 :: y) = some s ∧ (c1 :: x).length ≤ Fintype.card Q ∧
      (c2 :: y).length ≤ Fintype.card Q := by
  obtain ⟨c, c', q, q', hne, e, e', r, r'⟩ := h
  obtain ⟨p, hp⟩ := r
  obtain ⟨p', hp'⟩ := r'
  obtain ⟨p1, hp1, hp1'⟩ := shorten δ _ p rfl hp
  obtain ⟨p2, hp2, hp2'⟩ := shorten δ _ p' rfl hp'
  have u1 : run δ s (c :: p1) = some s := by simpa [run_cons, e] using hp1'
  have u2 : run δ s (c' :: p2) = some s := by simpa [run_cons, e'] using hp2'
  rcases lt_or_gt_of_ne hne with hlt | hlt
  · exact ⟨c, c', p1, p2, hlt, u1, u2, by simp; omega, by simp; omega⟩
  · exact ⟨c', c, p2, p1, hlt, u2, u1, by simp; omega, by simp; omega⟩

end Product


section CaseB
variable {Q : Type*} [Fintype Q] {k : ℕ} (δ : Q → Fin k → Option Q)

theorem caseB {M r : ℕ} (hM : 1 < M) (hr : 0 < r) (hk : (k : ZMod M) ^ r = 1) (hk2 : 2 ≤ k)
    {s0 s t0 : Q} {w : List (Fin k)} (h : run δ s0 w = some t0) (hbr : Branching δ s)
    (hvis : ∃ X Y, w = X ++ Y ∧ run δ s0 X = some s) :
    ∃ w', run δ s0 w' = some t0 ∧
      w'.length ≤ 4 * Fintype.card Q * k ^ (2 * Fintype.card Q) * r ∧
      ((val k w' : ℕ) : ZMod M) = ((val k w : ℕ) : ZMod M) := by
  obtain ⟨c1, c2, x, y, h12, e1, e2, l1, l2⟩ := branch_words_aux δ hbr
  obtain ⟨Ba, hBa⟩ : ∃ Ba, Ba = (c1 :: x) ++ (c2 :: y) := ⟨_, rfl⟩
  obtain ⟨Bb, hBb⟩ : ∃ Bb, Bb = (c2 :: y) ++ (c1 :: x) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = Ba.length := ⟨_, rfl⟩
  have hlenA : Ba.length = (c1 :: x).length + (c2 :: y).length := by rw [hBa, List.length_append]
  have hlenB : Bb.length = (c1 :: x).length + (c2 :: y).length := by
    rw [hBb, List.length_append, add_comm]
  have hdb : Bb.length = d := by rw [hd, hlenA, hlenB]
  have hda : Ba.length = d := hd.symm
  have hd1 : 1 ≤ d := by rw [hd, hlenA]; simp; omega
  have hd2 : d ≤ 2 * Fintype.card Q := by rw [hd, hlenA]; omega
  have hlt : val k Ba < val k Bb := by
    have e1' : Ba = c1 :: (x ++ c2 :: y) := by rw [hBa]; rfl
    have e2' : Bb = c2 :: (y ++ c1 :: x) := by rw [hBb]; rfl
    rw [e1', e2']
    apply val_lt_of_head k h12
    simp only [List.length_append, List.length_cons]
    omega
  obtain ⟨C, hv⟩ : ∃ C, val k Bb = val k Ba + C := ⟨val k Bb - val k Ba, by omega⟩
  have hC0 : 0 < C := by omega
  have hCd : C < k ^ d := by
    have := val_lt k Bb
    rw [hdb] at this; omega
  have rBa : run δ s Ba = some s := by rw [hBa]; exact run_append_of δ e1 e2
  have rBb : run δ s Bb = some s := by rw [hBb]; exact run_append_of δ e2 e1
  obtain ⟨X', Y', hX, hY, hlen, hmod⟩ := shorten_visit δ s C hC0 h hvis
  obtain ⟨z, hz⟩ := (Nat.modEq_iff_dvd.1 hmod.symm)
  have hz' : (val k (X' ++ Y') : ℤ) = (val k w : ℕ) + C * z := by linarith
  obtain ⟨l, hl, hval⟩ := core hM hr hk hk2 hd1 hda hdb hv X' Y' (val k w) z hz'
  refine ⟨X' ++ blocks Ba Bb l ++ Y', ?_, ?_, hval⟩
  · exact run_append_of δ (run_append_of δ hX (run_blocks δ rBa rBb l)) hY
  · have hP : C ≤ k ^ (2 * Fintype.card Q) :=
      le_trans hCd.le (Nat.pow_le_pow_right (by omega) hd2)
    have hP2 : k ^ d - 1 ≤ k ^ (2 * Fintype.card Q) :=
      le_trans (Nat.sub_le _ _) (Nat.pow_le_pow_right (by omega) hd2)
    have h1 : (X' ++ Y').length ≤ 2 * (Fintype.card Q * k ^ (2 * Fintype.card Q)) := by
      have : Fintype.card Q * (C * 2) ≤ Fintype.card Q * (k ^ (2 * Fintype.card Q) * 2) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hP)
      nlinarith
    have h2 : d * (r * (k ^ d - 1)) ≤ 2 * Fintype.card Q * (r * k ^ (2 * Fintype.card Q)) :=
      Nat.mul_le_mul hd2 (Nat.mul_le_mul_left _ hP2)
    have hlen' : (X' ++ blocks Ba Bb l ++ Y').length =
        (X' ++ Y').length + d * (r * (k ^ d - 1)) := by
      simp only [List.length_append, blocks_length hda hdb, hl]; ring
    rw [hlen']
    have hA : Fintype.card Q * k ^ (2 * Fintype.card Q) ≤
        Fintype.card Q * k ^ (2 * Fintype.card Q) * r := Nat.le_mul_of_pos_right _ hr
    nlinarith

end CaseB


section Main

/-- The constant of the residue-length lemma for automata with `N` states and base `k`. -/
def D (N k : ℕ) : ℕ := N * (N + 1) + N ^ 2 * k ^ N + 4 * N * k ^ (2 * N)

variable {Q : Type*} [Fintype Q] {k : ℕ} (δ : Q → Fin k → Option Q)

theorem residue_length_aux {M r : ℕ} (hM : 1 < M) (hr : 0 < r) (hk : (k : ZMod M) ^ r = 1)
    (hk2 : 2 ≤ k) {s0 t0 : Q} {w : List (Fin k)} (h : run δ s0 w = some t0) :
    ∃ w', run δ s0 w' = some t0 ∧ w'.length ≤ D (Fintype.card Q) k * r ∧
      ((val k w' : ℕ) : ZMod M) = ((val k w : ℕ) : ZMod M) := by
  by_cases hv : ∃ X Y s, w = X ++ Y ∧ run δ s0 X = some s ∧ Branching δ s
  · obtain ⟨X, Y, s, hw, hs, hb⟩ := hv
    obtain ⟨w', a, b, c⟩ := caseB δ hM hr hk hk2 h hb ⟨X, Y, hw, hs⟩
    exact ⟨w', a, le_trans b (Nat.mul_le_mul_right r (by unfold D; omega)), c⟩
  · have hnb : NBPath δ s0 w :=
      nbPath_of_visits δ w s0 (fun X Y s hw hs hb => hv ⟨X, Y, s, hw, hs, hb⟩)
    have hrk : rank δ s0 ≤ Fintype.card Q := Finset.card_le_univ _
    obtain ⟨w', a, b, c⟩ := caseA δ hk hr hk2 (Fintype.card Q) s0 t0 w hrk hnb h
    refine ⟨w', b, le_trans a ?_, c.2.symm⟩
    set N := Fintype.card Q
    have e : N * (segBound N k r + 1) = N * (N + 1) + N ^ 2 * k ^ N * r := by
      unfold segBound; ring
    have hA : N * (N + 1) ≤ N * (N + 1) * r := Nat.le_mul_of_pos_right _ hr
    have : D N k * r = N * (N + 1) * r + N ^ 2 * k ^ N * r + 4 * N * k ^ (2 * N) * r := by
      unfold D; ring
    nlinarith [Nat.zero_le (4 * N * k ^ (2 * N) * r)]

theorem order_facts {M : ℕ} (hM : 1 < M) (hc : Nat.Coprime M k) :
    0 < orderOf (k : ZMod M) ∧ (k : ZMod M) ^ orderOf (k : ZMod M) = 1 := by
  have : NeZero M := ⟨by omega⟩
  have h := ZMod.pow_totient (ZMod.unitOfCoprime k hc.symm)
  have hk' : (k : ZMod M) ^ Nat.totient M = 1 := by
    have := congrArg Units.val h
    rw [Units.val_pow_eq_pow_val, ZMod.coe_unitOfCoprime, Units.val_one] at this
    exact this
  refine ⟨orderOf_pos_iff.2 (isOfFinOrder_iff_pow_eq_one.2 ⟨Nat.totient M,
    Nat.totient_pos.2 (by omega), hk'⟩), pow_orderOf_eq_one _⟩

/-- **Residue-length lemma.** For a deterministic base-`k` digit automaton with `N` states, any
start and end states and any modulus `M > 1` coprime to `k`, every residue modulo `M` attained
by a path from the start to the end is attained by a path of length at most
`D N k * ord_M(k)`. -/
theorem residue_length_fintype (hk2 : 2 ≤ k) {M : ℕ} (hM : 1 < M) (hc : Nat.Coprime M k)
    {s0 t0 : Q} {w : List (Fin k)} (h : run δ s0 w = some t0) :
    ∃ w', run δ s0 w' = some t0 ∧ w'.length ≤ D (Fintype.card Q) k * orderOf (k : ZMod M) ∧
      ((val k w' : ℕ) : ZMod M) = ((val k w : ℕ) : ZMod M) := by
  obtain ⟨h1, h2⟩ := order_facts hM hc
  exact residue_length_aux δ hM h1 h2 hk2 h

end Main

/-- **Residue-length lemma (bounded partial component of Shallit's divisibility problem).**
For all `N` and every base `k ≥ 2` there is `D` such that for every deterministic partial
base-`k` digit automaton on `N` states, all states `s`, `t`, every modulus `M > 1` coprime to
`k`, and every digit word `w` leading from `s` to `t`, some digit word `w'` leading from `s` to
`t` has length at most `D * orderOf (k : ZMod M)` and the same numerical residue modulo `M`. -/
theorem shallit_residue_length (N k : ℕ) (hk2 : 2 ≤ k) :
    ∃ D : ℕ, ∀ (δ : Fin N → Fin k → Option (Fin N)) (s t : Fin N) (M : ℕ), 1 < M →
      Nat.Coprime M k → ∀ w : List (Fin k), run δ s w = some t →
        ∃ w' : List (Fin k), run δ s w' = some t ∧ w'.length ≤ D * orderOf (k : ZMod M) ∧
          ((val k w' : ℕ) : ZMod M) = ((val k w : ℕ) : ZMod M) := by
  refine ⟨D N k, fun δ s t M hM hc w h => ?_⟩
  have := residue_length_fintype δ hk2 hM hc h
  simpa using this

end ShallitResidueLength
