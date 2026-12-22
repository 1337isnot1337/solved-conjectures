import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Nat.Bits
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

/-!
# Erdős 609: graph lemmas

Graph-theoretic part of Section 3 of `results/erdos-609-short-odd-cycles/PROOF.md`.

* `exists_odd_cycle`: an odd closed walk contains an odd cycle no longer than itself.
* `PR G b x z` says that there is a walk from `x` to `z` whose length has parity `b`;
  `pd G b x z` is the least such length.  These are the distances `d(x^±, z^+)` in the
  bipartite double cover.
* `pd_adj`: along an edge `xy` the distances `d_b(x, z)` and `d_{!b}(y, z)` differ by one.
* `sq_sub_sq`: the scalar identity `q^d - q^e = β s(d) s(e) q^{d/2} q^{e/2}` with `q = p²`.
-/

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace Erdos609ShortOddCycles

open SimpleGraph

section Graph

variable {V : Type*} [DecidableEq V] {G : SimpleGraph V}

/-- A walk is either a path, or it revisits some vertex. -/
theorem path_or_loop : ∀ {y v : V} (q : G.Walk y v), q.IsPath ∨
    ∃ u, ∃ a : G.Walk y u, ∃ b : G.Walk u u, ∃ c : G.Walk u v,
      0 < b.length ∧ q.length = a.length + b.length + c.length
  | _, _, .nil => Or.inl Walk.IsPath.nil
  | x, _, .cons (v := y') h q => by
    rcases path_or_loop q with hp | ⟨u, a, b, c, hb, hl⟩
    · by_cases hx : x ∈ q.support
      · right
        refine ⟨x, .nil, .cons h (q.takeUntil x hx), q.dropUntil x hx, by simp, ?_⟩
        have := congrArg Walk.length (q.take_spec hx)
        rw [Walk.length_append] at this
        simp only [Walk.length_cons, Walk.length_nil]
        omega
      · left
        exact (Walk.cons_isPath_iff h q).mpr ⟨hp, hx⟩
    · right
      exact ⟨u, .cons h a, b, c, hb, by simp only [Walk.length_cons, hl]; ring⟩

/-- An odd closed walk contains an odd cycle of at most the same length. -/
theorem exists_odd_cycle : ∀ (n : ℕ) {v : V} (w : G.Walk v v), w.length = n → Odd n →
    ∃ u, ∃ c : G.Walk u u, c.IsCycle ∧ Odd c.length ∧ c.length ≤ n := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro v w hw hodd
  cases w with
  | nil =>
    simp only [Walk.length_nil] at hw
    subst hw
    exact absurd hodd (by decide)
  | cons h q =>
    rename_i y
    rcases path_or_loop q with hp | ⟨u, a, b, c, hb, hl⟩
    · refine ⟨_, Walk.cons h q, ?_, hw ▸ hodd, hw.le⟩
      rw [Walk.isCycle_iff_isPath_tail_and_le_length]
      refine ⟨by simpa using hp, ?_⟩
      simp only [Walk.length_cons] at hw ⊢
      have hq0 : q.length ≠ 0 := by
        intro h0
        have := Walk.eq_of_length_eq_zero h0
        subst this
        exact h.ne rfl
      have hq1 : q.length ≠ 1 := by
        intro h1
        rw [h1] at hw
        subst hw
        exact absurd hodd (by decide)
      omega
    · simp only [Walk.length_cons] at hw
      rcases Nat.even_or_odd b.length with hbe | hbo
      · have hlen : (Walk.cons h (a.append c)).length = a.length + c.length + 1 := by
          simp [Walk.length_append]
        have hodd' : Odd (a.length + c.length + 1) := by
          rw [Nat.odd_iff] at hodd ⊢
          rw [Nat.even_iff] at hbe
          omega
        obtain ⟨u', c', h1, h2, h3⟩ :=
          ih (a.length + c.length + 1) (by omega) (Walk.cons h (a.append c)) hlen hodd'
        exact ⟨u', c', h1, h2, by omega⟩
      · obtain ⟨u', c', h1, h2, h3⟩ := ih b.length (by omega) b rfl hbo
        exact ⟨u', c', h1, h2, by omega⟩

/-- Walks from `x` to `z` of parity `b`. -/
def PR (G : SimpleGraph V) (b : Bool) (x z : V) : Prop :=
  ∃ n : ℕ, n.bodd = b ∧ ∃ w : G.Walk x z, w.length = n

/-- The least length of a walk from `x` to `z` of parity `b` (or `0` if there is none). -/
noncomputable def pd (G : SimpleGraph V) (b : Bool) (x z : V) : ℕ := by
  classical exact if h : PR G b x z then Nat.find h else 0

theorem pd_spec {b : Bool} {x z : V} (h : PR G b x z) :
    (pd G b x z).bodd = b ∧ ∃ w : G.Walk x z, w.length = pd G b x z := by
  classical
  have := Nat.find_spec h
  simp only [pd, h, dite_true]
  convert this

theorem pd_le {x z : V} (w : G.Walk x z) :
    PR G w.length.bodd x z ∧ pd G w.length.bodd x z ≤ w.length := by
  classical
  have h : PR G w.length.bodd x z := ⟨w.length, rfl, w, rfl⟩
  refine ⟨h, ?_⟩
  simp only [pd, h, dite_true]
  convert Nat.find_min' h ⟨rfl, w, rfl⟩

theorem PR_self (x : V) : PR G false x x ∧ pd G false x x = 0 := by
  have := pd_le (G := G) (Walk.nil : G.Walk x x)
  simp only [Walk.length_nil, Nat.bodd_zero, nonpos_iff_eq_zero] at this
  exact this

theorem PR_adj {b : Bool} {x y z : V} (h : G.Adj x y) : PR G b x z ↔ PR G (!b) y z := by
  constructor
  · rintro ⟨n, hn, w, rfl⟩
    refine ⟨(Walk.cons h.symm w).length, ?_, _, rfl⟩
    simp [Walk.length_cons, Nat.bodd_succ, hn]
  · rintro ⟨n, hn, w, rfl⟩
    refine ⟨(Walk.cons h w).length, ?_, _, rfl⟩
    simp [Walk.length_cons, Nat.bodd_succ, hn]

theorem pd_adj {b : Bool} {x y z : V} (h : G.Adj x y) (hp : PR G b x z) :
    pd G b x z = pd G (!b) y z + 1 ∨ pd G (!b) y z = pd G b x z + 1 := by
  have hq : PR G (!b) y z := (PR_adj h).mp hp
  obtain ⟨h1, w1, hw1⟩ := pd_spec hp
  obtain ⟨h2, w2, hw2⟩ := pd_spec hq
  have e1 := pd_le (Walk.cons h w2)
  have e2 := pd_le (Walk.cons h.symm w1)
  simp only [Walk.length_cons, Nat.bodd_succ, hw2, hw1, h1, h2, Bool.not_not] at e1 e2
  have hne : pd G b x z ≠ pd G (!b) y z := by
    intro heq
    rw [heq] at h1
    rw [h1] at h2
    cases b <;> simp at h2
  omega

/-- Without short odd cycles, an even and an odd walk from `x` to `z` cannot both be short. -/
theorem pd_sum_gt {L : ℕ}
    (hno : ∀ v (c : G.Walk v v), c.IsCycle → Odd c.length → L < c.length)
    {x z : V} (h0 : PR G false x z) (h1 : PR G true x z) :
    L < pd G false x z + pd G true x z := by
  obtain ⟨e0, w0, hw0⟩ := pd_spec h0
  obtain ⟨e1, w1, hw1⟩ := pd_spec h1
  have hlen : (w0.append w1.reverse).length = pd G false x z + pd G true x z := by
    simp [Walk.length_append, Walk.length_reverse, hw0, hw1]
  have hodd : Odd (pd G false x z + pd G true x z) := by
    rw [Nat.odd_iff, Nat.mod_two_of_bodd, Nat.bodd_add, e0, e1]
    rfl
  obtain ⟨u, c, hc, hco, hcl⟩ := exists_odd_cycle _ _ hlen hodd
  have := hno u c hc hco
  omega

end Graph

/-! ### The scalar identity -/

/-- `s(d) = (-1)^{⌊d/2⌋}`. -/
noncomputable def sgn (n : ℕ) : ℝ := (-1) ^ (n / 2)

theorem sgn_mul_self (n : ℕ) : sgn n * sgn n = 1 := by
  unfold sgn
  rw [← mul_pow]
  norm_num

/-- For `d` even, `e` odd and `|d - e| = 1`:
`(p^d)² - (p^e)² = ((1 - p²)/p) s(d) s(e) p^d p^e`. -/
theorem sq_sub_sq {p : ℝ} (hp : 0 < p) {d e : ℕ} (hd : d.bodd = false) (he : e.bodd = true)
    (hde : d = e + 1 ∨ e = d + 1) :
    (p ^ d) ^ 2 - (p ^ e) ^ 2 = (1 - p ^ 2) / p * (sgn d * sgn e) * (p ^ d * p ^ e) := by
  have hd2 : d % 2 = 0 := by rw [Nat.mod_two_of_bodd, hd]; rfl
  have hσ : ∀ t : ℕ, (-1 : ℝ) ^ t * (-1) ^ t = 1 := fun t => by rw [← mul_pow]; norm_num
  rcases hde with rfl | rfl
  · obtain ⟨t, rfl⟩ : ∃ t, e = 2 * t + 1 := ⟨e / 2, by omega⟩
    have h1 : sgn (2 * t + 1 + 1) = -(-1) ^ t := by
      rw [sgn, show (2 * t + 1 + 1) / 2 = t + 1 by omega, pow_succ]; ring
    have h2 : sgn (2 * t + 1) = (-1) ^ t := by rw [sgn, show (2 * t + 1) / 2 = t by omega]
    have h3 : sgn (2 * t + 1 + 1) * sgn (2 * t + 1) = -1 := by
      rw [h1, h2]; linarith [hσ t]
    rw [h3]
    field_simp
    ring
  · obtain ⟨t, rfl⟩ : ∃ t, d = 2 * t := ⟨d / 2, by omega⟩
    have h1 : sgn (2 * t + 1) = (-1) ^ t := by rw [sgn, show (2 * t + 1) / 2 = t by omega]
    have h2 : sgn (2 * t) = (-1) ^ t := by rw [sgn, show (2 * t) / 2 = t by omega]
    have h3 : sgn (2 * t) * sgn (2 * t + 1) = 1 := by rw [h1, h2]; exact hσ t
    rw [h3]
    field_simp
    ring

end Erdos609ShortOddCycles
