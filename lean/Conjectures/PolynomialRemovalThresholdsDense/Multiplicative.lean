import Conjectures.PolynomialRemovalThresholdsDense.Defs
import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Push

/-!
# Circular colourings of categorical products

If `2 ≤ r < 4` and the categorical product `A × B` has an `r`-circular colouring, then `A` or `B`
has one. For `r = p/q` this is the theorem of Häggkvist, Hell, Miller and Neumann Lara (odd cycles)
and Tardif (all `K_{p/q}` with `2 ≤ p/q < 4`) that these graphs are multiplicative. The proof here
counts how often closed walks wind around the circle: closed walks of length four are trivial for
`r < 4`, and averaging a colouring over the two ends of an edge of `B` gives a colouring of `A`
unless a parity obstruction occurs, which then does not occur for `B`.
-/

namespace PolynomialRemovalThresholdsDense

open SimpleGraph Finset

/-! ## Representatives of points of the circle -/

/-- The representative in `[0, 1)` of a point of the circle. -/
noncomputable def rep (z : UnitAddCircle) : ℝ := (AddCircle.equivIco 1 0 z : ℝ)

theorem rep_mem (z : UnitAddCircle) : 0 ≤ rep z ∧ rep z < 1 := by
  have := (AddCircle.equivIco 1 0 z).2
  simpa [rep] using this

@[simp] theorem coe_rep (z : UnitAddCircle) : ((rep z : ℝ) : UnitAddCircle) = z :=
  AddCircle.coe_equivIco

theorem coe_eq_zero_iff_int {x : ℝ} : (x : UnitAddCircle) = 0 ↔ ∃ n : ℤ, x = n := by
  rw [AddCircle.coe_eq_zero_iff]
  simp [eq_comm]

theorem norm_coe_le_abs_sub (x : ℝ) (n : ℤ) : ‖(x : UnitAddCircle)‖ ≤ |x - n| := by
  rw [UnitAddCircle.norm_eq]
  exact round_le x n

theorem norm_coe_eq_abs {x : ℝ} (h : |x| ≤ 1 / 2) : ‖(x : UnitAddCircle)‖ = |x| :=
  (AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).2 (by simpa using h)

theorem norm_le_rep (z : UnitAddCircle) : ‖z‖ ≤ rep z ∧ ‖z‖ ≤ 1 - rep z := by
  have h := rep_mem z
  constructor
  · have := norm_coe_le_abs_sub (rep z) 0
    rwa [coe_rep, Int.cast_zero, sub_zero, abs_of_nonneg h.1] at this
  · have := norm_coe_le_abs_sub (rep z) 1
    rwa [coe_rep, Int.cast_one, abs_sub_comm, abs_of_nonneg (by linarith)] at this

theorem norm_coe_ge {s x : ℝ} (h0 : s ≤ x) (h1 : x ≤ 1 - s) :
    s ≤ ‖(x : UnitAddCircle)‖ := by
  by_cases h : x ≤ 1 / 2 ∧ -(1 / 2) ≤ x
  · rw [norm_coe_eq_abs (abs_le.2 ⟨h.2, h.1⟩)]
    exact h0.trans (le_abs_self x)
  by_cases h2 : 1 / 2 < x ∧ x ≤ 3 / 2
  · have h3 : (x : UnitAddCircle) = ((x - 1 : ℝ) : UnitAddCircle) := by
      rw [AddCircle.coe_sub, AddCircle.coe_period, sub_zero]
    rw [h3, norm_coe_eq_abs (abs_le.2 ⟨by linarith, by linarith⟩)]
    linarith [neg_le_abs (x - 1)]
  · refine le_trans ?_ (norm_nonneg _)
    by_contra hs
    push Not at hs
    exact h2 ⟨by by_contra h3; exact h ⟨by linarith, by linarith⟩, by linarith⟩

theorem rep_add_rep_neg {z : UnitAddCircle} (hz : z ≠ 0) : rep z + rep (-z) = 1 := by
  have h1 := rep_mem z
  have h2 := rep_mem (-z)
  have h : ((rep z + rep (-z) : ℝ) : UnitAddCircle) = 0 := by simp
  obtain ⟨n, hn⟩ := coe_eq_zero_iff_int.1 h
  have h3 : rep z ≠ 0 := fun h => hz (by rw [← coe_rep z, h]; simp)
  have h4 : 0 < rep z := lt_of_le_of_ne h1.1 (Ne.symm h3)
  have h5 : (0 : ℝ) < n := by linarith
  have h6 : (n : ℝ) < 2 := by linarith
  have h7 : 0 < n := by exact_mod_cast h5
  have h8 : n < 2 := by exact_mod_cast h6
  have : n = 1 := by omega
  rw [hn, this, Int.cast_one]

/-! ## Walk sums and potentials -/

/-- The sum of `T` along a walk. -/
def walkSum {V : Type*} {G : SimpleGraph V} (T : V → V → ℝ) : ∀ {u v : V}, G.Walk u v → ℝ
  | _, _, .nil => 0
  | u, _, .cons (v := v) _ p => T u v + walkSum T p

theorem walkSum_append {V : Type*} {G : SimpleGraph V} (T : V → V → ℝ) {u v w : V}
    (p : G.Walk u v) (q : G.Walk v w) : walkSum T (p.append q) = walkSum T p + walkSum T q := by
  induction p with
  | nil => simp [walkSum]
  | cons h p ih => simp [walkSum, ih, add_assoc]

theorem walkSum_reverse {V : Type*} {G : SimpleGraph V} (T : V → V → ℝ)
    (hT : ∀ u v, G.Adj u v → T u v + T v u = 1) {u v : V} (p : G.Walk u v) :
    walkSum T p.reverse = p.length - walkSum T p := by
  induction p with
  | nil => simp [walkSum]
  | @cons a b c h p ih =>
    rw [Walk.reverse_cons, walkSum_append, ih]
    simp only [walkSum, Walk.length_cons, Nat.cast_add, Nat.cast_one]
    linarith [hT a b h]

theorem walkSum_eq_sum {V : Type*} {G : SimpleGraph V} (T : V → V → ℝ) {u v : V}
    (p : G.Walk u v) :
    walkSum T p = ∑ i ∈ range p.length, T (p.getVert i) (p.getVert (i + 1)) := by
  induction p with
  | nil => simp [walkSum]
  | cons h p ih =>
    rw [Walk.length_cons, sum_range_succ', walkSum, ih, add_comm]
    simp

/-- If all closed walks have an integral sum, then `T` is a difference on the circle. -/
theorem exists_potential {V : Type*} {G : SimpleGraph V} (hG : G.Connected) (T : V → V → ℝ)
    (hT : ∀ u v, G.Adj u v → T u v + T v u = 1)
    (hc : ∀ (u : V) (p : G.Walk u u), ∃ n : ℤ, walkSum T p = n) :
    ∃ θ : V → UnitAddCircle, ∀ u v, G.Adj u v → θ v - θ u = (T u v : UnitAddCircle) := by
  obtain ⟨b⟩ := hG.nonempty
  choose w _ using fun v => (hG.preconnected b v).exists_walk_length_eq_dist
  refine ⟨fun v => (walkSum T (w v) : ℝ), fun u v h => ?_⟩
  obtain ⟨n, hn⟩ := hc b (((w u).append (.cons h .nil)).append (w v).reverse)
  rw [walkSum_append, walkSum_append, walkSum_reverse T hT] at hn
  simp only [walkSum] at hn
  rw [← AddCircle.coe_sub, ← sub_eq_zero, ← AddCircle.coe_sub, coe_eq_zero_iff_int]
  exact ⟨(w v).length - n, by push_cast; linarith⟩

/-! ## The parity argument -/

theorem circularColourable_of_two_colorable {V : Type*} {G : SimpleGraph V} {r : ℝ} (hr : 2 ≤ r)
    (h : G.Colorable 2) : CircularColourable G r := by
  obtain ⟨c⟩ := h
  refine ⟨fun v => (((c v : ℕ) : ℝ) / 2 : ℝ), fun u v huv => ?_⟩
  have h1 : 1 / r ≤ 1 / 2 := one_div_le_one_div_of_le two_pos hr
  have h2 := c.valid huv
  rw [← AddCircle.coe_sub]
  have h3 : ((c v : ℕ) : ℝ) / 2 - ((c u : ℕ) : ℝ) / 2 = 1 / 2 ∨
      ((c v : ℕ) : ℝ) / 2 - ((c u : ℕ) : ℝ) / 2 = -(1 / 2) := by
    generalize c v = x at *
    generalize c u = y at *
    fin_cases x <;> fin_cases y <;> simp_all
  rw [norm_coe_eq_abs] <;> rcases h3 with h3 | h3 <;> rw [h3] <;> norm_num [abs_of_pos] <;>
    simpa using h1

section Torus

variable {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℝ}
  {θ : A × B → UnitAddCircle}

/-- The length of the step from `x` to `y`, in `[0, 1)`. -/
noncomputable def step (θ : A × B → UnitAddCircle) (x y : A × B) : ℝ := rep (θ y - θ x)

theorem step_bounds (hr : 2 ≤ r) (hθ : IsCircularColouring (catProd G H) r θ) {a a' : A} {b b' : B}
    (ha : G.Adj a a') (hb : H.Adj b b') :
    1 / r ≤ step θ (a, b) (a', b') ∧ step θ (a, b) (a', b') ≤ 1 - 1 / r ∧
      step θ (a, b) (a', b') + step θ (a', b') (a, b) = 1 := by
  have h := hθ (a, b) (a', b') ⟨ha, hb⟩
  have h1 := norm_le_rep (θ (a', b') - θ (a, b))
  have h0 : 0 < 1 / r := by positivity
  refine ⟨h.trans h1.1, by unfold step; linarith, ?_⟩
  unfold step
  rw [← neg_sub (θ (a', b')) (θ (a, b))]
  refine rep_add_rep_neg fun h2 => ?_
  rw [h2, norm_zero] at h
  linarith

/-- Closed walks of length four have sum two. -/
theorem four_cycle (hr : 2 ≤ r) (hr4 : r < 4) (hθ : IsCircularColouring (catProd G H) r θ)
    {a x x' : A} {b b' b'' : B} (hx : G.Adj a x) (hx' : G.Adj a x') (h1 : H.Adj b b')
    (h2 : H.Adj b'' b') :
    step θ (a, b) (x, b') - step θ (a, b'') (x, b') =
      step θ (a, b) (x', b') - step θ (a, b'') (x', b') := by
  obtain ⟨p1, p2, p3⟩ := step_bounds hr hθ hx h1
  obtain ⟨q1, q2, q3⟩ := step_bounds hr hθ hx h2
  obtain ⟨s1, s2, s3⟩ := step_bounds hr hθ hx' h1
  obtain ⟨t1, t2, t3⟩ := step_bounds hr hθ hx' h2
  have h0 : 1 / 4 < 1 / r := one_div_lt_one_div_of_lt (by linarith) hr4
  have h : ((step θ (a, b) (x, b') - step θ (a, b'') (x, b') - step θ (a, b) (x', b')
      + step θ (a, b'') (x', b') : ℝ) : UnitAddCircle) = 0 := by
    simp only [step, AddCircle.coe_sub, AddCircle.coe_add, coe_rep]
    abel
  obtain ⟨n, hn⟩ := coe_eq_zero_iff_int.1 h
  have h5 : (n : ℝ) < 1 := by linarith
  have h6 : (-1 : ℝ) < n := by linarith
  have h7 : n < 1 := by exact_mod_cast h5
  have h8 : -1 < n := by exact_mod_cast h6
  have : n = 0 := by omega
  rw [this] at hn
  push_cast at hn
  linarith

/-- The averaged step in `A` along the edge `b b'` of `B`. -/
noncomputable def avgStep (θ : A × B → UnitAddCircle) (b b' : B) (a a' : A) : ℝ :=
  (step θ (a, b) (a', b') + step θ (a, b') (a', b)) / 2

theorem avgStep_swap (b b' : B) : avgStep θ b b' = avgStep θ b' b := by
  funext a a'
  rw [avgStep, avgStep, add_comm]

theorem walkSum_avgStep_eq (hr : 2 ≤ r) (hr4 : r < 4) (hθ : IsCircularColouring (catProd G H) r θ)
    {b b' b'' : B} (h1 : H.Adj b b') (h2 : H.Adj b'' b') {u : A} (p : G.Walk u u) :
    walkSum (avgStep θ b b') p = walkSum (avgStep θ b'' b') p := by
  suffices h : ∀ {u v : A} (p : G.Walk u v), ∀ x y, G.Adj u x → G.Adj v y →
      2 * (walkSum (avgStep θ b b') p - walkSum (avgStep θ b'' b') p) =
        (step θ (u, b) (x, b') - step θ (u, b'') (x, b')) -
          (step θ (v, b) (y, b') - step θ (v, b'') (y, b')) by
    cases p with
    | nil => rfl
    | @cons _ x _ hx p =>
      have := h (.cons hx p) x x hx hx
      linarith
  intro u v p
  induction p with
  | nil =>
    intro x y hx hy
    simp only [walkSum]
    linarith [four_cycle hr hr4 hθ hx hy h1 h2]
  | @cons u w v h p ih =>
    intro x y hx hy
    have h3 := ih u y h.symm hy
    have h4 := four_cycle hr hr4 hθ hx h h1 h2
    have h5 := (step_bounds hr hθ h h1.symm).2.2
    have h6 := (step_bounds hr hθ h h2.symm).2.2
    simp only [walkSum, avgStep] at h3 ⊢
    linarith

theorem walkSum_avgStep_const (hr : 2 ≤ r) (hr4 : r < 4)
    (hθ : IsCircularColouring (catProd G H) r θ) (hH : H.Connected)
    {b b' c c' : B} (hb : H.Adj b b') (hc : H.Adj c c') {u : A} (p : G.Walk u u) :
    walkSum (avgStep θ b b') p = walkSum (avgStep θ c c') p := by
  obtain ⟨w⟩ := hH.preconnected b c
  induction w generalizing b' with
  | nil =>
    rw [avgStep_swap, avgStep_swap _ c', walkSum_avgStep_eq hr hr4 hθ hb.symm hc.symm]
  | @cons b x c h w ih =>
    rw [← ih h.symm hc, avgStep_swap b b', walkSum_avgStep_eq hr hr4 hθ hb.symm h.symm]

end Torus

theorem sum_getVert_int {V : Type*} {G : SimpleGraph V} {u : V} (p : G.Walk u u)
    (g : V → UnitAddCircle) :
    ∑ i ∈ range p.length, (g (p.getVert (i + 1)) - g (p.getVert i)) = 0 := by
  rw [sum_range_sub (fun i => g (p.getVert i))]
  simp

theorem coe_sum {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    ((∑ i ∈ s, f i : ℝ) : UnitAddCircle) = ∑ i ∈ s, (f i : UnitAddCircle) :=
  map_sum (QuotientAddGroup.mk' _) f s

/-- Twice the averaged sum over a closed walk is an integer. -/
theorem two_mul_walkSum_avgStep {A B : Type*} {G : SimpleGraph A} (θ : A × B → UnitAddCircle)
    (b b' : B) {u : A} (p : G.Walk u u) : ∃ n : ℤ, 2 * walkSum (avgStep θ b b') p = n := by
  rw [← coe_eq_zero_iff_int, walkSum_eq_sum, mul_sum, coe_sum,
    ← sum_getVert_int p (fun a => θ (a, b) + θ (a, b'))]
  refine sum_congr rfl fun i _ => ?_
  rw [avgStep, mul_div_cancel₀ _ two_ne_zero, AddCircle.coe_add, step, step, coe_rep, coe_rep]
  abel

/-- The colouring of the product with exchanged factors. -/
theorem swap_colouring {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℝ}
    {θ : A × B → UnitAddCircle} (hθ : IsCircularColouring (catProd G H) r θ) :
    IsCircularColouring (catProd H G) r (θ ∘ Prod.swap) :=
  fun u v h => hθ u.swap v.swap ⟨h.2, h.1⟩

/-- The relation between the averaged sums over closed walks `p` in `A` and `q` in `B`. -/
theorem torus {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℝ}
    {θ : A × B → UnitAddCircle} (hr : 2 ≤ r) (hr4 : r < 4)
    (hθ : IsCircularColouring (catProd G H) r θ) (hG : G.Connected) (hH : H.Connected)
    {a a' : A} {b b' : B} (ha : G.Adj a a') (hb : H.Adj b b') {u : A} (p : G.Walk u u) {v : B}
    (q : H.Walk v v) :
    ∃ n : ℤ, 2 * q.length * walkSum (avgStep θ b b') p +
      2 * p.length * walkSum (avgStep (θ ∘ Prod.swap) a a') q = 2 * n + p.length * q.length := by
  let P := p.getVert
  let Q := q.getVert
  have hP : ∀ i ∈ range p.length, G.Adj (P i) (P (i + 1)) := fun i hi =>
    p.adj_getVert_succ (mem_range.1 hi)
  have hQ : ∀ i ∈ range q.length, H.Adj (Q i) (Q (i + 1)) := fun i hi =>
    q.adj_getVert_succ (mem_range.1 hi)
  have hn : ∃ n : ℤ, ∑ i ∈ range p.length, ∑ j ∈ range q.length,
      step θ (P i, Q j) (P (i + 1), Q (j + 1)) = n := by
    rw [← coe_eq_zero_iff_int, coe_sum]
    simp_rw [coe_sum, step, coe_rep]
    have h1 : ∀ i j, θ (P (i + 1), Q (j + 1)) - θ (P i, Q j) =
        (θ (P (i + 1), Q (j + 1)) - θ (P (i + 1), Q j)) +
          (θ (P (i + 1), Q j) - θ (P i, Q j)) := fun i j => by abel
    simp_rw [h1, sum_add_distrib]
    rw [sum_eq_zero fun i _ => sum_getVert_int q (fun x => θ (P (i + 1), x)), zero_add, sum_comm]
    exact sum_eq_zero fun j _ => sum_getVert_int p (fun x => θ (x, Q j))
  obtain ⟨n, hn⟩ := hn
  have e1 : 2 * q.length * walkSum (avgStep θ b b') p =
      ∑ i ∈ range p.length, ∑ j ∈ range q.length,
        (step θ (P i, Q j) (P (i + 1), Q (j + 1)) + step θ (P i, Q (j + 1)) (P (i + 1), Q j)) := by
    rw [sum_comm]
    have : ∀ j ∈ range q.length, ∑ i ∈ range p.length,
        (step θ (P i, Q j) (P (i + 1), Q (j + 1)) + step θ (P i, Q (j + 1)) (P (i + 1), Q j)) =
          2 * walkSum (avgStep θ b b') p := fun j hj => by
      rw [walkSum_avgStep_const hr hr4 hθ hH hb (hQ j hj), walkSum_eq_sum, mul_sum]
      exact sum_congr rfl fun i _ => by rw [avgStep, mul_div_cancel₀ _ two_ne_zero]
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    ring
  have e2 : 2 * p.length * walkSum (avgStep (θ ∘ Prod.swap) a a') q =
      ∑ i ∈ range p.length, ∑ j ∈ range q.length,
        (step θ (P i, Q j) (P (i + 1), Q (j + 1)) +
          (1 - step θ (P i, Q (j + 1)) (P (i + 1), Q j))) := by
    have : ∀ i ∈ range p.length, ∑ j ∈ range q.length,
        (step θ (P i, Q j) (P (i + 1), Q (j + 1)) +
          (1 - step θ (P i, Q (j + 1)) (P (i + 1), Q j))) =
          2 * walkSum (avgStep (θ ∘ Prod.swap) a a') q := fun i hi => by
      rw [walkSum_avgStep_const hr hr4 (swap_colouring hθ) hG ha (hP i hi), walkSum_eq_sum,
        mul_sum]
      refine sum_congr rfl fun j hj => ?_
      rw [avgStep, mul_div_cancel₀ _ two_ne_zero,
        ← (step_bounds hr hθ (hP i hi) (hQ j hj).symm).2.2, add_sub_cancel_left]
      rfl
    rw [sum_congr rfl this, sum_const, card_range, nsmul_eq_mul]
    ring
  refine ⟨n, ?_⟩
  rw [e1, e2, ← hn, ← sum_add_distrib, mul_sum]
  have : ∀ i ∈ range p.length, (∑ j ∈ range q.length,
      (step θ (P i, Q j) (P (i + 1), Q (j + 1)) + step θ (P i, Q (j + 1)) (P (i + 1), Q j)) +
      ∑ j ∈ range q.length, (step θ (P i, Q j) (P (i + 1), Q (j + 1)) +
          (1 - step θ (P i, Q (j + 1)) (P (i + 1), Q j)))) =
      2 * ∑ j ∈ range q.length, step θ (P i, Q j) (P (i + 1), Q (j + 1)) + q.length := by
    intro i _
    rw [← sum_add_distrib, mul_sum]
    have h : (q.length : ℝ) = ∑ _j ∈ range q.length, (1 : ℝ) := by simp
    rw [h, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => by ring
  rw [sum_congr rfl this, sum_add_distrib]
  simp

/-- If all averaged sums over closed walks are integers, the factor has a circular colouring. -/
theorem colourable_of_sums {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℝ}
    {θ : A × B → UnitAddCircle} (hr : 2 ≤ r) (hθ : IsCircularColouring (catProd G H) r θ)
    (hG : G.Connected) {b b' : B} (hb : H.Adj b b')
    (h : ∀ (u : A) (p : G.Walk u u), ∃ n : ℤ, walkSum (avgStep θ b b') p = n) :
    CircularColourable G r := by
  obtain ⟨φ, hφ⟩ := exists_potential hG (avgStep θ b b') (fun u v huv => by
    have h1 := (step_bounds hr hθ huv hb).2.2
    have h2 := (step_bounds hr hθ huv hb.symm).2.2
    simp only [avgStep]
    linarith) h
  refine ⟨φ, fun u v huv => ?_⟩
  obtain ⟨p1, p2, -⟩ := step_bounds hr hθ huv hb
  obtain ⟨q1, q2, -⟩ := step_bounds hr hθ huv hb.symm
  rw [hφ u v huv]
  exact norm_coe_ge (by rw [avgStep]; linarith) (by rw [avgStep]; linarith)

/-- Connected case of the theorem on products. -/
theorem multiplicative_connected {A B : Type*} {G : SimpleGraph A} {H : SimpleGraph B} {r : ℝ}
    (hr : 2 ≤ r) (hr4 : r < 4) (hG : G.Connected) (hH : H.Connected)
    (h : CircularColourable (catProd G H) r) :
    CircularColourable G r ∨ CircularColourable H r := by
  obtain ⟨θ, hθ⟩ := h
  by_cases hA : G.Colorable 2
  · exact .inl (circularColourable_of_two_colorable hr hA)
  by_cases hB : H.Colorable 2
  · exact .inr (circularColourable_of_two_colorable hr hB)
  have edge : ∀ {V : Type _} {K : SimpleGraph V}, ¬ K.Colorable 2 → ∃ x y, K.Adj x y := by
    intro V K hK
    by_contra hne
    push Not at hne
    exact hK ⟨Coloring.mk (fun _ => 0) fun {x y} h => absurd h (hne x y)⟩
  obtain ⟨a, a', ha⟩ := edge hA
  have edge' : ∃ x y, H.Adj x y := by
    by_contra hne
    push Not at hne
    exact hB ⟨Coloring.mk (fun _ => 0) fun {x y} h => absurd h (hne x y)⟩
  obtain ⟨b, b', hb⟩ := edge'
  by_cases hq : ∀ (v : B) (q : H.Walk v v),
      ∃ n : ℤ, walkSum (avgStep (θ ∘ Prod.swap) a a') q = n
  · exact .inr (colourable_of_sums hr (swap_colouring hθ) hH ha hq)
  push Not at hq
  obtain ⟨v, q, hq⟩ := hq
  left
  obtain ⟨V, hV⟩ := two_mul_walkSum_avgStep (θ ∘ Prod.swap) a a' q
  have hVodd : V % 2 = 1 := by
    by_contra h
    refine hq (V / 2) ?_
    have : V = 2 * (V / 2) := by omega
    rw [this] at hV
    push_cast at hV
    linarith
  have key : ∀ (u : A) (p : G.Walk u u) (U : ℤ), 2 * walkSum (avgStep θ b b') p = U →
      ∃ n : ℤ, (q.length : ℤ) * U + p.length * V = 2 * n + p.length * q.length := by
    intro u p U hU
    obtain ⟨n, hn⟩ := torus hr hr4 hθ hG hH ha hb p q
    refine ⟨n, ?_⟩
    have : (q.length : ℝ) * U + p.length * V = 2 * n + p.length * q.length := by
      rw [← hn, ← hU, ← hV]
      ring
    exact_mod_cast this
  rcases Nat.even_or_odd q.length with he | ho
  · refine absurd (two_colorable_iff_forall_loop_even.2 fun u p => ?_) hA
    obtain ⟨U, hU⟩ := two_mul_walkSum_avgStep θ b b' p
    obtain ⟨n, hn⟩ := key u p U hU
    by_contra hp
    have h1 : Odd ((p.length : ℤ) * V) :=
      ((Int.odd_coe_nat _).2 (Nat.not_even_iff_odd.1 hp)).mul (Int.odd_iff.2 hVodd)
    have h2 : Even ((q.length : ℤ) * U) := ((Int.even_coe_nat _).2 he).mul_right U
    have h3 : Even ((p.length : ℤ) * q.length) := ((Int.even_coe_nat _).2 he).mul_left _
    rw [Int.odd_iff] at h1
    rw [Int.even_iff] at h2 h3
    omega
  · refine colourable_of_sums hr hθ hG hb fun u p => ?_
    obtain ⟨U, hU⟩ := two_mul_walkSum_avgStep θ b b' p
    obtain ⟨n, hn⟩ := key u p U hU
    have hUe : Even U := by
      by_contra hU'
      have h0 : Odd (q.length : ℤ) := (Int.odd_coe_nat _).2 ho
      have h1 := h0.mul (Int.not_even_iff_odd.1 hU')
      have h2 : ((p.length : ℤ) * V) % 2 = p.length % 2 := by
        rw [Int.mul_emod, hVodd]; simp
      have h3 : ((p.length : ℤ) * q.length) % 2 = p.length % 2 := by
        rw [Int.mul_emod, Int.odd_iff.1 h0]; simp
      rw [Int.odd_iff] at h1
      omega
    obtain ⟨k, hk⟩ := hUe
    refine ⟨k, ?_⟩
    rw [hk] at hU
    push_cast at hU
    linarith

/-- A graph is colourable if its components are. -/
theorem circularColourable_of_components {V : Type*} {G : SimpleGraph V} {r : ℝ}
    (h : ∀ c : G.ConnectedComponent, CircularColourable c.toSimpleGraph r) :
    CircularColourable G r := by
  choose θ hθ using h
  refine ⟨fun v => θ (G.connectedComponentMk v) ⟨v, rfl⟩, fun u v huv => ?_⟩
  have hc : G.connectedComponentMk u = G.connectedComponentMk v :=
    ConnectedComponent.connectedComponentMk_eq_of_adj huv
  have h1 : ∀ c, ∀ (hu : u ∈ c.supp) (hv : v ∈ c.supp), 1 / r ≤ ‖θ c ⟨v, hv⟩ - θ c ⟨u, hu⟩‖ :=
    fun c hu hv => hθ c ⟨u, hu⟩ ⟨v, hv⟩ huv
  have h2 : ∀ c, ∀ hu : u ∈ c.supp, G.connectedComponentMk v = c →
      1 / r ≤ ‖θ (G.connectedComponentMk v) ⟨v, rfl⟩ - θ c ⟨u, hu⟩‖ := by
    rintro c hu rfl
    exact h1 _ hu rfl
  exact h2 _ rfl hc.symm

theorem CircularColourable.of_hom {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W} {r : ℝ}
    (f : G →g H) (h : CircularColourable H r) : CircularColourable G r := by
  obtain ⟨θ, hθ⟩ := h
  exact ⟨θ ∘ f, fun u v huv => hθ _ _ (f.map_adj huv)⟩

/-- **Multiplicativity.** If `2 ≤ r < 4` and `A × B` has an `r`-circular colouring, then `A` or
`B` has one. -/
theorem multiplicative {A B : Type*} (G : SimpleGraph A) (H : SimpleGraph B) {r : ℝ}
    (hr : 2 ≤ r) (hr4 : r < 4) (h : CircularColourable (catProd G H) r) :
    CircularColourable G r ∨ CircularColourable H r := by
  by_contra hne
  push Not at hne
  obtain ⟨c, hc⟩ := not_forall.1 fun h => hne.1 (circularColourable_of_components h)
  obtain ⟨d, hd⟩ := not_forall.1 fun h => hne.2 (circularColourable_of_components h)
  have f : catProd c.toSimpleGraph d.toSimpleGraph →g catProd G H :=
    ⟨fun x => (x.1.1, x.2.1), fun h => h⟩
  exact (multiplicative_connected hr hr4 c.connected_toSimpleGraph d.connected_toSimpleGraph
    (h.of_hom f)).elim hc hd

end PolynomialRemovalThresholdsDense
