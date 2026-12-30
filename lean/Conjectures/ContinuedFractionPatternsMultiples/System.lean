import Conjectures.ContinuedFractionPatternsMultiples.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Systems of pairs and their limiting sets

Sections 2 and 6 of the proof use only a few properties of the sets of pairs for the individual
multipliers. We record them as the structure `Ops`, together with the exclusion of an open set
of real bases (`Avoid`). The *limiting set* `Zset Q` consists of limits of pairs for multipliers
`n_j` such that every positive integer eventually divides `n_j`; it is closed under the rule (6)
for every positive rational `A / B`.

The interchange of axes `swap` turns a family with `Ops` into another one (Section 6).
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

/-- The properties of the families `P(n)` used in Sections 2–6. -/
structure Ops (Q : ℕ → Set Pair) : Prop where
  integral : ∀ n z, 0 < n → z ∈ Q n → Integral z.2
  op : ∀ n z, 0 < n → z ∈ Q n → ∀ A B : ℕ, 0 < A → 0 < B → B ∣ n → ∀ R : ZM,
    (R.det = A * B ∨ R.det = -(A * B)) → Cond z.2 A B R → ∀ s : ℝ, op A B s R z ∈ Q (n * A / B)
  offdiag : ∀ n z, 0 < n → z ∈ Q n → z.1 0 1 ≠ 0 ∧ z.1 1 0 ≠ 0

/-- An open set of real matrices avoided by every pair, containing all `U (y + k)` for `y` in a
nonempty open interval and integral `k`. -/
def Avoid (Q : ℕ → Set Pair) : Prop :=
  ∃ V : Set RM, IsOpen V ∧ (∀ n z, 0 < n → z ∈ Q n → z.1 ∉ V) ∧
    ∃ c d : ℝ, c < d ∧ ∀ y ∈ Ioo c d, ∀ k : ℤ, U (y + k) ∈ V

/-- The pairs for multipliers divisible by `N`. -/
def Sdiv (Q : ℕ → Set Pair) (N : ℕ) : Set Pair := {z | ∃ n, 0 < n ∧ N ∣ n ∧ z ∈ Q n}

/-- The limiting set (4): limits of pairs whose multipliers are eventually divisible by every
fixed positive integer. -/
def Zset (Q : ℕ → Set Pair) : Set Pair := {z | ∀ N : ℕ, 0 < N → z ∈ closure (Sdiv Q N)}

theorem Sdiv_mono {Q : ℕ → Set Pair} {N M : ℕ} (h : N ∣ M) : Sdiv Q M ⊆ Sdiv Q N := by
  rintro z ⟨n, hn, hd, hz⟩; exact ⟨n, hn, h.trans hd, hz⟩

theorem Zset_integral {Q : ℕ → Set Pair} (hQ : Ops Q) {z : Pair} (hz : z ∈ Zset Q) :
    Integral z.2 := by
  have h1 := hz 1 one_pos
  have hc : closure (Sdiv Q 1) ⊆ {z : Pair | Integral z.2} := by
    refine closure_minimal ?_ (isClosed_integral.preimage continuous_snd)
    rintro z ⟨n, hn, -, hz⟩
    exact hQ.integral n z hn hz
  exact hc h1

theorem Zset_avoid {Q : ℕ → Set Pair} {V : Set RM} (hV : IsOpen V)
    (hQ : ∀ n z, 0 < n → z ∈ Q n → z.1 ∉ V) {z : Pair} (hz : z ∈ Zset Q) : z.1 ∉ V := by
  have hc : closure (Sdiv Q 1) ⊆ {z : Pair | z.1 ∉ V} := by
    refine closure_minimal ?_ (hV.preimage continuous_fst).isClosed_compl
    rintro z ⟨n, hn, -, hz⟩
    exact hQ n z hn hz
  exact hc (hz 1 one_pos)

/-- Pairs near a pair satisfying (5) satisfy (5) too, if they are integral. -/
theorem eventually_cond {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (R : ZM) {z : Pair}
    (hz : Cond z.2 A B R) :
    ∀ᶠ z' in 𝓝 z, Integral z'.2 → Cond z'.2 A B R := by
  set S : Set Nat.Primes := {p | (p : ℕ) ∣ A * B}
  have hS : S.Finite := by
    have : S = (fun p : Nat.Primes => (p : ℕ)) ⁻¹' ((A * B).divisors : Set ℕ) := by
      ext p; simp [S, Nat.mem_divisors, (Nat.mul_pos hA hB).ne']
    rw [this]
    exact (Finset.finite_toSet _).preimage Nat.Primes.coe_nat_injective.injOn
  have key : ∀ p ∈ S, ∀ᶠ z' in 𝓝 z, ∀ i j,
      ‖(z'.2 p * toP R p) i j - (z.2 p * toP R p) i j‖ < ‖((![B, A] i : ℕ) : ℚ_[p])‖ := by
    intro p _
    rw [eventually_all]; intro i; rw [eventually_all]; intro j
    have hcont : Continuous fun z' : Pair => (z'.2 p * toP R p) i j - (z.2 p * toP R p) i j := by
      have : Continuous fun z' : Pair => z'.2 p := (continuous_apply p).comp continuous_snd
      exact ((continuous_apply j).comp ((continuous_apply i).comp
        (this.matrix_mul continuous_const))).sub continuous_const
    have hpos : 0 < ‖((![B, A] i : ℕ) : ℚ_[p])‖ :=
      norm_pos_iff.2 (Nat.cast_ne_zero.2 (dv_ne_zero hA hB i))
    have ht : Tendsto (fun z' : Pair => (z'.2 p * toP R p) i j - (z.2 p * toP R p) i j) (𝓝 z)
        (𝓝 0) := by
      have := hcont.continuousAt (x := z)
      rwa [ContinuousAt, sub_self] at this
    filter_upwards [ht (Metric.ball_mem_nhds _ hpos)] with z' hz'
    simpa [dist_eq_norm] using hz'
  have := (eventually_all_finite hS).2 key
  refine this.mono fun z' hz' hint p i j => ?_
  by_cases hp : (p : ℕ) ∣ A * B
  · have h1 := hz' p hp i j
    have h2 := hz p i j
    have e : (z'.2 p * toP R p) i j =
        ((z'.2 p * toP R p) i j - (z.2 p * toP R p) i j) + (z.2 p * toP R p) i j := by ring
    rw [e]
    exact norm_add_le_of_le h1.le h2
  · rw [norm_dv_eq_one hp i]
    exact norm_mul_toP_le (hint p).1 R i j

/-- **Section 2 for the limiting set.** Rule (6) holds on `Zset Q` for every positive rational
`A / B`. -/
theorem Zset_op {Q : ℕ → Set Pair} (hQ : Ops Q) {z : Pair} (hz : z ∈ Zset Q) {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) {R : ZM} (hR : R.det = A * B ∨ R.det = -(A * B))
    (hc : Cond z.2 A B R) (s : ℝ) : op A B s R z ∈ Zset Q := by
  intro N hN
  have h1 := mem_closure_iff_frequently.1 (hz (N * B) (Nat.mul_pos hN hB))
  have h2 := eventually_cond hA hB R hc
  rw [mem_closure_iff_frequently]
  refine ((continuous_op A B s R).tendsto z).frequently_map _ (p := fun z' =>
    z' ∈ Sdiv Q (N * B) ∧ (Integral z'.2 → Cond z'.2 A B R)) ?_ (h1.and_eventually h2)
  rintro z' ⟨⟨n, hn, hd, hz'⟩, hcz⟩
  have hBn : B ∣ n := (dvd_mul_left B N).trans hd
  refine ⟨n * A / B, ?_, ?_, hQ.op n z' hn hz' A B hA hB hBn R hR (hcz (hQ.integral n z' hn hz')) s⟩
  · obtain ⟨m, rfl⟩ := hBn
    rw [mul_assoc, Nat.mul_div_cancel_left _ hB]
    exact Nat.mul_pos (Nat.pos_of_mul_pos_left hn) hA
  · obtain ⟨m, rfl⟩ := hd
    rw [show N * B * m * A = B * (N * m * A) by ring, Nat.mul_div_cancel_left _ hB, mul_assoc]
    exact dvd_mul_right _ _

/-! ### The interchange of axes -/

/-- The family obtained by interchanging the axes. -/
def swapQ (Q : ℕ → Set Pair) : ℕ → Set Pair := fun n => swap '' Q n

theorem swap_swap (z : Pair) : swap (swap z) = z := by
  obtain ⟨g, C⟩ := z
  simp only [swap, Prod.mk.injEq]
  constructor
  · rw [mul_assoc, mul_assoc, WR_mul_WR, mul_one, ← mul_assoc, WR_mul_WR, one_mul]
  · funext p; rw [mul_assoc, WP_mul_WP, mul_one]

theorem WP_entry {p : Nat.Primes} (C : QM p) (i j : Fin 2) :
    (C * WP p) i j = C i (if j = 0 then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> simp [WP, Matrix.mul_apply, Fin.sum_univ_two]

theorem integral_swap {C : PM} (hC : Integral C) : Integral (fun p => C p * WP p) := by
  intro p
  refine ⟨fun i j => by show ‖(C p * WP p) i j‖ ≤ 1; rw [WP_entry]; exact (hC p).1 _ _, ?_⟩
  rw [Matrix.det_mul]
  have : (WP p).det = -1 := by simp [WP, Matrix.det_fin_two_of]
  rw [this, norm_mul, norm_neg, norm_one, mul_one]
  exact (hC p).2

/-- The real normalization after interchanging axes. -/
noncomputable def swapTime (A B : ℕ) (s : ℝ) : ℝ := Real.log B - Real.log A - s

theorem op_swap {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (s : ℝ) (R : ZM) (z : Pair) :
    op A B s R (swap z) = swap (op A B (swapTime A B s) (W * R * W) z) := by
  obtain ⟨g, C⟩ := z
  have hA' : (A : ℝ) ≠ 0 := by positivity
  have hB' : (B : ℝ) ≠ 0 := by positivity
  simp only [op, swap, opR, opP, Prod.mk.injEq]
  constructor
  · rw [toR_mul, toR_mul, toR_W]
    have e1 : Real.exp (swapTime A B s) = B / A * Real.exp (-s) := by
      rw [swapTime, Real.exp_sub, Real.exp_sub, Real.exp_log (by positivity),
        Real.exp_log (by positivity), Real.exp_neg]
      field_simp
    have e2 : Real.exp (-swapTime A B s) = A / B * Real.exp s := by
      rw [Real.exp_neg, e1, Real.exp_neg]
      field_simp
    have hD : WR * !![Real.exp (swapTime A B s) / B, 0; 0, Real.exp (-swapTime A B s) / A] * WR
        = !![Real.exp s / B, 0; 0, Real.exp (-s) / A] := by
      rw [e1, e2]
      ext i j; fin_cases i <;> fin_cases j <;> simp [WR, Matrix.mul_apply, Fin.sum_univ_two] <;>
        field_simp
    rw [← hD]
    have h2 : ∀ M : RM, WR * (WR * M) = M := fun M => by rw [← Matrix.mul_assoc, WR_mul_WR, one_mul]
    simp only [Matrix.mul_assoc, h2, WR_mul_WR, Matrix.mul_one]
  · funext p
    simp only [opP]
    rw [toP_mul, toP_mul, toP_W]
    simp only [Matrix.mul_assoc, WP_mul_WP, Matrix.mul_one]

theorem cond_swap {C : PM} {A B : ℕ} {R : ZM} (h : Cond (fun p => C p * WP p) A B R) :
    Cond C A B (W * R * W) := by
  intro p i j
  have := h p i (if j = 0 then 1 else 0)
  have e : (C p * toP (W * R * W) p) i j =
      ((C p * WP p) * toP R p) i (if j = 0 then 1 else 0) := by
    rw [toP_mul, toP_mul, toP_W, ← mul_assoc, ← mul_assoc, WP_entry]
  rw [e]; exact this

theorem det_WRW (R : ZM) : (W * R * W).det = R.det := by
  rw [det_mul, det_mul, det_W]; ring

/-- Interchanging the axes preserves the properties of Section 2. -/
theorem Ops.swapQ {Q : ℕ → Set Pair} (hQ : Ops Q) : Ops (swapQ Q) where
  integral := by
    rintro n _ hn ⟨z, hz, rfl⟩
    exact integral_swap (hQ.integral n z hn hz)
  op := by
    rintro n _ hn ⟨z, hz, rfl⟩ A B hA hB hBn R hR hc s
    rw [op_swap hA hB]
    refine ⟨_, hQ.op n z hn hz A B hA hB hBn (W * R * W) (by rwa [det_WRW]) (cond_swap hc) _, rfl⟩
  offdiag := by
    rintro n _ hn ⟨z, hz, rfl⟩
    obtain ⟨h1, h2⟩ := hQ.offdiag n z hn hz
    simp only [swap, WR, Matrix.mul_apply, Fin.sum_univ_two]
    simp [h1, h2]

end ContinuedFractionPatternsMultiples
