import Conjectures.ContinuedFractionPatternsMultiples.RigidRows

/-!
# Pairs for a multiplier

Section 1 of the proof. For a real `β` the *pairs for* `β` are the joint limits of
`(a t U(-β) L, L)` as `t → ∞`, with `L ∈ GL₂(ℤ)`, the second component taken in every `ℚ_[p]`.
For `β = n α` these are the pairs for `n`. We prove the three properties used in Sections 2–6:
integrality, the rule (6) for changing the multiplier, and nonvanishing of the off-diagonal real
entries when `β` is badly approximable.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix

/-- Badly approximable with constant `c`: `c ≤ q |q x - a|` for all integers `q ≥ 1` and `a`. -/
def Bad (c x : ℝ) : Prop := ∀ q : ℕ, 1 ≤ q → ∀ a : ℤ, c ≤ (q : ℝ) * |(q : ℝ) * x - a|

/-- The matrices (3) with `t ≥ T`, together with their integral bases. -/
def Sset (β : ℝ) (T : ℕ) : Set Pair :=
  {z | ∃ t : ℝ, (T : ℝ) ≤ t ∧ ∃ L ∈ Γ, z = (a t * U (-β) * toR L, toP L)}

/-- The pairs for `β`: limits of (3) as `t → ∞`, with the residues of the integral bases. -/
def Pset (β : ℝ) : Set Pair := ⋂ T : ℕ, closure (Sset β T)

/-- The pairs for the multiplier `n`. -/
def Qα (α : ℝ) : ℕ → Set Pair := fun n => Pset (n * α)

theorem Pset_sub {β : ℝ} (T : ℕ) : Pset β ⊆ closure (Sset β T) := iInter_subset _ T

theorem real_entries (t β : ℝ) (L : ZM) (l : Fin 2) :
    (a t * U (-β) * toR L) 0 l = Real.exp t * (L 0 l - β * L 1 l) ∧
      (a t * U (-β) * toR L) 1 l = Real.exp (-t) * L 1 l := by
  constructor <;> simp [a, U, toR, Matrix.mul_apply, Fin.sum_univ_two]
  ring

theorem Pset_integral {β : ℝ} {z : Pair} (hz : z ∈ Pset β) : Integral z.2 := by
  have h : closure (Sset β 0) ⊆ {z : Pair | Integral z.2} := by
    refine closure_minimal ?_ (isClosed_integral.preimage continuous_snd)
    rintro _ ⟨t, -, L, hL, rfl⟩
    exact toP_integral hL
  exact h (Pset_sub 0 hz)

/-- The new integral basis `D⁻¹ L R` of (6). -/
theorem exists_newBasis {A B : ℕ} (hA : 0 < A) (hB : 0 < B) {L R : ZM} (hL : L ∈ Γ)
    (hR : R.det = A * B ∨ R.det = -(A * B)) (hc : Cond (toP L) A B R) :
    ∃ L' ∈ Γ, (∀ p : Nat.Primes, opP A B R (toP L) p = toP L' p) ∧
      !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] * toR L * toR R = toR L' := by
  have hdv : ∀ i j, ((![B, A] i : ℕ) : ℤ) ∣ (L * R) i j := by
    intro i j
    refine dvd_of_norm_le (dv_ne_zero hA hB i) fun p => ?_
    have := hc p i j
    rwa [← toP_mul] at this
  set L' : ZM := Matrix.of fun i j => (L * R) i j / ((![B, A] i : ℕ) : ℤ)
  have hLR : ∀ i j, (L * R) i j = ((![B, A] i : ℕ) : ℤ) * L' i j := fun i j =>
    (Int.mul_ediv_cancel' (hdv i j)).symm
  have hD : L * R = !![(B : ℤ), 0; 0, (A : ℤ)] * L' := by
    ext i j; rw [hLR]; fin_cases i <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  have hdet : L'.det = 1 ∨ L'.det = -1 := by
    have h1 := congrArg Matrix.det hD
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_fin_two_of] at h1
    simp only [mul_zero, sub_zero] at h1
    have hAB : (B : ℤ) * A ≠ 0 := by positivity
    rcases hL with h | h <;> rcases hR with h' | h' <;> rw [h, h'] at h1
    · left; apply mul_left_cancel₀ hAB; linear_combination -h1
    · right; apply mul_left_cancel₀ hAB; linear_combination -h1
    · right; apply mul_left_cancel₀ hAB; linear_combination -h1
    · left; apply mul_left_cancel₀ hAB; linear_combination -h1
  refine ⟨L', hdet, fun p => ?_, ?_⟩
  · ext i j
    rw [opP_apply, ← toP_mul]
    simp only [toP, Matrix.map_apply, hLR, Int.cast_mul, Int.cast_natCast]
    have : ((![B, A] i : ℕ) : ℚ_[p]) ≠ 0 := by exact_mod_cast dv_ne_zero hA hB i
    field_simp
  · rw [Matrix.mul_assoc, ← toR_mul]
    have key : ∀ i j, toR (L * R) i j = ((![B, A] i : ℕ) : ℝ) * toR L' i j := by
      intro i j; simp only [toR, Matrix.map_apply, hLR]; push_cast; ring
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two, key, key]
    have hB' : (B : ℝ) ≠ 0 := by positivity
    have hA' : (A : ℝ) ≠ 0 := by positivity
    fin_cases i <;> simp <;> field_simp

/-- The real part of (6) applied to a matrix (3). -/
theorem opR_basis {A B : ℕ} (hA : 0 < A) (hB : 0 < B) (s t β : ℝ) {L R L' : ZM}
    (hRe : !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹] * toR L * toR R = toR L') :
    opR A B s R (a t * U (-β) * toR L) = a (t + s) * U (-(A * β / B)) * toR L' := by
  set D : RM := !![(B : ℝ)⁻¹, 0; 0, (A : ℝ)⁻¹]
  have e1 : opR A B s R (a t * U (-β) * toR L) = a s * (D * a t) * U (-β) * (toR L * toR R) := by
    rw [opR, diag_eq]; simp only [Matrix.mul_assoc]; rfl
  rw [e1, diag_mul_a]
  have e2 : a s * (a t * D) * U (-β) * (toR L * toR R) =
      a s * a t * (D * U (-β)) * (toR L * toR R) := by simp only [Matrix.mul_assoc]
  rw [e2, diag_mul_U A B hA hB, a_add, add_comm s t]
  rw [← hRe]
  simp only [Matrix.mul_assoc]; rfl

/-- **Rule (6) for pairs.** -/
theorem Pset_op {β : ℝ} {z : Pair} (hz : z ∈ Pset β) {A B : ℕ} (hA : 0 < A) (hB : 0 < B)
    {R : ZM} (hR : R.det = A * B ∨ R.det = -(A * B)) (hc : Cond z.2 A B R) (s : ℝ) :
    op A B s R z ∈ Pset (A * β / B) := by
  refine mem_iInter.2 fun T => ?_
  set T0 := T + ⌈|s|⌉₊
  have h1 := mem_closure_iff_frequently.1 (Pset_sub T0 hz)
  have h3 : z ∈ closure (Sset β T0 ∩ {w | Integral w.2 → Cond w.2 A B R}) :=
    mem_closure_iff_frequently.2 (h1.and_eventually (eventually_cond hA hB R hc))
  refine map_mem_closure (continuous_op A B s R) h3 ?_
  rintro _ ⟨⟨t, ht, L, hL, rfl⟩, hcL⟩
  obtain ⟨L', hL', hP, hRe⟩ := exists_newBasis hA hB hL hR (hcL (toP_integral hL))
  refine ⟨t + s, ?_, L', hL', ?_⟩
  · have h4 : |s| ≤ (⌈|s|⌉₊ : ℝ) := Nat.le_ceil _
    have h5 := neg_abs_le s
    have h6 : ((T0 : ℕ) : ℝ) = T + (⌈|s|⌉₊ : ℝ) := by simp only [T0]; push_cast; ring
    rw [h6] at ht
    linarith
  · simp only [op, Prod.mk.injEq]
    exact ⟨opR_basis hA hB s t β hRe, funext hP⟩

/-- A column of a matrix (3): either the product of its coordinates is at least the constant of
bad approximability, or its first coordinate is at least `e^t`. -/
theorem col_bound {β c : ℝ} (hb : Bad c β) (t : ℝ) {L : ZM} (hL : L ∈ Γ) (l : Fin 2) :
    c ≤ |(a t * U (-β) * toR L) 0 l * (a t * U (-β) * toR L) 1 l| ∨
      Real.exp t ≤ |(a t * U (-β) * toR L) 0 l| := by
  obtain ⟨e0, e1⟩ := real_entries t β L l
  rw [e0, e1]
  by_cases hq : L 1 l = 0
  · right
    have hp : L 0 l ≠ 0 := by
      intro hp
      have hd : L.det = 0 := by
        rw [Matrix.det_fin_two]
        fin_cases l <;> simp_all
      rcases hL with h | h <;> rw [hd] at h <;> norm_num at h
    rw [hq, Int.cast_zero, mul_zero, sub_zero, abs_mul, abs_of_pos (Real.exp_pos t)]
    have h3 : (1 : ℝ) ≤ |(L 0 l : ℝ)| := by
      rw [← Int.cast_abs]; exact_mod_cast Int.one_le_abs hp
    nlinarith [Real.exp_pos t]
  · left
    have e : Real.exp t * ((L 0 l : ℝ) - β * L 1 l) * (Real.exp (-t) * L 1 l) =
        ((L 0 l : ℝ) - β * L 1 l) * L 1 l := by
      rw [Real.exp_neg]; field_simp
    rw [e]
    rcases lt_or_gt_of_ne hq with hneg | hpos
    · have := hb (L 1 l).natAbs (by omega) (-L 0 l)
      have hcast : (((L 1 l).natAbs : ℕ) : ℝ) = -(L 1 l : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_neg (by exact_mod_cast hneg)]
      rw [hcast] at this
      have e2 : -(L 1 l : ℝ) * |-(L 1 l : ℝ) * β - ((-L 0 l : ℤ) : ℝ)| =
          |((L 0 l : ℝ) - β * L 1 l) * L 1 l| := by
        rw [abs_mul, abs_of_neg (by exact_mod_cast hneg : (L 1 l : ℝ) < 0)]
        push_cast
        rw [show -(L 1 l : ℝ) * β - -(L 0 l : ℝ) = (L 0 l : ℝ) - β * L 1 l by ring]
        ring
      linarith
    · have := hb (L 1 l).natAbs (by omega) (L 0 l)
      have hcast : (((L 1 l).natAbs : ℕ) : ℝ) = (L 1 l : ℝ) := by
        rw [Nat.cast_natAbs, Int.cast_abs, abs_of_pos (by exact_mod_cast hpos)]
      rw [hcast] at this
      have e2 : (L 1 l : ℝ) * |(L 1 l : ℝ) * β - (L 0 l : ℝ)| =
          |((L 0 l : ℝ) - β * L 1 l) * L 1 l| := by
        rw [abs_mul, abs_of_pos (by exact_mod_cast hpos : (0 : ℝ) < L 1 l)]
        rw [show (L 1 l : ℝ) * β - (L 0 l : ℝ) = -((L 0 l : ℝ) - β * L 1 l) by ring, abs_neg]
        ring
      linarith

/-- The product of the two coordinates of a column of a pair is bounded below. -/
theorem Pset_col {β c : ℝ} (hb : Bad c β) {z : Pair} (hz : z ∈ Pset β) (l : Fin 2) :
    c ≤ |z.1 0 l * z.1 1 l| := by
  by_contra hlt
  push Not at hlt
  set X := |z.1 0 l| + 1
  obtain ⟨T, hT⟩ := exists_nat_gt X
  have hc0 : Continuous fun w : Pair => w.1 0 l :=
    (continuous_apply l).comp ((continuous_apply 0).comp continuous_fst)
  have hc1 : Continuous fun w : Pair => w.1 1 l :=
    (continuous_apply l).comp ((continuous_apply 1).comp continuous_fst)
  have hO : {w : Pair | |w.1 0 l * w.1 1 l| < c ∧ |w.1 0 l| < X} ∈ 𝓝 z :=
    ((isOpen_lt (continuous_abs.comp (hc0.mul hc1)) continuous_const).inter
      (isOpen_lt (continuous_abs.comp hc0) continuous_const)).mem_nhds ⟨hlt, by simp [X]⟩
  obtain ⟨w, ⟨h1, h2⟩, t, ht, L, hL, rfl⟩ := mem_closure_iff_nhds.1 (Pset_sub T hz) _ hO
  rcases col_bound hb t hL l with h | h
  · exact absurd h (not_le.2 h1)
  · have h4 := Real.add_one_le_exp t
    have : (T : ℝ) ≤ t := ht
    linarith

theorem bad_mul {c α : ℝ} (hb : Bad c α) {n : ℕ} (hn : 0 < n) : Bad (c / n) (n * α) := by
  intro q hq a
  have := hb (q * n) (Nat.one_le_iff_ne_zero.2 (Nat.mul_pos hq hn).ne') a
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_le_iff₀ hn']
  push_cast at this
  calc c ≤ (q * n : ℝ) * |q * n * α - a| := this
    _ = q * |q * (n * α) - a| * n := by ring_nf

/-- **Section 1.** For a badly approximable `α` the pairs for the multipliers `n` satisfy the
properties used in Sections 2–6. -/
theorem ops_Qα {c α : ℝ} (hc : 0 < c) (hb : Bad c α) : Ops (Qα α) where
  integral := fun _ _ _ hz => Pset_integral hz
  op := by
    intro n z hn hz A B hA hB hBn R hR hcz s
    have h := Pset_op hz hA hB hR hcz s
    have e : (((n * A / B : ℕ) : ℝ)) * α = A * (n * α) / B := by
      rw [Nat.cast_div (dvd_mul_of_dvd_left hBn A) (by exact_mod_cast hB.ne')]
      push_cast; ring
    show op A B s R z ∈ Pset (((n * A / B : ℕ) : ℝ) * α)
    rwa [e]
  offdiag := by
    intro n z hn hz
    have hb' := bad_mul hb hn
    have hc' : 0 < c / n := div_pos hc (by exact_mod_cast hn)
    have h1 := Pset_col hb' hz 1
    have h0 := Pset_col hb' hz 0
    constructor
    · intro h; rw [h, zero_mul, abs_zero] at h1; linarith
    · intro h; rw [h, mul_zero, abs_zero] at h0; linarith

end ContinuedFractionPatternsMultiples
