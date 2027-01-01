import Conjectures.PythagoreanAverages.Recurrence

/-!
# Pythagorean averages: the hypothesis on the prime translates

Condition (C) for a square-integrable function, finitely generated actions, and the facts that
precompact families of prime translates, finitely generated actions and the actions with
`T_p = S ^ ⌊log log p⌋` satisfy condition (C).
-/

noncomputable section

namespace PythagoreanAverages

open Finset Filter MeasureTheory Topology
open scoped InnerProductSpace ENNReal NNReal
open OAI.EuclideanFiveColor.BoundedMeasurable

section Hilbert

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Condition (C) holds when the translates by the primes of `(X, X²]` are covered by the
translates of a bounded number of these primes. -/
theorem condC_of_cover {U : Rep H} {f : H} (h : ∀ τ : ℝ, 0 < τ → ∃ (K : ℕ) (X₀ : ℝ),
    ∀ X : ℝ, X₀ ≤ X → ∃ Q : Fin K → PosRat, ∀ p : ℕ, p.Prime → X < p → (p : ℝ) ≤ X ^ 2 →
      ∃ j, ‖U.op (pr p) f - U.op (Q j) f‖ ≤ τ) : CondC U f := by
  intro τ hτ
  obtain ⟨K, X₀, hK⟩ := h τ hτ
  refine ⟨K, X₀, fun X hX => ?_⟩
  obtain ⟨Q, hQ⟩ := hK X hX
  refine ⟨Q, ?_⟩
  rw [sum_eq_zero fun p hp => ?_]
  · exact hτ.le
  · exfalso
    rw [farPrimes, mem_filter, Nat.mem_primesLE] at hp
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hp
    have h5 : (p : ℝ) ≤ X ^ 2 := (Nat.cast_le.mpr h1).trans (Nat.floor_le (sq_nonneg X))
    obtain ⟨j, hj⟩ := hQ p h2 h3 h5
    exact absurd (h4 j) (not_lt.mpr hj)

/-- **Condition (C) for precompact families** of prime translates. -/
theorem condC_of_totallyBounded {U : Rep H} {f : H}
    (h : TotallyBounded (Set.range fun p : Nat.Primes => U.op (pr p) f)) : CondC U f := by
  refine condC_of_cover fun τ hτ => ?_
  obtain ⟨t, ht, htf, hcov⟩ := Metric.finite_approx_of_totallyBounded h τ hτ
  lift t to Finset H using htf
  choose r hr using fun x : t => ht x.2
  refine ⟨t.card, 0, fun X _ => ⟨fun j => pr ((r (t.equivFin.symm j) : Nat.Primes) : ℕ), fun p hp _ _ => ?_⟩⟩
  obtain ⟨y, hy, hd⟩ := Set.mem_iUnion₂.mp (hcov ⟨⟨p, hp⟩, rfl⟩)
  refine ⟨t.equivFin ⟨y, hy⟩, ?_⟩
  have h1 : U.op (pr (r ⟨y, hy⟩)) f = y := hr ⟨y, hy⟩
  beta_reduce
  rw [Equiv.symm_apply_apply]
  erw [h1]
  rw [← dist_eq_norm]
  exact (Metric.mem_ball.mp hd).le

end Hilbert

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

namespace MultAction

open scoped Classical in
/-- **Condition (C)** for a function `f`.  For each `τ > 0` there is a finite `K` such that for
all sufficiently large real `X` there are positive rationals `q₁, …, q_K`, depending on `X`, for
which the primes `X < p ≤ X²` with `‖T_p f - T_{q_j} f‖₂ > τ` for all `j` have reciprocal sum at
most `τ`. -/
def ConditionC (A : MultAction μ) (f : X → ℂ) : Prop :=
  ∀ τ : ℝ, 0 < τ → ∃ (K : ℕ) (X₀ : ℝ), ∀ Y : ℝ, X₀ ≤ Y → ∃ Q : Fin K → PosRat,
    ∑ p ∈ (Nat.primesLE ⌊Y ^ 2⌋₊).filter fun p : ℕ => Y < p ∧ ∀ j, ENNReal.ofReal τ <
      eLpNorm (fun x => f (A.T p.toPNat' x) - f (A.rat (Q j) x)) 2 μ, 1 / (p : ℝ) ≤ τ

/-- A multiplicative action is **finitely generated** if, up to null sets, only finitely many
maps occur among the `T_p` with `p` prime. -/
def IsFinitelyGenerated (A : MultAction μ) : Prop :=
  ∃ S : Set (X → X), S.Finite ∧ ∀ p : ℕ, p.Prime → ∃ R ∈ S, A.T p.toPNat' =ᵐ[μ] R

theorem isFinitelyGenerated_of_finite (A : MultAction μ)
    (h : (Set.range fun p : Nat.Primes => A.T (p : ℕ).toPNat').Finite) :
    A.IsFinitelyGenerated :=
  ⟨_, h.image fun R : Equiv.Perm X => (R : X → X), fun p hp =>
    ⟨_, ⟨_, ⟨⟨p, hp⟩, rfl⟩, rfl⟩, .rfl⟩⟩

theorem norm_op_sub (A : MultAction μ) {f : X → ℂ} (hf : MemLp f 2 μ) (r s : PosRat) :
    ENNReal.ofReal ‖A.rep.op r (hf.toLp f) - A.rep.op s (hf.toLp f)‖ =
      eLpNorm (fun x => f (A.rat r x) - f (A.rat s x)) 2 μ := by
  rw [Lp.norm_def, ENNReal.ofReal_toReal (Lp.eLpNorm_ne_top _)]
  refine eLpNorm_congr_ae ?_
  filter_upwards [Lp.coeFn_sub (A.rep.op r (hf.toLp f)) (A.rep.op s (hf.toLp f)),
    A.rep_ae r (hf.toLp f), A.rep_ae s (hf.toLp f), A.ae_rat hf.coeFn_toLp r,
    A.ae_rat hf.coeFn_toLp s] with x h1 h2 h3 h4 h5
  rw [h1, Pi.sub_apply, h2, h3, h4, h5]

theorem conditionC_iff (A : MultAction μ) {f : X → ℂ} (hf : MemLp f 2 μ) :
    A.ConditionC f ↔ CondC A.rep (hf.toLp f) := by
  refine forall₂_congr fun τ hτ => exists₂_congr fun K X₀ => forall₂_congr fun Y _ =>
    exists_congr fun Q => ?_
  rw [farPrimes]
  refine iff_of_eq (congrArg (· ≤ τ) (sum_congr (filter_congr fun p _ => ?_) fun _ _ => rfl))
  refine and_congr_right fun _ => forall_congr' fun j => ?_
  rw [T_eq_rat, ← A.norm_op_sub hf, ENNReal.ofReal_lt_ofReal_iff_of_nonneg hτ.le]

/-- **Precompact families satisfy condition (C).** -/
theorem conditionC_of_totallyBounded (A : MultAction μ) {f : X → ℂ} (hf : MemLp f 2 μ)
    (h : TotallyBounded (Set.range fun p : Nat.Primes =>
      (hf.comp_measurePreserving (A.preserves (p : ℕ).toPNat')).toLp _)) : A.ConditionC f := by
  refine (A.conditionC_iff hf).mpr (condC_of_totallyBounded ?_)
  refine (congrArg TotallyBounded (congrArg Set.range (funext fun p => Lp.ext ?_))).mp h
  filter_upwards [A.rep_ae (pr p) (hf.toLp f), A.ae_rat hf.coeFn_toLp (pr p),
    (hf.comp_measurePreserving (A.preserves (p : ℕ).toPNat')).coeFn_toLp] with x h1 h2 h3
  rw [h1, h2, h3, Function.comp, T_eq_rat]

open scoped Classical in
/-- In a finitely generated action every vector has finitely many translates by primes. -/
theorem IsFinitelyGenerated.finite_range {A : MultAction μ} (h : A.IsFinitelyGenerated)
    (f : Lp ℂ 2 μ) : (Set.range fun p : Nat.Primes => A.rep.op (pr p) f).Finite := by
  obtain ⟨S, hS, h1⟩ := h
  have h2 : ∀ p : Nat.Primes, ∃ R ∈ S, A.T (p : ℕ).toPNat' =ᵐ[μ] R := fun p => h1 p p.2
  choose R hR hae using h2
  refine Set.Finite.subset ((hS.subset (Set.range_subset_iff.mpr hR)).image fun r =>
    if hr : ∃ p, R p = r then A.rep.op (pr (hr.choose : Nat.Primes)) f else 0) ?_
  rintro _ ⟨p, rfl⟩
  have hp : ∃ p', R p' = R p := ⟨p, rfl⟩
  refine ⟨R p, ⟨p, rfl⟩, ?_⟩
  beta_reduce
  rw [dite_eq_left hp]
  refine Lp.ext ?_
  filter_upwards [A.rep_ae (pr p) f, A.rep_ae (pr (hp.choose : Nat.Primes)) f,
    hae p, hae hp.choose] with x h4 h5 h6 h7
  rw [h4, h5, ← T_eq_rat, ← T_eq_rat, h6, h7, hp.choose_spec]

/-- **Finitely generated actions satisfy condition (C)** for every square-integrable function. -/
theorem IsFinitelyGenerated.conditionC {A : MultAction μ} (h : A.IsFinitelyGenerated) {f : X → ℂ}
    (hf : MemLp f 2 μ) : A.ConditionC f :=
  (A.conditionC_iff hf).mpr (condC_of_totallyBounded (h.finite_range _).totallyBounded)

omit [MeasurableSpace X] in
theorem zpow_symm_eq (S : Equiv.Perm X) (z : ℤ) : (S ^ z).symm = S ^ (-z) := by
  rw [zpow_neg]; rfl

theorem preserves_zpow {S : Equiv.Perm X} (hS : MeasurePreserving S μ μ)
    (hS' : Measurable S.symm) (z : ℤ) : MeasurePreserving (S ^ z : Equiv.Perm X) μ μ := by
  have hsymm : MeasurePreserving (S⁻¹ : Equiv.Perm X) μ μ := by
    refine ⟨hS', ?_⟩
    have h := Measure.map_map (μ := μ) hS' hS.measurable
    rw [hS.map_eq, Equiv.symm_comp_self, Measure.map_id] at h
    exact h
  have hpow : ∀ (R : Equiv.Perm X), MeasurePreserving R μ μ → ∀ k : ℕ,
      MeasurePreserving (R ^ k : Equiv.Perm X) μ μ := fun R hR k => by
    rw [Equiv.Perm.coe_pow]; exact hR.iterate k
  obtain ⟨k, rfl | rfl⟩ := Int.eq_nat_or_neg z
  · rw [zpow_natCast]; exact hpow S hS k
  · rw [zpow_neg, zpow_natCast, ← inv_pow]; exact hpow _ hsymm k

/-- The multiplicative action by powers of one map, with exponent `e p` at the prime `p`. -/
def powerAction (S : Equiv.Perm X) (hS : MeasurePreserving S μ μ) (hS' : Measurable S.symm)
    (e : ℕ → ℤ) : MultAction μ where
  T n := S ^ ((n : ℕ).factorization.sum fun p v => (v : ℤ) * e p)
  map_one := by simp
  map_mul m n := by
    rw [PNat.mul_coe, Nat.factorization_mul m.ne_zero n.ne_zero,
      Finsupp.sum_add_index' (by simp) (fun p v w => by push_cast; ring), zpow_add]
  preserves n := preserves_zpow hS hS' _
  measurable_symm n := by
    rw [zpow_symm_eq]; exact (preserves_zpow hS hS' _).measurable

theorem powerAction_prime (S : Equiv.Perm X) (hS : MeasurePreserving S μ μ)
    (hS' : Measurable S.symm) (e : ℕ → ℤ) {p : ℕ} (hp : p.Prime) :
    (powerAction S hS hS' e).T p.toPNat' = S ^ e p := by
  change S ^ ((p.toPNat' : ℕ).factorization.sum fun p v => (v : ℤ) * e p) = _
  rw [Nat.toPNat'_coe, ite_eq_left hp.pos, hp.factorization, Finsupp.sum_single_index (by simp)]
  simp

/-- At most two consecutive values of `⌊log log p⌋` occur for `X < p ≤ X²`. -/
theorem floor_loglog {Y : ℝ} (hY : 2 ≤ Y) {p : ℝ} (h1 : Y < p) (h2 : p ≤ Y ^ 2) :
    ⌊Real.log (Real.log p)⌋ = ⌊Real.log (Real.log Y)⌋ ∨
      ⌊Real.log (Real.log p)⌋ = ⌊Real.log (Real.log Y)⌋ + 1 := by
  have h3 : 0 < Real.log Y := Real.log_pos (by linarith)
  have h4 : Real.log Y ≤ Real.log p := Real.log_le_log (by linarith) h1.le
  have h5 : Real.log p ≤ 2 * Real.log Y := by
    have := Real.log_le_log (by linarith) h2
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have h6 : Real.log (Real.log Y) ≤ Real.log (Real.log p) := Real.log_le_log h3 h4
  have h7 : Real.log (Real.log p) ≤ Real.log (Real.log Y) + 1 := by
    have h8 := Real.log_le_log (h3.trans_le h4) h5
    rw [Real.log_mul two_ne_zero h3.ne'] at h8
    linarith [Real.log_le_sub_one_of_pos (two_pos : (0 : ℝ) < 2)]
  have h8 := Int.floor_le_floor h6
  have h9 := Int.floor_le_floor h7
  rw [Int.floor_add_one] at h9
  omega

/-- **The example with infinitely many prime maps.**  If `T_p = S ^ ⌊log log p⌋` for all primes
`p`, every square-integrable function satisfies condition (C). -/
theorem conditionC_loglog (A : MultAction μ) (S : Equiv.Perm X)
    (h : ∀ p : ℕ, p.Prime → A.T p.toPNat' = S ^ ⌊Real.log (Real.log p)⌋) {f : X → ℂ}
    (hf : MemLp f 2 μ) : A.ConditionC f := by
  classical
  refine (A.conditionC_iff hf).mpr (condC_of_cover fun τ hτ => ⟨2, 2, fun Y hY => ?_⟩)
  let P : Fin 2 → ℕ → Prop := fun j p => p.Prime ∧
    ⌊Real.log (Real.log p)⌋ = ⌊Real.log (Real.log Y)⌋ + ((j : ℕ) : ℤ)
  refine ⟨fun j => if hj : ∃ p, P j p then pr hj.choose else 1, fun p hp h1 h2 => ?_⟩
  have key : ∀ j, P j p → ‖A.rep.op (pr p) (hf.toLp f) - A.rep.op
      (if hj : ∃ p, P j p then pr hj.choose else 1) (hf.toLp f)‖ ≤ τ := by
    intro j hj
    have hj' : ∃ p, P j p := ⟨p, hj⟩
    rw [dite_eq_left hj']
    have h3 : A.rat (pr p) = A.rat (pr hj'.choose) := by
      rw [← T_eq_rat, ← T_eq_rat, h p hp, h _ hj'.choose_spec.1, hj.2, hj'.choose_spec.2]
    have h4 : A.rep.op (pr p) (hf.toLp f) = A.rep.op (pr hj'.choose) (hf.toLp f) := by
      refine Lp.ext ?_
      filter_upwards [A.rep_ae (pr p) (hf.toLp f), A.rep_ae (pr hj'.choose) (hf.toLp f)]
        with x h5 h6
      rw [h5, h6, h3]
    rw [h4, sub_self, norm_zero]; exact hτ.le
  rcases floor_loglog hY h1 h2 with h3 | h3
  · exact ⟨0, key 0 ⟨hp, by rw [h3]; simp⟩⟩
  · exact ⟨1, key 1 ⟨hp, by rw [h3]; simp⟩⟩

/-- Every invertible measure-preserving map `S` has a multiplicative action with
`T_p = S ^ ⌊log log p⌋` at the primes. -/
def loglogAction (S : Equiv.Perm X) (hS : MeasurePreserving S μ μ) (hS' : Measurable S.symm) :
    MultAction μ :=
  powerAction S hS hS' fun p => ⌊Real.log (Real.log p)⌋

end MultAction

end PythagoreanAverages

end
