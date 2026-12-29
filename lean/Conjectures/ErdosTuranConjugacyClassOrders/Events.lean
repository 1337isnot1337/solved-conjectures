import Conjectures.ErdosTuranConjugacyClassOrders.TheoremA

/-!
# Higher prime powers are negligible
-/

open Real Filter Topology MeasureTheory ProbabilityTheory

namespace ErdosTuranConjugacyClassOrders

/-- The integer with exponents `ω p` at the primes up to `R`. -/
noncomputable def ordW (R : ℝ) (ω : ℕ → ℕ) : ℕ := ∏ p ∈ primesR R, p ^ ω p

lemma ordW_ne_zero (R : ℝ) (ω : ℕ → ℕ) : ordW R ω ≠ 0 :=
  Finset.prod_ne_zero_iff.2 fun _ hp => pow_ne_zero _ (mem_primesR.1 hp).2.ne_zero

/-- Which prime powers divide `ordW`. -/
lemma dvd_ordW {R : ℝ} {ω : ℕ → ℕ} {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    p ^ r ∣ ordW R ω ↔ p ∈ primesR R ∧ r ≤ ω p := by
  classical
  let f : ℕ →₀ ℕ := Finsupp.onFinset (primesR R) (fun p => if p ∈ primesR R then ω p else 0)
    fun p h => by by_contra h'; simp [h'] at h
  have hf : ordW R ω = f.prod (· ^ ·) := by
    rw [Finsupp.prod_of_support_subset f (s := primesR R) Finsupp.support_onFinset_subset _
      fun p _ => pow_zero p]
    exact Finset.prod_congr rfl fun p hp => by simp [f, hp]
  have hfac : (ordW R ω).factorization = f := by
    rw [hf]
    exact Nat.factorization_prod_pow_eq_self fun q hq =>
      (mem_primesR.1 (Finsupp.support_onFinset_subset hq)).2
  rw [hp.pow_dvd_iff_le_factorization (ordW_ne_zero R ω), hfac]
  simp only [f, Finsupp.onFinset_apply]
  split_ifs with h
  · simp [h]
  · simp only [h, false_and, iff_false]; omega

lemma card_primesR_le {x : ℝ} (hx : 0 ≤ x) : ((primesR x).card : ℝ) ≤ x := by
  have h := Finset.card_filter_le (Finset.Icc 1 ⌊x⌋₊) Nat.Prime
  rw [Nat.card_Icc, Nat.add_sub_cancel] at h
  exact (Nat.cast_le.2 h).trans (Nat.floor_le hx)

/-- The laws of all coordinates: `lawV t p` at primes and a point mass elsewhere. -/
noncomputable def fullLaw (t : ℝ) (p : ℕ) : Measure ℕ := if p.Prime then lawV t p else .dirac 0

section
variable {t : ℝ} (ht : 0 < t)
include ht

lemma isProb_fullLaw (p : ℕ) : IsProbabilityMeasure (fullLaw t p) := by
  unfold fullLaw
  split_ifs with h
  · exact isProb_lawV ht h
  · infer_instance

lemma fullLaw_lt {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (fullLaw t p).real {j | j < r} = eulerD (t * p ^ r) := by
  rw [fullLaw, ite_eq_left hp, lawV_lt ht hp hr]

lemma fullLaw_ge {p r : ℕ} (hp : p.Prime) (hr : 1 ≤ r) :
    (fullLaw t p).real {j | r ≤ j} = 1 - eulerD (t * p ^ r) := by
  have := isProb_fullLaw ht p
  rw [← fullLaw_lt ht hp hr, ← probReal_compl_eq_one_sub .of_discrete]
  congr 1; ext j; simp

/-- The finite product seen on all coordinates. -/
lemma pi_eq_full (R : ℝ) (E : Set ℕ) :
    (Measure.pi fun p : primesR R => lawV t p).real {f | ordOf R f ∈ E} =
      (Measure.infinitePi (fullLaw t)).real {ω | ordW R ω ∈ E} := by
  have := isProb_fullLaw ht
  have e : (fun p : primesR R => lawV t p) = fun p : primesR R => fullLaw t p := by
    funext p; rw [fullLaw, ite_eq_left (prime_of_mem p)]
  rw [e, ← Measure.infinitePi_map_restrict (μ := fullLaw t) (I := primesR R),
    map_measureReal_apply (by fun_prop) (Set.to_countable _).measurableSet]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, ordOf, ordW]
  rw [← Finset.prod_coe_sort (primesR R)]
  rfl

/-- A coordinate event. -/
lemma full_coord (p : ℕ) (s : Set ℕ) :
    (Measure.infinitePi (fullLaw t)).real {ω | ω p ∈ s} = (fullLaw t p).real s := by
  have := isProb_fullLaw ht
  rw [← Measure.infinitePi_map_eval (fullLaw t) p, map_measureReal_apply (measurable_pi_apply p)
    .of_discrete]
  rfl

/-- Some higher prime power up to `B` is missing. -/
def badLow (R B : ℝ) : Set (ℕ → ℕ) :=
  {ω | ∃ p ∈ primesR R, ∃ r, 2 ≤ r ∧ (p : ℝ) ^ r ≤ B ∧ ω p < r}

omit ht in
/-- Some higher prime power from `A` on divides. -/
def badHigh (R A : ℝ) : Set (ℕ → ℕ) :=
  {ω | ∃ p ∈ primesR R, ∃ r, 2 ≤ r ∧ A ≤ (p : ℝ) ^ r ∧ r ≤ ω p}

lemma badLow_le {R B : ℝ} (hB : 0 < B) :
    (Measure.infinitePi (fullLaw t)).real (badLow R B) ≤ √B * eulerD (t * B) := by
  have hP := isProb_fullLaw ht
  have hD := eulerD_nonneg (z := t * B) (by positivity)
  have hsub : badLow R B ⊆ ⋃ p ∈ primesR √B,
      {ω | ω p ∈ {j | ∃ r, 2 ≤ r ∧ (p : ℝ) ^ r ≤ B ∧ j < r}} := by
    rintro ω ⟨p, hp, r, hr, h1, h2⟩
    simp only [Set.mem_iUnion]
    refine ⟨p, mem_primesR.2 ⟨le_sqrt_of_sq_le ?_, (mem_primesR.1 hp).2⟩, r, hr, h1, h2⟩
    have : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primesR.1 hp).2.one_lt.le
    exact (pow_le_pow_right₀ this hr).trans h1
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hone : ∀ p ∈ primesR √B, (Measure.infinitePi (fullLaw t)).real
      {ω | ω p ∈ {j | ∃ r, 2 ≤ r ∧ (p : ℝ) ^ r ≤ B ∧ j < r}} ≤ eulerD (t * B) := by
    intro p hp
    have hpp := (mem_primesR.1 hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    rw [full_coord ht]
    set S : Set ℕ := {r | 2 ≤ r ∧ (p : ℝ) ^ r ≤ B} with hS
    rcases S.eq_empty_or_nonempty with h0 | h0
    · have : {j : ℕ | ∃ r, 2 ≤ r ∧ (p : ℝ) ^ r ≤ B ∧ j < r} = ∅ := by
        rw [Set.eq_empty_iff_forall_notMem]
        rintro j ⟨r, h1, h2, -⟩
        exact Set.eq_empty_iff_forall_notMem.1 h0 r ⟨h1, h2⟩
      rw [this, measureReal_empty]; exact hD
    · have hbdd : BddAbove S := by
        obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt B hp1
        refine ⟨N, fun r hr => ?_⟩
        by_contra h
        push Not at h
        have := pow_le_pow_right₀ hp1.le h.le
        linarith [hr.2]
      obtain ⟨h1, h2⟩ := Nat.sSup_mem h0 hbdd
      calc _ ≤ (fullLaw t p).real {j | j < sSup S} :=
            by
              refine measureReal_mono fun j hj => ?_
              obtain ⟨r, h3, h4, h5⟩ := hj
              exact h5.trans_le (le_csSup hbdd ⟨h3, h4⟩)
        _ = eulerD (t * p ^ sSup S) := fullLaw_lt ht hpp (by omega)
        _ ≤ _ := eulerD_mono (by have := hpp.pos; positivity) (by gcongr)
  calc _ ≤ ∑ p ∈ primesR √B, eulerD (t * B) := Finset.sum_le_sum hone
    _ = (primesR √B).card * eulerD (t * B) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ _ := by gcongr; exact card_primesR_le (sqrt_nonneg _)

lemma badHigh_le {R A : ℝ} (hA1 : 1 ≤ t * A) :
    (Measure.infinitePi (fullLaw t)).real (badHigh R A) ≤ √R * (3 * exp (-(t * A))) +
      3 * ∑' k : ℕ, Set.indicator {k : ℕ | R < (k : ℝ)} (fun k => exp (-(t * k))) k := by
  have hP := isProb_fullLaw ht
  set g : ℕ → ℝ := Set.indicator {k : ℕ | R < (k : ℝ)} fun k => exp (-(t * k)) with hg
  have hg0 : ∀ k, 0 ≤ g k := fun k => Set.indicator_nonneg (fun _ _ => (exp_pos _).le) k
  have hsub : badHigh R A ⊆ ⋃ p ∈ primesR R,
      {ω | ω p ∈ {j | ∃ r, 2 ≤ r ∧ A ≤ (p : ℝ) ^ r ∧ r ≤ j}} := by
    rintro ω ⟨p, hp, r, h⟩
    simp only [Set.mem_iUnion]
    exact ⟨p, hp, r, h⟩
  refine (measureReal_mono hsub (measure_ne_top _ _)).trans ((measureReal_biUnion_finset_le _ _).trans ?_)
  have hone : ∀ p ∈ primesR R, (Measure.infinitePi (fullLaw t)).real
      {ω | ω p ∈ {j | ∃ r, 2 ≤ r ∧ A ≤ (p : ℝ) ^ r ∧ r ≤ j}} ≤
      (if (p : ℝ) ≤ √R then 3 * exp (-(t * A)) else 0) + 3 * g (p ^ 2) := by
    intro p hp
    have hpp := (mem_primesR.1 hp).2
    have hp1 : (1 : ℝ) < p := by exact_mod_cast hpp.one_lt
    rw [full_coord ht]
    set S : Set ℕ := {r | 2 ≤ r ∧ A ≤ (p : ℝ) ^ r} with hS
    have h0 : S.Nonempty := by
      obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt A hp1
      exact ⟨N + 2, by omega, hN.le.trans (pow_le_pow_right₀ hp1.le (by omega))⟩
    obtain ⟨h1, h2⟩ := Nat.sInf_mem h0
    have hq1 : 1 ≤ t * (p : ℝ) ^ sInf S := hA1.trans (by gcongr)
    have h3 : (fullLaw t p).real {j | ∃ r, 2 ≤ r ∧ A ≤ (p : ℝ) ^ r ∧ r ≤ j} ≤
        3 * exp (-(t * (p : ℝ) ^ sInf S)) := by
      calc _ ≤ (fullLaw t p).real {j | sInf S ≤ j} :=
            by
              refine measureReal_mono fun j hj => ?_
              obtain ⟨r, h3, h4, h5⟩ := hj
              exact (Nat.sInf_le (show r ∈ S from ⟨h3, h4⟩)).trans h5
        _ = 1 - eulerD (t * p ^ sInf S) := fullLaw_ge ht hpp (by omega)
        _ ≤ _ := by
          have h4 := (one_sub_eulerD_near hq1).2
          have h5 : exp (-(t * (p : ℝ) ^ sInf S)) ≤ 1 := (exp_lt_one' (by linarith)).le
          nlinarith [exp_pos (-(t * (p : ℝ) ^ sInf S))]
    refine h3.trans ?_
    split_ifs with h
    · have : exp (-(t * (p : ℝ) ^ sInf S)) ≤ exp (-(t * A)) := by gcongr
      linarith [hg0 (p ^ 2)]
    · have h4 : R < ((p ^ 2 : ℕ) : ℝ) := by
        push Not at h
        push_cast
        exact (sqrt_lt' (by linarith)).1 h
      rw [hg, Set.indicator_of_mem (show p ^ 2 ∈ {k : ℕ | R < (k : ℝ)} from h4), zero_add]
      have h5 : ((p ^ 2 : ℕ) : ℝ) ≤ (p : ℝ) ^ sInf S := by
        push_cast; exact pow_le_pow_right₀ hp1.le h1
      gcongr
  refine (Finset.sum_le_sum hone).trans ?_
  rw [Finset.sum_add_distrib]
  refine add_le_add ?_ ?_
  · rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    gcongr
    refine le_trans ?_ (card_primesR_le (sqrt_nonneg R))
    exact_mod_cast Finset.card_le_card fun p hp => by
      rw [Finset.mem_filter] at hp
      exact mem_primesR.2 ⟨hp.2, (mem_primesR.1 hp.1).2⟩
  · rw [← Finset.mul_sum]
    gcongr
    have hinj : Set.InjOn (fun p : ℕ => p ^ 2) (primesR R : Set ℕ) := fun p _ q _ h =>
      Nat.pow_left_injective (n := 2) (by norm_num) h
    rw [← Finset.sum_image (f := g) (g := fun p : ℕ => p ^ 2) hinj]
    exact (summable_indicator ht _).sum_le_tsum _ fun k _ => hg0 k

end

end ErdosTuranConjugacyClassOrders
