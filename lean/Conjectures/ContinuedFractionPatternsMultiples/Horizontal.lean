import Conjectures.ContinuedFractionPatternsMultiples.Magnify
import Conjectures.ContinuedFractionPatternsMultiples.Avoid
import Conjectures.ContinuedFractionPatternsMultiples.Convergent
import Mathlib.Topology.Sequences

/-!
# Obtaining the horizontal vector

Section 5 of the proof. The cited theorem (1) of Einsiedler, Fishman and Shapira gives, for every
`j`, a multiple `n_j` of `j!` such that `n_j α` has infinitely many partial quotients greater than
`j`. The convergents before them give pairs for `n_j` whose real matrices are
`(1, x; y, 1 + x y)` with `0 ≤ x ≤ 1` and `|y| ≤ 1 / j`. A limit of a subsequence is `(U(x), C)` in
the limiting set, Section 4 makes `x` an integer, and right multiplication by `U(-x)` gives pairs
tending to `(1, C')`, which Section 6 excludes.
-/

namespace ContinuedFractionPatternsMultiples

open Set Filter Topology Matrix
open QueffelecContinuedFractionNormal

/-- **Einsiedler, Fishman and Shapira, Theorem 1.11**, as cited in (1), in the form of the source:
for every irrational `x ∈ [0, 1]`, `sup_{n ≥ 1} limsup_i a_i(n x mod 1) = ∞`. Here
`partialQuotient y i` is the partial quotient of index `i + 1` of `y mod 1`, and the supremum of
the upper limits is infinite exactly when for every bound `B` some multiple has infinitely many
partial quotients above `B`. -/
def EFSTheorem111 : Prop :=
  ∀ x : ℝ, Irrational x → 0 ≤ x → x ≤ 1 → ∀ B : ℕ,
    ∃ n : ℕ, 0 < n ∧ ∃ᶠ i in atTop, B < partialQuotient (n * x) i

instance (p : Nat.Primes) : FirstCountableTopology (QM p) :=
  inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℚ_[p]))

instance : FirstCountableTopology RM :=
  inferInstanceAs (FirstCountableTopology (Fin 2 → Fin 2 → ℝ))

theorem partialQuotient_add_int (y : ℝ) (k : ℤ) (i : ℕ) :
    partialQuotient (y + k) i = partialQuotient y i := by
  simp only [partialQuotient, Int.fract_add_intCast]

/-- The cited theorem for every irrational, through the integer part. -/
theorem efs_irrational (hE : EFSTheorem111) {x : ℝ} (hx : Irrational x) (B : ℕ) :
    ∃ n : ℕ, 0 < n ∧ ∃ᶠ i in atTop, B < partialQuotient (n * x) i := by
  have hx' : Irrational (Int.fract x) := by rw [Int.fract]; exact hx.sub_intCast _
  obtain ⟨n, hn, hf⟩ := hE _ hx' (Int.fract_nonneg x) (Int.fract_lt_one x).le B
  refine ⟨n, hn, hf.mono fun i hi => ?_⟩
  have e : (n : ℝ) * x = n * Int.fract x + ((n * ⌊x⌋ : ℤ) : ℝ) := by
    rw [Int.fract]; push_cast; ring
  rwa [e, partialQuotient_add_int]

theorem det_pair (t β : ℝ) {L : ZM} (hL : L.det = 1) : (a t * U (-β) * toR L).det = 1 := by
  rw [Matrix.det_mul, Matrix.det_mul, det_a]
  have h1 : (U (-β)).det = 1 := by simp [U, det_fin_two_of]
  have h2 : (toR L).det = 1 := by
    rw [Matrix.det_fin_two] at hL ⊢
    simp only [toR, Matrix.map_apply]
    exact_mod_cast hL
  rw [h1, h2, one_mul, one_mul]

/-- The real matrices of the flat pairs. -/
def Flat (j : ℕ) : Set Pair :=
  {z | z.1 0 0 = 1} ∩ {z | 0 ≤ z.1 0 1} ∩ {z | z.1 0 1 ≤ 1} ∩ {z | |z.1 1 0| ≤ 1 / (j + 1)} ∩
    {z | z.1.det = 1} ∩ {z | Integral z.2}

/-- The compact set holding the flat pairs. -/
def Kset : Set Pair := {g : RM | ∀ i j, |g i j| ≤ 2} ×ˢ {C : PM | ∀ p i j, ‖C p i j‖ ≤ 1}

theorem isCompact_Kset : IsCompact Kset := isCompact_box.prod isCompact_ball

theorem isClosed_Flat (j : ℕ) : IsClosed (Flat j) := by
  have hdet : Continuous fun z : Pair => z.1.det := continuous_fst.matrix_det
  refine ((((( isClosed_eq (continuous_entryR 0 0) continuous_const).inter
    (isClosed_le continuous_const (continuous_entryR 0 1))).inter
    (isClosed_le (continuous_entryR 0 1) continuous_const)).inter
    (isClosed_le (continuous_entryR 1 0).abs continuous_const)).inter
    (isClosed_eq hdet continuous_const)).inter (isClosed_integral.preimage continuous_snd)

theorem Flat_entry11 {j : ℕ} {z : Pair} (hz : z ∈ Flat j) : z.1 1 1 = 1 + z.1 0 1 * z.1 1 0 := by
  obtain ⟨⟨⟨⟨⟨h00, -⟩, -⟩, -⟩, hdet⟩, -⟩ := hz
  have hd : z.1.det = 1 := hdet
  rw [Matrix.det_fin_two, show z.1 0 0 = 1 from h00] at hd
  linarith

theorem Flat_sub_K (j : ℕ) : Flat j ⊆ Kset := by
  intro z hz
  have h11 := Flat_entry11 hz
  obtain ⟨⟨⟨⟨⟨h00, h01⟩, h01'⟩, h10⟩, -⟩, hint⟩ := hz
  simp only [Set.mem_ofPred_eq] at h00 h01 h01' h10 hint
  have hj : 1 / ((j : ℝ) + 1) ≤ 1 := by
    rw [div_le_one (by positivity)]; linarith [(j.cast_nonneg : (0 : ℝ) ≤ j)]
  have a00 : |z.1 0 0| ≤ 2 := by rw [h00]; norm_num
  have a01 : |z.1 0 1| ≤ 2 := by rw [abs_le]; constructor <;> linarith
  have a10 : |z.1 1 0| ≤ 2 := by linarith
  have a11 : |z.1 1 1| ≤ 2 := by
    rw [h11]
    have : |z.1 0 1 * z.1 1 0| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg h01]
      calc z.1 0 1 * |z.1 1 0| ≤ 1 * |z.1 1 0| := mul_le_mul_of_nonneg_right h01' (abs_nonneg _)
        _ ≤ 1 := by rw [one_mul]; exact h10.trans hj
    have := abs_add_le 1 (z.1 0 1 * z.1 1 0)
    rw [abs_one] at this
    linarith
  refine ⟨fun i k => ?_, fun p i k => (hint p).1 i k⟩
  fin_cases i <;> fin_cases k
  exacts [a00, a01, a10, a11]

/-- **A flat pair.** If an irrational `β` has infinitely many partial quotients greater than
`j + 1`, there is a pair for `β` whose real matrix is `(1, x; y, 1 + x y)` with `0 ≤ x ≤ 1` and
`|y| ≤ 1 / (j + 1)`. -/
theorem exists_flat {β : ℝ} (hβ : Irrational β) {j : ℕ}
    (hf : ∃ᶠ i in atTop, j + 1 < partialQuotient β i) : (Pset β ∩ Flat j).Nonempty := by
  set t : ℕ → Set Pair := fun T => closure (Sset β T) ∩ Flat j
  have htd : ∀ T, t (T + 1) ⊆ t T := by
    intro T
    refine inter_subset_inter_left _ (closure_mono ?_)
    rintro _ ⟨s, hs, L, hL, rfl⟩
    exact ⟨s, le_trans (by norm_num) hs, L, hL, rfl⟩
  have htn : ∀ T, (t T).Nonempty := by
    intro T
    obtain ⟨N, hN⟩ := pow_unbounded_of_one_lt (Real.exp T) (by norm_num : (1 : ℝ) < 2)
    obtain ⟨i, hpq, hi⟩ := (hf.and_eventually (eventually_ge_atTop (2 * N))).exists
    obtain ⟨L, hL, hdet, s, hs, h00, h01, h01', h10⟩ :=
      exists_basis hβ (j := j + 1) (Nat.succ_pos j) hpq
    refine ⟨(a s * U (-β) * toR L, toP L), subset_closure ⟨s, ?_, L, hL, rfl⟩, ?_⟩
    · have h1 : (2 : ℝ) ^ N ≤ 2 ^ (i / 2) :=
        pow_le_pow_right₀ (by norm_num) (by omega)
      have h2 : Real.exp T < Real.exp s := hN.trans_le (h1.trans hs)
      exact (Real.exp_lt_exp.1 h2).le
    · refine ⟨⟨⟨⟨⟨h00, h01⟩, h01'.le⟩, ?_⟩, det_pair s β hdet⟩, toP_integral hL⟩
      show |(a s * U (-β) * toR L) 1 0| ≤ 1 / ((j : ℝ) + 1)
      have := h10.le
      push_cast at this
      exact this
  have ht0 : IsCompact (t 0) :=
    isCompact_Kset.of_isClosed_subset (isClosed_closure.inter (isClosed_Flat j))
      (inter_subset_right.trans (Flat_sub_K j))
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed t htd htn
    ht0 fun T => isClosed_closure.inter (isClosed_Flat j)
  rw [mem_iInter] at hz
  exact ⟨z, mem_iInter.2 fun T => (hz T).1, (hz 0).2⟩

/-- Right multiplication by `U(b)` through the rule (6) with `A = B = 1`. -/
theorem op_one_UZ (b : ℤ) (g : RM) (C : PM) :
    op 1 1 0 (UZ b) (g, C) = (g * U b, fun p => C p * toP (UZ b) p) := by
  simp only [op, opR, toR_UZ, Prod.mk.injEq]
  constructor
  · simp [← Matrix.one_fin_two]
  · funext p
    simp only [opP, Nat.cast_one, inv_one, ← Matrix.one_fin_two, Matrix.one_mul]

/-- **Sections 5 and 6.** Flat pairs for multipliers divisible by `(j + 1)!` cannot exist for
every `j` in a family satisfying the properties of Section 1 and avoiding open sets as there,
together with its image under the interchange of axes. -/
theorem flat_contradiction {Q : ℕ → Set Pair} (hQ : Ops Q) (hav : Avoid Q)
    (havW : Avoid (swapQ Q))
    (hstep : ∀ j : ℕ, ∃ n : ℕ, 0 < n ∧ (j + 1).factorial ∣ n ∧ ∃ z, z ∈ Q n ∧ z ∈ Flat j) :
    False := by
  choose n hn hdvd f hfQ hfF using hstep
  -- a convergent subsequence
  obtain ⟨w, -, φ, hφ, hlim⟩ := isCompact_Kset.tendsto_subseq fun j => Flat_sub_K j (hfF j)
  have hev : ∀ N : ℕ, ∀ᶠ k in atTop, f (φ k) ∈ Flat N := by
    intro N
    filter_upwards [eventually_ge_atTop N] with k hk
    have hk' : N ≤ φ k := hk.trans (hφ.id_le k)
    have h := hfF (φ k)
    refine ⟨⟨⟨h.1.1.1, (show |(f (φ k)).1 1 0| ≤ 1 / ((φ k : ℝ) + 1) from h.1.1.2).trans ?_⟩,
      h.1.2⟩, h.2⟩
    have : ((N : ℝ) + 1) ≤ (φ k : ℝ) + 1 := by exact_mod_cast Nat.succ_le_succ hk'
    exact one_div_le_one_div_of_le (by positivity) this
  have hwF : ∀ N, w ∈ Flat N := fun N =>
    (isClosed_Flat N).mem_of_tendsto hlim (hev N)
  have hw10 : w.1 1 0 = 0 := by
    by_contra h
    have hpos := abs_pos.2 h
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hpos
    have := (hwF N).1.1.2
    simp only [Set.mem_ofPred_eq] at this
    linarith
  have hw : w = (U (w.1 0 1), w.2) := by
    have h11 := Flat_entry11 (hwF 0)
    have h00 : w.1 0 0 = 1 := (hwF 0).1.1.1.1.1
    refine Prod.ext ?_ rfl
    ext i k; fin_cases i <;> fin_cases k <;> simp [U, h00, hw10, h11]
  -- the limit lies in the limiting set
  have hdiv : ∀ N : ℕ, 0 < N → ∀ᶠ k in atTop, N ∣ n (φ k) := by
    intro N hN
    filter_upwards [eventually_ge_atTop N] with k hk
    exact (Nat.dvd_factorial hN (hk.trans ((hφ.id_le k).trans (Nat.le_succ _)))).trans
      (hdvd (φ k))
  have hZ : (U (w.1 0 1), w.2) ∈ Zset Q := by
    rw [← hw]
    exact mem_Zset_of_tendsto (fun k => hn (φ k)) (fun k => hfQ (φ k)) hdiv hlim
  obtain ⟨b, hb0, -⟩ := rigid hQ hav hZ
  -- right multiplication by the integral translation
  set g : ℕ → Pair := fun k => op 1 1 0 (UZ b) (f (φ k))
  have hgQ : ∀ k, g k ∈ Q (n (φ k)) := by
    intro k
    have hint : Integral (f (φ k)).2 := hQ.integral _ _ (hn _) (hfQ _)
    have hcd : Cond (f (φ k)).2 1 1 (UZ b) := fun p i j => by
      have : ((![1, 1] i : ℕ) : ℚ_[p]) = 1 := by fin_cases i <;> simp
      rw [this, norm_one]; exact norm_mul_toP_le (hint p).1 _ i j
    have h := hQ.op _ _ (hn _) (hfQ _) 1 1 one_pos one_pos (one_dvd _) (UZ b)
      (Or.inl (by simp [UZ, det_fin_two_of])) hcd 0
    simpa using h
  have hglim : Tendsto g atTop (𝓝 (1, fun p => w.2 p * toP (UZ b) p)) := by
    have h := ((continuous_op 1 1 0 (UZ b)).tendsto w).comp hlim
    rw [hw, op_one_UZ, U_add, hb0, U_zero] at h
    exact h
  exact no_identity_limit hQ hav havW (fun k => hn (φ k)) hgQ hdiv hglim


/-- **Section 5.** Under the cited theorem (1), the pairs of a badly approximable number cannot
avoid open sets as in Section 1, together with their images under the interchange of axes. -/
theorem horizontal_contradiction (hE : EFSTheorem111) {c α : ℝ} (hc : 0 < c) (hb : Bad c α)
    (hav : Avoid (Qα α)) (havW : Avoid (swapQ (Qα α))) : False := by
  have hQ := ops_Qα hc hb
  have hα := irrational_of_bad hc hb
  refine flat_contradiction hQ hav havW fun j => ?_
  -- the multipliers and the flat pairs
  have hx : Irrational (((j + 1).factorial : ℕ) * α) :=
    hα.natCast_mul (Nat.factorial_pos _).ne'
  obtain ⟨m, hm, hf⟩ := efs_irrational hE hx (j + 1)
  refine ⟨m * (j + 1).factorial, Nat.mul_pos hm (Nat.factorial_pos _), dvd_mul_left _ _, ?_⟩
  have e : ((m * (j + 1).factorial : ℕ) : ℝ) * α = m * (((j + 1).factorial : ℕ) * α) := by
    push_cast; ring
  have hβ : Irrational (((m * (j + 1).factorial : ℕ) : ℝ) * α) :=
    hα.natCast_mul (Nat.mul_pos hm (Nat.factorial_pos _)).ne'
  rw [← e] at hf
  obtain ⟨z, hz⟩ := exists_flat hβ hf
  exact ⟨z, hz.1, hz.2⟩

end ContinuedFractionPatternsMultiples
