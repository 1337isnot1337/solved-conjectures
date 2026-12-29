import Conjectures.ContinuedFractionPatternsMultiples.Avoid
import Conjectures.ContinuedFractionPatternsMultiples.Convergent
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The upper frequency corollary of the uniform theorem

`UNIFORM.md` proves a uniform version of the recurrence theorem: occurrences of `w` in some
multiple `n ≤ N` of `M` following a convergent denominator in every window `[e^{-L} X, e^L X]`,
`X ≥ X₀`. We state that conclusion as the proposition `UniformStatement` and derive from it the
Corollary of the note, a positive upper frequency of `w` in one fixed multiple, by the counting
argument given there. The uniform theorem itself is proved in `UHorizontal.lean`.
-/

namespace ContinuedFractionPatternsMultiples

open Filter Finset
open QueffelecContinuedFractionNormal

/-- The conclusion of the uniform theorem of `UNIFORM.md` for given `c`, `M` and `w`: integers
`N, L ≥ 1` and a real `X₀ > 1` such that for every `α` with `q ‖q α‖ ≥ c` and every `X ≥ X₀` some
positive multiple `n ≤ N` of `M` has an occurrence of `w` following a denominator in
`[e^{-L} X, e^L X]`. An occurrence starting at `a_{i+1}` follows `q_i`. -/
def UniformStatement (c : ℝ) (M : ℕ) {k : ℕ} (w : Fin k → ℕ) : Prop :=
  ∃ N L : ℕ, 1 ≤ N ∧ 1 ≤ L ∧ ∃ X₀ : ℝ, 1 < X₀ ∧ ∀ α : ℝ, Bad c α → ∀ X : ℝ, X₀ ≤ X →
    ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧ ∃ i : ℕ,
      Real.exp (-(L : ℝ)) * X ≤ convDen (n * α) i ∧ (convDen (n * α) i : ℝ) ≤ Real.exp L * X ∧
      Occurs (n * α) w i

theorem exp_le_four_pow (m : ℕ) : Real.exp m ≤ (4 : ℝ) ^ m := by
  rw [← Real.exp_one_pow]
  exact pow_le_pow_left₀ (Real.exp_pos 1).le
    (Real.exp_one_lt_three.le.trans (by norm_num)) m

open scoped Classical in
/-- **Corollary of `UNIFORM.md`**, derived from the uniform theorem: there are `N` and `η > 0`,
depending only on `c, M, w`, such that for each `α` with `q ‖q α‖ ≥ c` one fixed positive multiple
`n ≤ N` of `M` has, for infinitely many `r`, at least `η r` occurrences of `w` starting at the
indices `1 ≤ i ≤ r` (that is, `(a_i, …, a_{i+|w|-1})(n α) = w`). In particular the upper limit (3)
is at least `η`. -/
theorem upper_frequency_of_uniform {c : ℝ} (hc : 0 < c) {M k : ℕ} {w : Fin k → ℕ}
    (hU : UniformStatement c M w) :
    ∃ N : ℕ, ∃ η : ℝ, 0 < η ∧ ∀ α : ℝ, Bad c α → ∃ n : ℕ, 0 < n ∧ n ≤ N ∧ M ∣ n ∧
      ∃ᶠ r in atTop, η * r ≤ (#{i ∈ Icc 1 r | Occurs (n * α) w (i - 1)} : ℝ) := by
  obtain ⟨N, L, hN, hL, X₀, hX₀, hU⟩ := hU
  set l : ℕ := 2 * L + 1
  obtain ⟨a₀, ha₀⟩ := pow_unbounded_of_one_lt (Real.exp L * X₀) (by norm_num : (1 : ℝ) < 2)
  set D : ℕ := 2 * a₀ + 4 * l + 2
  have hD : 0 < D := by omega
  refine ⟨N, 1 / (2 * D * N), by positivity, fun α hb => ?_⟩
  set X : ℕ → ℝ := fun j => X₀ * Real.exp (l * j)
  have hX : ∀ j, X₀ ≤ X j := fun j =>
    le_mul_of_one_le_right (by linarith) (Real.one_le_exp (by positivity))
  choose nf hnf0 hnfN hnfM idx hlo hhi hocc using fun j => hU α hb (X j) (hX j)
  -- the index bound
  have hidx : ∀ j, 1 ≤ j → idx j + 1 ≤ D * j := by
    intro j hj
    have hirr : Irrational ((nf j : ℝ) * α) :=
      irrational_of_bad (div_pos hc (by exact_mod_cast hnf0 j)) (bad_mul hb (hnf0 j))
    have h1 := two_pow_le_den (pos_pre (fract_mem_Irr hirr) (idx j))
    rw [length_pre] at h1
    have h2 : ((2 : ℕ) : ℝ) ^ (idx j / 2) ≤ (2 : ℝ) ^ (a₀ + 2 * (l * j)) := by
      calc ((2 : ℕ) : ℝ) ^ (idx j / 2) ≤ convDen (nf j * α) (idx j) := by
            simp only [convDen]; exact_mod_cast h1
        _ ≤ Real.exp L * X j := hhi j
        _ = Real.exp L * X₀ * Real.exp ((l * j : ℕ) : ℝ) := by
            simp only [X]; push_cast; ring
        _ ≤ 2 ^ a₀ * 4 ^ (l * j) :=
            mul_le_mul ha₀.le (exp_le_four_pow _) (Real.exp_pos _).le (by positivity)
        _ = 2 ^ (a₀ + 2 * (l * j)) := by
            rw [pow_add, pow_mul (2 : ℝ) 2, show (4 : ℝ) = 2 ^ 2 by norm_num]
    have h3 : idx j / 2 ≤ a₀ + 2 * (l * j) := by
      have := (pow_le_pow_iff_right₀ (by norm_num : (1 : ℝ) < 2)).1 (by exact_mod_cast h2)
      exact this
    calc idx j + 1 ≤ 2 * a₀ + 4 * (l * j) + 2 := by omega
      _ ≤ 2 * a₀ * j + 4 * l * j + 2 * j := by nlinarith
      _ = D * j := by ring
  -- disjoint windows
  have hinj : ∀ j j', nf j = nf j' → idx j = idx j' → j = j' := by
    have key : ∀ j j', j < j' → nf j = nf j' → idx j = idx j' → False := by
      intro j j' hjj hn hi
      have h1 := hhi j
      have h2 := hlo j'
      rw [hn, hi] at h1
      have h3 : Real.exp L * X j < Real.exp (-(L : ℝ)) * X j' := by
        simp only [X]
        rw [mul_left_comm, mul_left_comm (Real.exp _), ← Real.exp_add, ← Real.exp_add]
        refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.2 ?_) (by linarith)
        have : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hjj
        have hl : (l : ℝ) = 2 * L + 1 := by simp [l]
        rw [hl]
        nlinarith [(L.cast_nonneg : (0 : ℝ) ≤ L)]
      linarith
    intro j j' hn hi
    rcases lt_trichotomy j j' with h | h | h
    · exact (key j j' h hn hi).elim
    · exact h
    · exact (key j' j h hn.symm hi.symm).elim
  -- pigeonhole for each number of windows
  set t : Finset ℕ := {m ∈ Icc 1 N | M ∣ m}
  have hmaps : ∀ j, nf j ∈ t := fun j => mem_filter.2 ⟨mem_Icc.2 ⟨hnf0 j, hnfN j⟩, hnfM j⟩
  have hpig : ∀ J : ℕ, ∃ n ∈ t, J / N ≤ #{j ∈ Icc 1 J | nf j = n} := by
    intro J
    refine exists_le_card_fiber_of_mul_le_card_of_maps_to (fun j _ => hmaps j) ⟨_, hmaps 0⟩ ?_
    have h1 : #t ≤ N := (card_filter_le _ _).trans (by simp)
    calc #t * (J / N) ≤ N * (J / N) := Nat.mul_le_mul_right _ h1
      _ ≤ J := Nat.mul_div_le J N
      _ = #(Icc 1 J) := by simp
  choose sel hsel hselc using hpig
  -- a multiplier chosen infinitely often
  obtain ⟨n, hn, hfreq⟩ : ∃ n ∈ t, ∃ᶠ J in atTop, sel J = n := by
    by_contra h
    push Not at h
    have : ∀ᶠ J in atTop, ∀ n ∈ t, sel J ≠ n :=
      (eventually_all_finset _).2 fun n hn => (h n hn).mono fun J hJ => hJ
    obtain ⟨J, hJ⟩ := this.exists
    exact hJ _ (hsel J) rfl
  obtain ⟨hnI, hnM⟩ := mem_filter.1 hn
  obtain ⟨hn1, hnN⟩ := mem_Icc.1 hnI
  refine ⟨n, hn1, hnN, hnM, ?_⟩
  have hDt : Tendsto (fun J : ℕ => D * J) atTop atTop :=
    tendsto_atTop_mono (fun J => Nat.le_mul_of_pos_left J hD) tendsto_id
  refine hDt.frequently ((hfreq.and_eventually (eventually_ge_atTop (2 * N))).mono ?_)
  rintro J ⟨hs, hJ⟩
  have hcard : #{j ∈ Icc 1 J | nf j = n} ≤ #{i ∈ Icc 1 (D * J) | Occurs (n * α) w (i - 1)} := by
    refine card_le_card_of_injOn (fun j => idx j + 1) ?_ ?_
    · intro j hj
      obtain ⟨hjI, hjn⟩ := mem_filter.1 (mem_coe.1 hj)
      obtain ⟨hj1, hjJ⟩ := mem_Icc.1 hjI
      refine mem_coe.2 (mem_filter.2 ⟨mem_Icc.2 ⟨Nat.le_add_left 1 _, ?_⟩, ?_⟩)
      · exact (hidx j hj1).trans (Nat.mul_le_mul_left _ hjJ)
      · simp only [Nat.add_sub_cancel]; rw [← hjn]; exact hocc j
    · intro j hj j' hj' he
      have hjn := (mem_filter.1 (mem_coe.1 hj)).2
      have hjn' := (mem_filter.1 (mem_coe.1 hj')).2
      exact hinj j j' (hjn.trans hjn'.symm) (by simpa using he)
  have hq := hselc J
  rw [hs] at hq
  have hmod : J < N * (J / N) + N := by
    have := Nat.mod_lt J (show 0 < N by omega)
    have := Nat.div_add_mod J N
    omega
  have h2 : J ≤ 2 * (N * (J / N)) := by
    generalize N * (J / N) = P at hmod
    omega
  have hNr : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hDr : (0 : ℝ) < D := by exact_mod_cast hD
  calc 1 / (2 * D * N) * ((D * J : ℕ) : ℝ) = (J : ℝ) / (2 * N) := by
        push_cast; field_simp
    _ ≤ ((J / N : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have : (J : ℝ) ≤ 2 * (N * (J / N : ℕ)) := by exact_mod_cast h2
        linarith
    _ ≤ _ := by exact_mod_cast hq.trans hcard

end ContinuedFractionPatternsMultiples
