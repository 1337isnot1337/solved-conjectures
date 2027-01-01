import Conjectures.PartialCubeProfiles.Upper

/-! # The upper bound at a fixed centre -/

open MeasureTheory Set Filter
open scoped ENNReal Topology NNReal

namespace PartialCubeProfiles

variable {d : ℕ} [NeZero d]

/-- The statistics of the profiles with cost at most `a` and mass at most `b`. The cost is
`(1/(2d)) ∫ |∇h|²`. -/
def target (d : ℕ) [NeZero d] (a : ℝ) (b : ℝ≥0∞) : Set (Stat d) := {S | ∃ h, Prof h (2 * d * a) b ∧ S = prof h}

/-- Finitely many constraints force the statistics into a given neighbourhood. -/
lemma finite_constraints (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) {b : ℝ≥0∞} {O : Set (Stat d)} (hO : IsOpen O)
    (hsub : target d q b ⊆ O) : ∃ (n : ℕ) (P : ℕ → ℝ → Site d → Steps d → ℕ → Prop), (∀ j, ∃ q' > q, Good q' (P j)) ∧
      ∀ r : ℝ, (n : ℝ) ≤ r → ∀ x ω (N : ℕ), ENNReal.ofReal (N / r ^ d) ≤ b → (∀ j ≤ n, P j r x ω N) → gam0 r x ω N ∈ O := by
  obtain ⟨F, hFc, hF, hlim⟩ := family hd hq
  have hT : Good (d := d) (q + 1) fun _ _ _ _ => True :=
    ⟨fun _ _ _ => dep_const _ _, ⟨0, le_rfl, Eventually.of_forall fun _ _ _ => ⟨trivial, fun _ _ _ => trivial⟩⟩,
      0, le_rfl, Eventually.of_forall fun _ _ => by simp [Pr]⟩
  obtain ⟨P, hPr⟩ := (hFc.insert fun _ _ _ _ => True).exists_eq_range (insert_nonempty _ _)
  have hPF : ∀ j, P j = (fun _ _ _ _ => True) ∨ P j ∈ F := fun j => by
    have : P j ∈ insert (fun _ _ _ _ => True) F := hPr ▸ ⟨j, rfl⟩
    exact this
  by_contra hcon
  push Not at hcon
  choose r hr x ω N hb hP hgam using fun n => hcon n P fun j => (hPF j).elim (fun h => ⟨q + 1, by simp, h ▸ hT⟩) (hF _)
  obtain ⟨h, hp, h1, h2⟩ := hlim ℕ (hyperfilter ℕ) r x ω N b
    (tendsto_atTop_mono hr tendsto_natCast_atTop_atTop |>.mono_left Nat.hyperfilter_le_atTop)
    (by
      intro Q hQ
      obtain ⟨j, rfl⟩ : Q ∈ range P := hPr ▸ mem_insert_of_mem _ hQ
      exact Nat.hyperfilter_le_atTop ((eventually_ge_atTop j).mono fun n hn => hP n j hn))
    fun c hc => Eventually.of_forall fun n => (hb n).trans hc.le
  have h3 : Tendsto (fun n => gam0 (r n) (x n) (ω n) (N n)) (hyperfilter ℕ) (𝓝 (prof h)) := gam0_tendsto h1 h2
  obtain ⟨n, hn⟩ := (h3.eventually (hO.mem_nhds (hsub ⟨h, hp, rfl⟩))).exists
  exact hgam n hn

/-- **The upper bound at a fixed centre**, uniform in the starting point and for all prefixes at once. -/
theorem fixed_upper (hd : 3 ≤ d) {q : ℝ} (hq : 0 ≤ q) {b : ℝ≥0∞} {O : Set (Stat d)} (hO : IsOpen O)
    (hsub : target d q b ⊆ O) : ∃ q' > q, ∀ᶠ r : ℝ in atTop, ∀ x,
      Pr {ω | ∃ N : ℕ, ENNReal.ofReal (N / r ^ d) ≤ b ∧ gam0 r x ω N ∉ O} ≤ Real.exp (-(q' * r ^ (d - 2))) := by
  obtain ⟨n, P, hP, h⟩ := finite_constraints hd hq hO hsub
  choose Q hQ hG using hP
  have h1 : ∀ᶠ q' in 𝓝[>] q, ∀ j ∈ Finset.range (n + 1), q' < Q j :=
    (Finset.eventually_all _).2 fun j _ => eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (hQ j))
  obtain ⟨q', h2, h3⟩ := (h1.and self_mem_nhdsWithin).exists
  refine ⟨q', h3, ?_⟩
  choose C hC hp using fun j => (hG j).prob
  have hpow : Tendsto (fun r : ℝ => r ^ (d - 2)) atTop atTop := tendsto_pow_atTop (by omega)
  have h4 : Tendsto (fun r : ℝ => ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - q') * r ^ (d - 2)))) atTop (𝓝 0) := by
    have : Tendsto (fun r : ℝ => ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - q') * r ^ (d - 2)))) atTop
        (𝓝 (∑ j ∈ Finset.range (n + 1), C j * 0)) := by
      refine tendsto_finsetSum _ fun j hj => Tendsto.const_mul _ (Real.tendsto_exp_atBot.comp ?_)
      exact tendsto_neg_atTop_atBot.comp (hpow.const_mul_atTop (sub_pos.2 (h2 j hj)))
    simpa using this
  filter_upwards [eventually_ge_atTop (n : ℝ), (Finset.eventually_all (Finset.range (n + 1))).2 fun j _ => hp j,
    h4.eventually_le_const zero_lt_one] with r a1 a2 a3 x
  calc _ ≤ Pr (⋃ j ∈ Finset.range (n + 1), {ω | ∃ N, ¬ P j r x ω N}) := by
        refine Pr_mono ?_
        rintro ω ⟨N, hN, hO⟩
        by_contra hcon
        simp only [mem_iUnion, not_exists, mem_ofPred_eq, not_not] at hcon
        exact hO (h r a1 x ω N hN fun j hj => hcon j (Finset.mem_range.2 (by omega)) N)
    _ ≤ ∑ j ∈ Finset.range (n + 1), C j * Real.exp (-(Q j * r ^ (d - 2))) :=
        (Pr_biUnion _ _).trans (Finset.sum_le_sum fun j hj => a2 j hj x)
    _ = (∑ j ∈ Finset.range (n + 1), C j * Real.exp (-((Q j - q') * r ^ (d - 2)))) * Real.exp (-(q' * r ^ (d - 2))) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => ?_
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
    _ ≤ _ := mul_le_of_le_one_left (Real.exp_pos _).le a3

end PartialCubeProfiles
