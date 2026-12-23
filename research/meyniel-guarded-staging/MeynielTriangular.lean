import Conjectures.MeynielGuardedTerritory

/-!
A triangular budget for the guarded two-turn result, building on
Farzan Ahmed Hossain's formalization in #2696. The integral argument below
adapts its greedy deletion and Hall step. The triangular threshold is used
in the one-shore setting of #2026, issuecomment-7876159468. Here we use it
for arbitrary guarded two-turn territories, including fractional stages.
-/

namespace MeynielGuardedTerritory
open Finset
variable {V ι : Type*}

/-- Largest k with k(k+1) ≤ 2n. -/
def triBudget (n : ℕ) : ℕ := (Nat.sqrt (8 * n + 1) - 1) / 2

theorem le_triBudget (k n : ℕ) : k ≤ triBudget n ↔ k * (k + 1) ≤ 2 * n := by
  have hs : 1 ≤ Nat.sqrt (8 * n + 1) := Nat.le_sqrt.mpr (by omega)
  rw [triBudget, show k ≤ (Nat.sqrt (8 * n + 1) - 1) / 2 ↔
      2 * k + 1 ≤ Nat.sqrt (8 * n + 1) by omega, Nat.le_sqrt]
  constructor <;> intro h <;> nlinarith

theorem tri_le_sqrt (n : ℕ) : triBudget n ≤ Nat.sqrt (2 * n) := by
  apply Nat.le_sqrt.mpr
  nlinarith [(le_triBudget _ n).mp (le_refl (triBudget n))]

theorem tri_mono : Monotone triBudget := by
  intro n m h
  exact (le_triBudget _ _).mpr <| le_trans ((le_triBudget _ _).mp le_rfl) (by omega)

theorem tri_drop (n a b : ℕ) (hn : n = a + b) (ha : triBudget n < a) :
    triBudget b < triBudget n := by
  have hnext : ¬ (triBudget n + 1) * (triBudget n + 1 + 1) ≤ 2 * n :=
    mt (le_triBudget _ n).mpr (by omega)
  apply lt_of_not_ge
  intro h
  have := (le_triBudget _ _).mp h
  apply hnext
  nlinarith

open Classical in
theorem greedy_tri [DecidableEq V] (G : SimpleGraph V) {ι : Type*} [Fintype ι] (Rs : ι → Finset V) :
    ∀ U : Finset V, ∃ S U' : Finset V, U' ⊆ U ∧
      (∀ x ∈ U, x ∉ U' → ∃ s ∈ S, Step G s x) ∧
      (∀ v ∈ U', ∀ i, (U'.filter (fun x => x ∈ Rs i ∧ Step G v x)).card ≤
        triBudget (U'.filter (· ∈ Rs i)).card) ∧
      S.card + ∑ i, triBudget (U'.filter (· ∈ Rs i)).card ≤
        ∑ i, triBudget (U.filter (· ∈ Rs i)).card := by
  intro U
  induction U using Finset.strongInduction with
  | H U ih =>
  by_cases hex : ∃ v ∈ U, ∃ i, triBudget (U.filter (· ∈ Rs i)).card <
      (U.filter (fun x => x ∈ Rs i ∧ Step G v x)).card
  · obtain ⟨v, hv, i0, hi0⟩ := hex
    let U1 := U.filter (fun x => ¬ Step G v x)
    have hsub : U1 ⊂ U := Finset.filter_ssubset.2 ⟨v, hv, by simp [Step]⟩
    obtain ⟨S1, U', hU'U1, hctrl1, hload, hpot⟩ := ih U1 hsub
    refine ⟨insert v S1, U', hU'U1.trans (Finset.filter_subset _ _), ?_, hload, ?_⟩
    · intro x hx hxU'
      by_cases hvx : Step G v x
      · exact ⟨v, Finset.mem_insert_self _ _, hvx⟩
      · obtain ⟨s, hs, hsx⟩ := hctrl1 x (Finset.mem_filter.2 ⟨hx, hvx⟩) hxU'
        exact ⟨s, Finset.mem_insert_of_mem hs, hsx⟩
    · have hdrop : ∑ i, triBudget (U1.filter (· ∈ Rs i)).card <
          ∑ i, triBudget (U.filter (· ∈ Rs i)).card := by
        apply Finset.sum_lt_sum
        · intro i _
          apply tri_mono
          have : (U1.filter (· ∈ Rs i)).card ≤ (U.filter (· ∈ Rs i)).card :=
            Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
          omega
        · refine ⟨i0, Finset.mem_univ _, ?_⟩
          have hsplit : (U.filter (· ∈ Rs i0)).card =
              (U.filter (fun x => x ∈ Rs i0 ∧ Step G v x)).card +
                (U1.filter (· ∈ Rs i0)).card := by
            rw [← Finset.card_filter_add_card_filter_not (p := fun x => Step G v x)
              (s := U.filter (· ∈ Rs i0))]
            congr 2
            · ext x; simp only [Finset.mem_filter]; tauto
            · ext x; simp only [U1, Finset.mem_filter]; tauto
          exact tri_drop _ _ _ hsplit hi0
      have := Finset.card_insert_le v S1
      omega
  · push Not at hex
    exact ⟨∅, U, subset_refl _, fun x hx hxU => absurd hx hxU, fun v hv i => hex v hv i,
      by simp⟩

theorem capture_triangular [Fintype V] [DecidableEq V] (G : SimpleGraph V) {ι : Type*}
    [Fintype ι] (Rs : ι → Finset V) (z : ι → V)
    (hz : ∀ i, ∀ x ∈ Rs i, G.edist (z i) x ≤ 2) :
    ∃ c : Fin (∑ i, triBudget (Rs i).card) → V,
      ∀ r ∈ Finset.univ.biUnion Rs, CopsWin G (Finset.univ.biUnion Rs) 2 c r := by
  classical
  set R := Finset.univ.biUnion Rs with hRdef
  obtain ⟨S, U', hU'R, hctrl, hload, hpot⟩ := greedy_tri G Rs R
  have hRi : ∀ i, R.filter (· ∈ Rs i) = Rs i := by
    intro i; ext x; simp only [Finset.mem_filter, hRdef, Finset.mem_biUnion, Finset.mem_univ,
      true_and]
    exact ⟨fun h => h.2, fun h => ⟨⟨i, h⟩, h⟩⟩
  simp only [hRi] at hpot
  let k : ι → ℕ := fun i => triBudget (U'.filter (· ∈ Rs i)).card
  have hteam : ∃ c : (↥S ⊕ Σ i, Fin (k i)) → V, ∀ r ∈ R, CopsWin G R 2 c r := by
    refine endgame G R z S U' k hctrl ?_
    intro v hv
    have hH : ∀ A ⊆ U'.filter (fun y => Step G v y),
        A.card ≤ ∑ i ∈ univ.filter (fun i => ∃ y ∈ A, y ∈ Rs i), k i := by
      intro A hA
      set I := univ.filter (fun i => ∃ y ∈ A, y ∈ Rs i)
      have hcov : A ⊆ I.biUnion (fun i => A.filter (· ∈ Rs i)) := by
        intro y hy
        have hyR : y ∈ R := hU'R (Finset.mem_filter.1 (hA hy)).1
        rw [hRdef, Finset.mem_biUnion] at hyR
        obtain ⟨i, _, hi⟩ := hyR
        simp only [Finset.mem_biUnion, Finset.mem_filter, I, Finset.mem_univ, true_and]
        exact ⟨i, ⟨y, hy, hi⟩, hy, hi⟩
      calc A.card ≤ (I.biUnion (fun i => A.filter (· ∈ Rs i))).card := Finset.card_le_card hcov
        _ ≤ ∑ i ∈ I, (A.filter (· ∈ Rs i)).card := Finset.card_biUnion_le
        _ ≤ ∑ i ∈ I, k i := by
          apply Finset.sum_le_sum
          intro i _
          refine le_trans (Finset.card_le_card ?_) (hload v hv i)
          intro y hy
          rw [Finset.mem_filter] at hy ⊢
          have := Finset.mem_filter.1 (hA hy.1)
          exact ⟨this.1, hy.2, this.2⟩
    obtain ⟨f, hf, hP⟩ := hall_slots (U'.filter (fun y => Step G v y)) k
      (fun i y => y ∈ Rs i) (by convert hH)
    exact ⟨f, hf, fun y => step_step_of_edist_le_two (hz _ _ (hP y))⟩
  refine exists_fin_team ?_ ?_ hteam
  · simp only [Fintype.card_sum, Fintype.card_coe, Fintype.card_sigma, Fintype.card_fin]
    exact hpot
  · rcases isEmpty_or_nonempty V with hV | hV
    · right
      simp [Finset.eq_empty_of_isEmpty, show triBudget 0 = 0 by decide]
    · exact Or.inl hV

/-- Continuous inverse to the triangular numbers. -/
noncomputable def triRate (m : ℝ) : ℝ := (Real.sqrt (8 * m + 1) - 1) / 2

theorem triRate_nonneg {m : ℝ} (hm : 0 ≤ m) : 0 ≤ triRate m := by
  have h : 1 ≤ Real.sqrt (8 * m + 1) :=
    Real.le_sqrt_of_sq_le (by linarith)
  unfold triRate
  linarith

theorem triRate_eq {m : ℝ} (hm : 0 ≤ m) : triRate m * (triRate m + 1) = 2 * m := by
  unfold triRate
  nlinarith [Real.sq_sqrt (show 0 ≤ 8 * m + 1 by linarith)]

theorem triRate_le_sqrt {m : ℝ} (hm : 0 ≤ m) : triRate m ≤ Real.sqrt (2 * m) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [triRate_eq hm, triRate_nonneg hm]

/-- Supporting line at a stage of mass m, including zero mass. -/
theorem tri_support (n : ℕ) {m : ℝ} (hm : 0 ≤ m) :
    (triBudget n : ℝ) ≤ triRate m + ((n : ℝ) - m) * (2 / (2 * triRate m + 1)) := by
  have h : (triBudget n : ℝ) * (triBudget n + 1) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (le_triBudget _ _).mp (le_refl (triBudget n))
  rw [← mul_div_assoc, ← sub_le_iff_le_add', le_div_iff₀ (by linarith [triRate_nonneg hm])]
  nlinarith [triRate_eq hm, sq_nonneg ((triBudget n : ℝ) - triRate m)]

open Classical in
/-- Assign each vertex to a minimum-price supported stage. This is deterministic
once ties are broken. Only the sum of the prices needs to be controlled. -/
theorem round_prices [Fintype ι] [Nonempty ι] (R : Finset V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (p : ι → ℝ) :
    ∃ s : V → ι, (∀ x ∈ R, 0 < ω (s x) x) ∧
      ∑ i, ((R.filter fun x => s x = i).card : ℝ) * p i ≤
      ∑ i, (∑ x ∈ R, ω i x) * p i := by
  have pick : ∀ x, ∃ i, x ∈ R → 0 < ω i x ∧ p i ≤ ∑ j, ω j x * p j := by
    intro x
    by_cases hx : x ∈ R
    · have hpos : (univ.filter (fun j => 0 < ω j x)).Nonempty := by
        by_contra he
        have hz : ∑ j, ω j x = 0 := by
          apply sum_eq_zero
          intro j hj
          exact le_antisymm (le_of_not_gt fun h => he ⟨j, mem_filter.mpr ⟨hj, h⟩⟩) (hω0 x hx j)
        linarith [hω1 x hx]
      obtain ⟨i, hi, hlo⟩ := exists_min_image _ p hpos
      refine ⟨i, fun _ => ⟨(mem_filter.mp hi).2, ?_⟩⟩
      calc p i = ∑ j, ω j x * p i := by rw [← sum_mul, hω1 x hx, one_mul]
           _ ≤ _ := by
            apply sum_le_sum
            intro j hj
            rcases (hω0 x hx j).eq_or_lt with he | h
            · simp [← he]
            exact mul_le_mul_of_nonneg_left (hlo j (mem_filter.mpr ⟨hj, h⟩)) h.le
    · exact ⟨Classical.arbitrary ι, fun h => (hx h).elim⟩
  choose s hs using pick
  refine ⟨s, fun x hx => (hs x hx).1, ?_⟩
  calc
    _ = ∑ i, ∑ x ∈ R with s x = i, p (s x) := by
      apply sum_congr rfl
      intro i _
      rw [← nsmul_eq_mul, ← sum_const]
      exact sum_congr rfl fun x hx => congrArg p (mem_filter.mp hx).2.symm
    _ = ∑ x ∈ R, p (s x) := sum_fiberwise R s (fun x => p (s x))
    _ ≤ ∑ x ∈ R, ∑ i, ω i x * p i := sum_le_sum fun x hx => (hs x hx).2
    _ = _ := by rw [sum_comm]; simp_rw [sum_mul]

/-- Any affine upper bound per stage gives a rounded certificate. -/
theorem capture_affine [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2)
    (C p : ι → ℝ)
    (hline : ∀ i (n : ℕ), (triBudget n : ℝ) ≤ C i + (n - ∑ x ∈ R, ω i x) * p i) :
    ∃ c : Fin ⌊∑ i, C i⌋₊ → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  classical
  rcases isEmpty_or_nonempty ι with hi | hi
  · refine exists_fin_team_congr ?_ (capture_two_turns_fractional G R z ω hω0 hω1 hωz)
    simp [Finset.univ_eq_empty]
  let M := fun i => ∑ x ∈ R, ω i x
  obtain ⟨s, hs, hprice⟩ := round_prices R ω hω0 hω1 p
  let S := fun i => R.filter (fun x => s x = i)
  have hR : univ.biUnion S = R := by ext x; simp [S]
  have hwin := capture_triangular G S z (by
    intro i x hx
    obtain ⟨hx', rfl⟩ := mem_filter.mp hx
    exact hωz x hx' _ (hs x hx'))
  rw [hR] at hwin
  refine exists_fin_team ?_ (Or.inl ⟨z (Classical.arbitrary ι)⟩) hwin
  rw [Fintype.card_fin]
  apply Nat.le_floor
  rw [Nat.cast_sum]
  calc
    _ ≤ ∑ i, (C i + (((S i).card : ℝ) - M i) * p i) :=
      sum_le_sum fun i _ => hline i _
    _ ≤ _ := by
      simp_rw [sub_mul, sum_add_distrib, sum_sub_distrib]
      exact add_le_of_nonpos_right (sub_nonpos.mpr hprice)

/-- Fractional loads rounded to a supported partition, with one floor on
the sum of continuous triangular costs. Compare the Jensen observation in
item 6 of the repository's Meyniel audit. -/
theorem capture_triangular_fractional [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) :
    ∃ c : Fin ⌊∑ i, triRate (∑ x ∈ R, ω i x)⌋₊ → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  let M := fun i => ∑ x ∈ R, ω i x
  have hM : ∀ i, 0 ≤ M i := fun i => sum_nonneg fun x hx => hω0 x hx i
  exact capture_affine G R z ω hω0 hω1 hωz (fun i => triRate (M i))
    (fun i => 2 / (2 * triRate (M i) + 1)) (fun i n => tri_support n (hM i))

/-- The line through two consecutive triangular thresholds. Since k is an
integer, (k−q)(k−q−1) is nonnegative even between the thresholds. -/
theorem tri_discrete_line (q n : ℕ) :
    (triBudget n : ℝ) ≤ (n : ℝ) / (q + 1) + (q : ℝ) / 2 := by
  have h : (triBudget n : ℝ) * (triBudget n + 1) ≤ 2 * (n : ℝ) := by
    exact_mod_cast (le_triBudget _ _).mp (le_refl (triBudget n))
  have hg : ((triBudget n : ℝ) - q) * (triBudget n - (q : ℝ) - 1) ≥ 0 := by
    rcases le_or_gt (triBudget n) q with hq | hq
    · have hq' : (triBudget n : ℝ) ≤ q := by exact_mod_cast hq
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have hq' : (q : ℝ) + 1 ≤ triBudget n := by exact_mod_cast hq
      exact mul_nonneg (by linarith) (by linarith)
  rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)]
  nlinarith

/-- Each stage can choose its own pair of consecutive thresholds. -/
theorem capture_discrete [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) (q : ι → ℕ) :
    ∃ c : Fin ⌊∑ i, ((∑ x ∈ R, ω i x) / (q i + 1) + (q i : ℝ) / 2)⌋₊ → V,
      ∀ r ∈ R, CopsWin G R 2 c r := by
  refine capture_affine G R z ω hω0 hω1 hωz _ (fun i => 1 / (q i + 1)) ?_
  intro i n
  refine (tri_discrete_line (q i) n).trans_eq ?_
  ring

/-- For a common threshold q the team needs only the total size of R
and the number of stages. The parameter q is arbitrary. -/
theorem capture_discrete_uniform [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) (q : ℕ) :
    ∃ c : Fin ⌊(R.card : ℝ) / (q + 1) + Fintype.card ι * ((q : ℝ) / 2)⌋₊ → V,
      ∀ r ∈ R, CopsWin G R 2 c r := by
  refine exists_fin_team_congr ?_ (capture_discrete G R z ω hω0 hω1 hωz (fun _ => q))
  have hsum : ∑ i, ∑ x ∈ R, ω i x = (R.card : ℝ) := by
    rw [sum_comm]
    exact (sum_congr rfl fun x hx => hω1 x hx).trans (by simp)
  rw [sum_add_distrib, ← sum_div, hsum, sum_const, card_univ, nsmul_eq_mul]

/-- A pivot which never costs more than the smooth square-root bound. -/
theorem discrete_le_rate {m : ℝ} (hm : 0 ≤ m) :
    let q : ℕ := ⌊triRate m⌋₊
    m / (q + 1) + (q : ℝ) / 2 ≤ triRate m := by
  intro q
  have hl : (q : ℝ) ≤ triRate m := Nat.floor_le (triRate_nonneg hm)
  have hu : triRate m < (q : ℝ) + 1 := Nat.lt_floor_add_one (triRate m)
  rw [← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith [triRate_eq hm, mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu.le)]

/-- For 35 vertices and eight stages, q = 2 gives 19. The continuous
inequality k(k+8) ≤ 560 alone permits k = 20. -/
theorem eight_stages [Fintype V] (G : SimpleGraph V)
    (R : Finset V) (z : Fin 8 → V) (ω : Fin 8 → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) (hR : R.card = 35) :
    ∃ c : Fin 19 → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  refine exists_fin_team_congr ?_ (capture_discrete_uniform G R z ω hω0 hω1 hωz 2)
  rw [hR, Fintype.card_fin]
  apply Nat.floor_eq_iff (by positivity) |>.mpr
  norm_num

/-- Uniform numerical corollary for m stages. -/
theorem tri_total [Fintype ι] (M : ι → ℝ) (hM : ∀ i, 0 ≤ M i) :
    (∑ i, triRate (M i)) * ((∑ i, triRate (M i)) + Fintype.card ι) ≤
      2 * Fintype.card ι * (∑ i, M i) := by
  have hcs := sum_mul_sq_le_sq_mul_sq univ (fun i => triRate (M i)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, sum_const, card_univ, nsmul_eq_mul] at hcs
  have he : (∑ i, triRate (M i) ^ 2) + (∑ i, triRate (M i)) = 2 * ∑ i, M i := by
    rw [← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro i _
    nlinarith [triRate_eq (hM i)]
  nlinarith [congrArg (fun x : ℝ => x * Fintype.card ι) he]

/-- The same team can be chosen with k(k+m) ≤ 2m|R|. -/
theorem capture_triangular_uniform [Fintype V] [Fintype ι] (G : SimpleGraph V)
    (R : Finset V) (z : ι → V) (ω : ι → V → ℝ)
    (hω0 : ∀ x ∈ R, ∀ i, 0 ≤ ω i x) (hω1 : ∀ x ∈ R, ∑ i, ω i x = 1)
    (hωz : ∀ x ∈ R, ∀ i, 0 < ω i x → G.edist (z i) x ≤ 2) :
    ∃ k : ℕ, k * (k + Fintype.card ι) ≤ 2 * Fintype.card ι * R.card ∧
      ∃ c : Fin k → V, ∀ r ∈ R, CopsWin G R 2 c r := by
  let M := fun i => ∑ x ∈ R, ω i x
  have hM : ∀ i, 0 ≤ M i := fun i => sum_nonneg fun x hx => hω0 x hx i
  have hsum : ∑ i, M i = (R.card : ℝ) := by
    unfold M
    rw [sum_comm]
    exact (sum_congr rfl fun x hx => hω1 x hx).trans (by simp)
  let T := ∑ i, triRate (M i)
  refine ⟨⌊T⌋₊, ?_, capture_triangular_fractional G R z ω hω0 hω1 hωz⟩
  have ht := tri_total M hM
  rw [hsum] at ht
  have hT : 0 ≤ T := sum_nonneg fun i _ => triRate_nonneg (hM i)
  have hk : (⌊T⌋₊ : ℝ) ≤ T := Nat.floor_le hT
  have hcap : (⌊T⌋₊ : ℝ) * (⌊T⌋₊ + (Fintype.card ι : ℝ)) ≤
      2 * Fintype.card ι * R.card :=
    le_trans (mul_le_mul hk (add_le_add hk le_rfl) (by positivity) hT) ht
  exact_mod_cast hcap

/-- Maximum of the sum of the integral stage budgets, over all load
vectors of a given size. This maximizes the stated charge over loads. Optimal play may cost less.
Take q from the mean load. Raise as many stages as possible to the next
triangular threshold, then put any surplus on one stage. -/
theorem sharp_stage_budget (m N : ℕ) (hm : 0 < m) :
    let q := triBudget (N / m)
    IsGreatest {k : ℕ | ∃ a : Fin m → ℕ, (∑ i, a i) = N ∧ (∑ i, triBudget (a i)) = k}
      ((2 * N + m * (q * (q + 1))) / (2 * (q + 1))) := by
  intro q
  have hd : 0 < 2 * (q + 1) := by positivity
  have upper : ∀ a : Fin m → ℕ, (∑ i, a i) = N →
      (∑ i, triBudget (a i)) ≤ (2 * N + m * (q * (q + 1))) / (2 * (q + 1)) := by
    intro a ha
    rw [Nat.le_div_iff_mul_le hd, sum_mul]
    calc
      _ ≤ ∑ i, (2 * a i + q * (q + 1)) := by
        apply sum_le_sum
        intro i _
        have hline := tri_discrete_line q (a i)
        rw [← sub_le_iff_le_add, le_div_iff₀ (by positivity)] at hline
        have hreal : (triBudget (a i) : ℝ) * (2 * (q + 1)) ≤
            2 * (a i : ℝ) + (q : ℝ) * (q + 1) := by nlinarith
        exact_mod_cast hreal
      _ = _ := by rw [sum_add_distrib, ← mul_sum, ha]; simp
  refine ⟨?_, ?_⟩
  case refine_2 =>
    rintro _ ⟨a, ha, rfl⟩
    exact upper a ha
  obtain ⟨t, ht⟩ := Nat.two_dvd_mul_add_one q
  have hsmall : t ≤ N / m := by
    have h : q * (q + 1) ≤ 2 * (N / m) := (le_triBudget _ _).mp le_rfl
    omega
  have hlarge : N / m < t + (q + 1) := by
    by_contra! h
    have hq : q + 1 ≤ triBudget (N / m) := (le_triBudget _ _).mpr (by nlinarith)
    exact Nat.not_succ_le_self _ hq
  have hlow : m * t ≤ N := by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hm).mp hsmall
  have hhigh := (Nat.div_lt_iff_lt_mul hm).mp hlarge
  let r := N - m * t
  have hr : r + m * t = N := Nat.sub_add_cancel hlow
  let b := r / (q + 1)
  have hb : b < m := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by nlinarith)
  obtain ⟨s, _, hs⟩ := exists_subset_card_eq (show b ≤ (univ : Finset (Fin m)).card by
    simpa using hb.le)
  let a : Fin m → ℕ := fun i =>
    t + (if i ∈ s then q + 1 else 0) + (if i = ⟨0, hm⟩ then r % (q + 1) else 0)
  have ha : ∑ i, a i = N := by
    unfold a
    rw [sum_add_distrib, sum_add_distrib, sum_ite_mem _ s (fun _ => q + 1)]
    simp only [univ_inter, sum_const, card_univ, Fintype.card_fin, smul_eq_mul, hs,
      sum_ite_eq', mem_univ, ↓reduceIte]
    have hdiv : (q + 1) * b + r % (q + 1) = r := Nat.div_add_mod r _
    rw [mul_comm b, add_assoc, hdiv, add_comm, hr]
  refine ⟨a, ha, le_antisymm (upper a ha) ?_⟩
  calc
    _ ≤ m * q + b := by
      apply Nat.lt_succ_iff.mp
      rw [Nat.div_lt_iff_lt_mul hd]
      have hdiv : r < (q + 1) * (b + 1) := Nat.lt_mul_div_succ r (by positivity)
      nlinarith [congrArg (fun x => m * x) ht]
    _ = ∑ i : Fin m, (q + if i ∈ s then 1 else 0) := by
      rw [sum_add_distrib, sum_ite_mem _ s (fun _ => 1)]
      simp [hs]
    _ ≤ _ := by
      apply sum_le_sum
      intro i _
      rw [le_triBudget]
      unfold a
      refine le_trans ?_ (Nat.mul_le_mul_left 2 (Nat.le_add_right _ _))
      split_ifs <;> nlinarith only [ht]

end MeynielGuardedTerritory
