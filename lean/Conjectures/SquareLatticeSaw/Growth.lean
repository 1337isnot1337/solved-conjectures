import Conjectures.SquareLatticeSaw.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Counts, submultiplicativity and growth rates

`sawCount d n` is the number `c_n` of self-avoiding walks of length `n` from the origin
of `ℤ^d`; `mu d = lim c_n^{1/n}` is the connective constant. For an axis `a` and a width
`m`, `tube a m` is the tube `ℤ × {0,…,m-1}^{d-1}` with longitudinal coordinate `a`;
`tubeCount a m n` is the maximum over starting vertices of the number of walks of length
`n` that stay in the tube, and `muTube a m` is its growth rate. All limits exist by
Fekete's lemma (Mathlib's `Submultiplicative.tendsto_lim`).
-/

namespace SquareLatticeSaw

open Finset Filter Topology

variable {d : ℕ}

/-- Translation by `c`. -/
def translate (c : Pt d) : LatticeMap d d where
  toFun x := x + c
  inj _ _ h := add_right_cancel h
  adj _ _ h := adj_add h c

/-- Walks of length `n` from `x` staying in the region `R`. -/
noncomputable def sawsR (R : Set (Pt d)) (x : Pt d) (n : ℕ) : Finset (List (Pt d)) := by
  classical
  exact (saws x n).filter fun γ => ∀ v ∈ γ, v ∈ R

theorem mem_sawsR {R : Set (Pt d)} {x : Pt d} {n : ℕ} {γ : List (Pt d)} :
    γ ∈ sawsR R x n ↔ (IsSAW x γ ∧ γ.length = n + 1) ∧ ∀ v ∈ γ, v ∈ R := by
  classical
  simp [sawsR, mem_saws]

/-- Number of self-avoiding walks of length `n` from `x` staying in `R`. -/
noncomputable def countIn (R : Set (Pt d)) (x : Pt d) (n : ℕ) : ℕ := (sawsR R x n).card

theorem getLastD_take {γ : List (Pt d)} {n : ℕ} (h : n < γ.length) (z : Pt d) :
    (γ.take (n + 1)).getLastD z = γ[n] := by
  rw [List.getLastD_eq_getLast?, List.getLast?_take]
  simp [h]

/-- Splitting a walk after `n` steps. -/
theorem countIn_add_le (R : Set (Pt d)) (x : Pt d) (n m M : ℕ)
    (hM : ∀ y ∈ R, countIn R y m ≤ M) : countIn R x (n + m) ≤ countIn R x n * M := by
  classical
  unfold countIn
  have hmaps : ∀ γ ∈ sawsR R x (n + m), γ.take (n + 1) ∈ sawsR R x n := by
    intro γ hγ
    obtain ⟨⟨hs, hl⟩, hR⟩ := mem_sawsR.mp hγ
    refine mem_sawsR.mpr ⟨⟨hs.take _ (by omega), by simp; omega⟩, ?_⟩
    intro v hv; exact hR v (List.mem_of_mem_take hv)
  rw [card_eq_sum_card_fiberwise hmaps]
  calc ∑ α ∈ sawsR R x n, (filter (fun γ => γ.take (n + 1) = α) (sawsR R x (n + m))).card
      ≤ ∑ _α ∈ sawsR R x n, M := sum_le_sum ?_
    _ = (sawsR R x n).card * M := by rw [sum_const, smul_eq_mul]
  intro α hα
  obtain ⟨⟨hαs, hαl⟩, hαR⟩ := mem_sawsR.mp hα
  have hyR : α.getLastD x ∈ R := by
    apply hαR
    cases α with
    | nil => simp at hαl
    | cons a t =>
      rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast (by simp)]
      exact List.getLast_mem _
  refine le_trans ?_ (hM _ hyR)
  apply card_le_card_of_injOn (fun γ => γ.drop n)
  · intro γ hγ
    obtain ⟨hγ1, hγ2⟩ := mem_filter.mp hγ
    obtain ⟨⟨hs, hl⟩, hR⟩ := mem_sawsR.mp hγ1
    have hn : n < γ.length := by omega
    have hy : α.getLastD x = γ[n] := by rw [← hγ2]; exact getLastD_take hn x
    refine mem_sawsR.mpr ⟨⟨?_, by simp; omega⟩, fun v hv => hR v (List.mem_of_mem_drop hv)⟩
    rw [hy]; exact hs.drop n hn
  · intro γ hγ γ' hγ' h
    obtain ⟨-, hγ2⟩ := mem_filter.mp hγ
    obtain ⟨-, hγ2'⟩ := mem_filter.mp hγ'
    simp only at h
    rw [← List.take_append_drop n γ, ← List.take_append_drop n γ', h]
    congr 1
    have e1 : γ.take n = (γ.take (n + 1)).take n := by rw [List.take_take]; simp
    have e2 : γ'.take n = (γ'.take (n + 1)).take n := by rw [List.take_take]; simp
    rw [e1, e2, hγ2, hγ2']

/-! ## The full lattice -/

/-- `c_n`: the number of self-avoiding walks of length `n` from the origin of `ℤ^d`. -/
noncomputable def sawCount (d n : ℕ) : ℕ := (saws (0 : Pt d) n).card

theorem card_saws_translate (x : Pt d) (n : ℕ) : (saws x n).card = sawCount d n := by
  have key : ∀ (y : Pt d) (c : Pt d), (saws y n).card ≤ (saws (y + c) n).card := by
    intro y c
    apply card_le_card_of_injOn (fun γ => γ.map (translate c).toFun)
    · intro γ hγ
      obtain ⟨hs, hl⟩ := mem_saws.mp hγ
      exact mem_saws.mpr ⟨hs.map (translate c), by simp [hl]⟩
    · intro γ _ γ' _ h
      exact List.map_injective_iff.mpr (translate c).inj h
  apply le_antisymm
  · have := key x (-x); simpa [sawCount] using this
  · have := key 0 x; simpa [sawCount] using this

theorem countIn_univ (x : Pt d) (n : ℕ) : countIn Set.univ x n = sawCount d n := by
  classical
  rw [← card_saws_translate x n]
  unfold countIn
  congr 1
  ext γ
  simp [mem_sawsR, mem_saws]

theorem sawCount_add_le (n m : ℕ) : sawCount d (n + m) ≤ sawCount d n * sawCount d m := by
  have := countIn_add_le Set.univ (0 : Pt d) n m (sawCount d m)
    (fun y _ => (countIn_univ y m).le)
  simpa [countIn_univ] using this

theorem card_allWalks_le (x : Pt d) (n : ℕ) : (allWalks x n).card ≤ (2 * d) ^ n := by
  induction n generalizing x with
  | zero => simp [allWalks]
  | succ n ih =>
    simp only [allWalks]
    refine (card_biUnion_le).trans ?_
    calc ∑ e : Fin d × Bool, ((allWalks (x + dir e) n).image (x :: ·)).card
        ≤ ∑ _e : Fin d × Bool, (2 * d) ^ n := sum_le_sum fun e _ => card_image_le.trans (ih _)
      _ = (2 * d) ^ (n + 1) := by simp [pow_succ]; ring

theorem sawCount_le (n : ℕ) : sawCount d n ≤ (2 * d) ^ n :=
  (card_filter_le _ _).trans (card_allWalks_le _ _)

theorem submultiplicative_sawCount :
    Submultiplicative fun n => (sawCount d n : ℝ) := by
  intro n m
  simp only
  exact_mod_cast sawCount_add_le n m

/-- The connective constant `μ = lim c_n^{1/n}` of `ℤ^d`. -/
noncomputable def mu (d : ℕ) : ℝ :=
  limUnder atTop fun n => (sawCount d n : ℝ) ^ ((n : ℝ)⁻¹)

theorem tendsto_mu (d : ℕ) :
    Tendsto (fun n => (sawCount d n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (mu d)) := by
  have h := (submultiplicative_sawCount (d := d)).tendsto_lim (fun n => by positivity)
  rwa [mu, h.limUnder_eq]

theorem mu_eq_lim (d : ℕ) : mu d = (submultiplicative_sawCount (d := d)).lim :=
  tendsto_nhds_unique (tendsto_mu d)
    ((submultiplicative_sawCount (d := d)).tendsto_lim (fun n => by positivity))

/-- Fekete: `μ ≤ c_n^{1/n}` for every `n ≥ 1`. -/
theorem mu_le_rpow {n : ℕ} (hn : n ≠ 0) : mu d ≤ (sawCount d n : ℝ) ^ ((n : ℝ)⁻¹) := by
  rw [mu_eq_lim]
  exact (submultiplicative_sawCount).lim_le_rpow (fun n => by positivity) hn

theorem mu_nonneg (d : ℕ) : 0 ≤ mu d :=
  ge_of_tendsto' (tendsto_mu d) fun n => by positivity

/-- `c_n ≥ μ^n`. -/
theorem mu_pow_le (n : ℕ) : mu d ^ n ≤ sawCount d n := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [sawCount, saws, allWalks, Finset.filter_singleton]
  have h := mu_le_rpow (d := d) hn.ne'
  have h0 := mu_nonneg d
  calc mu d ^ n ≤ ((sawCount d n : ℝ) ^ ((n : ℝ)⁻¹)) ^ n := pow_le_pow_left₀ h0 h n
    _ = sawCount d n := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
      rw [inv_mul_cancel₀ (by exact_mod_cast hn.ne'), Real.rpow_one]

theorem mu_le_two_d : mu d ≤ 2 * d := by
  have h := mu_le_rpow (d := d) (n := 1) one_ne_zero
  simp only [Nat.cast_one, inv_one, Real.rpow_one] at h
  refine h.trans ?_
  have := sawCount_le (d := d) 1
  exact_mod_cast (by simpa using this)

/-! ## Tubes -/

/-- The tube `ℤ × {0,…,m-1}^{d-1}` with longitudinal axis `a`. -/
def tube (a : Fin d) (m : ℕ) : Set (Pt d) := {x | ∀ j, j ≠ a → 0 ≤ x j ∧ x j < m}

/-- Starting vertices with longitudinal coordinate zero (a finite cross-section). -/
noncomputable def section0 (a : Fin d) (m : ℕ) : Finset (Pt d) := by
  classical
  exact (box 0 (max m 1)).filter
    fun p => p a = 0 ∧ p ∈ tube a m

/-- The maximum over starting vertices of the number of walks of length `n` in the tube. -/
noncomputable def tubeCount (a : Fin d) (m n : ℕ) : ℕ :=
  (section0 a m).sup fun p => countIn (tube a m) p n

theorem mem_section0 {a : Fin d} {m : ℕ} {p : Pt d} :
    p ∈ section0 a m ↔ p a = 0 ∧ p ∈ tube a m := by
  classical
  simp only [section0, mem_filter, mem_box, and_iff_right_iff_imp]
  rintro ⟨h0, ht⟩ i
  by_cases hi : i = a
  · subst hi; simp [h0]
  · have := ht i hi; simp; omega

/-- Translating along the axis preserves the tube. -/
theorem countIn_tube_shift (a : Fin d) (m : ℕ) (p : Pt d) (k : ℤ) (n : ℕ) :
    countIn (tube a m) p n ≤ countIn (tube a m) (p + Pi.single a k) n := by
  unfold countIn
  apply card_le_card_of_injOn (fun γ => γ.map (translate (Pi.single a k)).toFun)
  · intro γ hγ
    obtain ⟨⟨hs, hl⟩, hR⟩ := mem_sawsR.mp hγ
    refine mem_sawsR.mpr ⟨⟨hs.map _, by simp [hl]⟩, ?_⟩
    intro v hv
    obtain ⟨u, hu, rfl⟩ := List.mem_map.mp hv
    intro j hj
    have := hR u hu j hj
    simp [translate, hj]; exact this
  · intro γ _ γ' _ h
    exact List.map_injective_iff.mpr (translate _).inj h

/-- `tubeCount` is the maximum over all starting vertices in the tube. -/
theorem countIn_le_tubeCount {a : Fin d} {m : ℕ} {p : Pt d} (hp : p ∈ tube a m) (n : ℕ) :
    countIn (tube a m) p n ≤ tubeCount a m n := by
  have h := countIn_tube_shift a m p (-p a) n
  refine h.trans (le_sup (f := fun p => countIn (tube a m) p n) ?_)
  rw [mem_section0]
  refine ⟨by simp, ?_⟩
  intro j hj
  have := hp j hj
  simp [hj]; exact this

theorem exists_countIn_eq_tubeCount {a : Fin d} {m : ℕ} (hm : 1 ≤ m) (n : ℕ) :
    ∃ p ∈ tube a m, countIn (tube a m) p n = tubeCount a m n := by
  have hne : (section0 a m).Nonempty := ⟨0, mem_section0.mpr ⟨rfl, fun j _ => ⟨le_rfl, by simp; omega⟩⟩⟩
  obtain ⟨p, hp, he⟩ := exists_mem_eq_sup _ hne (fun p => countIn (tube a m) p n)
  exact ⟨p, (mem_section0.mp hp).2, he.symm⟩

theorem tubeCount_add_le (a : Fin d) (m n k : ℕ) :
    tubeCount a m (n + k) ≤ tubeCount a m n * tubeCount a m k := by
  apply Finset.sup_le
  intro p hp
  have hpt := (mem_section0.mp hp).2
  refine (countIn_add_le _ p n k _ fun y hy => countIn_le_tubeCount hy k).trans ?_
  exact Nat.mul_le_mul_right _ (countIn_le_tubeCount hpt n)

theorem countIn_mono {R R' : Set (Pt d)} (h : R ⊆ R') (x : Pt d) (n : ℕ) :
    countIn R x n ≤ countIn R' x n := by
  unfold countIn
  apply card_le_card
  intro γ hγ
  obtain ⟨h1, h2⟩ := mem_sawsR.mp hγ
  exact mem_sawsR.mpr ⟨h1, fun v hv => h (h2 v hv)⟩

theorem tubeCount_le_sawCount (a : Fin d) (m n : ℕ) : tubeCount a m n ≤ sawCount d n := by
  apply Finset.sup_le
  intro p _
  rw [← countIn_univ p n]
  exact countIn_mono (Set.subset_univ _) p n

theorem tube_mono (a : Fin d) {m m' : ℕ} (h : m ≤ m') : tube a m ⊆ tube a m' := by
  intro x hx j hj
  have := hx j hj
  constructor
  · exact this.1
  · have : (m : ℤ) ≤ m' := by exact_mod_cast h
    omega

theorem tubeCount_mono (a : Fin d) {m m' : ℕ} (h : m ≤ m') (hm : 1 ≤ m) (n : ℕ) :
    tubeCount a m n ≤ tubeCount a m' n := by
  obtain ⟨p, hp, he⟩ := exists_countIn_eq_tubeCount (a := a) hm n
  rw [← he]
  exact (countIn_mono (tube_mono a h) p n).trans (countIn_le_tubeCount (tube_mono a h hp) n)

theorem submultiplicative_tubeCount (a : Fin d) (m : ℕ) :
    Submultiplicative fun n => (tubeCount a m n : ℝ) := by
  intro n k
  simp only
  exact_mod_cast tubeCount_add_le a m n k

/-- The growth rate `μ_m` of walks in the tube of width `m` (maximum over starting vertices). -/
noncomputable def muTube (a : Fin d) (m : ℕ) : ℝ :=
  limUnder atTop fun n => (tubeCount a m n : ℝ) ^ ((n : ℝ)⁻¹)

theorem tendsto_muTube (a : Fin d) (m : ℕ) :
    Tendsto (fun n => (tubeCount a m n : ℝ) ^ ((n : ℝ)⁻¹)) atTop (𝓝 (muTube a m)) := by
  have h := (submultiplicative_tubeCount a m).tendsto_lim (fun n => by positivity)
  rwa [muTube, h.limUnder_eq]

theorem muTube_le_mu (a : Fin d) (m : ℕ) : muTube a m ≤ mu d := by
  refine le_of_tendsto_of_tendsto' (tendsto_muTube a m) (tendsto_mu d) fun n => ?_
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast tubeCount_le_sawCount a m n

theorem muTube_mono (a : Fin d) {m m' : ℕ} (h : m ≤ m') (hm : 1 ≤ m) :
    muTube a m ≤ muTube a m' := by
  refine le_of_tendsto_of_tendsto' (tendsto_muTube a m) (tendsto_muTube a m') fun n => ?_
  apply Real.rpow_le_rpow (by positivity) _ (by positivity)
  exact_mod_cast tubeCount_mono a h hm n

/-- The tube rate is the infimum of the roots (Fekete). -/
theorem muTube_le_rpow (a : Fin d) (m : ℕ) {n : ℕ} (hn : n ≠ 0) :
    muTube a m ≤ (tubeCount a m n : ℝ) ^ ((n : ℝ)⁻¹) := by
  have h1 := (submultiplicative_tubeCount a m).tendsto_lim (fun n => by positivity)
  rw [tendsto_nhds_unique (tendsto_muTube a m) h1]
  exact (submultiplicative_tubeCount a m).lim_le_rpow (fun n => by positivity) hn

end SquareLatticeSaw
