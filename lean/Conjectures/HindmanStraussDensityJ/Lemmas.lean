import Conjectures.HindmanStraussDensityJ.Density

/-!
# The four lemmas of the written density proof

Lemmas 1 to 4 of the written proof are stated here for upper Banach density. The hypothesis of
Lemma 4 that `D` consists of multiples of a fixed number is not needed.
-/

open Finset
open scoped Classical

namespace HindmanStraussDensityJ

open EssentialCrMatrixPreimages (im im_apply im_of_cast exists_dvd_sum)
open EssentialCrMatrixPreimages.Scalar (toInt)

/-- The set `U_s(C - n)`: the tuples of `s` positive integers for which `n` plus each nonempty
subsum belongs to `C`. -/
def shiftedSums (C : Set ℕ+) (n s : ℕ) : Set (Fin s → ℕ+) :=
  {x | ∀ I : Finset (Fin s), I.Nonempty → ∃ c ∈ C, (c : ℕ) = n + ∑ i ∈ I, (x i : ℕ)}

theorem exists_mean_of_le_upperDensity {C : Set ℕ+} {δ : ℝ} (h : δ ≤ upperDensity C) :
    ∃ M : Mean ℤ, M.Inv ∧ Far₁ M ∧ δ ≤ M.mass (ints C) := by
  obtain ⟨M, h1, h2, h3⟩ := exists_mean_of_le h
  refine ⟨M.map fun x => x (), h1.map (fun _ _ => rfl) fun x => ⟨fun _ => x, rfl⟩, fun K => ?_,
    h3.trans (M.mass_mono ?_)⟩
  · rw [← h2 K]
    exact congrArg M.mass (Set.ext fun x => ⟨fun h _ => h, fun h => h ()⟩)
  · rintro _ ⟨x, hx, rfl⟩
    exact ⟨x (), hx, rfl⟩

theorem le_density_shiftedSums {M : Mean ℤ} (h1 : M.Inv) (h2 : Far₁ M) {C : Set ℕ+} {n : ℕ+} {s : ℕ}
    {c : ℝ} (h : c ≤ (M.pow s).mass (subsums (Fin s) {x | toInt n + x ∈ ints C})) :
    c ≤ upperBanachDensity (shiftedSums C n s) := by
  refine le_of_mean (h1.pow s) (h2.pow s) (h.trans ?_)
  rw [← Mean.mass_inter_of_one _ (h2.pow s 0)]
  refine Mean.mass_mono _ fun x hx => ?_
  obtain ⟨y, rfl⟩ := exists_toZ hx.2
  refine ⟨y, fun I hI => ?_, rfl⟩
  obtain ⟨c, hc, h3⟩ := hx.1 I hI
  refine ⟨c, hc, ?_⟩
  simp only [toInt, toZ] at h3
  exact_mod_cast h3

/-- **Lemma 1.** -/
theorem lemma_one {C : Set ℕ+} (hC : 0 < upperDensity C) (s : ℕ) :
    ∃ n ∈ C, upperDensity C ^ 2 ^ s / 2 ≤ upperBanachDensity (shiftedSums C n s) := by
  obtain ⟨M, h1, h2, h3⟩ := exists_mean_of_le_upperDensity (le_refl (upperDensity C))
  obtain ⟨_, ⟨n, hn, rfl⟩, h4⟩ := exists_translate h1 hC h3 s
  exact ⟨n, hn, le_density_shiftedSums h1 h2 h4⟩

/-- **Lemma 2.** One translate works for all lengths up to `R`, with thresholds that do not depend on
`R`. -/
theorem lemma_two {C : Set ℕ+} {δ : ℝ} (hδ : 0 < δ) (hC : δ ≤ upperDensity C) (R : ℕ) :
    ∃ n ∈ C, ∀ s ≤ R, (δ / 2 ^ (s + 1)) ^ 2 ^ s / 2 ≤ upperBanachDensity (shiftedSums C n s) := by
  obtain ⟨M, h1, h2, h3⟩ := exists_mean_of_le_upperDensity hC
  obtain ⟨_, ⟨n, hn, rfl⟩, h4⟩ := exists_common_translate h1 hδ h3 R
  exact ⟨n, hn, fun s hs => le_density_shiftedSums h1 h2 (h4 s hs)⟩

/-- **Lemma 3.** The limiting proportions are given by an invariant mean on the integer vectors that
is concentrated on vectors with large entries. -/
theorem lemma_three (s k : ℕ) {γ : ℝ} (hγ : 0 < γ) : ∃ (N : ℕ) (η : ℝ), 0 < η ∧
    ∀ V : Set (Fin s → ℕ+), γ ≤ upperBanachDensity V →
      ∃ ν : Mean (Fin s → ℤ), ν.Inv ∧ Far ν ∧ γ ≤ ν.mass (toZ '' V) ∧
        ∀ (G : Type) [AddCommGroup G] (z : Fin N → G) (l : Fin k → G →+ (Fin s → ℤ)),
          ∃ J : Finset (Fin N), J.Nonempty ∧
            η ≤ ν.mass {t | ∀ i, t + l i (∑ j ∈ J, z j) ∈ toZ '' V} := by
  obtain ⟨N, η, hη, h⟩ := exists_recurrence (Fin k) hγ
  refine ⟨N, η, hη, fun V hV => ?_⟩
  obtain ⟨ν, h1, h2, h3⟩ := exists_mean_of_le hV
  exact ⟨ν, h1, h2, h3, fun G _ z l => h _ ν h1 _ h3 G z l⟩

/-- A first entries matrix: each row has a first nonzero entry, which is positive, and the rows whose
first nonzero entries are in the same column have the same first nonzero entry. -/
structure FirstEntries {u m : ℕ} (B : Matrix (Fin u) (Fin m) ℤ) where
  /-- The column of the first nonzero entry. -/
  first : Fin u → Fin m
  pos : ∀ i, 0 < B i (first i)
  zero : ∀ i, ∀ j < first i, B i j = 0
  common : ∀ i i', first i = first i' → B i (first i) = B i' (first i')

/-- The set `𝒳(B, D, s, g)`: the `s`-tuples of vectors of positive multiples of `g` for which `B` maps
all nonempty subsums to vectors with entries in `D`. -/
def goodInputs {u m : ℕ} (B : Matrix (Fin u) (Fin m) ℤ) (D : Set ℕ+) (s g : ℕ) :
    Set (Fin s × Fin m → ℕ+) :=
  {x | (∀ p, g ∣ (x p : ℕ)) ∧ ∀ I : Finset (Fin s), I.Nonempty → ∀ i, ∃ d ∈ D,
    ∑ j, B i j * ∑ t ∈ I, ((x (t, j) : ℕ) : ℤ) = (d : ℕ)}

/-- Grouping the variables gives the density conditions for the multiples of `Q` in `D`. -/
theorem dense_multiples {Q : ℕ} (hQ : 0 < Q) {γ : ℕ → ℝ} (hγ : ∀ t, 0 < γ t) :
    ∃ (n : ℕ) (γ' : ℕ → ℝ), (∀ t, 0 < γ' t) ∧ ∀ (R : ℕ) (D : Set ℤ), Dense γ (R * n) D →
      Dense γ' R {x | x ∈ D ∧ (Q : ℤ) ∣ x} := by
  obtain ⟨n, -, hn⟩ := exists_dvd_sum Q hQ Unit
  refine ⟨n, fun t => γ (t * n) / ((2 ^ n) ^ t + 1), fun t => div_pos (hγ _) (by positivity),
    fun R D h σ _ hσ => ?_⟩
  obtain ⟨ν, h1, h2, h3⟩ := h (σ × Fin n) (by
    rw [Fintype.card_prod, Fintype.card_fin]; exact Nat.mul_le_mul_right n hσ)
  rw [Fintype.card_prod, Fintype.card_fin] at h3
  let φ : (σ → Finset (Fin n)) → (σ × Fin n → ℤ) → σ → ℤ := fun H x s => ∑ i ∈ H s, x (s, i)
  let T : Finset (σ → Finset (Fin n)) := univ.filter fun H => ∀ s, (H s).Nonempty
  have h4 : subsums (σ × Fin n) D ⊆ ⋃ H ∈ T, φ H ⁻¹' subsums σ {x | x ∈ D ∧ (Q : ℤ) ∣ x} := by
    intro x hx
    choose H hH hd using fun s => hn fun i _ => x (s, i)
    refine Set.mem_iUnion₂.2 ⟨H, mem_filter.2 ⟨mem_univ _, hH⟩, fun I hI => ⟨?_, ?_⟩⟩
    · have h5 := hx (I.sigma H |>.map ⟨fun p => (p.1, p.2), fun p q h => by
        obtain ⟨a, b⟩ := p
        obtain ⟨c, d⟩ := q
        obtain ⟨h1, h2⟩ := Prod.mk.inj h
        dsimp only at h1 h2
        subst h1; subst h2; rfl⟩) (by
          obtain ⟨s, hs⟩ := hI
          obtain ⟨i, hi⟩ := hH s
          exact ⟨_, mem_map_of_mem _ (mem_sigma.2 ⟨hs, hi⟩ : (⟨s, i⟩ : Σ _ : σ, Fin n) ∈ _)⟩)
      rwa [sum_map, sum_sigma] at h5
    · exact dvd_sum fun s _ => hd s ()
  obtain ⟨H, hH, h5⟩ : ∃ H ∈ T, γ (Fintype.card σ * n) / ((2 ^ n) ^ Fintype.card σ + 1) ≤
      ν.mass (φ H ⁻¹' subsums σ {x | x ∈ D ∧ (Q : ℤ) ∣ x}) := by
    by_contra! hcon
    have h6 := h3.trans ((ν.mass_mono h4).trans (ν.mass_biUnion_le _ _))
    have h7 := sum_le_sum fun H hH => (hcon H hH).le
    rw [sum_const, nsmul_eq_mul] at h7
    have h8 : (#T : ℝ) ≤ (2 ^ n) ^ Fintype.card σ := by
      have := card_le_univ T
      rw [Fintype.card_fun, Fintype.card_finset, Fintype.card_fin] at this
      exact_mod_cast this
    have h9 : (#T : ℝ) * (γ (Fintype.card σ * n) / ((2 ^ n) ^ Fintype.card σ + 1)) <
        γ (Fintype.card σ * n) := by
      rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
      nlinarith [hγ (Fintype.card σ * n)]
    linarith
  have hH : ∀ s, (H s).Nonempty := (mem_filter.1 hH).2
  refine ⟨ν.map (φ H), h1.map (fun x y => ?_) fun y => ?_, fun K => ?_, h5⟩
  · funext s; simp only [φ, Pi.add_apply, sum_add_distrib]
  · choose i hi using hH
    refine ⟨fun p => if p.2 = i p.1 then y p.1 else 0, funext fun s => ?_⟩
    simp only [φ]
    rw [sum_ite_eq' (H s) (i s) fun _ => y s, ite_eq_left (hi s)]
  · refine le_antisymm (Mean.mass_le_one _ _) ?_
    rw [← h2 (max K 0), Mean.mass_map]
    refine ν.mass_mono fun x hx s => ?_
    obtain ⟨i, hi⟩ := hH s
    have h7 : ∀ p, max K 0 < x p := hx
    have h8 := single_le_sum (f := fun i => x (s, i))
      (fun i _ => ((le_max_right K 0).trans_lt (h7 (s, i))).le) hi
    exact ((le_max_left K 0).trans_lt (h7 (s, i))).trans_le h8

/-- **Lemma 4.** The number `R` depends only on the first entries matrix, on `s` and `g`, and on the
thresholds. -/
theorem lemma_four {u m : ℕ} {B : Matrix (Fin u) (Fin m) ℤ} (hB : FirstEntries B) (s : ℕ) {g : ℕ}
    (hg : 0 < g) {γ : ℕ → ℝ} (hγ : ∀ t, 0 < γ t) (hγ1 : ∀ t, γ t ≤ 1) : ∃ R, s ≤ R ∧ ∀ D : Set ℕ+,
      (∀ t, 1 ≤ t → t ≤ R → γ t ≤ upperBanachDensity (shiftedSums D 0 t)) →
        0 < upperBanachDensity (goodInputs B D s g) := by
  let A : Matrix (Fin u) (Fin m) ℚ := B.map (Int.cast : ℤ → ℚ)
  -- the layers of a first entries matrix
  let e : ℕ → Fin m → ℚ := fun l j =>
    if h : ∃ i, (hB.first i : ℕ) = l ∧ hB.first i = j then 1 / (B h.choose j : ℚ) else 0
  have he : ∀ l i, (hB.first i : ℕ) = l → ∀ j, e l j =
      if hB.first i = j then 1 / (B i (hB.first i) : ℚ) else 0 := by
    intro l i hi j
    by_cases hj : hB.first i = j
    · have h : ∃ i, (hB.first i : ℕ) = l ∧ hB.first i = j := ⟨i, hi, hj⟩
      simp only [e]
      rw [dite_eq_left h, ite_eq_left hj]
      have h1 := hB.common h.choose i (h.choose_spec.2.trans hj.symm)
      rw [h.choose_spec.2] at h1
      rw [h1]
    · simp only [e]
      rw [dite_eq_right fun ⟨i', h1, h2⟩ => hj ((Fin.ext (hi.trans h1.symm)).trans h2),
        ite_eq_right hj]
  have he' : ∀ l i, l < (hB.first i : ℕ) → ∀ j, A i j * e l j = 0 := by
    intro l i hi j
    by_cases h : ∃ i, (hB.first i : ℕ) = l ∧ hB.first i = j
    · obtain ⟨i', h1, rfl⟩ := h
      have h2 : B i (hB.first i') = 0 := hB.zero i _ (Fin.lt_def.2 (h1 ▸ hi))
      simp only [A, Matrix.map_apply, h2, Int.cast_zero, zero_mul]
    · simp only [e]
      rw [dite_eq_right h, mul_zero]
  have he0 : ∀ l j, 0 ≤ e l j := by
    intro l j
    by_cases h : ∃ i, (hB.first i : ℕ) = l ∧ hB.first i = j
    · obtain ⟨i, h1, -⟩ := h
      rw [he l i h1]
      split_ifs
      · exact one_div_nonneg.2 (by exact_mod_cast (hB.pos i).le)
      · exact le_rfl
    · simp only [e]
      rw [dite_eq_right h]
  obtain ⟨Q, hQ, h1⟩ := exists_stage (A := A) (ρ := fun i => (hB.first i : ℕ)) he0 (fun l i =>
    ⟨fun hi => by
      have h2 : ((B i (hB.first i) : ℤ) : ℚ) ≠ 0 := by exact_mod_cast (hB.pos i).ne'
      change ∑ j, A i j * e l j = 1
      simp only [he l i hi, mul_ite, mul_zero]
      rw [sum_ite_eq, ite_eq_left (mem_univ _)]
      exact mul_one_div_cancel h2,
    fun hi => sum_eq_zero fun j _ => he' l i hi j⟩) (m := m) (fun i => (hB.first i).2) m 0
      (by omega) g hg
  obtain ⟨n, γ', hγ', h2⟩ := dense_multiples hQ hγ
  obtain ⟨R, h3⟩ := h1 γ' hγ' (Fin s)
  refine ⟨max s (R * n), le_max_left _ _, fun D hD => ?_⟩
  have h4 : Dense γ (R * n) (ints D) := by
    intro σ _ hσ
    have key : ∃ ν : Mean (Fin (Fintype.card σ) → ℤ), ν.Inv ∧ Far ν ∧
        γ (Fintype.card σ) ≤ ν.mass (subsums (Fin (Fintype.card σ)) (ints D)) := by
      rcases Nat.eq_zero_or_pos (Fintype.card σ) with h0 | h0
      · obtain ⟨ν, a1, a2⟩ := exists_far (Fin (Fintype.card σ))
        refine ⟨ν, a1, a2, (hγ1 _).trans ?_⟩
        rw [← ν.mass_univ]
        refine ν.mass_mono fun x _ I hI => ?_
        obtain ⟨i, -⟩ := hI
        exact absurd i.2 (by omega)
      · obtain ⟨ν, a1, a2, a3⟩ := exists_mean_of_le (hD _ h0 (hσ.trans (le_max_right _ _)))
        refine ⟨ν, a1, a2, a3.trans (ν.mass_mono ?_)⟩
        rintro _ ⟨x, hx, rfl⟩ I hI
        obtain ⟨d, hd, h5⟩ := hx I hI
        refine ⟨d, hd, ?_⟩
        simp only [toInt, toZ, h5, zero_add]
        push_cast
        rfl
    obtain ⟨ν, a1, a2, a3⟩ := key
    let f := Fintype.equivFin σ
    refine ⟨ν.map fun x s => x (f s), a1.map (fun _ _ => rfl) fun x =>
      ⟨fun t => x (f.symm t), funext fun s => by simp⟩, fun K => ?_, a3.trans
        (ν.mass_mono fun x hx I hI => ?_)⟩
    · refine le_antisymm (Mean.mass_le_one _ _) ?_
      rw [← a2 K]
      exact ν.mass_mono fun x hx s => hx (f s)
    · have h5 := hx (I.map f.toEmbedding) hI.map
      rwa [sum_map] at h5
  obtain ⟨M, b1, b2, b3⟩ := h3 _ (fun x hx => hx.2) (h2 R _ h4)
  refine density_pos_iff.2 ⟨M.map fun X p => X p.1 p.2, b1.map (fun _ _ => rfl) fun x =>
    ⟨fun t j => x (t, j), rfl⟩, fun K => ?_, ?_⟩
  · rw [← b2 K]
    exact congrArg M.mass (Set.ext fun X => ⟨fun h t j => h (t, j), fun h p => h p.1 p.2⟩)
  · rw [← M.mass_inter_of_one (b2 0)] at b3
    refine b3.trans_le (M.mass_mono fun X hX => ?_)
    obtain ⟨y, hy⟩ := exists_toZ (x := fun p : Fin s × Fin m => X p.1 p.2) fun p => hX.2 p.1 p.2
    have hy' : ∀ t j, ((y (t, j) : ℕ) : ℤ) = X t j := fun t j => congrFun hy (t, j)
    refine ⟨y, ⟨fun p => ?_, fun I hI i => ?_⟩, hy⟩
    · have h5 := (hX.1 {p.1} (singleton_nonempty _)).1 p.2
      rw [sum_singleton, ← hy'] at h5
      exact Int.natCast_dvd_natCast.1 h5
    · obtain ⟨_, ⟨⟨d, hd, rfl⟩, -⟩, h5⟩ := (hX.1 I hI).2 i (Nat.zero_le _)
      refine ⟨d, hd, ?_⟩
      have h6 : im A (∑ t ∈ I, X t) i = ((∑ j, B i j * (∑ t ∈ I, X t) j : ℤ) : ℚ) := by
        rw [im_apply]
        push_cast
        rfl
      rw [h6] at h5
      simp only [hy']
      simp only [Finset.sum_apply] at h5
      exact_mod_cast h5

end HindmanStraussDensityJ
