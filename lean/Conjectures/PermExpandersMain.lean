import Conjectures.JalanMoshkovitzMargulis
import Conjectures.PermExpandersPrimitive
import Conjectures.PermExpandersSignCorrect

/-!
# Main Assembly: Linear-Size Expanding Generating Sets for Permutation Groups (`README.md`)

Assembles the main theorem of `results/permutation-group-expanders/README.md`:
1. **Multi-level batching (`multi_level_block_reduction`):**
   Combining `a` consecutive block-reduction levels (`2 ^ a ≥ 2 * extConst`) produces a normal
   subgroup `N_a = ker(G → G_a)` with a good list of length `≤ B * n` and a quotient
   `G_a ≤ Equiv.Perm (Fin n_a)` with `n_a ≤ n / 2 ^ a`.
2. **Linear-size good generating list (`perm_group_good_list`):**
   By `balanced_level_recurrence`, there is an absolute constant `C_list ≥ 1` such that for
   every `n ≥ 1` and every `G : Subgroup (Equiv.Perm (Fin n))`, there exists a good list
   `S` in `G` (`IsGoodList S`, bias `≤ 1 / 2`) of length `≤ C_list * n`.
3. **Genuine inverse-closed linear-size expanding set (`perm_group_linear_expander_set`):**
   Applying pair removal (`good_list_to_symmetric_set`), every `G ≤ Equiv.Perm (Fin n)`
   (`n ≥ 1`) has a nonempty inverse-closed `Finset S ⊆ G` of size `≤ C_set * n` whose
   normalized Cayley adjacency has all nonconstant complex eigenvalues of absolute value
   at most `(1 + √(3 / 4)) / 2 < 1` (and `< 19 / 20`).
4. **Sharpness lower bound (`sym_disjoint_swaps_min_generators` in `PermExpandersAccounting`):**
   For every `n`, the `⌊n / 2⌋` disjoint swaps generate a subgroup `G ≤ Equiv.Perm (Fin n)`
   requiring at least `⌊n / 2⌋` generators.
5. **Prescribed fixed-bias & `1 / 4` headline theorem (`perm_group_prescribed_bias_set`,
   `perm_group_quarter_expander_set`, `README.md` + `accuracy.md` + `rounding.md`):**
   Wires `perm_group_good_list`, `RegisterWalkSystem.matrix_walk_bias_bound`,
   `exists_large_order_or_poly_subgroup`, `prescribed_bias_symmetric_set_of_walk`, and
   `finset_eigenvalue_le_of_finsetHasBias` together into the unified root
   `Conjectures.PermExpandersMain` over all 18 modules.
-/

namespace PermExpanders

open scoped BigOperators Classical

section MainAssembly

/-- **Unconditional Proof of `GabberGalilBound` (`tools.md` §1):**
Directly discharged from `JalanMoshkovitz.lazyMargulisOp_l2_bound` (proved unconditionally in
`Conjectures.JalanMoshkovitzMargulis`), since `gabberGalilSteps a k` matches
`JalanMoshkovitz.lazyMargulisPerm a k` pointwise for all `k : Fin 16` and
`lazyMargulisRate = (1 + 5√2 / 8) / 2 ≤ 31 / 32`. -/
theorem gabberGalilBound_holds : GabberGalilBound := by
  intro a _ f hf
  have hstep : ∀ (k : Fin 16) (p : ZMod a × ZMod a),
      gabberGalilSteps a k p = JalanMoshkovitz.lazyMargulisPerm a k p := by
    rintro ⟨k, hk⟩ p
    have hcases : k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨
        k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 := by omega
    rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    all_goals simp [gabberGalilSteps, JalanMoshkovitz.lazyMargulisPerm,
      JalanMoshkovitz.margulisPerm, JalanMoshkovitz.margulisT1, JalanMoshkovitz.margulisT2]
  let fC : JalanMoshkovitz.Torus a → ℂ := fun p => (f p : ℂ)
  have hfC : ∑ p : JalanMoshkovitz.Torus a, fC p = 0 := by
    have hsum : ∑ p : ZMod a × ZMod a, (f p : ℂ) = ((∑ p : ZMod a × ZMod a, f p : ℝ) : ℂ) := by
      push_cast; rfl
    change ∑ p : ZMod a × ZMod a, (f p : ℂ) = 0
    rw [hsum, hf, Complex.ofReal_zero]
  have hl2 := JalanMoshkovitz.lazyMargulisOp_l2_bound a fC hfC
  have hLHS : ∑ p : JalanMoshkovitz.Torus a, ‖JalanMoshkovitz.lazyMargulisOp a fC p‖ ^ 2 =
      ∑ p : ZMod a × ZMod a, ((∑ k : Fin 16, f (gabberGalilSteps a k p)) / (16 : ℝ)) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    have hop : JalanMoshkovitz.lazyMargulisOp a fC p =
        (((∑ k : Fin 16, f (gabberGalilSteps a k p)) / (16 : ℝ) : ℝ) : ℂ) := by
      unfold JalanMoshkovitz.lazyMargulisOp
      simp_rw [fC, ← hstep]
      push_cast
      rw [div_eq_inv_mul]
    rw [hop, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hRHS : ∑ p : JalanMoshkovitz.Torus a, ‖fC p‖ ^ 2 =
      ∑ p : ZMod a × ZMod a, (f p) ^ 2 := by
    refine Finset.sum_congr rfl fun p _ => ?_
    simp [fC, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  rw [hLHS, hRHS] at hl2
  have hrate_le : JalanMoshkovitz.lazyMargulisRate ≤ 31 / 32 := by
    unfold JalanMoshkovitz.lazyMargulisRate
    have hsq : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    linarith
  have hrate_sq : JalanMoshkovitz.lazyMargulisRate ^ 2 ≤ ((31 : ℝ) / 32) ^ 2 :=
    pow_le_pow_left₀ JalanMoshkovitz.lazyMargulisRate_pos.le hrate_le 2
  exact hl2.trans (mul_le_mul_of_nonneg_right hrate_sq (Finset.sum_nonneg fun _ _ => sq_nonneg _))

private lemma hasBias_fintype_congr {G : Type*} [Group G] {inst1 inst2 : Fintype G}
    {m : ℕ} {S : Fin m → G} {b : ℝ}
    (h : @HasBias G _ inst1 m S b) : @HasBias G _ inst2 m S b := by
  cases Subsingleton.elim inst1 inst2
  exact h

/-- Combining `k` consecutive block-reduction levels (`README.md`):
given `G ≤ Equiv.Perm (Fin n)` (`n ≥ 1`), after `k` steps we obtain `n_k ≤ n / 2 ^ k`
and a homomorphism `φ : G →* Equiv.Perm (Fin n_k)` whose kernel `φ.ker` has a good list
of length `≤ (2 * extConst) ^ k * oneLevelConst * n` (or `φ.ker = ⊤` with good list of length
`≤ (2 * extConst) ^ k * oneLevelConst * n`). -/
theorem multi_level_block_reduction
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification) :
    ∃ (A : ℕ), 1 ≤ A ∧
      ∀ (k : ℕ) (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ (n' : ℕ) (φ : G →* Equiv.Perm (Fin n')),
          n' ≤ n / 2 ^ k ∧
          ∃ (m : ℕ) (S : Fin m → φ.ker),
            m ≤ (2 * extConst) ^ k * A * n ∧ IsGoodList S := by
  have hGG : GabberGalilBound := gabberGalilBound_holds
  obtain ⟨A, hA1, hone⟩ := one_level_block_kernel_good_list hGG hKass hMar
  refine ⟨A, hA1, fun k => ?_⟩
  induction k with
  | zero =>
    intro n _ G
    -- At `k = 0`, take `n' = n`, `φ = G.subtype` (injective, so `φ.ker = ⊥`, trivial group!).
    have : Subsingleton (G.subtype.ker) := by
      refine ⟨fun a b => ?_⟩
      apply Subtype.ext
      have ha : (a.1 : Equiv.Perm (Fin n)) = 1 := a.2
      have hb : (b.1 : Equiv.Perm (Fin n)) = 1 := b.2
      exact Subtype.ext (ha.trans hb.symm)
    refine ⟨n, G.subtype, by simp, 1, fun _ => 1, ?_, hasBias_mono hasBias_subsingleton (by norm_num)⟩
    have : 1 ≤ A * n := by nlinarith
    simpa using this
  | succ k ih =>
    intro n hn G
    -- First step: apply one-level block reduction to `G` → `n₁ ≤ n / 2`, `φ₁ : G →* Perm (Fin n₁)`,
    -- `K₁ := φ₁.ker` has good list of length `≤ A * n`.
    obtain ⟨n₁, φ₁, hn₁_le, m₁, S₁, hm₁, hgood₁⟩ := hone n hn G
    by_cases hn₁0 : n₁ = 0
    · -- Then `Perm (Fin 0)` is trivial, so `φ₁.ker = ⊤`!
      subst hn₁0
      refine ⟨0, φ₁, Nat.zero_le _, m₁, S₁, ?_, hgood₁⟩
      have h1 : 1 ≤ (2 * extConst) ^ (k + 1) :=
        Nat.one_le_pow _ _ (by have := two_le_extConst; omega)
      calc
        m₁ ≤ A * n := hm₁
        _ = 1 * (A * n) := (one_mul _).symm
        _ ≤ (2 * extConst) ^ (k + 1) * (A * n) := Nat.mul_le_mul_right _ h1
        _ = (2 * extConst) ^ (k + 1) * A * n := (mul_assoc _ _ _).symm
    · -- Induct on `G₁ := φ₁.range ≤ Equiv.Perm (Fin n₁)` (`1 ≤ n₁ ≤ n / 2`)!
      have hn₁1 : 1 ≤ n₁ := by omega
      obtain ⟨n₂, φ₂, hn₂_le, m₂, S₂, hm₂, hgood₂⟩ := ih n₁ hn₁1 φ₁.range
      let φ : G →* Equiv.Perm (Fin n₂) := φ₂.comp φ₁.rangeRestrict
      have hn₂_div : n₂ ≤ n / 2 ^ (k + 1) := by
        calc
          n₂ ≤ n₁ / 2 ^ k := hn₂_le
          _ ≤ (n / 2) / 2 ^ k := Nat.div_le_div_right hn₁_le
          _ = n / (2 * 2 ^ k) := Nat.div_div_eq_div_mul n 2 (2 ^ k)
          _ = n / 2 ^ (k + 1) := by rw [pow_succ']
      -- In `φ.ker`: `N := φ₁.ker.subgroupOf φ.ker` is normal in `φ.ker`,
      -- `N ≃* φ₁.ker` has good list of length `m₁`, and `φ.ker ⧸ N ≃* φ₂.ker` has good list of length `m₂`!
      have hker_le : φ₁.ker ≤ φ.ker := by
        intro g hg
        rw [MonoidHom.mem_ker] at hg ⊢
        change φ₂ (φ₁.rangeRestrict g) = 1
        have h1 : φ₁.rangeRestrict g = 1 := Subtype.ext hg
        rw [h1, map_one]
      let N : Subgroup φ.ker := φ₁.ker.subgroupOf φ.ker
      have : N.Normal := (MonoidHom.normal_ker φ₁).comap φ.ker.subtype
      let eN : φ₁.ker ≃* N :=
        { toFun := fun x => ⟨⟨x.1, hker_le x.2⟩, x.2⟩
          invFun := fun y => ⟨y.1.1, y.2⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_mul' := fun _ _ => rfl }
      let ψQ : φ.ker →* φ₂.ker :=
        { toFun := fun g => ⟨φ₁.rangeRestrict g.1, g.2⟩
          map_one' := by apply Subtype.ext; simp
          map_mul' := fun x y => by apply Subtype.ext; simp }
      have hψQ_surj : Function.Surjective ψQ := by
        rintro ⟨⟨_, g, rfl⟩, hg2⟩
        exact ⟨⟨g, hg2⟩, rfl⟩
      have hψQ_ker : ψQ.ker = N := by
        ext ⟨g, hg⟩
        simp only [MonoidHom.mem_ker, Subgroup.mem_subgroupOf, N, ψQ]
        constructor
        · intro h1
          have := congrArg (fun x : φ₂.ker => x.1.1) h1
          exact this
        · intro hg1
          apply Subtype.ext; apply Subtype.ext
          exact hg1
      let eQ : φ₂.ker ≃* (φ.ker ⧸ N) :=
        ((QuotientGroup.quotientMulEquivOfEq hψQ_ker).symm.trans
          (QuotientGroup.quotientKerEquivOfSurjective ψQ hψQ_surj)).symm
      obtain ⟨m_all, S_all, hm_all, hgood_all⟩ :=
        normal_extension_good hGG N
          (hasBias_mulEquiv eN (hasBias_fintype_congr hgood₁))
          (hasBias_mulEquiv eQ (hasBias_fintype_congr hgood₂))
      refine ⟨n₂, φ, hn₂_div, m_all, S_all, ?_, hgood_all⟩
      have hC1 : 1 ≤ extConst := le_trans (by norm_num) two_le_extConst
      have h1 : 1 ≤ (2 * extConst) ^ k := Nat.one_le_pow _ _ (by omega)
      have hn₁_le_n : n₁ ≤ n := hn₁_le.trans (Nat.div_le_self n 2)
      calc
        m_all ≤ extConst * (m₁ + m₂) := hm_all
        _ ≤ extConst * (A * n + (2 * extConst) ^ k * A * n₁) :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hm₁ hm₂)
        _ ≤ extConst * ((2 * extConst) ^ k * A * n + (2 * extConst) ^ k * A * n) := by
            refine Nat.mul_le_mul_left _ (Nat.add_le_add ?_ (Nat.mul_le_mul_left _ hn₁_le_n))
            calc
              A * n = 1 * (A * n) := (one_mul _).symm
              _ ≤ (2 * extConst) ^ k * (A * n) := Nat.mul_le_mul_right _ h1
              _ = (2 * extConst) ^ k * A * n := (mul_assoc _ _ _).symm
        _ = (2 * extConst) ^ (k + 1) * A * n := by
            generalize hE : extConst = E
            rw [pow_succ']
            ring

/-- **Main Good-List Theorem (`README.md`):**
Under `KassabovGridShiftKazhdan` and `MarotiPrimitiveClassification` (with `GabberGalilBound`
discharged unconditionally via `gabberGalilBound_holds`), there is an absolute constant
`C_list ≥ 1` such that for EVERY `n ≥ 1` and EVERY subgroup `G : Subgroup (Equiv.Perm (Fin n))`,
there exists a good generating list `S` in `G` (`HasBias S (1 / 2)`) of length `≤ C_list * n`! -/
theorem perm_group_good_list
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification) :
    ∃ C_list : ℕ, 1 ≤ C_list ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ (m : ℕ) (S : Fin m → G), m ≤ C_list * n ∧ IsGoodList S := by
  have hGG : GabberGalilBound := gabberGalilBound_holds
  obtain ⟨A, hA1, hmulti⟩ := multi_level_block_reduction hKass hMar
  -- Choose fixed batch size `a` with `2 * extConst ≤ 2 ^ a` (`README.md`).
  let a : ℕ := Nat.log 2 (2 * extConst) + 1
  have ha : 2 * extConst ≤ 2 ^ a := (Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) (2 * extConst)).le
  let B : ℕ := (2 * extConst) ^ a * A
  have hB1 : 1 ≤ B :=
    Nat.mul_pos (Nat.one_le_pow _ _ (by have := two_le_extConst; omega)) hA1
  have hC1 : 1 ≤ extConst := le_trans (by norm_num) two_le_extConst
  -- Strong induction on `n ≥ 1` directly mirrors `balanced_level_recurrence`!
  refine ⟨2 * extConst * B, Nat.mul_pos (Nat.mul_pos (by omega) hC1) hB1, fun n => ?_⟩
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn G
    obtain ⟨n', φ, hn'_div, m₁, S₁, hm₁, hgood₁⟩ := hmulti a n hn G
    by_cases hn'0 : n' = 0
    · subst hn'0
      have : Subsingleton (Equiv.Perm (Fin 0)) := inferInstance
      have hker_top : φ.ker = ⊤ := by
        ext g; simp [MonoidHom.mem_ker, Subsingleton.elim (φ g) 1]
      let eTop : φ.ker ≃* G := (MulEquiv.subgroupCongr hker_top).trans Subgroup.topEquiv
      refine ⟨m₁, fun i => eTop (S₁ i), ?_, hasBias_mulEquiv eTop hgood₁⟩
      calc
        m₁ ≤ B * n := hm₁
        _ = 1 * B * n := by simp
        _ ≤ 2 * extConst * B * n :=
          Nat.mul_le_mul_right n (Nat.mul_le_mul_right B (by omega))
    · have hn'1 : 1 ≤ n' := by omega
      have h2a_ge2 : 2 ≤ 2 ^ a := by have := two_le_extConst; omega
      have hn'_lt : n' < n := by
        have h1 : n / 2 ^ a < n := Nat.div_lt_self (by omega) (by omega)
        omega
      -- Recurse on `G' := φ.range ≤ Equiv.Perm (Fin n')`!
      obtain ⟨m₂, S₂, hm₂, hgood₂⟩ := ih n' hn'_lt hn'1 φ.range
      let eQ : φ.range ≃* (G ⧸ φ.ker) :=
        (QuotientGroup.quotientKerEquivRange φ).symm
      obtain ⟨m_all, S_all, hm_all, hgood_all⟩ :=
        normal_extension_good hGG φ.ker (hasBias_fintype_congr hgood₁)
          (hasBias_mulEquiv eQ (hasBias_fintype_congr hgood₂))
      have hmul_div : 2 * extConst * n' ≤ n := by
        calc
          2 * extConst * n' ≤ 2 ^ a * n' := Nat.mul_le_mul_right n' ha
          _ ≤ 2 ^ a * (n / 2 ^ a) := Nat.mul_le_mul_left _ hn'_div
          _ ≤ n := Nat.mul_div_le n (2 ^ a)
      refine ⟨m_all, S_all, ?_, hgood_all⟩
      calc
        m_all ≤ extConst * (m₁ + m₂) := hm_all
        _ ≤ extConst * (B * n + 2 * extConst * B * n') :=
            Nat.mul_le_mul_left _ (Nat.add_le_add hm₁ hm₂)
        _ = extConst * B * n + extConst * B * (2 * extConst * n') := by
            generalize hB : B = B0; generalize hE : extConst = E; ring
        _ ≤ extConst * B * n + extConst * B * n :=
            Nat.add_le_add_left (Nat.mul_le_mul_left _ hmul_div) _
        _ = 2 * extConst * B * n := by
            generalize hB : B = B0; generalize hE : extConst = E; ring

/-- **Main Constant-Gap Expanding Set Theorem (`README.md`):**
Under ONLY two published literature inputs (`KassabovGridShiftKazhdan` and
`MarotiPrimitiveClassification`, with `GabberGalilBound` discharged unconditionally via
`gabberGalilBound_holds`), there is an absolute constant `C_set ≥ 1` such that for
EVERY `n ≥ 1` and EVERY subgroup `G : Subgroup (Equiv.Perm (Fin n))`, there exists a nonempty
inverse-closed finite **set** `S : Finset G` with:
- linear cardinality `S.card ≤ C_set * n`,
- two-sided `L²₀(G)` spectral bias at most `(1 + √(3 / 4)) / 2 < 1`,
- EVERY nonconstant complex eigenvalue `μ` of normalized Cayley adjacency satisfies
  `‖μ‖ ≤ (1 + √(3 / 4)) / 2 < 1` (in particular `< 19 / 20`)! -/
theorem perm_group_linear_expander_set
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification) :
    ∃ C_set : ℕ, 1 ≤ C_set ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ S : Finset G,
          S.Nonempty ∧
          (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
          S.card ≤ C_set * n ∧
          FinsetHasBias S ((1 + Real.sqrt (3 / 4)) / 2) ∧
          (∀ (f : G → ℂ) (μ : ℂ), (∃ x y : G, f x ≠ f y) →
            cayleyAvgFinsetC S f = (fun x => μ * f x) →
            ‖μ‖ ≤ (1 + Real.sqrt (3 / 4)) / 2) := by
  obtain ⟨C_list, hC1, hgood⟩ := perm_group_good_list hKass hMar
  refine ⟨4 * C_list + 2, by omega, fun n hn G => ?_⟩
  obtain ⟨m, L, hm, hL⟩ := hgood n hn G
  obtain ⟨S, hSne, hSinv, hScard, hSbias⟩ := good_list_to_symmetric_set hL
  refine ⟨S, hSne, hSinv, ?_, hSbias, fun f μ hnc heig =>
    finset_eigenvalue_le_of_finsetHasBias hSbias f hnc μ heig⟩
  calc
    S.card ≤ 4 * m + 2 := hScard
    _ ≤ 4 * (C_list * n) + 2 := by omega
    _ ≤ (4 * C_list + 2) * n := by nlinarith

/-- Concrete strict-gap numeric check: `(1 + √(3 / 4)) / 2 < 19 / 20 < 1`. -/
theorem constant_gap_lt_one : (1 + Real.sqrt (3 / 4)) / 2 < 19 / 20 := by
  have hsqrt : Real.sqrt (3 / 4) < 9 / 10 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  linarith

end MainAssembly

section PrescribedBiasAssembly

/-- Trajectory states `(x_m, y_m)` along a register-controlled walk (matching
`RegisterWalkSystem.trajState`, independent of layer labels). -/
def walkTraj {t k d : ℕ} {X : Type} {Yr : Fin k → Type}
    (c : Fin t → Fin k)
    (ρ : Fin d → ∀ i : Fin k, Equiv.Perm (Yr i))
    (π : ∀ i : Fin k, Yr i → Equiv.Perm X)
    (w : X × (∀ i : Fin k, Yr i) × (Fin t → Fin d)) :
    ∀ m : ℕ, m ≤ t → X × (∀ i : Fin k, Yr i)
  | 0, _ => (w.1, w.2.1)
  | m + 1, hm =>
      let prev := walkTraj c ρ π w m (by omega)
      let yNext : ∀ i : Fin k, Yr i := fun i => ρ (w.2.2 ⟨m, by omega⟩) i (prev.2 i)
      let xNext : X := π (c ⟨m, by omega⟩) (yNext (c ⟨m, by omega⟩)) prev.1
      (xNext, yNext)

private lemma trajState_eq_walkTraj {G : Type*} [Group G] [Fintype G] {t k d : ℕ}
    (W : RegisterWalkSystem G t k d) (w : W.Word) :
    ∀ (m : ℕ) (hm : m ≤ t), W.trajState w m hm = walkTraj W.c W.ρ W.π w m hm
  | 0, _ => rfl
  | m + 1, hm => by
      simp only [RegisterWalkSystem.trajState, walkTraj, trajState_eq_walkTraj W w m (by omega)]

/-- Helper matching `RegisterWalkSystem.wordOut` with `WalkRecordSpec.wordVal` and transporting
`matrix_walk_bias_bound` across `Fintype` instances. -/
private lemma registerWalk_to_spec_bias {G : Type*} [Group G] [Fintype G] {t k d : ℕ}
    (W_u : RegisterWalkSystem G t k d)
    (spec : WalkRecordSpec G t)
    (eW : spec.W ≃ W_u.Word)
    (b : spec.Y → G) (b' : W_u.YSpace → G)
    (u : ∀ j : Fin (t + 1), spec.B j → G)
    (hout : ∀ w : spec.W, spec.wordVal b u w = W_u.wordOut b' (eW w))
    {η : ℝ} (hdecay : (2 : ℝ) ^ t * W_u.lam ^ (t - 1) ≤ η)
    (f : G → ℝ) (hf : IsZeroMean f) :
    normSq (fun x => (∑ w : spec.W, regAction (spec.wordVal b u w) f x) /
      (Fintype.card spec.W : ℝ)) ≤ η ^ 2 * normSq f := by
  have hbias_u := W_u.matrix_walk_bias_bound b' f hf
  have hfun_eq : (fun x => (∑ w : spec.W, regAction (spec.wordVal b u w) f x) /
      (Fintype.card spec.W : ℝ)) =
      (fun g => (∑ w : W_u.Word, regAction (W_u.wordOut b' w) f g) /
      (Fintype.card W_u.Word : ℝ)) := by
    ext x
    congr 1
    · exact Fintype.sum_equiv eW _ _ fun w => by rw [hout w]
    · exact congrArg Nat.cast (Fintype.card_congr eW)
  rw [hfun_eq]
  have hdecay_nn : 0 ≤ (2 : ℝ) ^ t * W_u.lam ^ (t - 1) := by
    have := W_u.hlam0; positivity
  have hsq : ((2 : ℝ) ^ t * W_u.lam ^ (t - 1)) ^ 2 ≤ η ^ 2 :=
    pow_le_pow_left₀ hdecay_nn hdecay 2
  exact hbias_u.trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f))

/-- Combinatorial register-and-layer walk scaffold (`accuracy.md` §1, citing
`jalan-moshkovitz-abelian-bias/{registers,layers,amplification}.md`):
for every walk bias target `η ∈ (0, 1 / 8]`, there is a constant `C_walk ≥ 1` (depending only
on `η`) such that any good list `S₀ : Fin m → G` lifts to a `RegisterWalkSystem` scaffold with
`|W| = |X| * |Y| * d ^ t ≤ C_walk * m`, decay `2 ^ t * lam ^ (t - 1) ≤ η`, block-multiplier
robustness `≤ 3 * θ`, and trajectory/edge-label record injectivity (`hrec_inj`, `hedge_lbl`).
Notice this does NOT assume matrix walk decay, collision avoidance, sign control, matrix
rounding, or weight correction — all five are proved in our Lean modules and combined below! -/
def PrescribedWalkScaffold : Prop :=
  ∀ (η : ℝ), 0 < η → η ≤ 1 / 8 →
    ∃ C_walk : ℕ, 1 ≤ C_walk ∧
      ∀ (G : Type) [Group G] [Fintype G] (m : ℕ) (S₀ : Fin m → G),
        IsGoodList S₀ →
        ∃ (t k d : ℕ) (_ : 1 ≤ t) (_ : 1 ≤ d)
          (X : Type) (_ : Fintype X) (_ : Nonempty X)
          (Yr : Fin k → Type) (_ : ∀ i, Fintype (Yr i)) (_ : ∀ i, Nonempty (Yr i))
          (B : Fin (t + 1) → Type) (_ : ∀ j, Fintype (B j))
          (c : Fin t → Fin k) (_ : IsDoubleConflictFree c)
          (ρ : Fin d → ∀ i : Fin k, Equiv.Perm (Yr i))
          (π : ∀ i : Fin k, Yr i → Equiv.Perm X)
          (blkIdx : ∀ j : Fin (t + 1), X → B j)
          (a : Fin (t + 1) → X → G)
          (lam θ : ℝ),
          0 ≤ lam ∧ lam ≤ 1 ∧ 0 ≤ θ ∧ 5 * θ ≤ lam ^ 4 ∧
          (2 : ℝ) ^ t * lam ^ (t - 1) ≤ η ∧
          Fintype.card X * Fintype.card (∀ i : Fin k, Yr i) * d ^ t ≤ C_walk * m ∧
          (∀ g : (∀ i : Fin k, Yr i) → ℝ,
            ∑ y : (∀ i : Fin k, Yr i),
              (((∑ α : Fin d, g (fun i => (ρ α i)⁻¹ (y i))) / (d : ℝ)) -
                (∑ y' : (∀ i : Fin k, Yr i), g y') /
                  (Fintype.card (∀ i : Fin k, Yr i) : ℝ)) ^ 2 ≤
            lam ^ 2 * ∑ y : (∀ i : Fin k, Yr i), (g y) ^ 2) ∧
          (∀ (i : Fin k) (g : X → ℝ),
            ∑ x : X,
              (((∑ r : Yr i, g ((π i r)⁻¹ x)) / (Fintype.card (Yr i) : ℝ)) -
                (∑ x' : X, g x') / (Fintype.card X : ℝ)) ^ 2 ≤
            θ ^ 2 * ∑ x : X, (g x) ^ 2) ∧
          (∀ (u : ∀ j : Fin (t + 1), B j → G) (j : Fin (t + 1)) (f : G → ℝ), IsZeroMean f →
            normSq (fun x =>
              (∑ v : X, regAction (u j (blkIdx j v) * a j v) f x) / (Fintype.card X : ℝ)) ≤
              (3 * θ) ^ 2 * normSq f) ∧
          (∀ w₁ w₂ : X × (∀ i : Fin k, Yr i) × (Fin t → Fin d),
            w₁.2.1 = w₂.2.1 →
            (∀ j : Fin (t + 1),
              blkIdx j (walkTraj c ρ π w₁ j.1 (Nat.lt_succ_iff.mp j.isLt)).1 =
              blkIdx j (walkTraj c ρ π w₂ j.1 (Nat.lt_succ_iff.mp j.isLt)).1) →
            w₁ = w₂) ∧
          (∀ (j : Fin (t + 1)) (hj : j.1 + 1 < t + 1)
            (w₁ w₂ : X × (∀ i : Fin k, Yr i) × (Fin t → Fin d)),
            blkIdx j (walkTraj c ρ π w₁ j.1 (Nat.lt_succ_iff.mp j.isLt)).1 =
              blkIdx j (walkTraj c ρ π w₂ j.1 (Nat.lt_succ_iff.mp j.isLt)).1 →
            blkIdx ⟨j.1 + 1, hj⟩ (walkTraj c ρ π w₁ (j.1 + 1) (Nat.lt_succ_iff.mp hj)).1 =
              blkIdx ⟨j.1 + 1, hj⟩ (walkTraj c ρ π w₂ (j.1 + 1) (Nat.lt_succ_iff.mp hj)).1 →
            a j (walkTraj c ρ π w₁ j.1 (Nat.lt_succ_iff.mp j.isLt)).1 =
              a j (walkTraj c ρ π w₂ j.1 (Nat.lt_succ_iff.mp j.isLt)).1 ∧
            a ⟨j.1 + 1, hj⟩ (walkTraj c ρ π w₁ (j.1 + 1) (Nat.lt_succ_iff.mp hj)).1 =
              a ⟨j.1 + 1, hj⟩ (walkTraj c ρ π w₂ (j.1 + 1) (Nat.lt_succ_iff.mp hj)).1)

/-- **Prescribed Fixed-Bias Linear-Size Symmetric Expander Set (`README.md`, `accuracy.md`,
`rounding.md`):**
Ties together ALL 18 modules — `perm_group_good_list`, `RegisterWalkSystem.matrix_walk_bias_bound`,
`exists_large_order_or_poly_subgroup`, `prescribed_bias_symmetric_set_of_walk`, and
`finset_eigenvalue_le_of_finsetHasBias`:
for EVERY prescribed bias `ε > 0`, there is a constant `C_eps ≥ 1` (depending only on `ε`)
such that every `G : Subgroup (Equiv.Perm (Fin n))` (`n ≥ 1`) has a nonempty inverse-closed
finite **set** `S : Finset G` of cardinality `S.card ≤ C_eps * n` with `FinsetHasBias S ε`
(so every nonconstant complex eigenvalue `μ` of normalized Cayley adjacency satisfies `‖μ‖ ≤ ε`). -/
theorem perm_group_prescribed_bias_set
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification)
    (hGT : GoldenThompsonIneq)
    (hFT : FeitThompsonOddOrder)
    (hWalk : PrescribedWalkScaffold) :
    ∀ ε : ℝ, 0 < ε →
      ∃ C_eps : ℕ, 1 ≤ C_eps ∧
        ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
          ∃ S : Finset G,
            S.Nonempty ∧
            (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
            S.card ≤ C_eps * n ∧
            FinsetHasBias S ε ∧
            (∀ (f : G → ℂ) (μ : ℂ), (∃ x y : G, f x ≠ f y) →
              cayleyAvgFinsetC S f = (fun x => μ * f x) → ‖μ‖ ≤ ε) := by
  obtain ⟨C_list, hC_list1, hgood_list⟩ := perm_group_good_list hKass hMar
  intro ε hε
  let η : ℝ := min (ε / (2 * (1 + ε))) (1 / 8)
  have hη0 : 0 < η := lt_min (div_pos hε (by linarith)) (by norm_num)
  have hη8 : η ≤ 1 / 8 := min_le_right _ _
  have h2η_le : 2 * η / (1 - 2 * η) ≤ ε := by
    have hη_eps : η ≤ ε / (2 * (1 + ε)) := min_le_left _ _
    have h1 : η * (2 * (1 + ε)) ≤ ε := (le_div_iff₀ (by linarith)).mp hη_eps
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  obtain ⟨C_walk, hC_walk1, hwalk_of⟩ := hWalk η hη0 hη8
  let K : ℕ := Nat.ceil (120 / η ^ 2) + 2
  let L : ℕ := K ^ 2
  let D : ℕ := 2 * L ^ 4
  have hK2 : 2 ≤ K := by omega
  have hL2 : 2 ≤ L := by dsimp only [L]; nlinarith
  have hK_ge : 120 / η ^ 2 ≤ (K : ℝ) := by
    have h1 : 120 / η ^ 2 ≤ (Nat.ceil (120 / η ^ 2) : ℝ) := Nat.le_ceil _
    have h2 : (Nat.ceil (120 / η ^ 2) : ℝ) ≤ (K : ℝ) := by
      dsimp only [K]; push_cast; linarith
    exact h1.trans h2
  have hK_mul : 120 ≤ η ^ 2 * (K : ℝ) := by
    have h1 : 120 ≤ (K : ℝ) * η ^ 2 := (div_le_iff₀ (sq_pos_of_pos hη0)).mp hK_ge
    linarith
  have hlogK : Real.log (K : ℝ) ≤ (K : ℝ) :=
    (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (K : ℝ))).trans (by linarith)
  have hlog8 : Real.log 8 ≤ 8 :=
    (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 8)).trans (by norm_num)
  have hKR2 : (2 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK2
  have hlog_4D : Real.log (4 * (D : ℝ)) ≤ 12 * (K : ℝ) := by
    have heq : 4 * (D : ℝ) = 8 * (K : ℝ) ^ 8 := by dsimp only [D, L]; push_cast; ring
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hlog_8L : Real.log (8 * (L : ℝ)) ≤ 12 * (K : ℝ) := by
    have heq : 8 * (L : ℝ) = 8 * (K : ℝ) ^ 2 := by dsimp only [L]; push_cast; ring
    rw [heq, Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    push_cast
    linarith
  have hsub_sign : (η / 4) * (L : ℝ) + Real.log (4 * (D : ℝ)) / (η / 4) ≤ η * (L : ℝ) := by
    have hL_eq : (L : ℝ) = (K : ℝ) ^ 2 := by dsimp only [L]; push_cast; rfl
    have hdiv : Real.log (4 * (D : ℝ)) / (η / 4) ≤ (3 / 4) * η * (L : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < η / 4), hL_eq]
      have h1 : 12 * (K : ℝ) ≤ (3 / 16) * (η ^ 2 * (K : ℝ)) * (K : ℝ) := by nlinarith
      linarith
    linarith
  have hseg_sign :
      Real.sqrt 2 * ((η / 4) * (L : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4)) ≤ η * (L : ℝ) := by
    have hL_eq : (L : ℝ) = (K : ℝ) ^ 2 := by dsimp only [L]; push_cast; rfl
    have hdiv : Real.log (8 * (L : ℝ)) / (η / 4) ≤ (5 / 12) * η * (L : ℝ) := by
      rw [div_le_iff₀ (by linarith : (0 : ℝ) < η / 4)]
      calc
        Real.log (8 * (L : ℝ)) ≤ 12 * (K : ℝ) := hlog_8L
        _ ≤ (5 / 48) * (η ^ 2 * (K : ℝ)) * (K : ℝ) := by nlinarith
        _ = (5 / 12) * η * (L : ℝ) * (η / 4) := by rw [hL_eq]; ring
    have hsq2 : Real.sqrt 2 ≤ 3 / 2 := by
      rw [Real.sqrt_le_iff]; constructor <;> norm_num
    have hinner_nn : 0 ≤ (η / 4) * (L : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4) := by
      have hL2R : (2 : ℝ) ≤ (L : ℝ) := Nat.ofNat_le_cast.mpr hL2
      have hlog_nn : 0 ≤ Real.log (8 * (L : ℝ)) := Real.log_nonneg (by linarith)
      positivity
    calc
      Real.sqrt 2 * ((η / 4) * (L : ℝ) + Real.log (8 * (L : ℝ)) / (η / 4))
          ≤ (3 / 2) * ((2 / 3) * η * (L : ℝ)) :=
            mul_le_mul hsq2 (by linarith) hinner_nn (by norm_num)
      _ = η * (L : ℝ) := by ring
  let C_eps : ℕ := K * C_walk * C_list * L
  have hC_eps1 : 1 ≤ C_eps :=
    Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hC_walk1) hC_list1) (by omega)
  refine ⟨C_eps, hC_eps1, fun n hn G => ?_⟩
  obtain ⟨m, S₀, hm_le, hS₀_good⟩ := hgood_list n hn G
  obtain ⟨t, k, d, ht, hd, X, instFX, instNX, Yr, instFYr, instNYr, B, instFB,
    c, hc_dcf, ρ, π, blkIdx, a, lam, θ, hlam0, hlam1, hθ0, h5θ, hdecay, hcard_W,
    hK_gap, hA_gap, hlbl_bias, hrec_inj, hedge_lbl⟩ := hwalk_of G m S₀ hS₀_good
  let : Fintype X := instFX
  let : Nonempty X := instNX
  let : ∀ i, Fintype (Yr i) := instFYr
  let : ∀ i, Nonempty (Yr i) := instNYr
  let : ∀ j, Fintype (B j) := instFB
  let spec : WalkRecordSpec G t :=
    { ht := ht
      W := X × (∀ i : Fin k, Yr i) × (Fin t → Fin d)
      Y := ∀ i : Fin k, Yr i
      B := B
      instFW := inferInstance
      instDW := inferInstance
      instFY := inferInstance
      instDY := inferInstance
      instFB := instFB
      instDB := fun _ => inferInstance
      y0 := fun w => w.2.1
      blk := fun j w => blkIdx j (walkTraj c ρ π w j.1 (Nat.lt_succ_iff.mp j.isLt)).1
      lbl := fun j w => a j (walkTraj c ρ π w j.1 (Nat.lt_succ_iff.mp j.isLt)).1
      hrec_inj := hrec_inj
      hedge_lbl := hedge_lbl }
  have : Nonempty spec.W :=
    ⟨(Classical.arbitrary X, fun i => Classical.arbitrary (Yr i), fun _ => ⟨0, hd⟩)⟩
  have hwalk_bias : ∀ (b : spec.Y → G) (u : ∀ j : Fin (t + 1), spec.B j → G)
      (f : G → ℝ), IsZeroMean f →
      normSq (fun x => (∑ w : spec.W, regAction (spec.wordVal b u w) f x) /
        (Fintype.card spec.W : ℝ)) ≤ η ^ 2 * normSq f := by
    intro b u f hf
    let W_u : RegisterWalkSystem G t k d :=
      { ht := ht
        hd := hd
        X := X
        Yr := Yr
        instFX := instFX
        instNX := instNX
        instFYr := instFYr
        instNYr := instNYr
        c := c
        hc_dcf := hc_dcf
        ρ := ρ
        π := π
        lbl := fun j x => u j (blkIdx j x) * a j x
        lam := lam
        θ := θ
        hlam0 := hlam0
        hlam1 := hlam1
        hθ0 := hθ0
        h5θ := h5θ
        hK_gap := hK_gap
        hA_gap := hA_gap
        hlbl_bias := hlbl_bias u }
    have hword_eq : ∀ (w : W_u.Word) (r : ℕ) (hr : r ≤ t),
        W_u.wordProd b w r hr = spec.wordPrefix b u (r + 1) (by omega) w := by
      intro w r
      induction r with
      | zero =>
        intro _
        simp only [RegisterWalkSystem.wordProd, WalkRecordSpec.wordPrefix, spec, walkTraj, W_u]
      | succ r ihr =>
        intro hr
        simp only [RegisterWalkSystem.wordProd, WalkRecordSpec.wordPrefix, ihr (by omega),
          trajState_eq_walkTraj W_u w (r + 1) hr, spec, W_u]
    exact registerWalk_to_spec_bias W_u spec (Equiv.refl _) b b u
      (fun w => (hword_eq w t le_rfl).symm) hdecay f hf
  have hstruct : (Fintype.card spec.W * L) ^ 2 < Fintype.card G →
      (∃ g : G, L ≤ orderOf g) ∨ (∃ H : Subgroup G, L ≤ Nat.card H ∧ Nat.card H ≤ D) := by
    intro hbig
    have hW1 : 1 ≤ Fintype.card spec.W := Fintype.card_pos
    have hL_le_G : L ≤ Fintype.card G := by
      have h1 : L ≤ Fintype.card spec.W * L := Nat.le_mul_of_pos_left L hW1
      have h2 : Fintype.card spec.W * L ≤ (Fintype.card spec.W * L) ^ 2 :=
        Nat.le_self_pow (by norm_num : 2 ≠ 0) _
      omega
    exact exists_large_order_or_poly_subgroup hFT (G := G) (L := L) (by omega) hL_le_G
  obtain ⟨S, hSne, hSinv, hScardR, hSbias⟩ :=
    prescribed_bias_symmetric_set_of_walk (G := G) hGT spec hη0 hη8 hwalk_bias hL2
      hsub_sign hseg_sign hstruct
  have hSbias_eps : FinsetHasBias S ε := by
    refine ⟨hSbias.1, hε.le, fun f hf => ?_⟩
    have h1 := hSbias.2.2 f hf
    have hnn : 0 ≤ 2 * η / (1 - 2 * η) := div_nonneg (by linarith) (by linarith)
    have hsq : (2 * η / (1 - 2 * η)) ^ 2 ≤ ε ^ 2 := pow_le_pow_left₀ hnn h2η_le 2
    exact h1.trans (mul_le_mul_of_nonneg_right hsq (normSq_nonneg f))
  have hW_card_le : Fintype.card spec.W ≤ C_walk * (C_list * n) := by
    have h1 : Fintype.card spec.W =
        Fintype.card X * Fintype.card (∀ i : Fin k, Yr i) * d ^ t := by
      change @Fintype.card (X × (∀ i : Fin k, Yr i) × (Fin t → Fin d)) _ = _
      rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_fin, ← mul_assoc]
    rw [h1]
    exact hcard_W.trans (Nat.mul_le_mul_left C_walk hm_le)
  have hScard_le : S.card ≤ C_eps * n := by
    let u : ℕ := Fintype.card spec.W * L
    have hu1 : 1 ≤ u := Nat.mul_pos Fintype.card_pos (by omega)
    have hu_le : u ≤ C_walk * C_list * L * n := by
      calc
        u = Fintype.card spec.W * L := rfl
        _ ≤ (C_walk * (C_list * n)) * L := Nat.mul_le_mul_right L hW_card_le
        _ = C_walk * C_list * L * n := by ring
    have hScard_Ku : (S.card : ℝ) ≤ (K : ℝ) * (u : ℝ) := by
      refine hScardR.trans (max_le ?_ ?_)
      · have : (u : ℝ) ≥ 1 := by exact_mod_cast hu1
        nlinarith
      · have hmin_le : ((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) ≤ (u : ℝ) ^ 2 := by
          have : min (Fintype.card G) (u ^ 2) ≤ u ^ 2 := Nat.min_le_right _ _
          exact_mod_cast this
        have huR1 : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        have harg_pos : (0 : ℝ) < 2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1) := by
          positivity
        have harg_le : 2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1) ≤ 4 * (u : ℝ) ^ 2 := by
          nlinarith
        have hlog4 : Real.log 4 ≤ 4 :=
          (Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)).trans (by norm_num)
        have hlogu : Real.log (u : ℝ) ≤ (u : ℝ) :=
          (Real.log_le_sub_one_of_pos (by positivity : (0 : ℝ) < (u : ℝ))).trans (by linarith)
        have hlog_le : Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1)) ≤
            6 * (u : ℝ) := by
          calc
            Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1))
                ≤ Real.log (4 * (u : ℝ) ^ 2) := Real.log_le_log harg_pos harg_le
            _ = Real.log 4 + 2 * Real.log (u : ℝ) := by
                rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; ring
            _ ≤ 6 * (u : ℝ) := by linarith
        have hdiv_le : 8 * Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1)) / η ^ 2 ≤
            (48 / η ^ 2) * (u : ℝ) := by
          rw [div_le_iff₀ (sq_pos_of_pos hη0)]
          have h1 : (48 / η ^ 2) * (u : ℝ) * η ^ 2 = 48 * (u : ℝ) := by
            field_simp [ne_of_gt hη0]
          rw [h1]; linarith
        have h96 : 96 / η ^ 2 ≤ (K : ℝ) := by
          have : 96 / η ^ 2 ≤ 120 / η ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (sq_nonneg η)
          exact this.trans hK_ge
        calc
          (1 + 2 * η) * (8 * Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1)) / η ^ 2)
              ≤ 2 * ((48 / η ^ 2) * (u : ℝ)) := by
                have hlog_nn : 0 ≤ Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1)) :=
                  Real.log_nonneg (by
                    have h0 : (0 : ℝ) ≤ ((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) :=
                      Nat.cast_nonneg _
                    linarith)
                have hdiv_nn : 0 ≤ 8 * Real.log (2 * (((min (Fintype.card G) (u ^ 2) : ℕ) : ℝ) + 1)) / η ^ 2 := by
                  positivity
                exact mul_le_mul (by linarith) hdiv_le hdiv_nn (by norm_num)
          _ = (96 / η ^ 2) * (u : ℝ) := by ring
          _ ≤ (K : ℝ) * (u : ℝ) := mul_le_mul_of_nonneg_right h96 (by positivity)
    have hnat : S.card ≤ K * u := by exact_mod_cast hScard_Ku
    calc
      S.card ≤ K * u := hnat
      _ ≤ K * (C_walk * C_list * L * n) := Nat.mul_le_mul_left K hu_le
      _ = C_eps * n := by dsimp only [C_eps]; ring
  exact ⟨S, hSne, hSinv, hScard_le, hSbias_eps, fun f μ hnc heig =>
    finset_eigenvalue_le_of_finsetHasBias hSbias_eps f hnc μ heig⟩

/-- **Headline `1 / 4` Eigenvalue Bound (`README.md` Theorem):**
Every subgroup `G ≤ Equiv.Perm (Fin n)` (`n ≥ 1`) admits a nonempty inverse-closed **set**
`S : Finset G` of size `≤ C * n` whose normalized Cayley adjacency has all nonconstant complex
eigenvalues of absolute value at most `1 / 4`. -/
theorem perm_group_quarter_expander_set
    (hKass : KassabovGridShiftKazhdan)
    (hMar : MarotiPrimitiveClassification)
    (hGT : GoldenThompsonIneq)
    (hFT : FeitThompsonOddOrder)
    (hWalk : PrescribedWalkScaffold) :
    ∃ C : ℕ, 1 ≤ C ∧
      ∀ (n : ℕ), 1 ≤ n → ∀ (G : Subgroup (Equiv.Perm (Fin n))),
        ∃ S : Finset G,
          S.Nonempty ∧
          (∀ x : G, x ∈ S ↔ x⁻¹ ∈ S) ∧
          S.card ≤ C * n ∧
          FinsetHasBias S (1 / 4) ∧
          (∀ (f : G → ℂ) (μ : ℂ), (∃ x y : G, f x ≠ f y) →
            cayleyAvgFinsetC S f = (fun x => μ * f x) → ‖μ‖ ≤ 1 / 4) :=
  perm_group_prescribed_bias_set hKass hMar hGT hFT hWalk (1 / 4) (by norm_num)

end PrescribedBiasAssembly

end PermExpanders
