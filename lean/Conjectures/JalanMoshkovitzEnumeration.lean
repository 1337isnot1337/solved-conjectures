import Conjectures.JalanMoshkovitzCore
import Conjectures.JalanMoshkovitzGroups
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Log

/-!
# Jalan–Moshkovitz: Small-Group Symmetric Subset Construction via Conditional Expectation

Complete, unconditional Lean 4 formalization of `results/jalan-moshkovitz-abelian-bias/enumeration.md`:
For every nontrivial finite abelian group `H` of order `N > 1` and every `0 < ε < 1`, there
exists a nonempty symmetric subset `S ⊆ H` of size at most `2 * ⌈4096 * ⌈log₂ N⌉ / ε²⌉`
such that every nontrivial character `χ : AddChar H ℂ` has bias at most `ε` on `S`.

The proof follows `enumeration.md` directly using negation orbits `O = {x, -x}`, independent
selection probability `r = m / N`, and the multiplicative potential
`∏_O (1 ± u b_O I_O) / (1 ± u b_O r)` selected orbit by orbit via conditional expectation.
-/

namespace JalanMoshkovitz

open scoped BigOperators

/-! ## 1. Elementary logarithm inequalities -/

/-- `log (1 + x) ≤ x` for `x > -1`. -/
private theorem log_one_add_le {x : ℝ} (hx : -1 < x) : Real.log (1 + x) ≤ x := by
  have h := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + x)
  linarith

/-- `x - 2 x^2 ≤ log (1 + x)` for `x ≥ -1 / 2`. -/
private theorem sub_two_sq_le_log_one_add {x : ℝ} (hx : -1 / 2 ≤ x) :
    x - 2 * x ^ 2 ≤ Real.log (1 + x) := by
  have hpos : 0 < 1 + x := by linarith
  have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hpos)
  rw [Real.log_inv] at hinv
  have hge : 1 - (1 + x)⁻¹ ≤ Real.log (1 + x) := by linarith
  have hfrac : 1 - (1 + x)⁻¹ = x / (1 + x) := by
    field_simp [ne_of_gt hpos]; ring
  rw [hfrac] at hge
  have hquad : x - 2 * x ^ 2 ≤ x / (1 + x) := by
    rw [le_div_iff₀ hpos]
    have hdiff : x - (x - 2 * x ^ 2) * (1 + x) = x ^ 2 * (1 + 2 * x) := by ring
    have hnn : 0 ≤ x ^ 2 * (1 + 2 * x) := mul_nonneg (sq_nonneg x) (by linarith)
    linarith
  exact hquad.trans hge

/-! ## 2. Conditional-expectation product selection -/

/-- Conditional expectation step for a finite family of normalized multiplicative potentials
    `∏_{o ∈ S} (1 + w i o * I o) / (1 + w i o * r)` over `I : α → Bool`. -/
theorem exists_bool_selector_prod_potential {α ι : Type*} [DecidableEq α]
    (S : Finset α) (T : Finset ι) (w : ι → α → ℝ) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1)
    (hw : ∀ i ∈ T, ∀ o ∈ S, -1 < w i o ∧ -1 < w i o * r) :
    ∃ I : α → Bool,
      ∑ i ∈ T, ∏ o ∈ S, ((1 + w i o * (if I o then (1 : ℝ) else 0)) / (1 + w i o * r)) ≤
        (T.card : ℝ) := by
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨fun _ => false, by simp⟩
  | @insert a s ha ih =>
    have hw_s : ∀ i ∈ T, ∀ o ∈ s, -1 < w i o ∧ -1 < w i o * r :=
      fun i hi o ho => hw i hi o (Finset.mem_insert_of_mem ho)
    obtain ⟨I₀, hI₀⟩ := ih hw_s
    let c : ι → ℝ := fun i =>
      ∏ o ∈ s, ((1 + w i o * (if I₀ o then (1 : ℝ) else 0)) / (1 + w i o * r))
    let valTrue : ℝ := ∑ i ∈ T, c i * ((1 + w i a) / (1 + w i a * r))
    let valFalse : ℝ := ∑ i ∈ T, c i * (1 / (1 + w i a * r))
    have havg : r * valTrue + (1 - r) * valFalse = ∑ i ∈ T, c i := by
      dsimp [valTrue, valFalse]
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl; intro i hi
      have hden : 1 + w i a * r ≠ 0 := ne_of_gt (by linarith [(hw i hi a (Finset.mem_insert_self a s)).2])
      have hfac : r * (c i * ((1 + w i a) / (1 + w i a * r))) +
          (1 - r) * (c i * (1 / (1 + w i a * r))) =
          c i * ((r * (1 + w i a) + (1 - r) * 1) / (1 + w i a * r)) := by ring
      rw [hfac, show r * (1 + w i a) + (1 - r) * 1 = 1 + w i a * r by ring, div_self hden, mul_one]
    have hmin : min valTrue valFalse ≤ ∑ i ∈ T, c i := by
      have h1 : min valTrue valFalse ≤ valTrue := min_le_left _ _
      have h2 : min valTrue valFalse ≤ valFalse := min_le_right _ _
      have hmul1 : r * min valTrue valFalse ≤ r * valTrue := mul_le_mul_of_nonneg_left h1 hr0
      have hmul2 : (1 - r) * min valTrue valFalse ≤ (1 - r) * valFalse :=
        mul_le_mul_of_nonneg_left h2 (by linarith)
      linarith
    by_cases hle : valTrue ≤ valFalse
    · refine ⟨fun o => if o = a then true else I₀ o, ?_⟩
      have heq : ∑ i ∈ T, ∏ o ∈ insert a s,
          ((1 + w i o * (if (if o = a then true else I₀ o) then (1 : ℝ) else 0)) / (1 + w i o * r)) =
          valTrue := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.prod_insert ha]
        simp only [↓reduceIte, mul_one, mul_comm, c]
        congr 1
        apply Finset.prod_congr rfl; intro o ho
        have hne : o ≠ a := fun h => ha (h ▸ ho)
        simp [hne]
      rw [heq]
      exact (min_eq_left hle ▸ hmin).trans hI₀
    · push Not at hle
      refine ⟨fun o => if o = a then false else I₀ o, ?_⟩
      have heq : ∑ i ∈ T, ∏ o ∈ insert a s,
          ((1 + w i o * (if (if o = a then false else I₀ o) then (1 : ℝ) else 0)) / (1 + w i o * r)) =
          valFalse := by
        apply Finset.sum_congr rfl; intro i _
        rw [Finset.prod_insert ha]
        simp only [↓reduceIte, Bool.false_eq_true, mul_zero, add_zero, mul_comm, c]
        congr 1
        apply Finset.prod_congr rfl; intro o ho
        have hne : o ≠ a := fun h => ha (h ▸ ho)
        simp [hne]
      rw [heq]
      exact (min_eq_right (le_of_lt hle) ▸ hmin).trans hI₀

/-! ## 3. Negation-orbit symmetric subset theorem (`enumeration.md`) -/

/-- **Small-group symmetric subset theorem** (`enumeration.md`): for every nontrivial finite
    abelian group `H` of order `N > 1` and every `0 < ε < 1`, there exists a nonempty symmetric
    subset `S ⊆ H` with `|S| ≤ 2 * ⌈4096 * ⌈log₂ N⌉ / ε²⌉` and `charBias χ S ≤ ε` for every
    nontrivial character `χ : AddChar H ℂ`. -/
theorem exists_small_group_symmetric_subset {H : Type*} [AddCommGroup H] [Fintype H] [DecidableEq H]
    (hN : 1 < Fintype.card H) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ S : Finset H,
      S.Nonempty ∧
      (∀ s ∈ S, -s ∈ S) ∧
      S.card ≤ 2 * Nat.ceil (4096 * (Nat.clog 2 (Fintype.card H) : ℝ) / ε ^ 2) ∧
      ∀ χ : AddChar H ℂ, χ ≠ 1 → charBias χ S ≤ ε := by
  classical
  set N := Fintype.card H
  set L := Nat.clog 2 N
  have hL1 : 1 ≤ L := Nat.clog_pos one_lt_two hN
  set m := Nat.ceil (4096 * (L : ℝ) / ε ^ 2)
  have hm_ge : 4096 * (L : ℝ) / ε ^ 2 ≤ (m : ℝ) := Nat.le_ceil _
  have hm_pos : 1 ≤ m := by
    have h1 : (1 : ℝ) < 4096 * (L : ℝ) / ε ^ 2 := by
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      have hε2 : ε ^ 2 < 1 := by nlinarith
      rw [lt_div_iff₀ (sq_pos_of_pos hε0)]
      nlinarith
    have : (1 : ℝ) < (m : ℝ) := lt_of_lt_of_le h1 hm_ge
    exact_mod_cast le_of_lt this
  by_cases hsmall : N ≤ m
  · refine ⟨Finset.univ, Finset.card_pos.mp (by rw [Finset.card_univ]; omega),
      fun _ _ => Finset.mem_univ _, by rw [Finset.card_univ]; omega, ?_⟩
    intro χ hχ
    rw [charBias_univ_eq_zero χ hχ]
    exact le_of_lt hε0
  · push Not at hsmall
    set r : ℝ := (m : ℝ) / (N : ℝ)
    have hNR_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hr0 : 0 < r := div_pos (by positivity) hNR_pos
    have hr1 : r < 1 := (div_lt_one hNR_pos).mpr (by exact_mod_cast hsmall)
    set u : ℝ := ε / 64
    have hu0 : 0 < u := by positivity
    have hu_small : u < 1 / 64 := by dsimp [u]; linarith
    -- Partition `H` into negation orbits `O(x) = {x, -x}`
    let orb (x : H) : Finset H := {x, -x}
    let Orbits : Finset (Finset H) := Finset.univ.image orb
    have horb_sym : ∀ O ∈ Orbits, ∀ x ∈ O, -x ∈ O := by
      intro O hO x hx
      rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩
      simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · right; rfl
      · left; exact neg_neg y
    have horb_card : ∀ O ∈ Orbits, 1 ≤ O.card ∧ O.card ≤ 2 := by
      intro O hO
      rcases Finset.mem_image.mp hO with ⟨y, _, rfl⟩
      refine ⟨Finset.card_pos.mpr ⟨y, by simp [orb]⟩, ?_⟩
      exact (Finset.card_insert_le y {-y}).trans (by simp)
    have horb_disj : Set.PairwiseDisjoint (Orbits : Set (Finset H)) id := by
      intro O₁ hO₁ O₂ hO₂ hne
      rcases Finset.mem_image.mp hO₁ with ⟨x, _, rfl⟩
      rcases Finset.mem_image.mp hO₂ with ⟨y, _, rfl⟩
      rw [Function.onFun, id_eq, id_eq, Finset.disjoint_left]
      intro z hz1 hz2
      simp only [orb, Finset.mem_insert, Finset.mem_singleton] at hz1 hz2
      apply hne
      rcases hz1 with rfl | rfl <;> rcases hz2 with rfl | hy
      · rfl
      · subst hy; ext t; simp [orb, or_comm]
      · ext t; simp [orb, or_comm]
      · have hxy : x = y := neg_inj.mp hy; subst hxy; rfl
    have horb_union : Orbits.biUnion id = Finset.univ := by
      ext x
      simp only [Finset.mem_biUnion, id_eq, Finset.mem_univ, iff_true]
      exact ⟨orb x, Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩, by simp [orb]⟩
    -- For every character `χ` and every symmetric orbit `O`, `∑ x ∈ O, χ x` is real!
    have horb_sum_real : ∀ (χ : AddChar H ℂ) (O : Finset H), O ∈ Orbits →
        ∑ x ∈ O, χ x = (((∑ x ∈ O, (χ x).re) : ℝ) : ℂ) := by
      intro χ O hO
      have hconj : starRingEnd ℂ (∑ x ∈ O, χ x) = ∑ x ∈ O, χ x := by
        rw [map_sum]
        refine Finset.sum_bij (fun x _ => -x) (fun x hx => horb_sym O hO x hx)
          (fun _ _ _ _ h => neg_inj.mp h)
          (fun x hx => ⟨-x, horb_sym O hO x hx, neg_neg x⟩) (fun x _ => ?_)
        have hinv : χ (-x) = starRingEnd ℂ (χ x) := by
          have h1 : χ x * χ (-x) = 1 := by
            rw [← AddChar.map_add_eq_mul, add_neg_cancel, AddChar.map_zero_eq_one]
          have h2 : χ x * starRingEnd ℂ (χ x) = 1 := by
            rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, addChar_norm_eq_one χ x]; norm_num
          have hne : χ x ≠ 0 := by intro h0; rw [h0, zero_mul] at h1; exact zero_ne_one h1
          exact mul_left_cancel₀ hne (h1.trans h2.symm)
        exact hinv.symm
      apply Complex.ext
      · simp [Complex.re_sum]
      · have him := congrArg Complex.im hconj
        simp only [Complex.conj_im, Complex.ofReal_im] at him ⊢
        linarith
    -- Parameterize all `N` characters via `exists_invariant_factor_equiv H` (no `Fintype (AddChar H ℂ)` needed!)
    obtain ⟨k, mf, hmf2, _, ⟨eH⟩⟩ := exists_invariant_factor_equiv H
    have hmf_nz : ∀ i, NeZero (mf i) := fun i => ⟨by have := hmf2 i; omega⟩
    let DualH := (i : Fin k) → ZMod (mf i)
    have hDualH_card : Fintype.card DualH = N := Fintype.card_congr eH.toEquiv.symm
    let coordChar (c : DualH) : AddChar H ℂ :=
      { toFun := fun x =>
          Complex.exp (2 * Real.pi * Complex.I *
            ((∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ))
        map_zero_eq_one' := by simp
        map_add_eq_mul' := fun x y => by
          rw [← Complex.exp_add]
          have hper : ∀ i : Fin k, ∃ qi : ℤ,
              (((c i).val : ℝ) * ((eH (x + y) i).val : ℝ) / (mf i : ℝ)) =
              (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) +
              (((c i).val : ℝ) * ((eH y i).val : ℝ) / (mf i : ℝ)) + (qi : ℝ) := by
            intro i
            have hmi : (0 : ℝ) < (mf i : ℝ) := by have := hmf2 i; positivity
            have hmod : (eH (x + y) i).val = ((eH x i).val + (eH y i).val) % mf i := by
              rw [map_add, Pi.add_apply, ZMod.val_add]
            set qnat : ℕ := ((eH x i).val + (eH y i).val) / mf i
            have hdiv : (eH (x + y) i).val + mf i * qnat = (eH x i).val + (eH y i).val := by
              rw [hmod]; exact Nat.mod_add_div _ _
            refine ⟨-((c i).val * qnat : ℕ), ?_⟩
            have hdivR : ((eH (x + y) i).val : ℝ) =
                ((eH x i).val : ℝ) + ((eH y i).val : ℝ) - (mf i : ℝ) * (qnat : ℝ) := by
              have hR : ((eH (x + y) i).val : ℝ) + (mf i : ℝ) * (qnat : ℝ) =
                  ((eH x i).val : ℝ) + ((eH y i).val : ℝ) := by exact_mod_cast hdiv
              linarith
            rw [hdivR]; push_cast; field_simp [ne_of_gt hmi]; ring
          choose qf hqf using hper
          have hsumR : ∑ i : Fin k, (((c i).val : ℝ) * ((eH (x + y) i).val : ℝ) / (mf i : ℝ)) =
              (∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ))) +
              (∑ i : Fin k, (((c i).val : ℝ) * ((eH y i).val : ℝ) / (mf i : ℝ))) +
              ((∑ i : Fin k, qf i : ℤ) : ℝ) := by
            simp_rw [hqf, Finset.sum_add_distrib, Int.cast_sum]
          have harg : 2 * Real.pi * Complex.I *
                ((∑ i : Fin k, (((c i).val : ℝ) * ((eH (x + y) i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ) =
              (2 * Real.pi * Complex.I *
                ((∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ) +
               2 * Real.pi * Complex.I *
                ((∑ i : Fin k, (((c i).val : ℝ) * ((eH y i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ)) +
              ((∑ i : Fin k, qf i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            rw [hsumR]; push_cast; ring
          rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one] }
    have hcoord0 : coordChar 0 = 1 := by
      ext x
      change Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin k, (((0 : DualH) i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ) : ℝ) : ℂ)) = 1
      have h0 : ∀ i : Fin k, ((0 : DualH) i).val = 0 := fun _ => ZMod.val_zero
      simp [h0]
    have hchar_repr : ∀ χ : AddChar H ℂ, ∃ c : DualH, coordChar c = χ := by
      intro χ
      let χ' : AddChar DualH ℂ := χ.compAddMonoidHom eH.symm.toAddMonoidHom
      obtain ⟨cZ, _, _, hχ'⟩ := exists_centered_char_coords hmf2 χ'
      let c : DualH := fun i => (cZ i : ZMod (mf i))
      refine ⟨c, ?_⟩
      ext x
      have h1 : χ x = χ' (eH x) := by simp [χ']
      rw [h1, hχ' (eH x)]
      have hper : ∀ i : Fin k, ∃ qi : ℤ,
          (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) =
          ((cZ i : ℝ) / (mf i : ℝ)) * ((eH x i).val : ℝ) + (qi : ℝ) := by
        intro i
        have hmi : (0 : ℝ) < (mf i : ℝ) := by have := hmf2 i; positivity
        have hdvd : (mf i : ℤ) ∣ (((c i).val : ℤ) - cZ i) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          simp [c]
        rcases hdvd with ⟨q0, hq0⟩
        refine ⟨q0 * ((eH x i).val : ℤ), ?_⟩
        have hvalR : ((c i).val : ℝ) = (cZ i : ℝ) + (mf i : ℝ) * (q0 : ℝ) := by
          have hZ : ((c i).val : ℤ) = cZ i + (mf i : ℤ) * q0 := by linarith
          exact_mod_cast hZ
        rw [hvalR]; push_cast; field_simp [ne_of_gt hmi]
      choose qf hqf using hper
      have hsumR : ∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) =
          (∑ i : Fin k, ((cZ i : ℝ) / (mf i : ℝ)) * ((eH x i).val : ℝ)) +
          ((∑ i : Fin k, qf i : ℤ) : ℝ) := by
        simp_rw [hqf, Finset.sum_add_distrib, Int.cast_sum]
      change Complex.exp (2 * Real.pi * Complex.I *
          ((∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ)) = _
      have harg : 2 * Real.pi * Complex.I *
            ((∑ i : Fin k, (((c i).val : ℝ) * ((eH x i).val : ℝ) / (mf i : ℝ)) : ℝ) : ℂ) =
          2 * Real.pi * Complex.I *
            ((∑ i : Fin k, ((cZ i : ℝ) / (mf i : ℝ)) * ((eH x i).val : ℝ) : ℝ) : ℂ) +
          ((∑ i : Fin k, qf i : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        rw [hsumR, Complex.ofReal_add, Complex.ofReal_intCast]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    -- Index set of `2 * N` tests: `DualH × Bool` (where `c = 0` gives the size test `|O|`,
    -- and `c ≠ 0` gives the character test `(∑ x ∈ O, coordChar c x).re`, with sign `±1` from `Bool`!).
    let bVal (c : DualH) (O : Finset H) : ℝ :=
      if c = 0 then (O.card : ℝ) else ∑ x ∈ O, (coordChar c x).re
    have hb_abs : ∀ (c : DualH) (O : Finset H), |bVal c O| ≤ (O.card : ℝ) := by
      intro c O
      dsimp [bVal]
      split_ifs
      · rw [abs_of_nonneg (Nat.cast_nonneg _)]
      · calc
          |∑ x ∈ O, (coordChar c x).re| ≤ ∑ x ∈ O, |(coordChar c x).re| := Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _x ∈ O, (1 : ℝ) := Finset.sum_le_sum (fun x _ =>
              (Complex.abs_re_le_norm (coordChar c x)).trans_eq (addChar_norm_eq_one (coordChar c) x))
          _ = (O.card : ℝ) := by simp
    have hb_sq : ∀ (c : DualH) (O : Finset H), O ∈ Orbits → bVal c O ^ 2 ≤ 2 * (O.card : ℝ) := by
      intro c O hO
      have ⟨_, h2⟩ := horb_card O hO
      have habs := hb_abs c O
      have h2R : (O.card : ℝ) ≤ 2 := by exact_mod_cast h2
      have hsq : bVal c O ^ 2 ≤ (O.card : ℝ) ^ 2 := by
        rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) habs 2
      have hmul := mul_le_mul_of_nonneg_right h2R (Nat.cast_nonneg O.card)
      have hsqeq : (O.card : ℝ) ^ 2 = (O.card : ℝ) * (O.card : ℝ) := sq _
      linarith
    let signVal (sg : Bool) : ℝ := if sg then 1 else -1
    let wFun (p : DualH × Bool) (O : Finset H) : ℝ := signVal p.2 * u * bVal p.1 O
    have hw_small : ∀ p : DualH × Bool, ∀ O ∈ Orbits, |wFun p O| ≤ 1 / 2 := by
      intro p O hO
      have ⟨_, h2⟩ := horb_card O hO
      have habs := hb_abs p.1 O
      have hsg : |signVal p.2| = 1 := by cases p.2 <;> simp [signVal]
      dsimp [wFun]
      rw [abs_mul, abs_mul, hsg, one_mul, abs_of_pos hu0]
      have h2R : (O.card : ℝ) ≤ 2 := by exact_mod_cast h2
      have hmul := mul_le_mul (le_of_lt hu_small) (habs.trans h2R) (abs_nonneg _) (by norm_num)
      linarith
    have hw_cond : ∀ p ∈ (Finset.univ : Finset (DualH × Bool)), ∀ O ∈ Orbits,
        -1 < wFun p O ∧ -1 < wFun p O * r := by
      intro p _ O hO
      have hsm := abs_le.mp (hw_small p O hO)
      constructor
      · linarith
      · have hprod : |wFun p O * r| ≤ 1 / 2 := by
          rw [abs_mul, abs_of_pos hr0]
          have hmul := mul_le_mul (hw_small p O hO) (le_of_lt hr1) (le_of_lt hr0) (by norm_num)
          linarith
        linarith [(abs_le.mp hprod).1]
    obtain ⟨I, hI_pot⟩ := exists_bool_selector_prod_potential Orbits Finset.univ wFun
      (le_of_lt hr0) (le_of_lt hr1) hw_cond
    have hcard_tests : ((Finset.univ : Finset (DualH × Bool)).card : ℝ) = 2 * (N : ℝ) := by
      rw [Finset.card_univ, Fintype.card_prod, hDualH_card, Fintype.card_bool]
      push_cast; ring
    rw [hcard_tests] at hI_pot
    -- Define the selected symmetric subset `S`!
    let selOrbs : Finset (Finset H) := Orbits.filter (fun O => I O)
    let S : Finset H := selOrbs.biUnion id
    have hS_sym : ∀ s ∈ S, -s ∈ S := by
      intro s hs
      rcases Finset.mem_biUnion.mp hs with ⟨O, hO, hsO⟩
      exact Finset.mem_biUnion.mpr ⟨O, hO, horb_sym O (Finset.mem_filter.mp hO).1 s hsO⟩
    have hS_card_eq : (S.card : ℝ) = ∑ O ∈ Orbits, (if I O then (1 : ℝ) else 0) * (O.card : ℝ) := by
      have hnat : S.card = ∑ O ∈ selOrbs, O.card := by
        dsimp [S]
        rw [Finset.card_biUnion (horb_disj.subset (Finset.filter_subset _ _))]
        rfl
      rw [hnat, Nat.cast_sum, Finset.sum_filter]
      apply Finset.sum_congr rfl; intro O _
      cases I O <;> simp
    -- Log lower bound for every test `(c, sg)`: `signVal sg * u * ∑_O bVal c O * (I O - r) - 4 u^2 |S| ≤ log(2 N)`
    have hlog_test : ∀ (c : DualH) (sg : Bool),
        signVal sg * u * (∑ O ∈ Orbits, bVal c O * ((if I O then (1 : ℝ) else 0) - r)) -
          4 * u ^ 2 * (S.card : ℝ) ≤ Real.log (2 * (N : ℝ)) := by
      intro c sg
      have hterm_pos : ∀ O ∈ Orbits,
          0 < (1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0)) / (1 + wFun (c, sg) O * r) := by
        intro O hO
        have hcond := hw_cond (c, sg) (Finset.mem_univ _) O hO
        apply div_pos _ (by linarith)
        cases I O <;> simp; linarith
      have hprod_pos : 0 < ∏ O ∈ Orbits,
          ((1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0)) / (1 + wFun (c, sg) O * r)) :=
        Finset.prod_pos hterm_pos
      have hprod_le : ∏ O ∈ Orbits,
          ((1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0)) / (1 + wFun (c, sg) O * r)) ≤
          2 * (N : ℝ) := by
        have hnn : ∀ p ∈ (Finset.univ : Finset (DualH × Bool)),
            0 ≤ ∏ O ∈ Orbits,
              ((1 + wFun p O * (if I O then (1 : ℝ) else 0)) / (1 + wFun p O * r)) := by
          intro p _
          apply Finset.prod_nonneg; intro O hO
          have hcond := hw_cond p (Finset.mem_univ _) O hO
          apply div_nonneg _ (by linarith)
          cases I O <;> simp; linarith
        exact (Finset.single_le_sum hnn (Finset.mem_univ (c, sg))).trans hI_pot
      have hlog_le : Real.log (∏ O ∈ Orbits,
          ((1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0)) / (1 + wFun (c, sg) O * r))) ≤
          Real.log (2 * (N : ℝ)) :=
        Real.log_le_log hprod_pos hprod_le
      rw [Real.log_prod (fun O hO => ne_of_gt (hterm_pos O hO))] at hlog_le
      have hpt_log : ∀ O ∈ Orbits,
          wFun (c, sg) O * ((if I O then (1 : ℝ) else 0) - r) -
            4 * u ^ 2 * ((if I O then (1 : ℝ) else 0) * (O.card : ℝ)) ≤
          Real.log ((1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0)) / (1 + wFun (c, sg) O * r)) := by
        intro O hO
        have hcond := hw_cond (c, sg) (Finset.mem_univ _) O hO
        have hden_pos : 0 < 1 + wFun (c, sg) O * r := by linarith
        have hnum_pos : 0 < 1 + wFun (c, sg) O * (if I O then (1 : ℝ) else 0) := by
          cases I O <;> simp; linarith
        rw [Real.log_div (ne_of_gt hnum_pos) (ne_of_gt hden_pos)]
        have hlog_den : Real.log (1 + wFun (c, sg) O * r) ≤ wFun (c, sg) O * r :=
          log_one_add_le hcond.2
        cases hIO : I O
        · simp only [Bool.false_eq_true, ↓reduceIte, mul_zero, add_zero, Real.log_one, zero_sub]
          linarith
        · simp only [↓reduceIte, mul_one, one_mul]
          have hlog_num := sub_two_sq_le_log_one_add (x := wFun (c, sg) O)
            (by linarith [(abs_le.mp (hw_small (c, sg) O hO)).1])
          have hsq_w : wFun (c, sg) O ^ 2 ≤ 2 * u ^ 2 * (O.card : ℝ) := by
            have hsg2 : signVal sg ^ 2 = 1 := by cases sg <;> simp [signVal]
            have hbq := hb_sq c O hO
            dsimp [wFun]
            have : (signVal sg * u * bVal c O) ^ 2 = u ^ 2 * bVal c O ^ 2 := by
              rw [mul_pow, mul_pow, hsg2, one_mul]
            rw [this]
            have hmul := mul_le_mul_of_nonneg_left hbq (sq_nonneg u)
            linarith
          linarith
      have hsum_log :
          ∑ O ∈ Orbits, (wFun (c, sg) O * ((if I O then (1 : ℝ) else 0) - r) -
            4 * u ^ 2 * ((if I O then (1 : ℝ) else 0) * (O.card : ℝ))) ≤
          Real.log (2 * (N : ℝ)) :=
        (Finset.sum_le_sum hpt_log).trans hlog_le
      rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS_card_eq] at hsum_log
      have hpull : ∑ O ∈ Orbits, wFun (c, sg) O * ((if I O then (1 : ℝ) else 0) - r) =
          signVal sg * u * ∑ O ∈ Orbits, bVal c O * ((if I O then (1 : ℝ) else 0) - r) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro O _
        dsimp [wFun]; ring
      rwa [hpull] at hsum_log
    -- Upper bound `Real.log (2 * N) ≤ 2 * L`
    have hlog2N : Real.log (2 * (N : ℝ)) ≤ 2 * (L : ℝ) := by
      have h2N_le : 2 * N ≤ 2 ^ (L + 1) := by
        rw [pow_succ, mul_comm]
        exact Nat.mul_le_mul_right 2 (Nat.le_pow_clog one_lt_two N)
      have h2NR : 2 * (N : ℝ) ≤ (2 : ℝ) ^ (L + 1) := by exact_mod_cast h2N_le
      have h1 : Real.log (2 * (N : ℝ)) ≤ Real.log ((2 : ℝ) ^ (L + 1)) :=
        Real.log_le_log (by positivity) h2NR
      rw [Real.log_pow] at h1
      have hlog2_le1 : Real.log 2 ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]
        linarith [Real.add_one_le_exp (1 : ℝ)]
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      push_cast at h1
      have hmul := mul_le_mul_of_nonneg_left hlog2_le1 (show (0 : ℝ) ≤ (L : ℝ) + 1 by positivity)
      linarith
    -- Size bounds from `c = 0`: `m / 2 ≤ S.card ≤ 2 * m`!
    have hsum_orbs_card : ∑ O ∈ Orbits, (O.card : ℝ) = (N : ℝ) := by
      have hnat : ∑ O ∈ Orbits, O.card = N := by
        change ∑ O ∈ Orbits, (id O).card = N
        rw [← Finset.card_biUnion horb_disj, horb_union, Finset.card_univ]
      exact_mod_cast hnat
    have hsize_sum : ∑ O ∈ Orbits, bVal 0 O * ((if I O then (1 : ℝ) else 0) - r) =
        (S.card : ℝ) - (m : ℝ) := by
      have hrew : ∀ O ∈ Orbits, bVal 0 O * ((if I O then (1 : ℝ) else 0) - r) =
          (if I O then (1 : ℝ) else 0) * (O.card : ℝ) - r * (O.card : ℝ) := by
        intro O _; cases I O <;> (simp [bVal]; ring)
      rw [Finset.sum_congr rfl hrew, Finset.sum_sub_distrib, ← hS_card_eq, ← Finset.mul_sum,
        hsum_orbs_card]
      dsimp [r]; field_simp [ne_of_gt hNR_pos]
    have hum_ge : 64 * (L : ℝ) ≤ u * (m : ℝ) := by
      have h1 : u * (4096 * (L : ℝ) / ε ^ 2) = 64 * (L : ℝ) / ε := by
        dsimp [u]; field_simp [ne_of_gt hε0]; ring
      have h2 : 64 * (L : ℝ) ≤ 64 * (L : ℝ) / ε := by
        rw [le_div_iff₀ hε0]
        have hLR : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
        have hmul := mul_le_mul_of_nonneg_left (le_of_lt hε1) (show (0 : ℝ) ≤ 64 * (L : ℝ) by positivity)
        linarith
      have h3 : u * (4096 * (L : ℝ) / ε ^ 2) ≤ u * (m : ℝ) :=
        mul_le_mul_of_nonneg_left hm_ge (le_of_lt hu0)
      linarith
    have h4u_S : 4 * u ^ 2 * (S.card : ℝ) ≤ (1 / 16) * (u * (S.card : ℝ)) := by
      have h1 : 4 * u ≤ 1 / 16 := by linarith [hu_small]
      have h2 : (4 * u) * (u * (S.card : ℝ)) ≤ (1 / 16) * (u * (S.card : ℝ)) :=
        mul_le_mul_of_nonneg_right h1 (mul_nonneg (le_of_lt hu0) (Nat.cast_nonneg _))
      linarith
    have hS_ge_half : (m : ℝ) / 2 ≤ (S.card : ℝ) := by
      by_contra hlt
      push Not at hlt
      have hneg := hlog_test 0 false
      rw [hsize_sum] at hneg
      simp only [signVal, Bool.false_eq_true, ↓reduceIte] at hneg
      have hmul : u * (S.card : ℝ) < u * ((m : ℝ) / 2) := mul_lt_mul_of_pos_left hlt hu0
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    have hS_le_two : (S.card : ℝ) ≤ 2 * (m : ℝ) := by
      by_contra hgt
      push Not at hgt
      have hpos := hlog_test 0 true
      rw [hsize_sum] at hpos
      simp only [signVal, ↓reduceIte] at hpos
      have hmul : u * (2 * (m : ℝ)) < u * (S.card : ℝ) := mul_lt_mul_of_pos_left hgt hu0
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    have hS_ne : S.Nonempty := by
      rw [Finset.nonempty_iff_ne_empty]
      intro hempty
      rw [hempty, Finset.card_empty, Nat.cast_zero] at hS_ge_half
      have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_pos
      linarith
    refine ⟨S, hS_ne, hS_sym, by exact_mod_cast hS_le_two, ?_⟩
    -- Character bias bound for every nontrivial `χ ≠ 1`!
    intro χ hχ
    obtain ⟨c, hc_eq⟩ := hchar_repr χ
    have hc_ne : c ≠ 0 := by
      intro h0; subst h0; exact hχ (hc_eq.symm.trans hcoord0)
    have hS_sum_real : ∑ x ∈ S, χ x = (((∑ O ∈ Orbits, bVal c O * (if I O then (1 : ℝ) else 0)) : ℝ) : ℂ) := by
      dsimp [S]
      rw [Finset.sum_biUnion (horb_disj.subset (Finset.filter_subset _ _))]
      simp only [id_eq]
      have h1 : ∑ O ∈ selOrbs, ∑ x ∈ O, χ x =
          ∑ O ∈ selOrbs, (((∑ x ∈ O, (χ x).re) : ℝ) : ℂ) :=
        Finset.sum_congr rfl (fun O hO => horb_sum_real χ O (Finset.mem_filter.mp hO).1)
      change ∑ O ∈ selOrbs, ∑ x ∈ O, χ x = _
      rw [h1, ← Complex.ofReal_sum]
      congr 1
      rw [Finset.sum_filter]
      apply Finset.sum_congr rfl; intro O _
      dsimp [bVal]
      simp only [hc_ne, ↓reduceIte, hc_eq]
      cases I O <;> simp
    have hfull_zero : ∑ O ∈ Orbits, bVal c O = 0 := by
      have hsum_all : ∑ x : H, χ x = 0 := by
        have h := AddChar.sum_eq_ite (ψ := χ)
        have h0 : χ ≠ 0 := hχ
        simpa [h0] using h
      have hrew : ∑ x : H, χ x = ∑ O ∈ Orbits, ∑ x ∈ O, χ x := by
        have h := Finset.sum_biUnion (f := χ) horb_disj
        rw [horb_union] at h
        simpa only [id_eq] using h
      rw [hrew] at hsum_all
      have hreal : ∑ O ∈ Orbits, ∑ x ∈ O, χ x = (((∑ O ∈ Orbits, bVal c O) : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]
        apply Finset.sum_congr rfl; intro O hO
        dsimp [bVal]; simp only [hc_ne, ↓reduceIte, hc_eq]
        exact horb_sum_real χ O hO
      rw [hreal] at hsum_all
      exact Complex.ofReal_eq_zero.mp hsum_all
    have hcenter_eq : ∑ O ∈ Orbits, bVal c O * ((if I O then (1 : ℝ) else 0) - r) =
        ∑ O ∈ Orbits, bVal c O * (if I O then (1 : ℝ) else 0) := by
      simp_rw [mul_sub]
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, hfull_zero, zero_mul, sub_zero]
    set Xsum : ℝ := ∑ O ∈ Orbits, bVal c O * (if I O then (1 : ℝ) else 0)
    have hnorm_eq : ‖∑ x ∈ S, χ x‖ = |Xsum| := by
      rw [hS_sum_real, Complex.norm_real, Real.norm_eq_abs]
    have hSpos : (0 : ℝ) < (S.card : ℝ) := Nat.cast_pos.mpr hS_ne.card_pos
    unfold charBias
    rw [hnorm_eq, div_le_iff₀ hSpos]
    by_contra hgt
    push Not at hgt
    have hu_eps_S : u * ε * (S.card : ℝ) - 4 * u ^ 2 * (S.card : ℝ) > Real.log (2 * (N : ℝ)) := by
      have hfactor : u * ε - 4 * u ^ 2 = (15 / 16) * (ε ^ 2 / 64) := by dsimp [u]; ring
      have h1 : (u * ε - 4 * u ^ 2) * (S.card : ℝ) ≥ (15 / 16) * (ε ^ 2 / 64) * ((m : ℝ) / 2) := by
        rw [hfactor]
        exact mul_le_mul_of_nonneg_left hS_ge_half (by positivity)
      have h2 : (15 / 16) * (ε ^ 2 / 64) * ((m : ℝ) / 2) ≥ 30 * (L : ℝ) := by
        have h3 : (15 / 16) * (ε ^ 2 / 64) * ((4096 * (L : ℝ) / ε ^ 2) / 2) = 30 * (L : ℝ) := by
          field_simp [ne_of_gt hε0]; ring
        have h4 : (4096 * (L : ℝ) / ε ^ 2) / 2 ≤ (m : ℝ) / 2 := by linarith
        have h5 := mul_le_mul_of_nonneg_left h4 (by positivity : 0 ≤ (15 / 16 : ℝ) * (ε ^ 2 / 64))
        linarith
      have hLR : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL1
      linarith
    rcases le_or_gt 0 Xsum with hX | hX
    · have hpos := hlog_test c true
      rw [hcenter_eq] at hpos
      simp only [signVal, ↓reduceIte, one_mul] at hpos
      rw [abs_of_nonneg hX] at hgt
      have hmul : u * (ε * (S.card : ℝ)) < u * Xsum := mul_lt_mul_of_pos_left hgt hu0
      linarith
    · have hneg := hlog_test c false
      rw [hcenter_eq] at hneg
      simp only [signVal, Bool.false_eq_true, ↓reduceIte, neg_mul, one_mul] at hneg
      rw [abs_of_neg hX] at hgt
      have hmul : u * (ε * (S.card : ℝ)) < u * (-Xsum) := mul_lt_mul_of_pos_left hgt hu0
      linarith

end JalanMoshkovitz
