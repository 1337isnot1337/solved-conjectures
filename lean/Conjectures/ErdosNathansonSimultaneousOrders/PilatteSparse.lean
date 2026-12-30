import Conjectures.ErdosNathansonSimultaneousOrders.PilatteReps
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# The sparse-set requirements for `w = 3`, assuming Pilatte's Lemma 5.2
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial MeasureTheory Filter
open scoped ENNReal

/-- Almost surely every admissible modulus and every choice of classes has many representations. -/
lemma ae_manyReps_of_triples {q : ℕ} [Fact q.Prime] (hq : 4 ≤ q) (hq103 : 103 ≤ q) {γ : ℝ} (hγ1 : 1 / 3 < γ)
    (hγ2 : γ < 7 / 20)
    (htri : ∀ k d : ℕ, K0 ≤ k → 7 * k ^ 2 ≤ 20 * d → ∀ x : ℕ → ℕ, ∃ u : (ZMod q)[X],
      (∀ i < k, AdjoinRoot.mk (g q hq i) u = (ω hq i : AdjoinRoot (g q hq i)) ^ x i) ∧
      q ^ (3 * d) ≤ 192 * d ^ 3 * q ^ (k ^ 2) *
        (triples (ZMod q) d (modulus hq k)
          (Ideal.Quotient.mk (Ideal.span {modulus hq k}) u)).ncard) :
    ∀ᵐ w ∂pμ hq γ, ∀ m, Admissible (pprimes q) m → ∀ r : Fin 3 → ℕ,
      ManyReps 3 (pset w) m r := by
  classical
  have hq2 : 2 ≤ q := by omega
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  rw [ae_all_iff]
  intro m
  by_cases hm : Admissible (pprimes q) m
  swap
  · exact Eventually.of_forall fun _ h => absurd h hm
  rw [eventually_imp_distrib_left]
  intro _
  rw [ae_all_iff]
  intro r
  set bad : ℕ → Set (Idx q → ℕ) := fun z => {w | z ≡ ∑ j, r j [MOD m] ∧
    ¬ ∃ F : Finset (Fin 3 → ℕ), Real.log z ^ 3 ≤ F.card ∧
      (∀ x ∈ F, IsRep (pset w) m r z x) ∧ DisjFam F} with hbad
  -- the level needed for the estimates
  set δ : ℝ := 3 * γ - 1 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  have hlarge : ∀ᶠ k : ℕ in atTop, 1000 ≤ k ∧ (3 * m + 3) * 103 + 1 ≤ k ∧ 14 / δ ≤ (k : ℝ) ∧
      3072 * Real.log q ^ 3 * (k : ℝ) ^ 12 ≤ (q : ℝ) ^ k := by
    have h1 := (tendsto_pow_const_div_const_pow_of_one_lt 12 hq1).const_mul
      (3072 * Real.log q ^ 3)
    rw [mul_zero] at h1
    filter_upwards [eventually_ge_atTop 1000, eventually_ge_atTop ((3 * m + 3) * 103 + 1),
      tendsto_natCast_atTop_atTop.eventually_ge_atTop (14 / δ),
      h1.eventually_le_const one_pos] with k a b c d
    refine ⟨a, b, c, ?_⟩
    rwa [mul_div_assoc', div_le_one (pow_pos hq0 _)] at d
  obtain ⟨K, hK⟩ := eventually_atTop.1 hlarge
  set M := (3 * m + 3) * 103 * q ^ (2 * K + 1) * H q K +
    ∑ j ∈ range K, (B q j + B q j * 138) * H q j with hM
  have hbound : ∀ᶠ z : ℕ in atTop, (pμ hq γ) (bad z) ≤ ENNReal.ofReal (((z : ℝ) ^ 2)⁻¹) := by
    filter_upwards [eventually_gt_atTop M, eventually_ge_atTop (3 * m),
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (3 : ℝ)]
      with z hzM hz3 hlog
    simp only [Function.comp_apply] at hlog
    by_cases hz : z ≡ ∑ j, r j [MOD m]
    swap
    · have : bad z = ∅ := Set.eq_empty_of_forall_notMem fun w hw => hz hw.1
      rw [this, measure_empty]
      exact zero_le
    obtain ⟨k, s, x, y, -, hs1, hs2, hxy, hexp⟩ := exists_expansion hq2 hm.1 0 z hz3
    rw [show H q 0 = 1 from rfl, mul_one, ← range_eq_Ico] at hexp
    have hKk : K < k := by
      by_contra h
      rw [not_lt] at h
      have h1 : s * H q k ≤ (3 * m + 3) * 103 * q ^ (2 * K + 1) * H q K :=
        Nat.mul_le_mul (hs2.trans (Nat.mul_le_mul_left _
          (Nat.pow_le_pow_right (by omega) (by omega)))) (H_mono hq2 h)
      have h2 : ∑ i ∈ range k, (x i + B q i * y i) * H q i ≤
          ∑ j ∈ range K, (B q j + B q j * 138) * H q j := by
        refine (sum_le_sum fun i hi => ?_).trans (sum_le_sum_of_subset (range_mono h))
        obtain ⟨hx, -, hy⟩ := hxy i (Nat.zero_le _) (mem_range.1 hi)
        exact Nat.mul_le_mul_right _ (Nat.add_le_add hx.le (Nat.mul_le_mul_left _ hy.le))
      omega
    obtain ⟨hk, hkm, hkδ, hkpow⟩ := hK k hKk.le
    have hsq : s ≤ q ^ (3 * k) := by
      refine hs2.trans ?_
      have h1 : (3 * m + 3) * 103 ≤ q ^ (k - 1) :=
        (show (3 * m + 3) * 103 ≤ k - 1 by omega).trans
          (Nat.lt_pow_self (by omega : 1 < q)).le
      refine (Nat.mul_le_mul_right _ h1).trans ?_
      rw [← pow_add]
      exact Nat.pow_le_pow_right (by omega) (by omega)
    obtain ⟨u, hu, hN⟩ := htri k (deg k) hk (deg_spec hk).2.1 x
    set a := Ideal.Quotient.mk (Ideal.span {modulus hq k}) u with ha
    have hfin : (triples (ZMod q) (deg k) (modulus hq k) a).Finite := by
      refine Set.Finite.subset (finite_irreducibles (ZMod q) (deg k)).toFinset.powerset.finite_toSet
        fun T hT => ?_
      rw [mem_coe, mem_powerset]
      intro f hf
      exact (Set.Finite.mem_toFinset _).2 (hT.2.1 hf)
    set I := hfin.toFinset with hI
    have hIcard : (triples (ZMod q) (deg k) (modulus hq k) a).ncard = I.card :=
      Set.ncard_eq_toFinset_card _ hfin
    rw [hIcard] at hN
    have hrep : ∀ T : I, ∃ R : Rep hq m z r k, ∀ j, (R.f j).f ∈ T.1 := fun T =>
      exists_rep hq hm hz hk hs1 hsq (fun i hi => hxy i (Nat.zero_le _) hi) hexp hu
        (hfin.mem_toFinset.1 T.2)
    choose R hR using hrep
    set E : I → Set (Idx q → ℕ) := fun T => {w | ∀ j, w ((R T).f j) = pval hq _ ((R T).p j)}
      with hE
    set S : I → Finset (Idx q) := fun T => univ.image (R T).f with hS
    -- triples with a common polynomial coincide
    have hsame : ∀ (T T' : I) (i j : Fin 3), (R T).f i = (R T').f j → T = T' := by
      intro T T' i j h
      refine Subtype.ext (triples_disjoint hq hk (hfin.mem_toFinset.1 T.2)
        (hfin.mem_toFinset.1 T'.2) (hR T i) ?_)
      rw [h]
      exact hR T' j
    have hdep : ∀ T ∈ (univ : Finset I), Depends (E T) (S T) := by
      intro T _ w w' h hw j
      rw [← h _ (mem_image_of_mem _ (mem_univ j))]
      exact hw j
    have hdis : ((univ : Finset I) : Set I).PairwiseDisjoint S := by
      intro T _ T' _ hne
      refine disjoint_left.2 fun b hb hb' => hne ?_
      obtain ⟨i, -, hi⟩ := mem_image.1 hb
      obtain ⟨j, -, hj⟩ := mem_image.1 hb'
      exact hsame T T' i j (hi.trans hj.symm)
    set p0 := ((q : ℝ) ^ ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) /
      (15 ^ k * (q : ℝ) ^ (3 * k))) ^ 3 with hp0
    have hp : ∀ T ∈ (univ : Finset I), p0 ≤ (pμ hq γ).real (E T) := by
      intro T _
      rw [hE, pμ_real_eq hq γ _ (R T).inj]
      have := prod_le_prod₀ (s := (univ : Finset (Fin 3)))
        (f := fun _ => (q : ℝ) ^ ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) /
          (15 ^ k * (q : ℝ) ^ (3 * k)))
        (g := fun j => (law hq γ ((R T).f j)).real {pval hq _ ((R T).p j)})
        (fun _ _ => by positivity)
        (fun j _ => le_law_real hq hq103 hγ2 _ _ ((R T).lev j))
      rwa [prod_const, card_univ, Fintype.card_fin] at this
    -- the expected number of representations is large
    have hkR : (1000 : ℝ) ≤ k := by exact_mod_cast hk
    have hIpos : 0 < I.card := by
      by_contra h
      rw [Nat.eq_zero_of_not_pos h, mul_zero, Nat.le_zero] at hN
      exact pow_ne_zero _ (by omega : q ≠ 0) hN
    have hlogz : Real.log z ≤ 2 * (k : ℝ) ^ 2 * Real.log q := by
      obtain ⟨T, hT⟩ := card_pos.1 hIpos
      have h1 : z ≤ 3 * q ^ (k ^ 2 + 5 * k) := by
        rw [← (R ⟨T, hT⟩).sum]
        refine (sum_le_card_nsmul univ _ (q ^ (k ^ 2 + 5 * k)) fun j _ => ?_).trans_eq (by simp)
        have := ((val_pval hq _ ((R ⟨T, hT⟩).p j)).bounds hq hq103).2
        rwa [(R ⟨T, hT⟩).lev j] at this
      have h2 : z ≤ q ^ (2 * k ^ 2) := by
        refine h1.trans ((Nat.mul_le_mul_right _ (by omega : 3 ≤ q)).trans ?_)
        rw [← pow_succ']
        refine Nat.pow_le_pow_right (by omega) ?_
        have : 1000 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ hk
        omega
      have h3 : (z : ℝ) ≤ (q : ℝ) ^ (2 * k ^ 2) := by exact_mod_cast h2
      have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
      have h4 := Real.log_le_log hz0 h3
      rw [Real.log_pow] at h4
      push_cast at h4
      exact h4
    have hmean : 2 * Real.log z ^ 3 ≤ (univ : Finset I).card * p0 := by
      rw [card_univ, Fintype.card_coe]
      have hN' : (q : ℝ) ^ ((k : ℝ) ^ 2 / 20) ≤ 192 * (k : ℝ) ^ 6 * I.card := by
        have h1 : (q : ℝ) ^ (3 * deg k) ≤ 192 * (deg k : ℝ) ^ 3 * (q : ℝ) ^ (k ^ 2) * I.card := by
          exact_mod_cast hN
        have h2 : (deg k : ℝ) ^ 3 ≤ (k : ℝ) ^ 6 := by
          rw [show (k : ℝ) ^ 6 = ((k : ℝ) ^ 2) ^ 3 by ring]
          exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (deg_spec hk).2.2.1) 3
        have h3 : (q : ℝ) ^ ((k : ℝ) ^ 2 / 20) * (q : ℝ) ^ (k ^ 2) ≤
            (q : ℝ) ^ (3 * deg k) := by
          rw [← Real.rpow_natCast (q : ℝ) (k ^ 2), ← Real.rpow_natCast (q : ℝ) (3 * deg k),
            ← Real.rpow_add hq0]
          refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
          have : (7 : ℝ) * (k : ℝ) ^ 2 ≤ 20 * deg k := by exact_mod_cast (deg_spec hk).2.1
          push_cast
          linarith
        refine le_of_mul_le_mul_right (h3.trans (h1.trans ?_)) (pow_pos hq0 (k ^ 2))
        have := mul_le_mul_of_nonneg_left h2 (show (0 : ℝ) ≤ 192 * (q : ℝ) ^ (k ^ 2) * I.card by
          positivity)
        nlinarith only [this]
      have hp1 : (q : ℝ) ^ (3 * ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) - 12 * k) ≤ p0 := by
        have h15 : (15 : ℝ) ^ k ≤ (q : ℝ) ^ k :=
          pow_le_pow_left₀ (by norm_num) (by exact_mod_cast (by omega : 15 ≤ q)) k
        have h1 : (q : ℝ) ^ (3 * ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) - 12 * k) =
            ((q : ℝ) ^ ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) /
              ((q : ℝ) ^ k * (q : ℝ) ^ (3 * k))) ^ 3 := by
          rw [div_pow, ← pow_add, ← pow_mul, ← Real.rpow_natCast (q : ℝ) ((k + 3 * k) * 3),
            ← Real.rpow_natCast _ 3, ← Real.rpow_mul hq0.le, ← Real.rpow_sub hq0]
          congr 1
          push_cast
          ring
        rw [h1, hp0]
        refine pow_le_pow_left₀ (by positivity) ?_ 3
        exact div_le_div_of_nonneg_left (by positivity) (by positivity)
          (mul_le_mul_of_nonneg_right h15 (by positivity))
      have hexp2 : (q : ℝ) ^ (k : ℝ) ≤ (q : ℝ) ^ ((k : ℝ) ^ 2 / 20) *
          (q : ℝ) ^ (3 * ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) - 12 * k) := by
        rw [← Real.rpow_add hq0]
        refine Real.rpow_le_rpow_of_exponent_le hq1.le ?_
        have h1 : 14 ≤ (k : ℝ) * δ := (div_le_iff₀ hδ0).1 hkδ
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ k by positivity)
        have h3 := mul_le_mul_of_nonneg_right hγ1.le (show (0 : ℝ) ≤ k by positivity)
        rw [hδ] at h2
        nlinarith only [h2, h3]
      have hlz : 2 * Real.log z ^ 3 * (192 * (k : ℝ) ^ 6) ≤ (q : ℝ) ^ (k : ℝ) := by
        rw [Real.rpow_natCast]
        refine le_trans ?_ hkpow
        have h1 := pow_le_pow_left₀ (by linarith) hlogz 3
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 384 * (k : ℝ) ^ 6 by positivity)
        nlinarith only [h2]
      have hfin2 := hlz.trans (hexp2.trans (mul_le_mul hN' hp1 (Real.rpow_nonneg hq0.le _)
        (by positivity)))
      have h6 : (0 : ℝ) < 192 * (k : ℝ) ^ 6 := by
        have : (0 : ℝ) < k := by linarith
        positivity
      refine le_of_mul_le_mul_right (hfin2.trans_eq ?_) h6
      ring
    have hsub : bad z ⊆ {w | ((univ.filter fun T : I => w ∈ E T).card : ℝ) <
        (univ : Finset I).card * p0 / 2} := by
      intro w hw
      by_contra hc
      rw [Set.mem_ofPred_eq, not_lt] at hc
      set J := univ.filter fun T : I => w ∈ E T with hJ
      set v : I → Fin 3 → ℕ := fun T j => pval hq _ ((R T).p j) with hv
      have hval : ∀ (T T' : I) (i j : Fin 3), v T i = v T' j → (R T).f i = (R T').f j := by
        intro T T' i j h
        refine Idx.f_injective (Val.inj hq hq103 (v := v T i) (val_pval hq _ _) ?_)
        rw [h]
        exact val_pval hq _ _
      have hinj : Function.Injective v := fun T T' h =>
        hsame T T' 0 0 (hval T T' 0 0 (congrFun h 0))
      refine hw.2 ⟨J.image v, ?_, ?_, ?_⟩
      · rw [card_image_of_injective _ hinj]
        linarith
      · intro x hx
        obtain ⟨T, hT, rfl⟩ := mem_image.1 hx
        have hw' : ∀ j, w ((R T).f j) = v T j := (mem_filter.1 hT).2
        refine ⟨fun i j h => (R T).inj (hval T T i j h), fun j => ?_, (R T).mod, (R T).sum⟩
        refine ⟨?_, _, hw' j⟩
        exact (Nat.lt_of_lt_of_le Nat.one_pos (one_le_pval hq hq103 _ _)).ne'
      · intro x hx x' hx' hne i j h
        obtain ⟨T, -, rfl⟩ := mem_image.1 hx
        obtain ⟨T', -, rfl⟩ := mem_image.1 hx'
        exact hne (congrArg v (hsame T T' i j (hval T T' i j h)))
    refine (measure_mono hsub).trans ?_
    have h1 := measure_few_le (law hq γ) univ E S hdep hdis p0 hp
    have h2 : (pμ hq γ).real {w | ((univ.filter fun T : I => w ∈ E T).card : ℝ) <
        (univ : Finset I).card * p0 / 2} ≤ ((z : ℝ) ^ 2)⁻¹ := by
      refine h1.trans ?_
      have hz0 : (0 : ℝ) < z := by exact_mod_cast (by omega : 0 < z)
      rw [← Real.exp_log (show (0 : ℝ) < ((z : ℝ) ^ 2)⁻¹ by positivity), Real.log_inv,
        Real.log_pow]
      refine Real.exp_le_exp.2 ?_
      have h3 : 9 ≤ Real.log z ^ 2 := by nlinarith only [hlog]
      have h4 := mul_le_mul_of_nonneg_right h3 (show 0 ≤ Real.log z by linarith)
      push_cast at hmean ⊢
      nlinarith only [h4, hmean, hlog]
    exact (ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) (by positivity)).2 h2
  have hsumm : Summable fun z : ℕ => ((z : ℝ) ^ 2)⁻¹ := Real.summable_nat_pow_inv.2 one_lt_two
  filter_upwards [ae_eventually_notMem_of_le bad _ hsumm hbound] with w hw
  intro c
  filter_upwards [hw, (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop
    (c : ℝ), (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (0 : ℝ)]
    with z hz hc h0 hmod
  simp only [Function.comp_apply] at hc h0
  have : ∃ F : Finset (Fin 3 → ℕ), Real.log z ^ 3 ≤ F.card ∧
      (∀ x ∈ F, IsRep (pset w) m r z x) ∧ DisjFam F := by
    by_contra h
    exact hz ⟨hmod, h⟩
  obtain ⟨F, hF, hrep, hd⟩ := this
  refine ⟨F, le_trans ?_ hF, hrep, hd⟩
  rw [pow_succ' _ 2]
  exact mul_le_mul_of_nonneg_right hc (sq_nonneg _)

/-- **The sparse-set requirements for `w = 3`** (`pilatte.md`), assuming Pilatte's Lemma 5.2. -/
theorem exists_sparse_three_of_pilatte (hP : PilatteEquidistribution) {ε : ℝ} (hε : 0 < ε) :
    ∃ α : ℝ, 1 / 3 < α ∧ α < 1 / 2 ∧ α < 1 / 3 + ε ∧ ∃ P R : Set ℕ, P.Infinite ∧
      (∀ p ∈ P, p.Prime) ∧ Sparse 3 α P R := by
  classical
  obtain ⟨C, hC⟩ := exists_many_triples hP
  obtain ⟨q, hqge, hqp⟩ := Nat.exists_infinite_primes
    (max 103 ⌈Real.exp (14 * (|C| + 10))⌉₊)
  have : Fact q.Prime := ⟨hqp⟩
  have hq103 : 103 ≤ q := le_trans (le_max_left _ _) hqge
  have hq : 4 ≤ q := by omega
  have hqe : Real.exp (14 * (|C| + 10)) ≤ q :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_trans (le_max_right _ _) hqge)
  have hodd : Odd q := hqp.odd_of_ne_two (by omega)
  -- the exponents
  set α : ℝ := 1 / 3 + min (ε / 2) (1 / 100) with hα
  set γ : ℝ := 1 / 3 + min (ε / 4) (1 / 200) with hγ
  have h1 := min_le_left (ε / 2) (1 / 100)
  have h2 := min_le_right (ε / 2) (1 / 100)
  have h3 := min_le_right (ε / 4) (1 / 200)
  have h4 : 0 < min (ε / 2) (1 / 100) := lt_min (by linarith) (by norm_num)
  have h5 : 0 < min (ε / 4) (1 / 200) := lt_min (by linarith) (by norm_num)
  have h6 : min (ε / 4) (1 / 200) < min (ε / 2) (1 / 100) :=
    lt_min ((min_le_left _ _).trans_lt (by linarith)) ((min_le_right _ _).trans_lt (by norm_num))
  have hγ1 : 1 / 3 < γ := by rw [hγ]; linarith
  have hγ2 : γ < 7 / 20 := by rw [hγ]; linarith
  have hγα : γ < α := by rw [hγ, hα]; linarith
  have hα0 : 0 < α := by linarith
  have hmany := ae_manyReps_of_triples hq hq103 hγ1 hγ2 (hC q hq hqe)
  obtain ⟨w, hw1, hw2, hw3⟩ := ((ae_val hq γ).and ((ae_pset_growth hq hq103 hα0 hγα).and hmany)).exists
  have hsid : Sidon (pset w) := sidon_pset hq hq103 hw1
  refine ⟨α, by rw [hα]; linarith, by rw [hα]; linarith, by rw [hα]; linarith,
    pprimes q, pset w, infinite_pprimes hodd (by omega), fun p hp => hp.1, ?_⟩
  refine ⟨fun x hx => Nat.pos_of_ne_zero hx.1, hw2, hsid, ⟨2, fun j hj1 hj3 t => ?_⟩, hw3⟩
  have hfin := finite_tuples_sum j t (pset w)
  rcases (by omega : j = 1 ∨ j = 2) with rfl | rfl
  · refine le_trans ((Set.ncard_le_one hfin).2 fun a ha b hb => ?_) one_le_two
    funext i
    have ha' := ha.2
    have hb' := hb.2
    rw [Fin.sum_univ_one] at ha' hb'
    rw [Subsingleton.elim i 0, ha', hb']
  · by_cases hne : {x : Fin 2 → ℕ | (∀ i, x i ∈ pset w) ∧ ∑ i, x i = t}.Nonempty
    swap
    · rw [Set.not_nonempty_iff_eq_empty.1 hne, Set.ncard_empty]
      omega
    obtain ⟨c, hc⟩ := hne
    refine le_trans (Set.ncard_le_ncard (t := {c, ![c 1, c 0]}) (fun a ha => ?_)
      (Set.toFinite _)) ((Set.ncard_insert_le _ _).trans (by rw [Set.ncard_singleton]))
    have ha' := ha.2
    have hc' := hc.2
    rw [Fin.sum_univ_two] at ha' hc'
    rcases hsid _ (ha.1 0) _ (ha.1 1) _ (hc.1 0) _ (hc.1 1) (by omega) with ⟨e0, e1⟩ | ⟨e0, e1⟩
    · left
      funext i
      fin_cases i <;> assumption
    · right
      rw [Set.mem_singleton_iff]
      funext i
      fin_cases i <;> assumption

end ErdosNathansonSimultaneousOrders
