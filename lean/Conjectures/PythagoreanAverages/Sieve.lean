import Conjectures.PythagoreanAverages.Divisibility
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Nat.Squarefree

/-!
# Pythagorean averages: domination by the small-prime model

For every complete label pattern whose primes with a nonzero label have product at most `R`,
the number of points of the square with this pattern is at most four times the prediction of
the independent model.  The proof is the square-weight sieve of the written argument.
-/

namespace PythagoreanAverages

open Finset

/-! ## Random subsets with independent inclusion -/

theorem subset_weight_sum (S : Finset ℕ) (h : ℕ → ℝ) :
    ∑ e ∈ S.powerset, (∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p) = 1 := by
  rw [← prod_add]; simp

theorem subset_weight_mem (S : Finset ℕ) (h : ℕ → ℝ) {r : ℕ} (hr : r ∈ S) :
    ∑ e ∈ S.powerset, ((∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p)) * (if r ∈ e then 1 else 0) =
      h r := by
  have h1 : ∀ e ∈ S.powerset, ((∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p)) *
      (if r ∈ e then 1 else 0) =
      (∏ p ∈ e, h p) * ∏ p ∈ S \ e, (if p = r then 0 else 1 - h p) := by
    intro e he
    split_ifs with hre
    · rw [mul_one]; congr 1
      refine prod_congr rfl fun p hp => ?_
      rw [ite_eq_right]; rintro rfl; exact (mem_sdiff.mp hp).2 hre
    · rw [mul_zero, prod_eq_zero (i := r) (mem_sdiff.mpr ⟨hr, hre⟩) (by simp), mul_zero]
  rw [sum_congr rfl h1, ← prod_add, ← mul_prod_erase S _ hr]
  simp only [ite_true, add_zero]
  rw [prod_eq_one, mul_one]
  intro p hp
  rw [ite_eq_right (ne_of_mem_erase hp)]; ring

theorem subset_weight_nonneg (S : Finset ℕ) (h : ℕ → ℝ) (h0 : ∀ p ∈ S, 0 ≤ h p)
    (h1 : ∀ p ∈ S, h p ≤ 1) {e : Finset ℕ} (he : e ∈ S.powerset) :
    0 ≤ (∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p) :=
  mul_nonneg (prod_nonneg fun p hp => h0 p (mem_powerset.mp he hp))
    (prod_nonneg fun p hp => sub_nonneg.mpr (h1 p (mem_sdiff.mp hp).1))

/-- Markov's inequality for the product of the chosen primes. -/
theorem subset_weight_markov (S : Finset ℕ) (h : ℕ → ℝ) (h0 : ∀ p ∈ S, 0 ≤ h p)
    (h1 : ∀ p ∈ S, h p ≤ 1) (hS : ∀ p ∈ S, 0 < p) {R : ℕ} (hR : 2 ≤ R) :
    Real.log R * ∑ e ∈ S.powerset.filter (fun e => R < ∏ p ∈ e, p),
      (∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p) ≤ ∑ p ∈ S, h p * Real.log p := by
  have hlog : ∀ p ∈ S, 0 ≤ Real.log p := fun p _ => Real.log_natCast_nonneg p
  calc _ ≤ ∑ e ∈ S.powerset, ((∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p)) *
        ∑ p ∈ e, Real.log p := by
        rw [mul_sum]
        refine (sum_le_sum fun e he => ?_).trans
          (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun e he _ => ?_)
        · obtain ⟨he, hlt⟩ := mem_filter.mp he
          rw [mul_comm]
          refine mul_le_mul_of_nonneg_left ?_ (subset_weight_nonneg S h h0 h1 he)
          have hpos : ∀ p ∈ e, (p : ℝ) ≠ 0 := fun p hp => by
            exact_mod_cast (hS p (mem_powerset.mp he hp)).ne'
          rw [← Real.log_prod hpos]
          refine Real.log_le_log (by positivity) ?_
          rw [← Nat.cast_prod]; exact_mod_cast hlt.le
        · exact mul_nonneg (subset_weight_nonneg S h h0 h1 he)
            (sum_nonneg fun p hp => hlog p (mem_powerset.mp he hp))
    _ = ∑ e ∈ S.powerset, ∑ p ∈ S, (((∏ p ∈ e, h p) * ∏ p ∈ S \ e, (1 - h p)) *
        (if p ∈ e then 1 else 0)) * Real.log p := by
        refine sum_congr rfl fun e he => ?_
        simp only [mul_assoc, ← mul_sum]
        congr 2
        simp only [ite_mul, one_mul, zero_mul, sum_ite_mem]
        rw [inter_eq_right.mpr (mem_powerset.mp he)]
    _ = ∑ p ∈ S, h p * Real.log p := by
        rw [sum_comm]
        refine sum_congr rfl fun p hp => ?_
        rw [← sum_mul, subset_weight_mem S h hp]

/-! ## The sieve -/

/-- The model probability of a nonzero label. -/
noncomputable def nz (q : Fin 3 → Quad) (p : ℕ) : ℝ := 1 - freq q p 0

theorem nz_nonneg (q : Fin 3 → Quad) {p : ℕ} (hp : 0 < p) : 0 ≤ nz q p := by
  have h := sum_freq q hp
  rw [Fin.sum_univ_succ] at h
  have : 0 ≤ ∑ i : Fin 3, freq q p i.succ := sum_nonneg fun i _ => freq_nonneg _ _ _
  unfold nz; linarith

theorem nz_le {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ} (hp : p.Prime)
    (hp7 : 7 ≤ p) : nz q p ≤ 12 / p := by
  have h := sum_freq q hp.pos
  rw [Fin.sum_univ_succ] at h
  have h1 := sum_le_sum fun (i : Fin 3) (_ : i ∈ univ) => freq_le hq hp hp7 i
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at h1
  have e : ((3 : ℕ) : ℝ) * (4 / p) = 12 / p := by push_cast; ring
  rw [e] at h1
  unfold nz; linarith

theorem nz_le_half {q : Fin 3 → Quad} (hq : Function.Injective q) {p : ℕ} (hp : p.Prime)
    (hp29 : 29 ≤ p) : nz q p ≤ 1 / 2 := by
  refine (nz_le hq hp (by omega)).trans ?_
  have : (29 : ℝ) ≤ p := by exact_mod_cast hp29
  rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith

/-- The centred weight at one prime, as a function of the label. -/
noncomputable def sieveY (q : Fin 3 → Quad) (p : ℕ) (j : Fin 4) : ℝ :=
  if j = 0 then nz q p / (1 - nz q p) else -1

theorem sieveY_mean {q : Fin 3 → Quad} {p : ℕ} (hp : 0 < p) (h : nz q p ≤ 1 / 2) :
    resAvg p (fun x => sieveY q p (label q p x)) = 0 := by
  rw [resAvg_label, Fin.sum_univ_succ]
  have h1 := sum_freq q hp
  rw [Fin.sum_univ_succ] at h1
  have h2 : ∀ i : Fin 3, freq q p i.succ * sieveY q p i.succ = - freq q p i.succ := fun i => by
    simp [sieveY]
  simp only [h2, sum_neg_distrib]
  have h3 : ∑ i : Fin 3, freq q p i.succ = nz q p := by unfold nz; linarith
  have h4 : freq q p 0 = 1 - nz q p := by unfold nz; ring
  have h5 : 1 - nz q p ≠ 0 := by linarith
  rw [h3, h4, sieveY, ite_eq_left rfl]; field_simp; ring

theorem sieveY_sq_mean {q : Fin 3 → Quad} {p : ℕ} (hp : 0 < p) (h : nz q p ≤ 1 / 2) :
    resAvg p (fun x => sieveY q p (label q p x) * sieveY q p (label q p x)) =
      nz q p / (1 - nz q p) := by
  rw [resAvg_label q p fun j => sieveY q p j * sieveY q p j, Fin.sum_univ_succ]
  have h1 := sum_freq q hp
  rw [Fin.sum_univ_succ] at h1
  have h2 : ∀ i : Fin 3, freq q p i.succ * (sieveY q p i.succ * sieveY q p i.succ) =
      freq q p i.succ := fun i => by simp [sieveY]
  simp only [h2]
  have h3 : ∑ i : Fin 3, freq q p i.succ = nz q p := by unfold nz; linarith
  have h4 : freq q p 0 = 1 - nz q p := by unfold nz; ring
  have h5 : 1 - nz q p ≠ 0 := by linarith
  rw [h3, h4, sieveY, ite_eq_left rfl]; field_simp; ring

theorem abs_sieveY_le {q : Fin 3 → Quad} {p : ℕ} (hp : 0 < p) (h : nz q p ≤ 1 / 2) (j : Fin 4) :
    |sieveY q p j| ≤ 1 := by
  have h0 := nz_nonneg q hp
  unfold sieveY
  split_ifs
  · rw [abs_of_nonneg (div_nonneg h0 (by linarith)), div_le_one (by linarith)]; linarith
  · simp

theorem resAvg_le_one {p : ℕ} (hp : 0 < p) {φ : ℕ × ℕ → ℝ} (h : ∀ x, φ x ≤ 1) :
    resAvg p φ ≤ 1 := by
  unfold resAvg
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  rw [div_le_one (by positivity)]
  refine (sum_le_sum fun x _ => h x).trans ?_
  simp [sq]

/-- The subsets of primes with product at most `R` number at most `R`. -/
theorem card_small_products (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (R : ℕ) :
    (S.powerset.filter fun e => ∏ p ∈ e, p ≤ R).card ≤ R := by
  have h1 : ∀ e ∈ S.powerset.filter (fun e => ∏ p ∈ e, p ≤ R), ∏ p ∈ e, p ∈ Icc 1 R := by
    intro e he
    obtain ⟨he, hR⟩ := mem_filter.mp he
    exact mem_Icc.mpr ⟨prod_pos fun p hp => (hS p (mem_powerset.mp he hp)).pos, hR⟩
  have h2 : Set.InjOn (fun e : Finset ℕ => ∏ p ∈ e, p)
      (S.powerset.filter fun e => ∏ p ∈ e, p ≤ R) := by
    intro e he f hf hef
    have he' := (mem_filter.mp (mem_coe.mp he)).1
    have hf' := (mem_filter.mp (mem_coe.mp hf)).1
    have e1 := Nat.primeFactors_prod fun p hp => hS p (mem_powerset.mp he' hp)
    have e2 := Nat.primeFactors_prod fun p hp => hS p (mem_powerset.mp hf' hp)
    rw [← e1, ← e2]; exact congrArg Nat.primeFactors hef
  simpa using card_le_card_of_injOn _ h1 h2

theorem prod_union_le (A C : Finset ℕ) (h : ∀ p ∈ A ∪ C, 0 < p) :
    ∏ p ∈ A ∪ C, p ≤ (∏ p ∈ A, p) * ∏ p ∈ C, p := by
  rw [← prod_union_inter]
  exact Nat.le_mul_of_pos_right _
    (prod_pos fun p hp => h p (mem_union_left _ (mem_inter.mp hp).1))

/-- **Domination of complete patterns.**  Let `S` be a finite set of primes `p ≥ 29` for which
the model expectation of the logarithm of the product of the primes with a nonzero label is at
most `log R / 2`, and let `3 R⁵ ≤ N`.  Every complete label pattern `z` on `S` whose primes with a
nonzero label have product at most `R` occurs on the square `[1, N]²` with probability at most
four times its probability in the independent model. -/
theorem pattern_domination {q : Fin 3 → Quad} (hq : Function.Injective q) {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) (hS29 : ∀ p ∈ S, 29 ≤ p) {R N : ℕ} (hR : 2 ≤ R) (hRN : 3 * R ^ 5 ≤ N)
    (hsmall : ∑ p ∈ S, nz q p * Real.log p ≤ Real.log R / 2) (z : ℕ → Fin 4)
    (hz : ∏ p ∈ S.filter (fun p => z p ≠ 0), p ≤ R) :
    cnt (box N) (fun x => ∀ p ∈ S, label q p x = z p) ≤
      4 * (N : ℝ) ^ 2 * ∏ p ∈ S, freq q p (z p) := by
  classical
  set D := S.filter (fun p => z p ≠ 0) with hD
  set S0 := S \ D with hS0
  have hDS : D ⊆ S := filter_subset _ _
  have hS0S : S0 ⊆ S := sdiff_subset
  have hS0z : ∀ p ∈ S0, z p = 0 := by
    intro p hp
    by_contra h
    exact (mem_sdiff.mp hp).2 (mem_filter.mpr ⟨(mem_sdiff.mp hp).1, h⟩)
  have hhalf : ∀ p ∈ S, nz q p ≤ 1 / 2 := fun p hp => nz_le_half hq (hS p hp) (hS29 p hp)
  have hnn : ∀ p ∈ S, 0 ≤ nz q p := fun p hp => nz_nonneg q (hS p hp).pos
  set g : ℕ → ℝ := fun p => nz q p / (1 - nz q p) with hg
  have hg0 : ∀ p ∈ S, 0 ≤ g p := fun p hp => div_nonneg (hnn p hp) (by linarith [hhalf p hp])
  set E := S0.powerset.filter (fun e => ∏ p ∈ e, p ≤ R) with hE
  have hEs : ∀ e ∈ E, e ⊆ S0 := fun e he => mem_powerset.mp (mem_filter.mp he).1
  have hER : ∀ e ∈ E, ∏ p ∈ e, p ≤ R := fun e he => (mem_filter.mp he).2
  set WW : ℕ × ℕ → ℝ := fun x => ∑ e ∈ E, ∏ p ∈ e, sieveY q p (label q p x) with hWW
  set L : ℝ := ∑ e ∈ E, ∏ p ∈ e, g p with hL
  set b : ℝ := ∏ p ∈ D, freq q p (z p) with hb
  have hb0 : 0 ≤ b := prod_nonneg fun p _ => freq_nonneg _ _ _
  have hN0 : (0 : ℝ) < N := by
    have : 0 < N := lt_of_lt_of_le (by positivity) hRN
    exact_mod_cast this
  have hL1 : 1 ≤ L := by
    have he : (∅ : Finset ℕ) ∈ E := mem_filter.mpr ⟨empty_mem_powerset _, by simp; omega⟩
    have := single_le_sum (f := fun e => ∏ p ∈ e, g p)
      (fun e he => prod_nonneg fun p hp => hg0 p (hS0S (hEs e he hp))) he
    simpa using this
  set ind : ℕ × ℕ → ℝ := fun x => ∏ p ∈ D, if label q p x = z p then 1 else 0 with hind
  have hind0 : ∀ x, 0 ≤ ind x := fun x => prod_nonneg fun p _ => by split_ifs <;> norm_num
  -- lower bound for the weighted sum
  have hlow : cnt (box N) (fun x => ∀ p ∈ S, label q p x = z p) * L ^ 2 ≤
      ∑ x ∈ box N, ind x * WW x ^ 2 := by
    unfold cnt
    rw [← nsmul_eq_mul, ← sum_const]
    refine (sum_le_sum (g := fun x => ind x * WW x ^ 2) fun x hx => ?_).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun x _ _ =>
        mul_nonneg (hind0 x) (sq_nonneg _))
    have hx' := (mem_filter.mp hx).2
    have h1 : ind x = 1 := prod_eq_one fun p hp => by rw [ite_eq_left (hx' p (hDS hp))]
    have h2 : WW x = L := by
      refine sum_congr rfl fun e he => prod_congr rfl fun p hp => ?_
      have hp0 := hEs e he hp
      rw [hx' p (hS0S hp0), hS0z p hp0, sieveY, ite_eq_left rfl]
    simp only [h1, h2, one_mul, le_refl]
  -- the individual terms of the expansion
  have hterm : ∀ e ∈ E, ∀ f ∈ E, ∑ x ∈ box N, ind x * ((∏ p ∈ e, sieveY q p (label q p x)) *
      ∏ p ∈ f, sieveY q p (label q p x)) ≤
      (N : ℝ) ^ 2 * (b * if e = f then ∏ p ∈ e, g p else 0) + 3 * (R : ℝ) ^ 3 * N * b := by
    intro e he f hf
    set T := D ∪ (e ∪ f) with hT
    have hTS : T ⊆ S := union_subset hDS (union_subset ((hEs e he).trans hS0S)
      ((hEs f hf).trans hS0S))
    have hdisj : Disjoint D (e ∪ f) := by
      refine disjoint_left.mpr fun p hp hp' => ?_
      have : p ∈ S0 := by
        rcases mem_union.mp hp' with h | h
        · exact hEs e he h
        · exact hEs f hf h
      exact (mem_sdiff.mp this).2 hp
    set G : ℕ → Fin 4 → ℝ := fun p j => if p ∈ D then (if j = z p then 1 else 0)
      else (if p ∈ e then sieveY q p j else 1) * (if p ∈ f then sieveY q p j else 1) with hG
    have hprod : ∀ x, ind x * ((∏ p ∈ e, sieveY q p (label q p x)) *
        ∏ p ∈ f, sieveY q p (label q p x)) = ∏ p ∈ T, G p (label q p x) := by
      intro x
      rw [hT, prod_union hdisj]
      congr 1
      · exact prod_congr rfl fun p hp => by simp only [hG, ite_eq_left hp]
      · have h1 : ∏ p ∈ e ∪ f, G p (label q p x) = (∏ p ∈ e ∪ f,
            if p ∈ e then sieveY q p (label q p x) else 1) *
            ∏ p ∈ e ∪ f, if p ∈ f then sieveY q p (label q p x) else 1 := by
          rw [← prod_mul_distrib]
          refine prod_congr rfl fun p hp => ?_
          have : p ∉ D := fun h => disjoint_left.mp hdisj h hp
          simp only [hG, ite_eq_right this]
        rw [h1, prod_ite_mem, prod_ite_mem, inter_eq_right.mpr subset_union_left,
          inter_eq_right.mpr subset_union_right]
    have hTpos : ∀ p ∈ T, 0 < p := fun p hp => (hS p (hTS hp)).pos
    have hQ : ∏ p ∈ T, p ≤ R ^ 3 := by
      have h1 := prod_union_le D (e ∪ f) hTpos
      have h2 := prod_union_le e f fun p hp => hTpos p (mem_union_right _ hp)
      calc ∏ p ∈ T, p ≤ (∏ p ∈ D, p) * ((∏ p ∈ e, p) * ∏ p ∈ f, p) :=
            h1.trans (Nat.mul_le_mul_left _ h2)
        _ ≤ R * (R * R) := Nat.mul_le_mul hz (Nat.mul_le_mul (hER e he) (hER f hf))
        _ = R ^ 3 := by ring
    have hR3 : R ^ 3 ≤ N := by
      have : R ^ 3 ≤ R ^ 5 := Nat.pow_le_pow_right (by omega) (by norm_num)
      omega
    have happ := box_prod_approx N T (fun p hp => hS p (hTS hp)) (hQ.trans hR3)
      (fun p x => G p (label q p x)) (fun p _ => per_label q p (G p))
    have hmain : ∏ p ∈ T, resAvg p (fun x => G p (label q p x)) =
        b * if e = f then ∏ p ∈ e, g p else 0 := by
      rw [hT, prod_union hdisj]
      congr 1
      · refine prod_congr rfl fun p hp => ?_
        simp only [hG, ite_eq_left hp]; rfl
      · have hGp : ∀ p ∈ e ∪ f, p ∉ D := fun p hp h => disjoint_left.mp hdisj h hp
        split_ifs with hef
        · subst hef
          rw [union_self]
          refine prod_congr rfl fun p hp => ?_
          have hpS := hTS (mem_union_right _ (mem_union_left _ hp))
          simp only [hG, ite_eq_right (hGp p (mem_union_left _ hp)), ite_eq_left hp]
          exact sieveY_sq_mean (hS p hpS).pos (hhalf p hpS)
        · obtain ⟨p, hp⟩ : ∃ p, ¬ (p ∈ e ↔ p ∈ f) := by
            by_contra! h; exact hef (Finset.ext h)
          have hpu : p ∈ e ∪ f := by rw [mem_union]; tauto
          have hpS := hTS (mem_union_right _ hpu)
          refine prod_eq_zero hpu ?_
          by_cases hpe : p ∈ e
          · have hpf : p ∉ f := by tauto
            simp only [hG, ite_eq_right (hGp p hpu), ite_eq_left hpe, ite_eq_right hpf, mul_one]
            exact sieveY_mean (hS p hpS).pos (hhalf p hpS)
          · have hpf : p ∈ f := by tauto
            simp only [hG, ite_eq_right (hGp p hpu), ite_eq_right hpe, ite_eq_left hpf, one_mul]
            exact sieveY_mean (hS p hpS).pos (hhalf p hpS)
    have habs : ∏ p ∈ T, resAvg p (fun x => |G p (label q p x)|) ≤ b := by
      rw [hT, prod_union hdisj]
      have h1 : ∏ p ∈ D, resAvg p (fun x => |G p (label q p x)|) = b := by
        refine prod_congr rfl fun p hp => ?_
        simp only [hG, ite_eq_left hp, freq]
        congr 1; funext x; split_ifs <;> simp
      rw [h1]
      refine mul_le_of_le_one_right hb0 (prod_le_one₀
        (fun p _ => resAvg_nonneg _ fun x => abs_nonneg _) fun p hp => ?_)
      have hpS := hTS (mem_union_right _ hp)
      refine resAvg_le_one (hS p hpS).pos fun x => ?_
      have hpD : p ∉ D := fun h => disjoint_left.mp hdisj h hp
      simp only [hG, ite_eq_right hpD, abs_mul]
      have hy := abs_sieveY_le (hS p hpS).pos (hhalf p hpS) (label q p x)
      refine (mul_le_mul (b := 1) (d := 1) ?_ ?_ (abs_nonneg _) zero_le_one).trans_eq
        (one_mul 1) <;> split_ifs <;> simp [hy]
    simp only [hprod]
    rw [hmain] at happ
    have h1 := (abs_le.mp happ).2
    have h2 : 3 * ((∏ p ∈ T, p : ℕ) : ℝ) * N *
        ∏ p ∈ T, resAvg p (fun x => |G p (label q p x)|) ≤ 3 * (R : ℝ) ^ 3 * N * b := by
      have : ((∏ p ∈ T, p : ℕ) : ℝ) ≤ (R : ℝ) ^ 3 := by exact_mod_cast hQ
      have h3 : 0 ≤ ∏ p ∈ T, resAvg p (fun x => |G p (label q p x)|) :=
        prod_nonneg fun p _ => resAvg_nonneg _ fun x => abs_nonneg _
      gcongr
    linarith
  -- upper bound for the weighted sum
  have hup : ∑ x ∈ box N, ind x * WW x ^ 2 ≤ 2 * (N : ℝ) ^ 2 * b * L := by
    have h1 : ∑ x ∈ box N, ind x * WW x ^ 2 = ∑ e ∈ E, ∑ f ∈ E, ∑ x ∈ box N,
        ind x * ((∏ p ∈ e, sieveY q p (label q p x)) * ∏ p ∈ f, sieveY q p (label q p x)) := by
      have h0 : ∀ x, ind x * WW x ^ 2 = ∑ e ∈ E, ∑ f ∈ E, ind x *
          ((∏ p ∈ e, sieveY q p (label q p x)) * ∏ p ∈ f, sieveY q p (label q p x)) := by
        intro x
        rw [hWW, sq, sum_mul_sum, mul_sum]
        exact sum_congr rfl fun e _ => mul_sum _ _ _
      rw [sum_congr rfl fun x _ => h0 x, sum_comm]
      exact sum_congr rfl fun e _ => sum_comm
    rw [h1]
    refine (sum_le_sum fun e he => sum_le_sum fun f hf => hterm e he f hf).trans ?_
    simp only [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]
    have h2 : ∑ e ∈ E, ∑ f ∈ E, (if e = f then ∏ p ∈ e, g p else 0) = L :=
      sum_congr rfl fun e he => by simp [he]
    rw [h2]
    have h3 : (E.card : ℝ) ≤ R := by
      exact_mod_cast card_small_products S0 (fun p hp => hS p (hS0S hp)) R
    have h4 : (3 : ℝ) * (R : ℝ) ^ 5 ≤ N := by exact_mod_cast hRN
    have h5 : (E.card : ℝ) * (E.card * (3 * (R : ℝ) ^ 3 * N * b)) ≤
        R * (R * (3 * (R : ℝ) ^ 3 * N * b)) := by gcongr
    have h6 : (R : ℝ) * (R * (3 * (R : ℝ) ^ 3 * N * b)) = (3 * (R : ℝ) ^ 5) * (N * b) := by ring
    have h7 : (3 * (R : ℝ) ^ 5) * (N * b) ≤ N * (N * b) := by gcongr
    have h8 : (N : ℝ) * (N * b) ≤ N * (N * b) * L := le_mul_of_one_le_right (by positivity) hL1
    nlinarith
  -- the normalising sum is large
  have hLlow : 1 / 2 ≤ L * ∏ p ∈ S0, (1 - nz q p) := by
    have h1 : L * ∏ p ∈ S0, (1 - nz q p) =
        ∑ e ∈ E, (∏ p ∈ e, nz q p) * ∏ p ∈ S0 \ e, (1 - nz q p) := by
      rw [hL, sum_mul]
      refine sum_congr rfl fun e he => ?_
      rw [← prod_sdiff (hEs e he), mul_comm (∏ p ∈ S0 \ e, _), ← mul_assoc, ← prod_mul_distrib]
      congr 1
      refine prod_congr rfl fun p hp => ?_
      have : 1 - nz q p ≠ 0 := by linarith [hhalf p (hS0S (hEs e he hp))]
      simp only [hg]; field_simp
    have h2 := subset_weight_sum S0 (nz q)
    rw [← sum_filter_add_sum_filter_not _ (fun e => ∏ p ∈ e, p ≤ R)] at h2
    have h3 := subset_weight_markov S0 (nz q) (fun p hp => hnn p (hS0S hp))
      (fun p hp => by linarith [hhalf p (hS0S hp)]) (fun p hp => (hS p (hS0S hp)).pos) hR
    have h4 : ∑ p ∈ S0, nz q p * Real.log p ≤ Real.log R / 2 :=
      (sum_le_sum_of_subset_of_nonneg hS0S fun p hp _ =>
        mul_nonneg (hnn p hp) (Real.log_natCast_nonneg p)).trans hsmall
    have hlogR : 0 < Real.log R := Real.log_pos (by exact_mod_cast hR)
    simp only [not_le] at h2
    have h5 := h3.trans h4
    have h6 : ∑ e ∈ S0.powerset.filter (fun e => R < ∏ p ∈ e, p),
        (∏ p ∈ e, nz q p) * ∏ p ∈ S0 \ e, (1 - nz q p) ≤ 1 / 2 := by
      by_contra! h
      nlinarith
    rw [h1]; linarith
  -- conclusion
  have hfin : ∏ p ∈ S, freq q p (z p) = b * ∏ p ∈ S0, (1 - nz q p) := by
    rw [← prod_sdiff hDS, mul_comm]
    congr 1
    refine prod_congr rfl fun p hp => ?_
    rw [hS0z p hp]; unfold nz; ring
  have hcnt := cnt_nonneg (box N) (fun x => ∀ p ∈ S, label q p x = z p)
  set P := ∏ p ∈ S0, (1 - nz q p)
  set c := cnt (box N) (fun x => ∀ p ∈ S, label q p x = z p)
  have hLpos : 0 < L := by linarith
  have h1 : c * L ≤ 2 * (N : ℝ) ^ 2 * b := by
    have := hlow.trans hup
    have h2 : (c * L) * L ≤ (2 * (N : ℝ) ^ 2 * b) * L := by nlinarith
    exact le_of_mul_le_mul_right h2 hLpos
  rw [hfin]
  have h2 : c ≤ c * (2 * (L * P)) := le_mul_of_one_le_right hcnt (by linarith)
  have hP0 : 0 ≤ P := prod_nonneg fun p hp => by linarith [hhalf p (hS0S hp)]
  have h3 : c * L * P ≤ 2 * (N : ℝ) ^ 2 * b * P := by gcongr
  nlinarith

end PythagoreanAverages
