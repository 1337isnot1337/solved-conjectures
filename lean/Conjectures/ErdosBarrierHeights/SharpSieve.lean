import Conjectures.HallTenenbaumMinimum.Sieve

/-!
# The grouped sieve with relative error `η`

This is the sieve of `Conjectures.HallTenenbaumMinimum.Sieve` with its constants `1 / 2` and `2`
replaced by `1 - η` and `1 + η`. The grouping of the primes, the count of the truncated expansions
and the model bounds are imported from there. Only the truncation level changes.
-/

namespace ErdosBarrierHeights

open Finset
open scoped Classical
open HallTenenbaumMinimum (Classes linear_count prod_minorant sum_small_subsets_le group_model
  error_prod_le)
open Erdos301Density (grp grp_disjoint exists_grp bon esym bonferroni sum_powerset_le_eq_bon
  sum_exp_err_le)

/-- **The sieve estimate (5).** Impose `r` residue classes modulo `q` and exclude `ρ p ≤ k` classes
modulo each prime `p ∈ 𝒬`, where the primes are at most `z`, larger than `2 k` and prime to `q`. The
count in `(u, v]` is the expected one up to a relative error `η` and an additive error `r z ^ E`,
with `E` depending only on `k` and `η`. -/
theorem sieve_sharp (k : ℕ) {η : ℝ} (hη : 0 < η) (hη1 : η ≤ 1) : ∃ E : ℕ, ∀ z : ℕ, 2 ≤ z →
    ∀ 𝒬 : Finset ℕ, 𝒬 ⊆ Nat.primesLE z → (∀ p ∈ 𝒬, 2 * k < p) → ∀ (H : ℕ → ℕ → Prop) (ρ : ℕ → ℕ),
    (∀ p ∈ 𝒬, Classes (H p) p (ρ p) ∧ ρ p ≤ k) → ∀ (B : ℕ → Prop) (q r : ℕ), Classes B q r →
    (∀ p ∈ 𝒬, q.Coprime p) → ∀ u v : ℕ, u ≤ v →
    (1 - η) * ((r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p)) - r * (z : ℝ) ^ E ≤
      (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ∧
    (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ≤
      (1 + η) * ((r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p)) +
        r * (z : ℝ) ^ E := by
  set A := ⌈4 / η * Real.exp (16 * k)⌉₊ with hA
  refine ⟨8 * A + 14, fun z hz 𝒬 h𝒬 hlarge H ρ hH B q r hB hq u v huv => ?_⟩
  set s : ℝ := Real.exp (16 * k) / (A + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs4 : s ≤ η / 4 := by
    rw [hs, div_le_iff₀ (by positivity)]
    have h1 := Nat.le_ceil (4 / η * Real.exp (16 * k))
    have h2 : Real.exp (16 * k) = η / 4 * (4 / η * Real.exp (16 * k)) := by field_simp
    rw [h2]
    gcongr
    linarith
  -- groups
  set G : Fin z → Finset ℕ := fun j => 𝒬.filter (· ∈ grp z j) with hG
  have hGsub : ∀ j, G j ⊆ grp z j := fun j p hp => (mem_filter.1 hp).2
  have hGP : ∀ j, G j ⊆ 𝒬 := fun j => filter_subset _ _
  have hGd : ∀ i j, i ≠ j → Disjoint (G i) (G j) := fun i j hij =>
    disjoint_of_subset_left (hGsub i) (disjoint_of_subset_right (hGsub j)
      (grp_disjoint z (fun h => hij (Fin.ext h))))
  have hGu : (univ : Finset (Fin z)).biUnion G = 𝒬 := by
    ext p
    simp only [mem_biUnion, mem_univ, true_and]
    constructor
    · rintro ⟨j, hj⟩; exact hGP j hj
    · intro hp
      obtain ⟨j, hjz, hj⟩ := exists_grp (h𝒬 hp)
      exact ⟨⟨j, hjz⟩, mem_filter.2 ⟨hp, hj⟩⟩
  have hprod : ∀ f : ℕ → ℝ, ∏ p ∈ 𝒬, f p = ∏ j, ∏ p ∈ G j, f p := by
    intro f
    conv_lhs => rw [← hGu]
    exact prod_biUnion (fun i _ j _ hij => hGd i j hij)
  have hprime : ∀ j, ∀ p ∈ G j, p.Prime := fun j p hp =>
    Nat.prime_of_mem_primesLE (h𝒬 (hGP j hp))
  set R : Fin z → ℕ := fun j => 2 * (A + (j : ℕ)) with hR
  have hRe : ∀ j, Even (R j) := fun j => ⟨A + j, by simp only [hR]; ring⟩
  -- the two expansions
  set T : Fin z → Finset (Finset ℕ) := fun j => (G j).powerset.filter (fun K => K.card ≤ R j)
  set c : Fin z → Finset ℕ → ℝ := fun _ K => (-1) ^ K.card
  have hTb : ∀ (x : ℕ → ℝ) j, ∑ K ∈ T j, c j K * ∏ p ∈ K, x p = bon (G j) (R j) x :=
    fun x j => sum_powerset_le_eq_bon (G j) (R j) x
  have hTm : ∀ j, ∀ K ∈ T j, K ⊆ G j ∧ K.card ≤ R j + 1 := by
    intro j K hK
    simp only [T, mem_filter, mem_powerset] at hK
    exact ⟨hK.1, by omega⟩
  set T' : Fin z → Fin z → Finset (Finset ℕ) := fun i =>
    Function.update T i ((G i).powersetCard (R i + 1))
  set c' : Fin z → Fin z → Finset ℕ → ℝ := fun i => Function.update c i (fun _ => 1)
  have hTb' : ∀ (x : ℕ → ℝ) i, ∏ j, ∑ K ∈ T' i j, c' i j K * ∏ p ∈ K, x p =
      esym (G i) (R i + 1) x * ∏ j ∈ univ.erase i, bon (G j) (R j) x := by
    intro x i
    rw [← mul_prod_erase univ _ (mem_univ i)]
    congr 1
    · simp only [T', c', Function.update_self, one_mul]; rfl
    · apply prod_congr rfl
      intro j hj
      simp only [T', c', Function.update_of_ne (ne_of_mem_erase hj)]
      exact hTb x j
  have hTm' : ∀ i j, ∀ K ∈ T' i j, K ⊆ G j ∧ K.card ≤ R j + 1 := by
    intro i j K hK
    by_cases hij : j = i
    · subst hij
      simp only [T', Function.update_self, mem_powersetCard] at hK
      exact ⟨hK.1, hK.2.le⟩
    · simp only [T', Function.update_of_ne hij] at hK
      exact hTm j K hK
  have herr : ∀ T₀ : Fin z → Finset (Finset ℕ),
      (∀ j, ∀ K ∈ T₀ j, K ⊆ G j ∧ K.card ≤ R j + 1) →
      ∏ j, ∑ K ∈ T₀ j, ∏ p ∈ K, (ρ p : ℝ) ≤ (z : ℝ) ^ (8 * A + 12) := by
    intro T₀ h0
    refine le_trans (prod_le_prod₀ (fun j _ => sum_nonneg fun K _ => by positivity)
      (fun j _ => sum_small_subsets_le (G j) (R j + 1) k
        (fun p hp => (hH p (hGP j hp)).2) (T₀ j) (h0 j))) ?_
    exact error_prod_le z k A hz G hGsub (fun j p hp => by have := hlarge p (hGP j hp); omega)
  -- names for the three products
  set M : ℝ := (r : ℝ) * (((v : ℝ) - u) / q)
  have hM : 0 ≤ M := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    have : 0 ≤ (v : ℝ) - u := by linarith
    positivity
  set x : ℕ → ℝ := fun p => (ρ p : ℝ) / p with hx
  set w : ℕ → ℕ → ℝ := fun n p => if H p n then (1 : ℝ) else 0
  have hw01 : ∀ n p, 0 ≤ w n p ∧ w n p ≤ 1 := by
    intro n p; simp only [w]; split_ifs <;> norm_num
  have hxp : ∀ j, ∀ p ∈ G j, 0 ≤ x p ∧ x p ≤ 1 / 2 ∧ x p ≤ k * (1 / (p : ℝ)) := by
    intro j p hp
    have h1 := (hH p (hGP j hp)).2
    have h2 := hlarge p (hGP j hp)
    have h1' : (ρ p : ℝ) ≤ k := by exact_mod_cast h1
    have h2' : (2 : ℝ) * k < p := by exact_mod_cast h2
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hprime j p hp).pos
    refine ⟨by positivity, ?_, ?_⟩
    · simp only [hx]; rw [div_le_iff₀ hp0]; linarith
    · simp only [hx]; rw [mul_one_div]; gcongr
  have hlin : ∀ (T₀ : Fin z → Finset (Finset ℕ)) (c₀ : Fin z → Finset ℕ → ℝ),
      (∀ j, ∀ K ∈ T₀ j, K ⊆ G j ∧ K.card ≤ R j + 1) → (∀ j, ∀ K ∈ T₀ j, |c₀ j K| ≤ 1) →
      |∑ n ∈ (Ioc u v).filter B, ∏ j, ∑ K ∈ T₀ j, c₀ j K * ∏ p ∈ K, w n p -
        M * ∏ j, ∑ K ∈ T₀ j, c₀ j K * ∏ p ∈ K, x p| ≤ r * (z : ℝ) ^ (8 * A + 12) := by
    intro T₀ c₀ h0 h1
    refine (linear_count G hGd hprime (fun j p hp => (hH p (hGP j hp)).1) hB
      (fun j p hp => hq p (hGP j hp)) T₀ (fun j K hK => (h0 j K hK).1) c₀ h1 huv).trans ?_
    exact mul_le_mul_of_nonneg_left (herr T₀ h0) (by positivity)
  have hV := hlin T c hTm (fun j K _ => by simp [c])
  have hV' := fun i => hlin (T' i) (c' i) (hTm' i) (fun j K _ => by
    by_cases hij : j = i
    · subst hij; simp [c']
    · simp [c', Function.update_of_ne hij, c])
  simp_rw [hTb] at hV
  simp_rw [hTb'] at hV'
  -- pointwise inequalities
  have hind : ∀ n, (if ∀ p ∈ 𝒬, ¬ H p n then (1 : ℝ) else 0) = ∏ j, ∏ p ∈ G j, (1 - w n p) := by
    intro n
    rw [← hprod (fun p => 1 - w n p)]
    have : ∀ p, 1 - w n p = if ¬ H p n then (1 : ℝ) else 0 := by
      intro p; simp only [w]; split_ifs <;> simp
    simp_rw [this, prod_boole]
  have hpt : ∀ n, ∀ j ∈ (univ : Finset (Fin z)), 0 ≤ ∏ p ∈ G j, (1 - w n p) ∧
      ∏ p ∈ G j, (1 - w n p) ≤ bon (G j) (R j) (w n) ∧
      bon (G j) (R j) (w n) ≤ ∏ p ∈ G j, (1 - w n p) + esym (G j) (R j + 1) (w n) := by
    intro n j _
    have hb := bonferroni (G j) (x := w n) (fun p _ => hw01 n p) (R j)
    rw [(hRe j).neg_one_pow, one_mul] at hb
    exact ⟨prod_nonneg fun p _ => by linarith [(hw01 n p).2], by linarith [hb.1],
      by linarith [hb.2]⟩
  have hcard : (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) =
      ∑ n ∈ (Ioc u v).filter B, ∏ j, ∏ p ∈ G j, (1 - w n p) := by
    simp_rw [← hind]
    rw [← filter_filter, card_filter]
    push_cast; rfl
  -- the model
  have hmod := fun j : Fin z => group_model z k j (R j) (by omega) (hRe j) (hGsub j) (hxp j)
  set W : ℝ := ∏ p ∈ 𝒬, (1 - x p) with hW
  have hWe : W = ∏ j, ∏ p ∈ G j, (1 - x p) := hprod _
  have hW0 : 0 ≤ W := by rw [hWe]; exact prod_nonneg fun j _ => (hmod j).1.le
  set σ : Fin z → ℝ := fun j => Real.exp (16 * k) / 2 ^ (R j + 1)
  have hσ0 : ∀ j, 0 ≤ σ j := fun j => by positivity
  have hσ : ∑ j, σ j ≤ s := by
    have h1 := sum_exp_err_le z A
    have e1 : ∑ j : Fin z, Real.exp 16 / (2 : ℝ) ^ (2 * (A + (j : ℕ)) + 1) =
        Real.exp 16 * ∑ j : Fin z, 1 / (2 : ℝ) ^ (2 * (A + (j : ℕ)) + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ j, σ j = Real.exp (16 * k) *
        ∑ j : Fin z, 1 / (2 : ℝ) ^ (2 * (A + (j : ℕ)) + 1) := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by simp only [σ, hR]; ring
    rw [e1, div_eq_mul_one_div] at h1
    have h2 := le_of_mul_le_mul_left h1 (Real.exp_pos _)
    rw [e2, hs, div_eq_mul_one_div]
    exact mul_le_mul_of_nonneg_left h2 (Real.exp_pos _).le
  have hexps : Real.exp s ≤ 1 + η / 2 := by
    have h1 := Real.one_sub_le_exp_neg s
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos s
    have h4 : Real.exp s * (1 - η / 4) ≤ 1 := by
      rw [← h2]; gcongr; linarith
    have h5 : 1 ≤ (1 + η / 2) * (1 - η / 4) := by nlinarith
    exact le_of_mul_le_mul_right (h4.trans h5) (by linarith)
  have hbonU : ∀ S : Finset (Fin z), ∏ j ∈ S, bon (G j) (R j) x ≤
      (∏ j ∈ S, ∏ p ∈ G j, (1 - x p)) * Real.exp s := by
    intro S
    calc _ ≤ ∏ j ∈ S, ((∏ p ∈ G j, (1 - x p)) * Real.exp (σ j)) :=
          prod_le_prod₀ (fun j _ => (hmod j).1.le.trans (hmod j).2.1) (fun j _ => (hmod j).2.2.1)
      _ = (∏ j ∈ S, ∏ p ∈ G j, (1 - x p)) * Real.exp (∑ j ∈ S, σ j) := by
          rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := by
          have h0 : 0 ≤ ∏ j ∈ S, ∏ p ∈ G j, (1 - x p) := prod_nonneg fun j _ => (hmod j).1.le
          have h1 : ∑ j ∈ S, σ j ≤ s :=
            (sum_le_sum_of_subset_of_nonneg (subset_univ S) (fun j _ _ => hσ0 j)).trans hσ
          gcongr
  have hbonL : W ≤ ∏ j, bon (G j) (R j) x := by
    rw [hWe]; exact prod_le_prod₀ (fun j _ => (hmod j).1.le) (fun j _ => (hmod j).2.1)
  have hsub : ∑ i, esym (G i) (R i + 1) x * ∏ j ∈ univ.erase i, bon (G j) (R j) x ≤ η * W := by
    calc _ ≤ ∑ i, σ i * (W * Real.exp s) := by
          apply sum_le_sum
          intro i _
          have h1 := hbonU (univ.erase i)
          have h2 : 0 ≤ ∏ j ∈ univ.erase i, bon (G j) (R j) x :=
            prod_nonneg fun j _ => (hmod j).1.le.trans (hmod j).2.1
          calc _ ≤ ((∏ p ∈ G i, (1 - x p)) * σ i) *
                ((∏ j ∈ univ.erase i, ∏ p ∈ G j, (1 - x p)) * Real.exp s) :=
                mul_le_mul (hmod i).2.2.2.2 h1 h2 (mul_nonneg (hmod i).1.le (hσ0 i))
            _ = σ i * (((∏ p ∈ G i, (1 - x p)) *
                  ∏ j ∈ univ.erase i, ∏ p ∈ G j, (1 - x p)) * Real.exp s) := by ring
            _ = _ := by rw [mul_prod_erase univ (fun j => ∏ p ∈ G j, (1 - x p)) (mem_univ i), ← hWe]
      _ = (∑ i, σ i) * (W * Real.exp s) := by rw [sum_mul]
      _ ≤ η / 4 * (W * (1 + η / 2)) := by
          have := hσ.trans hs4
          have h0 : 0 ≤ ∑ i, σ i := sum_nonneg fun i _ => hσ0 i
          gcongr
      _ ≤ η * W := by nlinarith [mul_nonneg hη.le hW0]
  have hz1 : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hze : (z : ℝ) ^ (8 * A + 14) = (z : ℝ) ^ (8 * A + 12) * z ^ 2 := by rw [← pow_add]
  have hZ : (0 : ℝ) ≤ r * (z : ℝ) ^ (8 * A + 12) := by positivity
  have hze' : (r : ℝ) * (z : ℝ) ^ (8 * A + 14) = (r * (z : ℝ) ^ (8 * A + 12)) * z ^ 2 := by
    rw [hze]; ring
  rw [hcard]
  constructor
  · have h1 : ∑ n ∈ (Ioc u v).filter B, (∏ j, bon (G j) (R j) (w n) -
        ∑ i, esym (G i) (R i + 1) (w n) * ∏ j ∈ univ.erase i, bon (G j) (R j) (w n)) ≤
        ∑ n ∈ (Ioc u v).filter B, ∏ j, ∏ p ∈ G j, (1 - w n p) :=
      sum_le_sum fun n _ => prod_minorant univ _ _ _ (hpt n)
    rw [sum_sub_distrib, sum_comm] at h1
    have h2 : ∑ i, ∑ n ∈ (Ioc u v).filter B, esym (G i) (R i + 1) (w n) *
        ∏ j ∈ univ.erase i, bon (G j) (R j) (w n) ≤
        M * (η * W) + z * (r * (z : ℝ) ^ (8 * A + 12)) := by
      calc _ ≤ ∑ i, (M * (esym (G i) (R i + 1) x * ∏ j ∈ univ.erase i, bon (G j) (R j) x) +
            r * (z : ℝ) ^ (8 * A + 12)) :=
            sum_le_sum fun i _ => by linarith [(abs_le.1 (hV' i)).2]
        _ = M * (∑ i, esym (G i) (R i + 1) x * ∏ j ∈ univ.erase i, bon (G j) (R j) x) +
            z * (r * (z : ℝ) ^ (8 * A + 12)) := by
            rw [sum_add_distrib, ← mul_sum, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        _ ≤ _ := by gcongr
    have h3 := (abs_le.1 hV).1
    have h4 : M * W ≤ M * ∏ j, bon (G j) (R j) x := by gcongr
    have h5 : (z + 1) * (r * (z : ℝ) ^ (8 * A + 12)) ≤ (r * (z : ℝ) ^ (8 * A + 12)) * z ^ 2 := by
      rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (by nlinarith) hZ
    rw [hze']
    linarith
  · have h1 : ∑ n ∈ (Ioc u v).filter B, ∏ j, ∏ p ∈ G j, (1 - w n p) ≤
        ∑ n ∈ (Ioc u v).filter B, ∏ j, bon (G j) (R j) (w n) :=
      sum_le_sum fun n _ => prod_le_prod₀ (fun j hj => (hpt n j hj).1) (fun j hj => (hpt n j hj).2.1)
    have h3 := (abs_le.1 hV).2
    have h4 : M * ∏ j, bon (G j) (R j) x ≤ M * (W * (1 + η / 2)) := by
      have := hbonU univ
      rw [← hWe] at this
      have h5 : W * Real.exp s ≤ W * (1 + η / 2) := by gcongr
      exact mul_le_mul_of_nonneg_left (this.trans h5) hM
    have h6 : 0 ≤ η * (M * W) := mul_nonneg hη.le (mul_nonneg hM hW0)
    have h7 : (r * (z : ℝ) ^ (8 * A + 12)) * 1 ≤ (r * (z : ℝ) ^ (8 * A + 12)) * z ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hZ
    rw [hze']
    linarith


end ErdosBarrierHeights
