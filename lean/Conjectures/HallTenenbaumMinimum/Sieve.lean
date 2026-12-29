import Conjectures.HallTenenbaumMinimum.Classes

/-!
# Hall–Tenenbaum minimum: the two-sided grouped sieve

For primes `p ∈ 𝒬`, all at most `z` and larger than `2k`, forbid `ρ p ≤ k` residue classes
modulo `p`. Among the integers of `(u, v]` in `r` given classes modulo `q`, with `q` prime to
`𝒬`, the number avoiding all forbidden classes is
between `W r (v - u) / (2 q) - r z ^ E` and `2 W r (v - u) / q + r z ^ E`, where
`W = ∏ (1 - ρ p / p)` and `E` depends only on `k` (`sieve_two_sided`).

The primes are grouped by `p ^ (2 ^ j) ≤ z < p ^ (2 ^ (j + 1))` as in
`Conjectures.Erdos301Density.Sieve`, and in each group inclusion–exclusion is truncated.
-/

namespace HallTenenbaumMinimum

open Finset
open scoped Classical
open Erdos301Density (grp grp_subset grp_disjoint exists_grp grp_recip_le bon esym bonferroni
  esym_le esym_nonneg sum_powerset_le_eq_bon one_sub_ge_exp zgrp zgrp_spec le_zgrp one_le_zgrp
  four_pow_ge sum_r_div_pow_le sum_exp_err_le)

/-- Expansion of a product of divisor-type sums over an interval, main term and error. -/
theorem linear_count {N : ℕ} (G : Fin N → Finset ℕ)
    (hG : ∀ i j, i ≠ j → Disjoint (G i) (G j)) (hprime : ∀ j, ∀ p ∈ G j, p.Prime)
    {H : ℕ → ℕ → Prop} {ρ : ℕ → ℕ} (hH : ∀ j, ∀ p ∈ G j, Classes (H p) p (ρ p))
    {E : ℕ → Prop} {q r : ℕ} (hE : Classes E q r) (hq : ∀ j, ∀ p ∈ G j, q.Coprime p)
    (T : Fin N → Finset (Finset ℕ)) (hT : ∀ j, ∀ K ∈ T j, K ⊆ G j)
    (c : Fin N → Finset ℕ → ℝ) (hc : ∀ j, ∀ K ∈ T j, |c j K| ≤ 1) {u v : ℕ} (huv : u ≤ v) :
    |∑ n ∈ (Ioc u v).filter E, ∏ j, ∑ K ∈ T j, c j K * ∏ p ∈ K, (if H p n then (1 : ℝ) else 0) -
      (r : ℝ) * (((v : ℝ) - u) / q) * ∏ j, ∑ K ∈ T j, c j K * ∏ p ∈ K, ((ρ p : ℝ) / p)| ≤
    r * ∏ j, ∑ K ∈ T j, ∏ p ∈ K, (ρ p : ℝ) := by
  set F := Fintype.piFinset T with hF
  have hsub : ∀ K ∈ F, ∀ j, K j ⊆ G j := fun K hK j => hT j _ (Fintype.mem_piFinset.1 hK j)
  have hdisj : ∀ K ∈ F, ((univ : Finset (Fin N)) : Set (Fin N)).PairwiseDisjoint K :=
    fun K hK i _ j _ hij =>
      disjoint_of_subset_left (hsub K hK i) (disjoint_of_subset_right (hsub K hK j) (hG i j hij))
  set U : (Fin N → Finset ℕ) → Finset ℕ := fun K => univ.biUnion K with hU
  have hmem : ∀ K ∈ F, ∀ p ∈ U K, ∃ j, p ∈ G j := by
    intro K hK p hp
    simp only [hU, mem_biUnion, mem_univ, true_and] at hp
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, hsub K hK j hj⟩
  have hcount : ∀ K ∈ F, |∑ n ∈ (Ioc u v).filter E, ∏ p ∈ U K, (if H p n then (1 : ℝ) else 0) -
      (r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ U K, ((ρ p : ℝ) / p)| ≤ r * ∏ p ∈ U K, (ρ p : ℝ) := by
    intro K hK
    have h1 : Classes (fun n => ∀ p ∈ U K, H p n) (∏ p ∈ U K, p) (∏ p ∈ U K, ρ p) := by
      apply classes_forall (U K) (q := fun p => p)
      · intro p hp; obtain ⟨j, hj⟩ := hmem K hK p hp; exact hH j p hj
      · intro p hp p' hp' hne
        obtain ⟨j, hj⟩ := hmem K hK p hp
        obtain ⟨j', hj'⟩ := hmem K hK p' hp'
        exact (Nat.coprime_primes (hprime j p hj) (hprime j' p' hj')).2 hne
    have h2 := hE.and h1 (Nat.Coprime.prod_right (fun p hp => by
      obtain ⟨j, hj⟩ := hmem K hK p hp; exact hq j p hj))
    have h3 := h2.count_near huv
    have e1 : ∑ n ∈ (Ioc u v).filter E, ∏ p ∈ U K, (if H p n then (1 : ℝ) else 0) =
        (((Ioc u v).filter (fun n => E n ∧ ∀ p ∈ U K, H p n)).card : ℝ) := by
      simp_rw [prod_boole]
      rw [← filter_filter, card_filter]
      push_cast; rfl
    rw [e1]
    push_cast at h3
    rw [prod_div_distrib]
    have e2 : (r : ℝ) * (((v : ℝ) - u) / q) * ((∏ p ∈ U K, (ρ p : ℝ)) / ∏ p ∈ U K, (p : ℝ)) =
        (r * ∏ p ∈ U K, (ρ p : ℝ)) * (((v : ℝ) - u) / (q * ∏ p ∈ U K, (p : ℝ))) := by
      simp only [div_eq_mul_inv, mul_inv]
      ring
    rw [e2]
    convert h3
  have hexp : ∀ x : ℕ → ℝ, ∏ j, ∑ K ∈ T j, c j K * ∏ p ∈ K, x p =
      ∑ K ∈ F, (∏ j, c j (K j)) * ∏ p ∈ U K, x p := by
    intro x
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro K hK
    rw [prod_mul_distrib, hU, prod_biUnion (hdisj K hK)]
  have hexp' : ∏ j, ∑ K ∈ T j, ∏ p ∈ K, (ρ p : ℝ) = ∑ K ∈ F, ∏ p ∈ U K, (ρ p : ℝ) := by
    rw [prod_univ_sum]
    apply sum_congr rfl
    intro K hK
    rw [hU, prod_biUnion (hdisj K hK)]
  simp_rw [hexp]
  rw [hexp', sum_comm, mul_sum, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun K hK => ?_)
  have hcK : |∏ j, c j (K j)| ≤ 1 := by
    rw [abs_prod]
    exact prod_le_one₀ (fun j _ => abs_nonneg _) (fun j _ => hc j _ (Fintype.mem_piFinset.1 hK j))
  calc _ = |∏ j, c j (K j)| * |∑ n ∈ (Ioc u v).filter E,
        ∏ p ∈ U K, (if H p n then (1 : ℝ) else 0) -
      (r : ℝ) * (((v : ℝ) - u) / q) * ∏ p ∈ U K, ((ρ p : ℝ) / p)| := by
        rw [← abs_mul, mul_sub, mul_sum]; congr 2; ring
    _ ≤ 1 * (r * ∏ p ∈ U K, (ρ p : ℝ)) :=
        mul_le_mul hcK (hcount K hK) (abs_nonneg _) zero_le_one
    _ = _ := one_mul _

/-- If `I j ≤ V j ≤ I j + B j`, replacing the factors one at a time gives a minorant. -/
theorem prod_minorant {α : Type*} [DecidableEq α] (s : Finset α) (V I B : α → ℝ)
    (h : ∀ j ∈ s, 0 ≤ I j ∧ I j ≤ V j ∧ V j ≤ I j + B j) :
    ∏ j ∈ s, V j - ∑ j ∈ s, B j * ∏ i ∈ s.erase j, V i ≤ ∏ j ∈ s, I j := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ih' := ih (fun j hj => h j (mem_insert_of_mem hj))
    obtain ⟨h0, h1, h2⟩ := h a (mem_insert_self _ _)
    have hV : ∀ j ∈ s, 0 ≤ V j := fun j hj =>
      (h j (mem_insert_of_mem hj)).1.trans (h j (mem_insert_of_mem hj)).2.1
    have hB : ∀ j ∈ s, 0 ≤ B j := fun j hj => by
      have := h j (mem_insert_of_mem hj); linarith
    rw [prod_insert ha, prod_insert ha, sum_insert ha, erase_insert ha]
    have e : ∑ j ∈ s, B j * ∏ i ∈ (insert a s).erase j, V i =
        V a * ∑ j ∈ s, B j * ∏ i ∈ s.erase j, V i := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j hj
      have hja : a ≠ j := fun h => ha (h ▸ hj)
      rw [erase_insert_of_ne hja, prod_insert (fun h => ha (mem_of_mem_erase h))]
      ring
    rw [e]
    have hP : 0 ≤ ∏ j ∈ s, V j := prod_nonneg hV
    have hS : 0 ≤ ∑ j ∈ s, B j * ∏ i ∈ s.erase j, V i :=
      sum_nonneg fun j hj => mul_nonneg (hB j hj)
        (prod_nonneg fun i hi => hV i (mem_of_mem_erase hi))
    have hI : 0 ≤ ∏ j ∈ s, I j := prod_nonneg fun j hj => (h j (mem_insert_of_mem hj)).1
    nlinarith [mul_le_mul_of_nonneg_left ih' h0, mul_nonneg (sub_nonneg.2 h1) hS,
      mul_le_mul_of_nonneg_right h2 hP]

/-- The subsets of `G` with at most `R` elements, weighted by `k` per element. -/
theorem sum_small_subsets_le (G : Finset ℕ) (R k : ℕ) {ρ : ℕ → ℕ} (hρ : ∀ p ∈ G, ρ p ≤ k)
    (T : Finset (Finset ℕ)) (hT : ∀ K ∈ T, K ⊆ G ∧ K.card ≤ R) :
    ∑ K ∈ T, ∏ p ∈ K, (ρ p : ℝ) ≤ (1 + (k : ℝ) * G.card) ^ R := by
  have h1 : ∑ K ∈ T, ∏ p ∈ K, (ρ p : ℝ) ≤
      ∑ i ∈ range (R + 1), esym G i (fun _ => (k : ℝ)) := by
    calc ∑ K ∈ T, ∏ p ∈ K, (ρ p : ℝ) ≤ ∑ K ∈ T, ∏ _p ∈ K, (k : ℝ) := by
          apply sum_le_sum
          intro K hK
          apply prod_le_prod₀
          · intro p _; positivity
          · intro p hp; exact_mod_cast hρ p ((hT K hK).1 hp)
      _ ≤ ∑ K ∈ G.powerset.filter (fun K => K.card ≤ R), ∏ _p ∈ K, (k : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro K hK; simp only [mem_filter, mem_powerset]; exact hT K hK
          · intro K _ _; positivity
      _ = _ := by
          rw [← sum_fiberwise_of_maps_to (g := Finset.card) (t := range (R + 1))]
          · apply sum_congr rfl
            intro i hi
            unfold esym
            apply sum_congr _ (fun _ _ => rfl)
            ext K
            simp only [mem_filter, mem_powerset, mem_powersetCard, mem_range] at hi ⊢
            constructor
            · rintro ⟨⟨a, _⟩, c⟩; exact ⟨a, c⟩
            · rintro ⟨a, c⟩; exact ⟨⟨a, by omega⟩, c⟩
          · intro K hK
            simp only [mem_filter, mem_range] at hK ⊢; omega
  refine h1.trans ?_
  rw [add_comm (1 : ℝ), add_pow]
  apply sum_le_sum
  intro i hi
  have h2 := esym_le G (x := fun _ => (k : ℝ)) (fun _ _ => by positivity) i
  rw [sum_const, nsmul_eq_mul] at h2
  have hch : (1 : ℝ) ≤ (R.choose i : ℝ) := by
    exact_mod_cast Nat.choose_pos (by simp only [mem_range] at hi; omega)
  have hf : (1 : ℝ) ≤ (i.factorial : ℝ) := by exact_mod_cast i.factorial_pos
  have hp : (0 : ℝ) ≤ ((k : ℝ) * G.card) ^ i := by positivity
  calc esym G i (fun _ => (k : ℝ)) ≤ ((k : ℝ) * G.card) ^ i / i.factorial := by
        rwa [mul_comm (k : ℝ)]
    _ ≤ ((k : ℝ) * G.card) ^ i := div_le_self hp hf
    _ ≤ _ := by rw [one_pow, mul_one]; exact le_mul_of_one_le_right hp hch

theorem pow_div_factorial_le' {t : ℝ} (ht : 0 ≤ t) (m : ℕ) :
    t ^ m / m.factorial ≤ Real.exp (2 * t) / 2 ^ m := by
  have h1 : (2 * t) ^ m / m.factorial ≤ Real.exp (2 * t) := by
    refine le_trans ?_ (Real.sum_le_exp_of_nonneg (x := 2 * t) (by positivity) (m + 1))
    rw [sum_range_succ]
    have : 0 ≤ ∑ i ∈ range m, (2 * t) ^ i / i.factorial := sum_nonneg fun i _ => by positivity
    linarith
  rw [le_div_iff₀ (by positivity)]
  calc _ = (2 * t) ^ m / m.factorial := by rw [mul_pow]; ring
    _ ≤ _ := h1

/-- One group of the model: the truncated sum, its excess, and the exact avoidance product. -/
theorem group_model (z k j R : ℕ) (hz : 1 ≤ z) (hR : Even R) {S : Finset ℕ} (hS : S ⊆ grp z j)
    {x : ℕ → ℝ} (hx : ∀ p ∈ S, 0 ≤ x p ∧ x p ≤ 1 / 2 ∧ x p ≤ k * (1 / (p : ℝ))) :
    0 < ∏ p ∈ S, (1 - x p) ∧ ∏ p ∈ S, (1 - x p) ≤ bon S R x ∧
    bon S R x ≤ (∏ p ∈ S, (1 - x p)) * Real.exp (Real.exp (16 * k) / 2 ^ (R + 1)) ∧
    0 ≤ esym S (R + 1) x ∧
    esym S (R + 1) x ≤ (∏ p ∈ S, (1 - x p)) * (Real.exp (16 * k) / 2 ^ (R + 1)) := by
  have hsum : ∑ p ∈ S, x p ≤ 4 * k := by
    calc ∑ p ∈ S, x p ≤ ∑ p ∈ S, k * (1 / (p : ℝ)) := sum_le_sum fun p hp => (hx p hp).2.2
      _ ≤ ∑ p ∈ grp z j, k * (1 / (p : ℝ)) :=
          sum_le_sum_of_subset_of_nonneg hS (fun _ _ _ => by positivity)
      _ = k * ∑ p ∈ grp z j, (1 / (p : ℝ)) := by rw [mul_sum]
      _ ≤ k * 4 := by have := grp_recip_le z j hz; gcongr
      _ = _ := by ring
  have hs0 : 0 ≤ ∑ p ∈ S, x p := sum_nonneg fun p hp => (hx p hp).1
  have hv : Real.exp (-(8 * k)) ≤ ∏ p ∈ S, (1 - x p) := by
    calc Real.exp (-(8 * k)) ≤ Real.exp (-2 * ∑ p ∈ S, x p) := by
          apply Real.exp_le_exp.2; linarith
      _ = ∏ p ∈ S, Real.exp (-2 * x p) := by rw [mul_sum, Real.exp_sum]
      _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le)
          (fun p hp => one_sub_ge_exp (hx p hp).1 (hx p hp).2.1)
  have hb := bonferroni S (x := x) (fun p hp => ⟨(hx p hp).1, by linarith [(hx p hp).2.1]⟩) R
  rw [hR.neg_one_pow, one_mul] at hb
  set w := ∏ p ∈ S, (1 - x p)
  have hw : 0 < w := (Real.exp_pos _).trans_le hv
  have he : esym S (R + 1) x ≤ w * (Real.exp (16 * k) / 2 ^ (R + 1)) := by
    have h1 := esym_le S (fun p hp => (hx p hp).1) (R + 1)
    have h2 : (∑ p ∈ S, x p) ^ (R + 1) / (R + 1).factorial ≤
        (4 * k) ^ (R + 1) / (R + 1).factorial := by gcongr
    have h3 := pow_div_factorial_le' (t := 4 * k) (by positivity) (R + 1)
    have h4 : Real.exp (2 * (4 * k)) ≤ w * Real.exp (16 * k) := by
      calc Real.exp (2 * (4 * k)) = Real.exp (-(8 * k)) * Real.exp (16 * k) := by
            rw [← Real.exp_add]; congr 1; ring
        _ ≤ _ := by gcongr
    calc _ ≤ _ := h1.trans (h2.trans h3)
      _ ≤ w * Real.exp (16 * k) / 2 ^ (R + 1) := by gcongr
      _ = _ := by ring
  refine ⟨hw, by linarith [hb.1], ?_, esym_nonneg S _ (fun p hp => (hx p hp).1), he⟩
  have h5 := Real.add_one_le_exp (Real.exp (16 * k) / 2 ^ (R + 1))
  nlinarith [hb.2]

/-- The size of the error of the grouped sieve. -/
theorem error_prod_le (z k A : ℕ) (hz : 2 ≤ z) (G : Fin z → Finset ℕ)
    (hG : ∀ j, G j ⊆ grp z j) (hk : ∀ j, ∀ p ∈ G j, k ≤ p) :
    ∏ j : Fin z, (1 + (k : ℝ) * (G j).card) ^ (2 * (A + (j : ℕ)) + 1) ≤
      (z : ℝ) ^ (8 * A + 12) := by
  have hz' : (1 : ℝ) ≤ z := by exact_mod_cast (by omega : 1 ≤ z)
  have h1 : ∀ j : Fin z, (1 + (k : ℝ) * (G j).card) ^ (2 * (A + (j : ℕ)) + 1) ≤
      (z : ℝ) ^ (2 * ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) + 2 * (1 / 2) ^ (j : ℕ)) := by
    intro j
    set y := zgrp z j
    have hy1 : 1 ≤ y := one_le_zgrp z j (by omega)
    have hyz : y ^ (2 ^ (j : ℕ)) ≤ z := zgrp_spec z j (by omega)
    have hb : 1 + k * (G j).card ≤ y * y := by
      rcases (G j).eq_empty_or_nonempty with h0 | ⟨p, hp⟩
      · rw [h0]; simp only [card_empty, mul_zero, add_zero]; exact Nat.mul_pos hy1 hy1
      · have hky : k ≤ y := (hk j p hp).trans (le_zgrp (hG j hp))
        have hsub : G j ⊆ Icc 2 y := by
          intro q hq
          have h2 := Nat.prime_of_mem_primesLE (grp_subset z j (hG j hq))
          exact mem_Icc.2 ⟨h2.two_le, le_zgrp (hG j hq)⟩
        have hc := card_le_card hsub
        rw [Nat.card_Icc] at hc
        have hc' : (G j).card + 1 ≤ y := by omega
        calc 1 + k * (G j).card ≤ y + y * (G j).card := by gcongr
          _ = y * ((G j).card + 1) := by ring
          _ ≤ y * y := by gcongr
    have hy0 : (0 : ℝ) ≤ y := by positivity
    have hyr : (y : ℝ) ≤ (z : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ)) := by
      calc (y : ℝ) = ((y : ℝ) ^ (2 ^ (j : ℕ))) ^ ((1 : ℝ) / 2 ^ (j : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hy0]
            push_cast
            rw [mul_one_div_cancel (by positivity), Real.rpow_one]
        _ ≤ _ := Real.rpow_le_rpow (by positivity) (by exact_mod_cast hyz) (by positivity)
    have hb' : 1 + (k : ℝ) * (G j).card ≤ ((z : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ))) ^ 2 := by
      calc 1 + (k : ℝ) * (G j).card ≤ (y : ℝ) * y := by exact_mod_cast hb
        _ = (y : ℝ) ^ 2 := by ring
        _ ≤ _ := by gcongr
    calc _ ≤ (((z : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ))) ^ 2) ^ (2 * (A + (j : ℕ)) + 1) := by gcongr
      _ = _ := by
        rw [← pow_mul, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        congr 1
        rw [one_div_pow]
        push_cast
        ring
  calc _ ≤ ∏ j : Fin z, (z : ℝ) ^ (2 * ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) +
        2 * (1 / 2) ^ (j : ℕ)) := prod_le_prod₀ (fun j _ => by positivity) (fun j _ => h1 j)
    _ = (z : ℝ) ^ (∑ j : Fin z, (2 * ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) +
        2 * (1 / 2) ^ (j : ℕ))) := by rw [Real.rpow_sum_of_pos (by linarith)]
    _ ≤ (z : ℝ) ^ ((8 * A + 12 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hz'
        rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        have h2 := sum_r_div_pow_le z A
        have h3 : ∑ j : Fin z, ((1 : ℝ) / 2) ^ (j : ℕ) ≤ 2 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ((1 : ℝ) / 2) ^ j), geom_sum_eq (by norm_num)]
          have : (0 : ℝ) ≤ (1 / 2) ^ z := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        push_cast
        linarith
    _ = _ := Real.rpow_natCast _ _

/-- The two-sided sieve inequality with error exponent `E`: the number of `n ∈ (u, v]` that lie
in `r` given classes modulo `q` and avoid `ρ p ≤ k` classes modulo each prime `p ∈ 𝒬` is
`r (v - u) / q * ∏ (1 - ρ p / p)` up to a factor two and an error of at most `r z ^ E`. -/
def SieveBound (k E : ℕ) : Prop := ∀ z : ℕ, 2 ≤ z → ∀ 𝒬 : Finset ℕ,
    𝒬 ⊆ Nat.primesLE z → (∀ p ∈ 𝒬, 2 * k < p) → ∀ (H : ℕ → ℕ → Prop) (ρ : ℕ → ℕ),
    (∀ p ∈ 𝒬, Classes (H p) p (ρ p) ∧ ρ p ≤ k) → ∀ (B : ℕ → Prop) (q r : ℕ), Classes B q r →
    (∀ p ∈ 𝒬, q.Coprime p) → ∀ u v : ℕ, u ≤ v →
    (r : ℝ) * (((v : ℝ) - u) / q) * (∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p)) / 2 - r * (z : ℝ) ^ E ≤
      (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ∧
    (((Ioc u v).filter (fun n => B n ∧ ∀ p ∈ 𝒬, ¬ H p n)).card : ℝ) ≤
      2 * ((r : ℝ) * (((v : ℝ) - u) / q) * (∏ p ∈ 𝒬, (1 - (ρ p : ℝ) / p))) + r * (z : ℝ) ^ E

/-- **Two-sided sieve.** For every `k` some error exponent works. -/
theorem sieve_two_sided (k : ℕ) : ∃ E : ℕ, SieveBound k E := by
  set A := ⌈4 * Real.exp (16 * k)⌉₊ with hA
  refine ⟨8 * A + 14, fun z hz 𝒬 h𝒬 hlarge H ρ hH B q r hB hq u v huv => ?_⟩
  set s : ℝ := Real.exp (16 * k) / (A + 1) with hs
  have hs0 : 0 ≤ s := by positivity
  have hs4 : s ≤ 1 / 4 := by
    rw [hs, div_le_iff₀ (by positivity)]
    have := Nat.le_ceil (4 * Real.exp (16 * k))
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
  have hexps : Real.exp s ≤ 4 / 3 := by
    have h1 := Real.one_sub_le_exp_neg s
    have h2 : Real.exp s * Real.exp (-s) = 1 := by rw [← Real.exp_add]; simp
    have h3 := Real.exp_pos s
    nlinarith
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
  have hsub : ∑ i, esym (G i) (R i + 1) x * ∏ j ∈ univ.erase i, bon (G j) (R j) x ≤ W / 2 := by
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
      _ ≤ 1 / 4 * (W * (4 / 3)) := by
          have := hσ.trans hs4
          have h0 : 0 ≤ ∑ i, σ i := sum_nonneg fun i _ => hσ0 i
          gcongr
      _ ≤ W / 2 := by linarith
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
        M * (W / 2) + z * (r * (z : ℝ) ^ (8 * A + 12)) := by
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
    have h4 : M * ∏ j, bon (G j) (R j) x ≤ M * (W * (4 / 3)) := by
      have := hbonU univ
      rw [← hWe] at this
      have h5 : W * Real.exp s ≤ W * (4 / 3) := by gcongr
      exact mul_le_mul_of_nonneg_left (this.trans h5) hM
    have h6 : 0 ≤ M * W := mul_nonneg hM hW0
    have h7 : (r * (z : ℝ) ^ (8 * A + 12)) * 1 ≤ (r * (z : ℝ) ^ (8 * A + 12)) * z ^ 2 :=
      mul_le_mul_of_nonneg_left (by nlinarith) hZ
    rw [hze']
    linarith

end HallTenenbaumMinimum
