import Mathlib.Tactic
import Conjectures.Erdos301Density.Bonferroni
import Conjectures.Erdos301Density.Mertens

/-!
# Erdős 301 density: an elementary upper-bound sieve for rough numbers

Primes up to `p` are grouped by `q^(2^j) ≤ p < q^(2^(j+1))`; a truncated Brun sieve with
even truncation level `2(A+j)` in group `j` gives
`#{b ∈ (u,v] : b has no prime factor ≤ p} ≤ (v-u) d_p (1 + K/(A+1)) + p^(4A+4)`.
-/

namespace Erdos301Density

open Finset

/-- `b` has no prime factor `≤ p`. -/
def rough (p b : ℕ) : Prop := ∀ q, q.Prime → q ∣ b → p < q

noncomputable instance (p b : ℕ) : Decidable (rough p b) := Classical.dec _

/-- `d_p = ∏_{q ≤ p} (1 - 1/q)`. -/
noncomputable def dprod (p : ℕ) : ℝ := ∏ q ∈ Nat.primesLE p, (1 - 1 / (q : ℝ))

/-- The `j`-th group of primes. -/
def grp (p j : ℕ) : Finset ℕ :=
  (Nat.primesLE p).filter (fun q => q ^ (2 ^ j) ≤ p ∧ p < q ^ (2 ^ (j + 1)))

theorem grp_subset (p j : ℕ) : grp p j ⊆ Nat.primesLE p := Finset.filter_subset _ _

theorem grp_disjoint (p : ℕ) {i j : ℕ} (hij : i ≠ j) : Disjoint (grp p i) (grp p j) := by
  rw [Finset.disjoint_left]
  intro q hi hj
  simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hi hj
  have hq1 : 1 ≤ q := hi.1.2.one_lt.le
  rcases Nat.lt_or_gt_of_ne hij with h | h
  · have : q ^ (2 ^ (i + 1)) ≤ q ^ (2 ^ j) :=
      Nat.pow_le_pow_right hq1 (Nat.pow_le_pow_right (by norm_num) h)
    omega
  · have : q ^ (2 ^ (j + 1)) ≤ q ^ (2 ^ i) :=
      Nat.pow_le_pow_right hq1 (Nat.pow_le_pow_right (by norm_num) h)
    omega

theorem exists_grp {p q : ℕ} (hq : q ∈ Nat.primesLE p) : ∃ j < p, q ∈ grp p j := by
  classical
  rw [Nat.mem_primesLE] at hq
  have hq2 := hq.2.two_le
  have hp : 2 ≤ p := hq2.trans hq.1
  have hex : ∃ j, p < q ^ (2 ^ (j + 1)) := by
    refine ⟨p, ?_⟩
    calc p < 2 ^ p := Nat.lt_two_pow_self
      _ ≤ 2 ^ (2 ^ (p + 1)) := Nat.pow_le_pow_right (by norm_num)
          (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_right (by norm_num) (by omega)))
      _ ≤ q ^ (2 ^ (p + 1)) := Nat.pow_le_pow_left hq2 _
  refine ⟨Nat.find hex, ?_, ?_⟩
  · have hmin : Nat.find hex ≤ p - 1 := by
      apply Nat.find_min'
      rw [show p - 1 + 1 = p by omega]
      calc p < 2 ^ p := Nat.lt_two_pow_self
        _ ≤ 2 ^ (2 ^ p) := Nat.pow_le_pow_right (by norm_num) Nat.lt_two_pow_self.le
        _ ≤ q ^ (2 ^ p) := Nat.pow_le_pow_left hq2 _
    omega
  · simp only [grp, Finset.mem_filter, Nat.mem_primesLE]
    refine ⟨hq, ?_, Nat.find_spec hex⟩
    rcases h : Nat.find hex with _ | i
    · simpa using hq.1
    · have := Nat.find_min hex (show i < Nat.find hex by omega)
      omega

theorem biUnion_grp (p : ℕ) :
    (Finset.univ : Finset (Fin p)).biUnion (fun j => grp p j) = Nat.primesLE p := by
  ext q
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨j, hj⟩; exact grp_subset p j hj
  · intro hq
    obtain ⟨j, hjp, hj⟩ := exists_grp hq
    exact ⟨⟨j, hjp⟩, hj⟩

theorem pairwiseDisjoint_grp (p : ℕ) :
    ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint (fun j => grp p j) := by
  intro i _ j _ hij
  exact grp_disjoint p (fun h => hij (Fin.ext h))

theorem dprod_eq (p : ℕ) :
    dprod p = ∏ j : Fin p, ∏ q ∈ grp p j, (1 - 1 / (q : ℝ)) := by
  rw [dprod, ← biUnion_grp p, Finset.prod_biUnion (pairwiseDisjoint_grp p)]

/-- The largest `z` with `z^(2^j) ≤ p`. -/
noncomputable def zgrp (p j : ℕ) : ℕ := Nat.findGreatest (fun n => n ^ (2 ^ j) ≤ p) p

theorem zgrp_spec (p j : ℕ) (hp : 1 ≤ p) : zgrp p j ^ (2 ^ j) ≤ p := by
  classical
  unfold zgrp
  exact Nat.findGreatest_spec (P := fun n => n ^ (2 ^ j) ≤ p) hp (by simpa using hp)

theorem le_zgrp {p j q : ℕ} (hq : q ∈ grp p j) : q ≤ zgrp p j := by
  classical
  simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq
  unfold zgrp
  exact Nat.le_findGreatest (P := fun n => n ^ (2 ^ j) ≤ p) hq.1.1 hq.2.1

theorem one_le_zgrp (p j : ℕ) (hp : 1 ≤ p) : 1 ≤ zgrp p j := by
  classical
  unfold zgrp
  exact Nat.le_findGreatest (P := fun n => n ^ (2 ^ j) ≤ p) hp (by simpa using hp)

theorem card_grp_pow_le (p j : ℕ) (hp : 1 ≤ p) : ((grp p j).card + 1) ^ (2 ^ j) ≤ p := by
  have hsub : grp p j ⊆ Finset.Icc 2 (zgrp p j) := by
    intro q hq
    have := le_zgrp hq
    simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq
    simp only [Finset.mem_Icc]
    exact ⟨hq.1.2.two_le, this⟩
  have h1 := Finset.card_le_card hsub
  simp only [Nat.card_Icc] at h1
  have h2 := one_le_zgrp p j hp
  have h3 : (grp p j).card + 1 ≤ zgrp p j := by omega
  exact (Nat.pow_le_pow_left h3 _).trans (zgrp_spec p j hp)

theorem grp_recip_le (p j : ℕ) (hp : 1 ≤ p) : ∑ q ∈ grp p j, (1 / (q : ℝ)) ≤ 4 := by
  by_cases hz : 2 ≤ zgrp p j
  · have hsub : grp p j ⊆ (Nat.primesLE (zgrp p j)).filter (fun q => zgrp p j < q ^ 2) := by
      intro q hq
      have hqz := le_zgrp hq
      have hzs := zgrp_spec p j hp
      simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq ⊢
      refine ⟨⟨hqz, hq.1.2⟩, ?_⟩
      have h1 : zgrp p j ^ (2 ^ j) < (q ^ 2) ^ (2 ^ j) := by
        rw [← pow_mul, show 2 * 2 ^ j = 2 ^ (j + 1) by ring]
        omega
      exact lt_of_pow_lt_pow_left₀ _ (Nat.zero_le _) h1
    calc ∑ q ∈ grp p j, (1 / (q : ℝ))
        ≤ ∑ q ∈ (Nat.primesLE (zgrp p j)).filter (fun q => zgrp p j < q ^ 2), (1 / (q : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 4 := group_sum_le _ hz
  · have : grp p j = ∅ := by
      apply Finset.eq_empty_of_forall_notMem
      intro q hq
      have h1 := le_zgrp hq
      simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq
      have := hq.1.2.two_le
      omega
    rw [this]; simp

theorem one_sub_ge_exp {y : ℝ} (hy0 : 0 ≤ y) (hy : y ≤ 1 / 2) : Real.exp (-2 * y) ≤ 1 - y := by
  have h1 : 1 + 2 * y ≤ Real.exp (2 * y) := by linarith [Real.add_one_le_exp (2 * y)]
  have h2 : Real.exp (-2 * y) = 1 / Real.exp (2 * y) := by
    rw [show -2 * y = -(2 * y) by ring, Real.exp_neg, one_div]
  rw [h2, div_le_iff₀ (Real.exp_pos _)]
  have : 1 ≤ (1 - y) * (1 + 2 * y) := by nlinarith
  have h3 : 0 ≤ 1 - y := by linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 h3]

theorem vgrp_ge (p j : ℕ) (hp : 1 ≤ p) :
    Real.exp (-8) ≤ ∏ q ∈ grp p j, (1 - 1 / (q : ℝ)) := by
  have hq : ∀ q ∈ grp p j, (0 : ℝ) ≤ 1 / q ∧ 1 / (q : ℝ) ≤ 1 / 2 := by
    intro q hq
    simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq
    have : (2 : ℝ) ≤ q := by exact_mod_cast hq.1.2.two_le
    exact ⟨by positivity, by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith⟩
  calc Real.exp (-8) ≤ Real.exp (-2 * ∑ q ∈ grp p j, (1 / (q : ℝ))) := by
        apply Real.exp_le_exp.2
        have := grp_recip_le p j hp
        linarith
    _ = ∏ q ∈ grp p j, Real.exp (-2 * (1 / (q : ℝ))) := by
        rw [Finset.mul_sum, Real.exp_sum]
    _ ≤ ∏ q ∈ grp p j, (1 - 1 / (q : ℝ)) := by
        apply Finset.prod_le_prod₀
        · intro q _; exact (Real.exp_pos _).le
        · intro q hq'; exact one_sub_ge_exp (hq q hq').1 (hq q hq').2

/-! ## The sieve weights -/

/-- The family of subsets of group `j` of size at most `2(A+j)`. -/
def fam (p A j : ℕ) : Finset (Finset ℕ) :=
  (grp p j).powerset.filter (fun K => K.card ≤ 2 * (A + j))

open Classical in
/-- Truncated inclusion–exclusion weight of group `j`. -/
noncomputable def Ufac (p A j b : ℕ) : ℝ :=
  ∑ K ∈ fam p A j, (-1 : ℝ) ^ K.card * (if (∏ q ∈ K, q) ∣ b then 1 else 0)

theorem prod_dvd_iff {K : Finset ℕ} (hK : ∀ q ∈ K, q.Prime) (b : ℕ) :
    (∏ q ∈ K, q) ∣ b ↔ ∀ q ∈ K, q ∣ b := by
  constructor
  · intro h q hq; exact (Finset.dvd_prod_of_mem _ hq).trans h
  · intro h
    exact Finset.prod_primes_dvd b (fun q hq => Nat.prime_iff.1 (hK q hq)) h

theorem Ufac_eq (p A j b : ℕ) :
    Ufac p A j b = ∑ k ∈ Finset.range (2 * (A + j) + 1),
      (-1 : ℝ) ^ k * (((grp p j).filter (· ∣ b)).card.choose k : ℕ) := by
  classical
  set D := (grp p j).filter (· ∣ b)
  have h1 : Ufac p A j b = ∑ K ∈ D.powerset.filter (fun K => K.card ≤ 2 * (A + j)),
      (-1 : ℝ) ^ K.card := by
    unfold Ufac
    simp only [mul_ite, mul_one, mul_zero]
    rw [← Finset.sum_filter]
    apply Finset.sum_congr _ (fun _ _ => rfl)
    ext K
    simp only [fam, Finset.mem_filter, Finset.mem_powerset, D]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      refine ⟨fun q hq => Finset.mem_filter.2 ⟨h1 hq, ?_⟩, h2⟩
      exact (prod_dvd_iff (fun q hq => Nat.prime_of_mem_primesLE (grp_subset p j (h1 hq))) b).1
        h3 q hq
    · rintro ⟨h1, h2⟩
      have hK : K ⊆ grp p j := fun q hq => (Finset.mem_filter.1 (h1 hq)).1
      refine ⟨⟨hK, h2⟩, ?_⟩
      exact (prod_dvd_iff (fun q hq => Nat.prime_of_mem_primesLE (grp_subset p j (hK hq))) b).2
        (fun q hq => (Finset.mem_filter.1 (h1 hq)).2)
  rw [h1]
  have h2 := sum_powerset_le_eq_bon D (2 * (A + j)) (fun _ => (1 : ℝ))
  simp only [Finset.prod_const_one, mul_one] at h2
  rw [h2, bon]
  apply Finset.sum_congr rfl
  intro k _
  congr 1
  simp [esym, Finset.card_powersetCard]

theorem rough_le_prod (p A b : ℕ) :
    (if rough p b then (1 : ℝ) else 0) ≤ ∏ j : Fin p, Ufac p A j b := by
  classical
  have hge : ∀ j : Fin p, (if ((grp p j).filter (· ∣ b)).card = 0 then (1 : ℝ) else 0) ≤
      Ufac p A j b ∧ 0 ≤ Ufac p A j b := by
    intro j
    rw [Ufac_eq]
    exact alt_choose_ge _ _ ⟨A + j, by ring⟩
  split_ifs with hr
  · calc (1 : ℝ) = ∏ _j : Fin p, (1 : ℝ) := by simp
      _ ≤ ∏ j : Fin p, Ufac p A j b := by
          apply Finset.prod_le_prod₀
          · intro j _; norm_num
          · intro j _
            have h := (hge j).1
            have h0 : ((grp p j).filter (· ∣ b)).card = 0 := by
              rw [Finset.card_eq_zero]
              apply Finset.eq_empty_of_forall_notMem
              intro q hq
              simp only [Finset.mem_filter, grp, Nat.mem_primesLE] at hq
              have := hr q hq.1.1.2 hq.2
              omega
            simp only [h0, ↓reduceIte] at h
            exact h
  · exact Finset.prod_nonneg (fun j _ => (hge j).2)


theorem card_Ioc_dvd (u v D : ℕ) (huv : u ≤ v) :
    ((Finset.Ioc u v).filter (D ∣ ·)).card = v / D - u / D := by
  have h1 := Nat.Ioc_filter_dvd_card_eq_div v D
  have h2 := Nat.Ioc_filter_dvd_card_eq_div u D
  rw [← Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le u) huv, Finset.filter_union,
    Finset.card_union_of_disjoint] at h1
  · omega
  · exact Finset.disjoint_filter_filter (Finset.Ioc_disjoint_Ioc_of_le le_rfl)

theorem card_Ioc_dvd_near (u v D : ℕ) (huv : u ≤ v) (hD : 0 < D) :
    |(((Finset.Ioc u v).filter (D ∣ ·)).card : ℝ) - ((v : ℝ) - u) / D| ≤ 1 := by
  rw [card_Ioc_dvd u v D huv]
  have hle : u / D ≤ v / D := Nat.div_le_div_right huv
  rw [Nat.cast_sub hle]
  have hD' : (0 : ℝ) < D := by exact_mod_cast hD
  have a1 : ((v / D : ℕ) : ℝ) ≤ (v : ℝ) / D := Nat.cast_div_le
  have a2 : ((u / D : ℕ) : ℝ) ≤ (u : ℝ) / D := Nat.cast_div_le
  have b1 : (v : ℝ) / D - 1 < ((v / D : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := v) hD
    rw [div_sub_one hD'.ne', div_lt_iff₀ hD']
    have : (v : ℝ) < ((v / D : ℕ) : ℝ) * D + D := by exact_mod_cast this
    linarith
  have b2 : (u : ℝ) / D - 1 < ((u / D : ℕ) : ℝ) := by
    have := Nat.lt_div_mul_add (a := u) hD
    rw [div_sub_one hD'.ne', div_lt_iff₀ hD']
    have : (u : ℝ) < ((u / D : ℕ) : ℝ) * D + D := by exact_mod_cast this
    linarith
  rw [sub_div, abs_le]
  constructor <;> linarith

/-- The elementary sieve inequality. -/
theorem sieve_count (p A u v : ℕ) (huv : u ≤ v) :
    (((Finset.Ioc u v).filter (rough p)).card : ℝ) ≤
      ((v : ℝ) - u) * ∏ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) +
        ∏ j : Fin p, ((fam p A j).card : ℝ) := by
  classical
  set F := Fintype.piFinset (fun j : Fin p => fam p A j) with hF
  -- the divisor attached to a tuple
  have hKsub : ∀ K ∈ F, ∀ j, K j ⊆ grp p j := by
    intro K hK j
    have := (Fintype.mem_piFinset.1 hK) j
    simp only [fam, Finset.mem_filter, Finset.mem_powerset] at this
    exact this.1
  have hdisj : ∀ K ∈ F, ((Finset.univ : Finset (Fin p)) : Set (Fin p)).PairwiseDisjoint K := by
    intro K hK i _ j _ hij
    exact Finset.disjoint_of_subset_left (hKsub K hK i)
      (Finset.disjoint_of_subset_right (hKsub K hK j) (grp_disjoint p (fun h => hij (Fin.ext h))))
  set U : (Fin p → Finset ℕ) → Finset ℕ := fun K => Finset.univ.biUnion K with hU
  have hUprime : ∀ K ∈ F, ∀ q ∈ U K, q.Prime := by
    intro K hK q hq
    simp only [hU, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
    obtain ⟨j, hj⟩ := hq
    exact Nat.prime_of_mem_primesLE (grp_subset p j (hKsub K hK j hj))
  set D : (Fin p → Finset ℕ) → ℕ := fun K => ∏ q ∈ U K, q with hD
  have hDpos : ∀ K ∈ F, 0 < D K := by
    intro K hK
    exact Finset.prod_pos (fun q hq => (hUprime K hK q hq).pos)
  have hind : ∀ K ∈ F, ∀ b, (∏ j : Fin p, (if (∏ q ∈ K j, q) ∣ b then (1 : ℝ) else 0)) =
      if D K ∣ b then 1 else 0 := by
    intro K hK b
    rw [Finset.prod_boole]
    congr 1
    apply propext
    rw [hD, prod_dvd_iff (hUprime K hK) b]
    constructor
    · intro h q hq
      simp only [hU, Finset.mem_biUnion, Finset.mem_univ, true_and] at hq
      obtain ⟨j, hj⟩ := hq
      exact (prod_dvd_iff (fun q hq => hUprime K hK q (by
        simp only [hU, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hq⟩)) b).1
        (h j (Finset.mem_univ _)) q hj
    · intro h j _
      apply (prod_dvd_iff (fun q hq => hUprime K hK q (by
        simp only [hU, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hq⟩)) b).2
      intro q hq
      apply h
      simp only [hU, Finset.mem_biUnion, Finset.mem_univ, true_and]; exact ⟨j, hq⟩
  set w : (Fin p → Finset ℕ) → ℝ := fun K => ∏ j : Fin p, (-1 : ℝ) ^ (K j).card with hw
  have hwabs : ∀ K, |w K| = 1 := by
    intro K
    rw [hw, Finset.abs_prod]
    apply Finset.prod_eq_one
    intro j _
    simp
  -- step 1: expand
  have hexp : ∀ b, ∏ j : Fin p, Ufac p A j b = ∑ K ∈ F, w K * (if D K ∣ b then 1 else 0) := by
    intro b
    unfold Ufac
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro K hK
    rw [Finset.prod_mul_distrib, hind K hK b]
  have h1 : (((Finset.Ioc u v).filter (rough p)).card : ℝ) ≤
      ∑ b ∈ Finset.Ioc u v, ∏ j : Fin p, Ufac p A j b := by
    rw [Finset.card_filter]
    push_cast
    apply Finset.sum_le_sum
    intro b _
    have := rough_le_prod p A b
    convert this
  have h2 : ∑ b ∈ Finset.Ioc u v, ∏ j : Fin p, Ufac p A j b =
      ∑ K ∈ F, w K * (((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) := by
    simp_rw [hexp]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro K _
    rw [← Finset.mul_sum, Finset.card_filter]
    push_cast
    rfl
  have h3 : ∀ K ∈ F, w K * (((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) ≤
      ((v : ℝ) - u) * (w K * (1 / (D K : ℝ))) + 1 := by
    intro K hK
    have hn := card_Ioc_dvd_near u v (D K) huv (hDpos K hK)
    have : w K * (((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) -
        w K * (((v : ℝ) - u) / D K) ≤ 1 := by
      rw [← mul_sub]
      calc _ ≤ |w K * ((((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) - ((v : ℝ) - u) / D K)| :=
            le_abs_self _
        _ = |(((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) - ((v : ℝ) - u) / D K| := by
            rw [abs_mul, hwabs, one_mul]
        _ ≤ 1 := hn
    have e : ((v : ℝ) - u) * (w K * (1 / (D K : ℝ))) = w K * (((v : ℝ) - u) / D K) := by ring
    linarith
  have h4 : ∑ K ∈ F, w K * (1 / (D K : ℝ)) =
      ∏ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) := by
    have : ∀ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) =
        ∑ K ∈ fam p A j, (-1 : ℝ) ^ K.card * ∏ q ∈ K, (1 / (q : ℝ)) := by
      intro j
      rw [← sum_powerset_le_eq_bon]
      rfl
    simp_rw [this]
    rw [Finset.prod_univ_sum]
    apply Finset.sum_congr rfl
    intro K hK
    rw [Finset.prod_mul_distrib, hw, hD]
    congr 1
    rw [Nat.cast_prod, one_div, ← Finset.prod_inv_distrib, hU,
      Finset.prod_biUnion (hdisj K hK)]
    simp only [one_div]
  have h5 : ∑ _K ∈ F, (1 : ℝ) = ∏ j : Fin p, ((fam p A j).card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_one, hF, Fintype.card_piFinset]
    push_cast
    rfl
  calc (((Finset.Ioc u v).filter (rough p)).card : ℝ)
      ≤ ∑ K ∈ F, w K * (((Finset.Ioc u v).filter (D K ∣ ·)).card : ℝ) := h1.trans h2.le
    _ ≤ ∑ K ∈ F, (((v : ℝ) - u) * (w K * (1 / (D K : ℝ))) + 1) := Finset.sum_le_sum h3
    _ = ((v : ℝ) - u) * ∑ K ∈ F, w K * (1 / (D K : ℝ)) + ∑ _K ∈ F, (1 : ℝ) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
    _ = _ := by rw [h4, h5]


/-! ## The main term -/

theorem pow_div_factorial_le (m : ℕ) : (4 : ℝ) ^ m / m.factorial ≤ Real.exp 8 / 2 ^ m := by
  have h1 : (8 : ℝ) ^ m / m.factorial ≤ Real.exp 8 := by
    have := Real.sum_le_exp_of_nonneg (x := 8) (by norm_num) (m + 1)
    refine le_trans ?_ this
    rw [Finset.sum_range_succ]
    have : 0 ≤ ∑ i ∈ Finset.range m, (8 : ℝ) ^ i / i.factorial :=
      Finset.sum_nonneg (fun i _ => by positivity)
    linarith
  have e : (4 : ℝ) ^ m / m.factorial = (8 : ℝ) ^ m / m.factorial / 2 ^ m := by
    rw [show (8 : ℝ) = 4 * 2 by norm_num, mul_pow]; field_simp
  rw [e]
  exact div_le_div_of_nonneg_right h1 (by positivity)

theorem bon_grp_le (p A j : ℕ) (hp : 1 ≤ p) :
    0 ≤ bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) ∧
    bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) ≤
      (∏ q ∈ grp p j, (1 - 1 / (q : ℝ))) *
        Real.exp (Real.exp 16 / 2 ^ (2 * (A + j) + 1)) := by
  have hx : ∀ q ∈ grp p j, (0 : ℝ) ≤ 1 / q ∧ 1 / (q : ℝ) ≤ 1 := by
    intro q hq
    simp only [grp, Finset.mem_filter, Nat.mem_primesLE] at hq
    have : (1 : ℝ) ≤ q := by exact_mod_cast hq.1.2.one_lt.le
    exact ⟨by positivity, by rw [div_le_one (by linarith)]; exact this⟩
  have hb := bonferroni (grp p j) hx (2 * (A + j))
  have hev : ((-1 : ℝ)) ^ (2 * (A + j)) = 1 := by rw [pow_mul]; simp
  rw [hev, one_mul] at hb
  set v := ∏ q ∈ grp p j, (1 - 1 / (q : ℝ))
  have hv := vgrp_ge p j hp
  have he := esym_le (grp p j) (fun q hq => (hx q hq).1) (2 * (A + j) + 1)
  have hs := grp_recip_le p j hp
  have he2 : esym (grp p j) (2 * (A + j) + 1) (fun q => 1 / (q : ℝ)) ≤
      Real.exp 8 / 2 ^ (2 * (A + j) + 1) := by
    refine he.trans (le_trans ?_ (pow_div_factorial_le _))
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply pow_le_pow_left₀ (Finset.sum_nonneg (fun q hq => (hx q hq).1)) hs
  constructor
  · have : 0 ≤ v := (Real.exp_pos _).le.trans hv
    linarith [hb.1]
  · set m := 2 * (A + j) + 1
    have h1 : Real.exp 8 / 2 ^ m ≤ v * (Real.exp 16 / 2 ^ m) := by
      have : Real.exp 16 = Real.exp 8 * Real.exp 8 := by rw [← Real.exp_add]; norm_num
      rw [this]
      have h8 : 1 ≤ v * Real.exp 8 := by
        have := mul_le_mul_of_nonneg_right hv (Real.exp_pos 8).le
        rwa [← Real.exp_add, show (-8 : ℝ) + 8 = 0 by norm_num, Real.exp_zero] at this
      have : 0 ≤ Real.exp 8 / 2 ^ m := by positivity
      calc Real.exp 8 / 2 ^ m = 1 * (Real.exp 8 / 2 ^ m) := by ring
        _ ≤ v * Real.exp 8 * (Real.exp 8 / 2 ^ m) := by gcongr
        _ = _ := by ring
    have h2 : v * (1 + Real.exp 16 / 2 ^ m) ≤ v * Real.exp (Real.exp 16 / 2 ^ m) := by
      have : 0 ≤ v := (Real.exp_pos _).le.trans hv
      apply mul_le_mul_of_nonneg_left _ this
      linarith [Real.add_one_le_exp (Real.exp 16 / 2 ^ m)]
    nlinarith [hb.2]

theorem four_pow_ge (A : ℕ) : (A : ℝ) + 1 ≤ 4 ^ A := by
  induction A with
  | zero => norm_num
  | succ n ih =>
    push_cast
    rw [pow_succ]
    have : (1 : ℝ) ≤ 4 ^ n := one_le_pow₀ (by norm_num)
    nlinarith

theorem sum_exp_err_le (p A : ℕ) :
    ∑ j : Fin p, Real.exp 16 / (2 : ℝ) ^ (2 * (A + (j : ℕ)) + 1) ≤ Real.exp 16 / (A + 1) := by
  have e : ∀ j : ℕ, Real.exp 16 / (2 : ℝ) ^ (2 * (A + j) + 1) =
      Real.exp 16 / (2 * 4 ^ A) * (1 / 4) ^ j := by
    intro j
    have h2 : (2 : ℝ) ^ (2 * (A + j) + 1) = 2 * 4 ^ A * 4 ^ j := by
      rw [show 2 * (A + j) + 1 = 1 + 2 * A + 2 * j by ring, pow_add, pow_add, pow_mul, pow_mul]
      norm_num
    rw [h2, one_div_pow]
    field_simp
  rw [Fin.sum_univ_eq_sum_range (fun j => Real.exp 16 / (2 : ℝ) ^ (2 * (A + j) + 1))]
  simp_rw [e]
  rw [← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have h4 := four_pow_ge A
  have hq : ((1 / 4 : ℝ) ^ p - 1) / (1 / 4 - 1) ≤ 4 / 3 := by
    have : (0 : ℝ) ≤ (1 / 4) ^ p := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hpos : (0 : ℝ) ≤ Real.exp 16 / (2 * 4 ^ A) := by positivity
  calc Real.exp 16 / (2 * 4 ^ A) * (((1 / 4 : ℝ) ^ p - 1) / (1 / 4 - 1))
      ≤ Real.exp 16 / (2 * 4 ^ A) * (4 / 3) := mul_le_mul_of_nonneg_left hq hpos
    _ ≤ Real.exp 16 / 4 ^ A := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
        have : 0 < Real.exp 16 * 4 ^ A := by positivity
        nlinarith
    _ ≤ Real.exp 16 / (A + 1) := by
        apply div_le_div_of_nonneg_left (Real.exp_pos _).le (by positivity) h4

theorem prod_bon_le (p A : ℕ) (hp : 1 ≤ p) :
    0 ≤ ∏ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) ∧
    ∏ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ)) ≤
      dprod p * Real.exp (Real.exp 16 / (A + 1)) := by
  constructor
  · exact Finset.prod_nonneg (fun j _ => (bon_grp_le p A j hp).1)
  · calc ∏ j : Fin p, bon (grp p j) (2 * (A + j)) (fun q => 1 / (q : ℝ))
        ≤ ∏ j : Fin p, ((∏ q ∈ grp p j, (1 - 1 / (q : ℝ))) *
            Real.exp (Real.exp 16 / 2 ^ (2 * (A + (j : ℕ)) + 1))) := by
          apply Finset.prod_le_prod₀
          · intro j _; exact (bon_grp_le p A j hp).1
          · intro j _; exact (bon_grp_le p A j hp).2
      _ = dprod p * Real.exp (∑ j : Fin p, Real.exp 16 / (2 : ℝ) ^ (2 * (A + (j : ℕ)) + 1)) := by
          rw [Finset.prod_mul_distrib, ← dprod_eq, Real.exp_sum]
      _ ≤ dprod p * Real.exp (Real.exp 16 / (A + 1)) := by
          have : 0 ≤ dprod p := by
            unfold dprod
            apply Finset.prod_nonneg
            intro q hq
            have : (1 : ℝ) ≤ q := by exact_mod_cast (Nat.prime_of_mem_primesLE hq).one_lt.le
            rw [sub_nonneg, div_le_one (by linarith)]; exact this
          gcongr
          exact sum_exp_err_le p A

/-! ## The number of terms -/

theorem sum_j_div_pow (n : ℕ) :
    ∑ j ∈ Finset.range n, (j : ℝ) / 2 ^ j + 2 * (n + 1) / 2 ^ n = 2 := by
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    rw [this]
    push_cast
    have h2 : (0 : ℝ) < 2 ^ n := by positivity
    field_simp
    field_simp at ih
    linarith

theorem sum_r_div_pow_le (p A : ℕ) :
    ∑ j : Fin p, (2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ) ≤ 4 * A + 4 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (2 * ((A : ℝ) + j)) / 2 ^ j)]
  have e : ∀ j : ℕ, (2 * ((A : ℝ) + j)) / 2 ^ j = 2 * A * (1 / 2) ^ j + 2 * ((j : ℝ) / 2 ^ j) := by
    intro j; rw [one_div_pow]; field_simp
  simp_rw [e]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, geom_sum_eq (by norm_num)]
  have h1 := sum_j_div_pow p
  have h2 : (0 : ℝ) ≤ 2 * (p + 1) / 2 ^ p := by positivity
  have h3 : ((1 / 2 : ℝ) ^ p - 1) / (1 / 2 - 1) ≤ 2 := by
    have : (0 : ℝ) ≤ (1 / 2) ^ p := by positivity
    rw [div_le_iff_of_neg (by norm_num)]
    linarith
  have hA : (0 : ℝ) ≤ 2 * A := by positivity
  nlinarith [mul_le_mul_of_nonneg_left h3 hA]

theorem prod_card_fam_le (p A : ℕ) (hp : 1 ≤ p) :
    ∏ j : Fin p, ((fam p A j).card : ℝ) ≤ (p : ℝ) ^ (4 * A + 4) := by
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have h1 : ∀ j : Fin p, ((fam p A j).card : ℝ) ≤
      (p : ℝ) ^ ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) := by
    intro j
    have hc := card_powerset_le (grp p j) (2 * (A + j))
    have hc' : ((fam p A j).card : ℝ) ≤ (((grp p j).card : ℝ) + 1) ^ (2 * (A + (j : ℕ))) := by
      unfold fam; exact_mod_cast hc
    have hg := card_grp_pow_le p j hp
    have hg' : (((grp p j).card : ℝ) + 1) ^ (2 ^ (j : ℕ)) ≤ p := by exact_mod_cast hg
    have hb : ((grp p j).card : ℝ) + 1 ≤ (p : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ)) := by
      have h0 : (0 : ℝ) ≤ ((grp p j).card : ℝ) + 1 := by positivity
      calc ((grp p j).card : ℝ) + 1
          = ((((grp p j).card : ℝ) + 1) ^ (2 ^ (j : ℕ))) ^ ((1 : ℝ) / 2 ^ (j : ℕ)) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul h0]
            push_cast
            rw [mul_one_div_cancel (by positivity), Real.rpow_one]
        _ ≤ (p : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ)) :=
            Real.rpow_le_rpow (by positivity) hg' (by positivity)
    calc ((fam p A j).card : ℝ) ≤ (((grp p j).card : ℝ) + 1) ^ (2 * (A + (j : ℕ))) := hc'
      _ ≤ ((p : ℝ) ^ ((1 : ℝ) / 2 ^ (j : ℕ))) ^ (2 * (A + (j : ℕ))) :=
          pow_le_pow_left₀ (by positivity) hb _
      _ = (p : ℝ) ^ ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
          congr 1
          push_cast
          ring
  calc ∏ j : Fin p, ((fam p A j).card : ℝ)
      ≤ ∏ j : Fin p, (p : ℝ) ^ ((2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) :=
        Finset.prod_le_prod₀ (fun j _ => Nat.cast_nonneg _) (fun j _ => h1 j)
    _ = (p : ℝ) ^ (∑ j : Fin p, (2 * ((A : ℝ) + j)) / 2 ^ (j : ℕ)) := by
        rw [Real.rpow_sum_of_pos (by linarith)]
    _ ≤ (p : ℝ) ^ ((4 * A + 4 : ℕ) : ℝ) := by
        apply Real.rpow_le_rpow_of_exponent_le hp'
        push_cast
        exact sum_r_div_pow_le p A
    _ = (p : ℝ) ^ (4 * A + 4) := Real.rpow_natCast _ _

/-- **Upper-bound sieve.** For `p ≥ 1`, `u ≤ v` and any `A`,
`#{b ∈ (u,v] : b has no prime factor ≤ p} ≤ (v-u) d_p exp(e^16/(A+1)) + p^(4A+4)`. -/
theorem sieve_upper (p A u v : ℕ) (hp : 1 ≤ p) (huv : u ≤ v) :
    (((Finset.Ioc u v).filter (rough p)).card : ℝ) ≤
      ((v : ℝ) - u) * (dprod p * Real.exp (Real.exp 16 / (A + 1))) + (p : ℝ) ^ (4 * A + 4) := by
  have h := sieve_count p A u v huv
  have hb := prod_bon_le p A hp
  have hc := prod_card_fam_le p A hp
  have hvu : (0 : ℝ) ≤ (v : ℝ) - u := by
    have : (u : ℝ) ≤ v := by exact_mod_cast huv
    linarith
  nlinarith [mul_le_mul_of_nonneg_left hb.2 hvu]

end Erdos301Density
