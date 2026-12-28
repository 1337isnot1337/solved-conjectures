import Conjectures.ErdosAdjacentGcdPermutations.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.NumberTheory.EulerProduct.Basic
import Mathlib.NumberTheory.SmoothNumbers
import Mathlib.Data.Nat.Periodic
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Algebra.Order.Floor.Semifield

/-!
# Cost densities of partitions that are invariant under scaling

Fix a level `j`.  Every positive integer is `r * s` with `s` smooth (all prime factors at most
`j`) and `r` rough (no prime factor at most `j`).  For a partition whose blocks are the `r`-multiples
of blocks of smooth numbers, the cost through `u` divided by `u` has an explicit limit.
-/

namespace ErdosAdjacentGcdPermutations

open Finset Filter Topology

/-- The primes up to `j`. -/
def primesTo (j : ℕ) : Finset ℕ := (range (j + 1)).filter Nat.Prime

/-- `s` is positive and has no prime factor greater than `j`. -/
def Smooth (j s : ℕ) : Prop := 0 < s ∧ ∀ p, p.Prime → p ∣ s → p ≤ j

/-- `r` is positive and has no prime factor at most `j`. -/
def Rough (j r : ℕ) : Prop := 0 < r ∧ ∀ p, p.Prime → p ≤ j → ¬ p ∣ r

/-- The proportion of integers without prime factors up to `j`. -/
noncomputable def delta (j : ℕ) : ℝ := ∏ p ∈ primesTo j, (1 - 1 / (p : ℝ))

lemma mem_primesTo {j p : ℕ} : p ∈ primesTo j ↔ p ≤ j ∧ p.Prime := by
  simp [primesTo]

/-- The smooth part of `n` at level `j`. -/
def sp (j n : ℕ) : ℕ := ∏ p ∈ primesTo j, p ^ n.factorization p

/-- The rough part of `n` at level `j`. -/
def rp (j n : ℕ) : ℕ := n / sp j n

lemma sp_smooth (j n : ℕ) : Smooth j (sp j n) := by
  refine ⟨Finset.prod_pos fun p hp => pow_pos (mem_primesTo.1 hp).2.pos _, fun p hp hd => ?_⟩
  obtain ⟨q, hq, hd⟩ := (hp.prime.dvd_finsetProd_iff _).1 hd
  have := (Nat.prime_dvd_prime_iff_eq hp (mem_primesTo.1 hq).2).1 (hp.dvd_of_dvd_pow hd)
  exact this ▸ (mem_primesTo.1 hq).1

lemma sp_dvd (j n : ℕ) : sp j n ∣ n := by
  refine Finset.prod_dvd_of_isRelPrime (fun p hp q hq hpq => ?_) fun p _ => Nat.ordProj_dvd n p
  rw [Function.onFun, ← Nat.coprime_iff_isRelPrime]
  exact Nat.Coprime.pow _ _
    ((Nat.coprime_primes (mem_primesTo.1 hp).2 (mem_primesTo.1 hq).2).2 hpq)

lemma rp_mul_sp (j n : ℕ) : rp j n * sp j n = n := Nat.div_mul_cancel (sp_dvd j n)

lemma rp_rough (j : ℕ) {n : ℕ} (hn : 0 < n) : Rough j (rp j n) := by
  refine ⟨Nat.div_pos (Nat.le_of_dvd hn (sp_dvd j n)) (sp_smooth j n).1, fun p hp hpj hd => ?_⟩
  have h1 : p ^ n.factorization p ∣ sp j n :=
    Finset.dvd_prod_of_mem (fun p => p ^ n.factorization p) (mem_primesTo.2 ⟨hpj, hp⟩)
  have h2 : p * p ^ n.factorization p ∣ n := by
    have := mul_dvd_mul hd h1
    rwa [rp_mul_sp] at this
  rw [← pow_succ'] at h2
  exact Nat.pow_succ_factorization_not_dvd hn.ne' hp h2

lemma Rough.coprime {j r s : ℕ} (hr : Rough j r) (hs : Smooth j s) : Nat.Coprime r s :=
  Nat.coprime_of_dvd fun p hp h1 h2 => hr.2 p hp (hs.2 p hp h2) h1

lemma sp_mul {j r s : ℕ} (hr : Rough j r) (hs : Smooth j s) : sp j (r * s) = s := by
  have hn : 0 < r * s := Nat.mul_pos hr.1 hs.1
  have h := rp_mul_sp j (r * s)
  refine Nat.dvd_antisymm ?_ ?_
  · exact (hr.coprime (sp_smooth j _)).symm.dvd_of_dvd_mul_left (sp_dvd j _)
  · refine ((rp_rough j hn).coprime hs).symm.dvd_of_dvd_mul_left ?_
    rw [h]
    exact Dvd.intro_left _ rfl

lemma rp_mul {j r s : ℕ} (hr : Rough j r) (hs : Smooth j s) : rp j (r * s) = r := by
  rw [rp, sp_mul hr hs, Nat.mul_div_cancel _ hs.1]

lemma Rough.mul {j r r' : ℕ} (h : Rough j r) (h' : Rough j r') : Rough j (r * r') :=
  ⟨Nat.mul_pos h.1 h'.1, fun p hp hpj hd => (hp.dvd_mul.1 hd).elim (h.2 p hp hpj) (h'.2 p hp hpj)⟩

lemma Smooth.mul {j s s' : ℕ} (h : Smooth j s) (h' : Smooth j s') : Smooth j (s * s') :=
  ⟨Nat.mul_pos h.1 h'.1, fun p hp hd => (hp.dvd_mul.1 hd).elim (h.2 p hp) (h'.2 p hp)⟩

lemma Smooth.mono {j j' s : ℕ} (hj : j ≤ j') (h : Smooth j s) : Smooth j' s :=
  ⟨h.1, fun p hp hd => (h.2 p hp hd).trans hj⟩

lemma Rough.mono {j j' r : ℕ} (hj : j ≤ j') (h : Rough j' r) : Rough j r :=
  ⟨h.1, fun p hp hpj => h.2 p hp (hpj.trans hj)⟩

lemma rp_rough_mul {j r n : ℕ} (hr : Rough j r) (hn : 0 < n) : rp j (r * n) = r * rp j n := by
  conv_lhs => rw [← rp_mul_sp j n, ← mul_assoc]
  exact rp_mul (hr.mul (rp_rough j hn)) (sp_smooth j n)

lemma sp_rough_mul {j r n : ℕ} (hr : Rough j r) (hn : 0 < n) : sp j (r * n) = sp j n := by
  conv_lhs => rw [← rp_mul_sp j n, ← mul_assoc]
  exact sp_mul (hr.mul (rp_rough j hn)) (sp_smooth j n)

lemma rp_mul_smooth {j n s : ℕ} (hn : 0 < n) (hs : Smooth j s) : rp j (n * s) = rp j n := by
  conv_lhs => rw [← rp_mul_sp j n, mul_assoc]
  exact rp_mul (rp_rough j hn) ((sp_smooth j n).mul hs)

/-- The rough part at a higher level only depends on the rough part at a lower level. -/
lemma rp_rp {j j' n : ℕ} (hj : j ≤ j') (hn : 0 < n) : rp j' (rp j n) = rp j' n := by
  conv_rhs => rw [← rp_mul_sp j n]
  exact (rp_mul_smooth (rp_rough j hn).1 ((sp_smooth j n).mono hj)).symm

lemma rp_le (j n : ℕ) : rp j n ≤ n := Nat.div_le_self _ _

lemma rp_anti {j j' n : ℕ} (hj : j ≤ j') (hn : 0 < n) : rp j' n ≤ rp j n := by
  rw [← rp_rp hj hn]
  exact rp_le _ _

lemma delta_pos (j : ℕ) : 0 < delta j := by
  refine Finset.prod_pos fun p hp => ?_
  have h : (1 : ℝ) < p := by exact_mod_cast (mem_primesTo.1 hp).2.one_lt
  have := (div_lt_one (by linarith)).2 h
  linarith

/-- The reciprocals of the smooth numbers sum to `1 / delta j`. -/
lemma hasSum_smooth (j : ℕ) :
    HasSum (Set.indicator {s | Smooth j s} fun s : ℕ => 1 / (s : ℝ)) (1 / delta j) := by
  let f : ℕ →* ℝ :=
    { toFun := fun n => ((n : ℝ))⁻¹
      map_one' := by simp
      map_mul' := fun m n => by push_cast; rw [mul_inv] }
  have h := (EulerProduct.summable_and_hasSum_smoothNumbers_prod_primesBelow_geometric
    (f := f) (fun {p} hp => by
      have : (1 : ℝ) < p := by exact_mod_cast hp.one_lt
      simpa [f] using inv_lt_one_of_one_lt₀ this) (j + 1)).2
  have hset : (Nat.smoothNumbers (j + 1)) = {s | Smooth j s} := by
    ext s
    rw [Nat.mem_smoothNumbers']
    constructor
    · intro h
      refine ⟨Nat.pos_of_ne_zero ?_, fun p hp hd => Nat.lt_succ_iff.1 (h p hp hd)⟩
      rintro rfl
      obtain ⟨p, hp, hp'⟩ := Nat.exists_infinite_primes (j + 1)
      exact absurd (h p hp' (dvd_zero _)) (by omega)
    · exact fun h p hp hd => Nat.lt_succ_iff.2 (h.2 p hp hd)
  have h2 : ∏ p ∈ (j + 1).primesBelow, (1 - f p)⁻¹ = 1 / delta j := by
    rw [Finset.prod_inv_distrib, one_div]
    simp only [one_div, f, delta, MonoidHom.coe_mk, OneHom.coe_mk]
    rfl
  rw [h2, hset] at h
  have h3 := (hasSum_subtype_iff_indicator (f := fun s : ℕ => f s)).1 h
  simpa [f, one_div] using h3

/-! ### Counting rough numbers -/

/-- `p` has density `κ` among the rough numbers, with a bounded error. -/
def Dens (j : ℕ) (p : ℕ → Prop) (κ : ℝ) : Prop := by
  classical
  exact ∃ K : ℝ, ∀ x : ℕ, |(#((Icc 1 x).filter fun r => Rough j r ∧ p r) : ℝ) - κ * x| ≤ K

lemma dens_periodic {p : ℕ → Prop} [DecidablePred p] {m : ℕ} (hm : 0 < m)
    (hp : Function.Periodic p m) :
    ∃ K : ℝ, ∀ x : ℕ, |(#((Icc 1 x).filter p) : ℝ) - (Nat.count p m : ℝ) / m * x| ≤ K := by
  have hle : Nat.count p m ≤ m := Nat.count_le _
  have h1 : ∀ k, #((Ico 1 (1 + k * m)).filter p) = k * Nat.count p m := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      have h2 := Nat.filter_Ico_card_eq_of_periodic (1 + k * m) m p hp
      have h3 : 1 + (k + 1) * m = 1 + k * m + m := by ring
      rw [h3, ← Finset.Ico_union_Ico_eq_Ico (b := 1 + k * m) (by omega) (by omega),
        filter_union, card_union_of_disjoint, ih, h2]
      · ring
      · exact disjoint_filter_filter (Ico_disjoint_Ico_consecutive _ _ _)
  refine ⟨m, fun x => ?_⟩
  set k := x / m
  have hk : k * m ≤ x := Nat.div_mul_le_self x m
  have hk' : x < k * m + m := by
    have := Nat.lt_div_mul_add (a := x) hm
    simpa [k] using this
  have h4 : #((Ico 1 (1 + k * m)).filter p) ≤ #((Icc 1 x).filter p) := by
    refine card_le_card (filter_subset_filter _ fun y hy => ?_)
    rw [mem_Ico] at hy
    exact mem_Icc.2 ⟨hy.1, by omega⟩
  have h5 : #((Icc 1 x).filter p) ≤ #((Ico 1 (1 + (k + 1) * m)).filter p) := by
    refine card_le_card (filter_subset_filter _ fun y hy => ?_)
    rw [mem_Icc] at hy
    refine mem_Ico.2 ⟨hy.1, ?_⟩
    rw [add_mul]
    omega
  rw [h1] at h4 h5
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  set c := Nat.count p m
  have hc : (c : ℝ) / m ≤ 1 := (div_le_one hm').2 (by exact_mod_cast hle)
  have hc0 : (0 : ℝ) ≤ (c : ℝ) / m := by positivity
  have hcm : (c : ℝ) / m * m = c := by field_simp
  have h4' : (k : ℝ) * c ≤ #((Icc 1 x).filter p) := by exact_mod_cast h4
  have h5' : (#((Icc 1 x).filter p) : ℝ) ≤ (k + 1) * c := by exact_mod_cast h5
  have hkr : (k : ℝ) * m ≤ x := by exact_mod_cast hk
  have hkr' : (x : ℝ) ≤ k * m + m := by exact_mod_cast hk'.le
  have hcr : (c : ℝ) ≤ m := by exact_mod_cast hle
  have h6 : (c : ℝ) / m * (k * m) ≤ (c : ℝ) / m * x := by gcongr
  have h7 : (c : ℝ) / m * x ≤ (c : ℝ) / m * (k * m + m) := by gcongr
  have h8 : (c : ℝ) / m * (k * m) = k * c := by rw [mul_left_comm, hcm]
  rw [mul_add, h8, hcm] at h7
  rw [h8] at h6
  rw [abs_le]
  constructor <;> linarith

/-- The product of the primes up to `j`. -/
def primorialTo (j : ℕ) : ℕ := ∏ p ∈ primesTo j, p

lemma primorialTo_pos (j : ℕ) : 0 < primorialTo j :=
  Finset.prod_pos fun _ hp => (mem_primesTo.1 hp).2.pos

lemma coprime_primorialTo {j r : ℕ} :
    Nat.Coprime (primorialTo j) r ↔ ∀ p, p.Prime → p ≤ j → ¬ p ∣ r := by
  rw [primorialTo, Nat.coprime_prod_left_iff]
  constructor
  · exact fun h p hp hpj => (Nat.Prime.coprime_iff_not_dvd hp).1 (h p (mem_primesTo.2 ⟨hpj, hp⟩))
  · intro h p hp
    obtain ⟨h1, h2⟩ := mem_primesTo.1 hp
    exact (Nat.Prime.coprime_iff_not_dvd h2).2 (h p h2 h1)

lemma totient_primorialTo (j : ℕ) :
    ((primorialTo j).totient : ℝ) = primorialTo j * delta j := by
  have h1 : (primorialTo j).primeFactors = primesTo j :=
    Nat.primeFactors_prod fun _ hp => (mem_primesTo.1 hp).2
  have h2 := Nat.totient_eq_mul_prod_factors (primorialTo j)
  rw [h1] at h2
  have h3 := congrArg (fun x : ℚ => (x : ℝ)) h2
  simpa [delta] using h3

lemma dens_class {j q : ℕ} (hq : q.Prime) (hqj : j < q) (b : ℕ) (hb : b < q) :
    Dens j (fun r => r % q = b) (delta j / q) := by
  classical
  set m := primorialTo j with hm
  have hm0 := primorialTo_pos j
  have hcop : Nat.Coprime m q := Nat.coprime_comm.1
    ((Nat.Prime.coprime_iff_not_dvd hq).2 fun hd => by
      obtain ⟨p, hp, hd⟩ := (hq.prime.dvd_finsetProd_iff _).1 hd
      obtain ⟨h1, h2⟩ := mem_primesTo.1 hp
      have := (Nat.prime_dvd_prime_iff_eq hq h2).1 hd
      omega)
  let p : ℕ → Prop := fun r => Nat.Coprime m r ∧ r % q = b
  have hp : Function.Periodic p (m * q) := by
    intro r
    simp only [p, Nat.add_mul_mod_self_right, eq_iff_iff]
    rw [Nat.coprime_add_mul_left_right]
  obtain ⟨K, hK⟩ := dens_periodic (Nat.mul_pos hm0 hq.pos) hp
  have hcount : Nat.count p (m * q) = m.totient := by
    rw [Nat.count_eq_card_filter_range, Nat.totient_eq_card_coprime]
    refine Finset.card_bij (fun r _ => r % m) (fun r hr => ?_) (fun r hr r' hr' h => ?_)
      fun u hu => ?_
    · simp only [p, mem_filter, mem_range] at hr ⊢
      refine ⟨Nat.mod_lt _ hm0, ?_⟩
      rw [Nat.coprime_comm, Nat.Coprime, ← Nat.gcd_rec]
      exact hr.2.1
    · simp only [p, mem_filter, mem_range] at hr hr'
      have h1 : r ≡ r' [MOD m * q] :=
        (Nat.modEq_and_modEq_iff_modEq_mul hcop).1 ⟨h, hr.2.2.trans hr'.2.2.symm⟩
      exact Nat.ModEq.eq_of_lt_of_lt h1 hr.1 hr'.1
    · simp only [mem_filter, mem_range] at hu
      let k := Nat.chineseRemainder hcop u b
      have hk1 : (k : ℕ) % m = u := by
        have := k.2.1
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hu.1] at this
      have hk2 : (k : ℕ) % q = b := by
        have := k.2.2
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hb] at this
      refine ⟨k, ?_, hk1⟩
      simp only [p, mem_filter, mem_range]
      refine ⟨Nat.chineseRemainder_lt_mul hcop _ _ hm0.ne' hq.pos.ne', ?_, hk2⟩
      rw [Nat.Coprime, Nat.gcd_rec, hk1, Nat.gcd_comm]
      exact hu.2
  refine ⟨K, fun x => ?_⟩
  have h1 : (Icc 1 x).filter (fun r => Rough j r ∧ r % q = b) = (Icc 1 x).filter p := by
    refine filter_congr fun r hr => ?_
    have : 0 < r := (mem_Icc.1 hr).1
    simp only [p, Rough, hm, coprime_primorialTo, this, true_and]
  have h2 : delta j / q = (Nat.count p (m * q) : ℝ) / ((m * q : ℕ) : ℝ) := by
    have h3 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    have h4 : (q : ℝ) ≠ 0 := by exact_mod_cast hq.pos.ne'
    rw [hcount, totient_primorialTo, ← hm]
    push_cast
    field_simp
  rw [h2]
  convert hK x using 4
  convert congrArg card h1

/-- All rough numbers together have density `delta j`. -/
lemma dens_all (j : ℕ) : Dens j (fun _ => True) (delta j) := by
  classical
  set m := primorialTo j with hm
  have hm0 := primorialTo_pos j
  have hp : Function.Periodic (fun r => Nat.Coprime m r) m := by
    intro r
    simp
  obtain ⟨K, hK⟩ := dens_periodic hm0 hp
  refine ⟨K, fun x => ?_⟩
  have h1 : (Icc 1 x).filter (fun r => Rough j r ∧ True) = (Icc 1 x).filter (Nat.Coprime m) := by
    refine filter_congr fun r hr => ?_
    have : 0 < r := (mem_Icc.1 hr).1
    simp only [Rough, hm, coprime_primorialTo, this, true_and, and_true]
  have h2 : delta j = (Nat.count (Nat.Coprime m) m : ℝ) / (m : ℝ) := by
    have h3 : (m : ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
    rw [Nat.count_eq_card_filter_range, ← Nat.totient_eq_card_coprime, totient_primorialTo, ← hm]
    field_simp
  conv in delta j => rw [h2]
  convert hK x using 4
  convert congrArg card h1

/-- Removing the rough numbers below a threshold does not change the density. -/
lemma Dens.ge {j : ℕ} {p : ℕ → Prop} {κ : ℝ} (h : Dens j p κ) (T : ℕ) :
    Dens j (fun r => p r ∧ T ≤ r) κ := by
  classical
  obtain ⟨K, hK⟩ := h
  refine ⟨K + T, fun x => ?_⟩
  have h1 : (Icc 1 x).filter (fun r => Rough j r ∧ p r ∧ T ≤ r) ⊆
      (Icc 1 x).filter (fun r => Rough j r ∧ p r) :=
    fun r h => by
      rw [mem_filter] at h ⊢
      exact ⟨h.1, h.2.1, h.2.2.1⟩
  have h2 : (Icc 1 x).filter (fun r => Rough j r ∧ p r) ⊆
      (Icc 1 x).filter (fun r => Rough j r ∧ p r ∧ T ≤ r) ∪ range T := by
    intro r hr
    simp only [mem_union, mem_filter, mem_range] at hr ⊢
    by_cases hT : r < T
    · exact Or.inr hT
    · exact Or.inl ⟨hr.1, hr.2.1, hr.2.2, by omega⟩
  have h3 := card_le_card h1
  have h4 := (card_le_card h2).trans (card_union_le _ _)
  rw [card_range] at h4
  have h3' : (#((Icc 1 x).filter (fun r => Rough j r ∧ p r ∧ T ≤ r)) : ℝ) ≤
    #((Icc 1 x).filter (fun r => Rough j r ∧ p r)) := by exact_mod_cast h3
  have h4' : (#((Icc 1 x).filter (fun r => Rough j r ∧ p r)) : ℝ) ≤
    #((Icc 1 x).filter (fun r => Rough j r ∧ p r ∧ T ≤ r)) + T := by exact_mod_cast h4
  have h5 := abs_le.1 (hK x)
  have h6 : (0 : ℝ) ≤ T := Nat.cast_nonneg T
  have h7 : |(#((Icc 1 x).filter (fun r => Rough j r ∧ p r ∧ T ≤ r)) : ℝ) - κ * x| ≤ K + T := by
    rw [abs_le]
    constructor
    · linarith [h5.1]
    · linarith [h5.2]
  convert h7

end ErdosAdjacentGcdPermutations
