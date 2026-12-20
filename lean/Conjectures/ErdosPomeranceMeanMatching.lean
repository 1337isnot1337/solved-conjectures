module

public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! # Erdős–Pomerance mean matching: the upper bound

Formalizes the upper bound of `results/erdos-pomerance-mean-matching/PROOF.md`:
the mean over a period `L = lcm(1,…,n)` of the Erdős–Pomerance matching length `f(n,m)`
is `≪ n (log n)² log log n / log log log n` for all large `n`, together with the
`O_A(n^{-A})` upper-tail estimate.

Proved here: the definition of `f` (least `h` admitting distinct multiples `x_d ∈ (m, m+h]`),
the block bound `f ≤ n²`, periodicity, the rough-number encoding, the lift to `[0, L²)` and the
Chinese-remainder uniformity of `⌊m/d⌋` modulo the primorial, the late-prime induction
inequality `(1-r)^s + (s/p) r (1-r)^(s-1) ≤ (1-q)^s`, the union bound over `d`, and the
choice of parameters.

Two analytic inputs enter only as explicit hypotheses:
`BFTSieveHypothesis` (Banks–Ford–Tao, arXiv:1908.08613v3, (1.11)–(1.12) and Corollary 6.2)
and `MertensProductHypothesis` (Mertens' product theorem, lower-bound form).
The lower bound `n (log n)^{1-o(1)}` and the prime-case asymptotic are not formalized.
-/

@[expose] public section

open Finset Real

namespace ErdosPomeranceMeanMatching

/-- `Matchable n m h`: there are distinct integers `x d` with `m < x d ≤ m + h` and `d ∣ x d`
for every `1 ≤ d ≤ n`. -/
def Matchable (n m h : ℕ) : Prop :=
  ∃ x : ℕ → ℕ, (∀ d ∈ Icc 1 n, m < x d ∧ x d ≤ m + h ∧ d ∣ x d) ∧
    Set.InjOn x (Icc 1 n : Set ℕ)

/-- The Erdős–Pomerance matching length `f(n,m)`: the least `h` with `Matchable n m h`. -/
noncomputable def f (n m : ℕ) : ℕ := sInf {h | Matchable n m h}

lemma f_le {n m h : ℕ} (hm : Matchable n m h) : f n m ≤ h := Nat.sInf_le hm

/-- Block construction: length `n * n` always suffices. -/
lemma matchable_block (n m : ℕ) : Matchable n m (n * n) := by
  refine ⟨fun d => d * ((m + (d - 1) * n) / d + 1), ?_, ?_⟩
  · intro d hd
    rw [mem_Icc] at hd
    have hd0 : 0 < d := hd.1
    show m < d * ((m + (d - 1) * n) / d + 1) ∧ d * ((m + (d - 1) * n) / d + 1) ≤ m + n * n ∧
      d ∣ d * ((m + (d - 1) * n) / d + 1)
    refine ⟨?_, ?_, dvd_mul_right _ _⟩
    · have := Nat.lt_mul_div_succ (m + (d - 1) * n) hd0
      nlinarith [Nat.zero_le ((d-1)*n)]
    · have h1 : d * ((m + (d - 1) * n) / d) ≤ m + (d - 1) * n := Nat.mul_div_le _ _
      have h2 : (d - 1) * n + d ≤ n * n := by
        have : d - 1 + 1 = d := Nat.sub_add_cancel hd.1
        nlinarith [hd.2]
      rw [Nat.mul_add, Nat.mul_one]
      omega
  · intro d hd d' hd' hxx
    simp only [coe_Icc, Set.mem_Icc] at hd hd'
    simp only at hxx
    by_contra hne
    -- blocks are disjoint
    have key : ∀ a b : ℕ, 1 ≤ a → a < b → b ≤ n →
        a * ((m + (a - 1) * n) / a + 1) < b * ((m + (b - 1) * n) / b + 1) := by
      intro a b ha hab hb
      have h1 : a * ((m + (a - 1) * n) / a) ≤ m + (a - 1) * n := Nat.mul_div_le _ _
      have h2 := Nat.lt_mul_div_succ (m + (b - 1) * n) (by omega : 0 < b)
      have h3 : (a - 1) * n + a ≤ (b - 1) * n := by
        have : a - 1 + 1 ≤ b - 1 := by omega
        have : (a - 1 + 1) * n ≤ (b - 1) * n := Nat.mul_le_mul_right _ this
        nlinarith
      rw [Nat.mul_add, Nat.mul_one]
      omega
    rcases lt_or_gt_of_ne hne with h | h
    · exact absurd hxx (key d d' hd.1 h hd'.2).ne
    · exact absurd hxx (key d' d hd'.1 h hd.2).ne'

lemma f_le_sq (n m : ℕ) : f n m ≤ n * n := f_le (matchable_block n m)

lemma matchable_nonempty (n m : ℕ) : {h | Matchable n m h}.Nonempty := ⟨_, matchable_block n m⟩

/-- `f n m` is attained: it is the least admissible length. -/
lemma matchable_f (n m : ℕ) : Matchable n m (f n m) := Nat.sInf_mem (matchable_nonempty n m)

lemma f_least {n m h : ℕ} (hh : Matchable n m h) : f n m ≤ h := f_le hh

/-- An integer coprime to the primorial of `n` is coprime to every `1 ≤ d ≤ n`. -/
lemma coprime_of_coprime_primorial {y d n : ℕ} (hy : Nat.Coprime y (primorial n))
    (hd1 : 1 ≤ d) (hd : d ≤ n) : Nat.Coprime y d := by
  apply Nat.coprime_of_dvd
  intro p hp hpy hpd
  have hd0 : d ≠ 0 := by omega
  have hpn : p ≤ n := le_trans (Nat.le_of_dvd (Nat.pos_of_ne_zero hd0) hpd) hd
  have h1 : p ∣ primorial n := (Nat.Prime.dvd_primorial_iff hp).2 hpn
  have := Nat.dvd_gcd hpy h1
  rw [hy] at this
  exact hp.one_lt.ne' (Nat.dvd_one.1 this)

/-- The rough-number encoding (PROOF.md §1). -/
lemma matchable_of_rough_search {n m H : ℕ}
    (hs : ∀ d ∈ Icc 1 n, ∃ j ∈ Icc 1 H, Nat.Coprime (m / d + j) (primorial n)) :
    Matchable n m (n * H) := by
  classical
  choose! J hJ hJc using hs
  refine ⟨fun d => d * (m / d + J d), ?_, ?_⟩
  · intro d hd
    have hd' := mem_Icc.1 hd
    have hj := mem_Icc.1 (hJ d hd)
    show m < d * (m / d + J d) ∧ d * (m / d + J d) ≤ m + n * H ∧ d ∣ d * (m / d + J d)
    refine ⟨?_, ?_, dvd_mul_right _ _⟩
    · have := Nat.lt_mul_div_succ m (by omega : 0 < d)
      have : d * (m / d + 1) ≤ d * (m / d + J d) := Nat.mul_le_mul_left _ (by omega)
      omega
    · have h1 : d * (m / d) ≤ m := Nat.mul_div_le _ _
      have h2 : d * J d ≤ n * H := Nat.mul_le_mul hd'.2 hj.2
      rw [Nat.mul_add]
      omega
  · intro d hd d' hd' hxx
    simp only [coe_Icc, Set.mem_Icc] at hd hd'
    simp only at hxx
    have c1 : Nat.Coprime (m / d + J d) d' :=
      coprime_of_coprime_primorial (hJc d (mem_Icc.2 hd)) hd'.1 hd'.2
    have c2 : Nat.Coprime (m / d' + J d') d :=
      coprime_of_coprime_primorial (hJc d' (mem_Icc.2 hd')) hd.1 hd.2
    have a1 : d' ∣ d := by
      have : d' ∣ d * (m / d + J d) := hxx ▸ dvd_mul_right _ _
      exact (Nat.Coprime.symm c1).dvd_of_dvd_mul_right this
    have a2 : d ∣ d' := by
      have : d ∣ d' * (m / d' + J d') := hxx ▸ dvd_mul_right _ _
      exact (Nat.Coprime.symm c2).dvd_of_dvd_mul_right this
    exact Nat.dvd_antisymm a2 a1

lemma dvd_lcmUpto {d n : ℕ} (hd : d ∈ Icc 1 n) : d ∣ Nat.lcmUpto n :=
  Finset.dvd_lcm (s := Icc 1 n) (f := id) hd

/-- Periodicity of the matching length. -/
lemma matchable_add_lcm {n m h : ℕ} : Matchable n (m + Nat.lcmUpto n) h ↔ Matchable n m h := by
  set L := Nat.lcmUpto n
  constructor
  · rintro ⟨x, hx, hinj⟩
    refine ⟨fun d => x d - L, ?_, ?_⟩
    · intro d hd
      obtain ⟨a, b, c⟩ := hx d hd
      show m < x d - L ∧ x d - L ≤ m + h ∧ d ∣ x d - L
      refine ⟨by omega, by omega, ?_⟩
      exact Nat.dvd_sub c (dvd_lcmUpto hd)
    · intro d hd d' hd' hxx
      have a := (hx d hd).1
      have b := (hx d' hd').1
      simp only at hxx
      exact hinj hd hd' (by omega)
  · rintro ⟨x, hx, hinj⟩
    refine ⟨fun d => x d + L, ?_, ?_⟩
    · intro d hd
      obtain ⟨a, b, c⟩ := hx d hd
      show m + L < x d + L ∧ x d + L ≤ m + L + h ∧ d ∣ x d + L
      refine ⟨by omega, by omega, ?_⟩
      exact Nat.dvd_add c (dvd_lcmUpto hd)
    · intro d hd d' hd' hxx
      simp only at hxx
      exact hinj hd hd' (by omega)

lemma f_add_lcm (n m : ℕ) : f n (m + Nat.lcmUpto n) = f n m := by
  unfold f
  congr 1
  ext h
  exact matchable_add_lcm

/-! ## Counting lemmas -/

section Counting

variable {M : Type*} [AddCommMonoid M]

lemma sum_range_mul_periodic (g : ℕ → M) {L : ℕ} (hg : ∀ m, g (m + L) = g m) (k : ℕ) :
    ∑ m ∈ range (k * L), g m = k • ∑ m ∈ range L, g m := by
  have hper : ∀ k i, g (k * L + i) = g i := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      intro i
      rw [show (k + 1) * L + i = (k * L + i) + L by ring, hg, ih]
  induction k with
  | zero => simp
  | succ k ih =>
    rw [show (k + 1) * L = k * L + L by ring, sum_range_add, ih, succ_nsmul]
    congr 1
    exact sum_congr rfl fun i _ => hper k i

lemma sum_range_mul_div (g : ℕ → M) (d N : ℕ) :
    ∑ m ∈ range (d * N), g (m / d) = d • ∑ q ∈ range N, g q := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [show d * (N + 1) = d * N + d by ring, sum_range_add, ih, sum_range_succ, smul_add]
    congr 1
    rcases Nat.eq_zero_or_pos d with hd | hd
    · subst hd; simp
    · have : ∀ i ∈ range d, g ((d * N + i) / d) = g N := by
        intro i hi
        congr 1
        rw [mem_range] at hi
        rw [Nat.add_comm, Nat.add_mul_div_left _ _ hd, Nat.div_eq_of_lt hi, zero_add]
      rw [sum_congr rfl this, sum_const, card_range]

lemma sum_Icc_eq_sum_range_of_periodic (g : ℕ → M) {L : ℕ} (hg : ∀ m, g (m + L) = g m) :
    ∑ m ∈ Icc 1 L, g m = ∑ m ∈ range L, g m := by
  have h1 : ∑ m ∈ Icc 1 L, g m = ∑ i ∈ range L, g (i + 1) := by
    rw [range_eq_Ico, Finset.sum_Ico_add' g 0 L 1]
    congr 1
  rw [h1]
  rcases Nat.eq_zero_or_pos L with hL | hL
  · subst hL; simp
  · obtain ⟨K, rfl⟩ : ∃ K, L = K + 1 := ⟨L - 1, by omega⟩
    rw [sum_range_succ, sum_range_succ' (fun m => g m)]
    have := hg 0
    simp only [zero_add] at this
    rw [this]

/-- Chinese remainder theorem, counting form. -/
lemma sum_range_mul_crt (F : ℕ → ℕ → M) {a b : ℕ} (hab : Nat.Coprime a b) (ha : 0 < a)
    (hb : 0 < b) :
    ∑ v ∈ range (a * b), F (v % a) (v % b) = ∑ r ∈ range a, ∑ s ∈ range b, F r s := by
  rw [← sum_product' (f := F)]
  refine sum_nbij' (fun v => (v % a, v % b))
    (fun rs => (Nat.chineseRemainder hab rs.1 rs.2 : ℕ)) ?_ ?_ ?_ ?_ ?_
  · intro v _
    simp only [mem_product, mem_range]
    exact ⟨Nat.mod_lt _ ha, Nat.mod_lt _ hb⟩
  · intro rs _
    simp only [mem_range]
    exact Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne'
  · intro v hv
    simp only [mem_range] at hv
    have h := Nat.chineseRemainder_modEq_unique hab (Nat.ModEq.refl v |>.symm.trans
      (Nat.mod_modEq v a).symm) ((Nat.mod_modEq v b).symm)
    exact (h.eq_of_lt_of_lt hv (Nat.chineseRemainder_lt_mul hab _ _ ha.ne' hb.ne')).symm
  · intro rs hrs
    simp only [mem_product, mem_range] at hrs
    obtain ⟨r, s⟩ := rs
    have h := (Nat.chineseRemainder hab r s).prop
    simp only [Prod.mk.injEq]
    exact ⟨by rw [h.1]; exact Nat.mod_eq_of_lt hrs.1, by rw [h.2]; exact Nat.mod_eq_of_lt hrs.2⟩
  · intro v _
    rfl

end Counting

/-! ## The sieve by the late primes (PROOF.md §2, induction inequality) -/

/-- Two-term binomial lower bound: `a^(t+1) + (t+1) a^t b ≤ (a+b)^(t+1)`. -/
lemma two_term_binomial {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (t : ℕ) :
    a ^ (t + 1) + (t + 1) * a ^ t * b ≤ (a + b) ^ (t + 1) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h1 : 0 ≤ ((t : ℝ) + 1) * a ^ t * b ^ 2 := by positivity
    have e : (a + b) * (a ^ (t + 1) + ((t : ℝ) + 1) * a ^ t * b) =
        a ^ (t + 1 + 1) + (((t + 1 : ℕ) : ℝ) + 1) * a ^ (t + 1) * b +
          ((t : ℝ) + 1) * a ^ t * b ^ 2 := by push_cast; ring
    calc a ^ (t + 1 + 1) + (((t + 1 : ℕ) : ℝ) + 1) * a ^ (t + 1) * b
        ≤ (a + b) * (a ^ (t + 1) + ((t : ℝ) + 1) * a ^ t * b) := by rw [e]; linarith
      _ ≤ (a + b) * (a + b) ^ (t + 1) := mul_le_mul_of_nonneg_left ih (by positivity)
      _ = (a + b) ^ (t + 1 + 1) := by ring

/-- The averaged one-step inequality behind the induction:
`(1-r)^s + (s/p) r (1-r)^(s-1) ≤ (1 - r + r/p)^s`, written as a sum over the residue `r`
of the new prime's class, where `h r ∈ {0,1}` sites are hit and `∑ h = s`. -/
lemma sum_pow_sub_le (p : ℕ) (hp : 0 < p) {a : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (s : ℕ)
    (h : ℕ → ℕ) (hh : ∀ r ∈ range p, h r ≤ 1) (hsum : ∑ r ∈ range p, h r = s) :
    ∑ r ∈ range p, a ^ (s - h r) ≤ p * (a + (1 - a) / p) ^ s := by
  have hpR : (0 : ℝ) < p := by exact_mod_cast hp
  rcases s with _ | t
  · simp
  · have key : ∀ r ∈ range p, a ^ (t + 1 - h r) = a ^ (t + 1) + (h r : ℝ) * (a ^ t - a ^ (t + 1)) := by
      intro r hr
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 (hh r hr) with h0 | h1
      · rw [h0]; simp
      · rw [h1]; simp
    rw [sum_congr rfl key, sum_add_distrib, ← sum_mul, sum_const, card_range, nsmul_eq_mul]
    have hs : (∑ r ∈ range p, (h r : ℝ)) = (t + 1 : ℕ) := by exact_mod_cast hsum
    rw [hs]
    have hb : 0 ≤ (1 - a) / p := div_nonneg (by linarith) hpR.le
    have := two_term_binomial ha0 hb t
    have e : (p : ℝ) * (a ^ (t + 1) + ((t : ℝ) + 1) * a ^ t * ((1 - a) / p)) =
        p * a ^ (t + 1) + ((t + 1 : ℕ) : ℝ) * (a ^ t - a ^ (t + 1)) := by
      field_simp; push_cast; ring
    rw [← e]
    exact mul_le_mul_of_nonneg_left this hpR.le

lemma card_filter_dvd_add (p j : ℕ) (hp : 0 < p) :
    ((range p).filter (fun r => p ∣ r + j)).card = 1 := by
  rw [card_eq_one]
  refine ⟨(p - j % p) % p, ?_⟩
  have h0 : p ∣ (p - j % p) % p + j := by
    have hjm := Nat.mod_add_div j p
    have hlt := Nat.mod_lt j hp
    rcases Nat.eq_zero_or_pos (j % p) with ht | ht
    · rw [ht, Nat.sub_zero, Nat.mod_self, zero_add]
      exact Nat.dvd_of_mod_eq_zero ht
    · rw [Nat.mod_eq_of_lt (by omega : p - j % p < p)]
      refine ⟨j / p + 1, ?_⟩
      have : p - j % p + j = p * (j / p) + p := by omega
      rw [this]; ring
  ext r
  simp only [mem_filter, mem_range, mem_singleton]
  constructor
  · rintro ⟨hr, hd⟩
    have e1 : r + j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 hd
    have e2 : (p - j % p) % p + j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 h0
    exact Nat.ModEq.eq_of_lt_of_lt (Nat.ModEq.add_right_cancel' j (e1.trans e2.symm)) hr
      (Nat.mod_lt _ hp)
  · rintro rfl
    exact ⟨Nat.mod_lt _ hp, h0⟩

/-- **Late-prime sieve bound.** For a finite set `T` of primes and a finite set `U` of sites
that are pairwise incongruent modulo every prime of `T`, the proportion of residues `v` modulo
`∏ T` whose classes delete every site is at most `(1 - q)^|U|`, `q = ∏_{p ∈ T} (1 - 1/p)`. -/
theorem late_sieve (T : Finset ℕ) (hT : ∀ p ∈ T, p.Prime) (U : Finset ℕ)
    (hsep : ∀ p ∈ T, ∀ j ∈ U, ∀ j' ∈ U, j ≡ j' [MOD p] → j = j') :
    (((range (∏ p ∈ T, p)).filter
        (fun v => ∀ j ∈ U, ¬ Nat.Coprime (v + j) (∏ p ∈ T, p))).card : ℝ)
      ≤ (1 - ∏ p ∈ T, (1 - 1 / (p : ℝ))) ^ U.card * ∏ p ∈ T, (p : ℝ) := by
  classical
  induction T using Finset.induction_on generalizing U with
  | empty =>
    rcases U.eq_empty_or_nonempty with hU | ⟨j, hj⟩
    · subst hU; simp
    · have : (range (∏ p ∈ (∅ : Finset ℕ), p)).filter (fun v => ∀ j ∈ U,
          ¬ Nat.Coprime (v + j) (∏ p ∈ (∅ : Finset ℕ), p)) = ∅ := by
        apply filter_eq_empty_iff.2
        intro v _ h
        exact h j hj (by simp)
      rw [this, card_empty, Nat.cast_zero]
      simp only [prod_empty, sub_self, mul_one]
      positivity
  | insert p T hpT ih =>
    have hp : p.Prime := hT p (mem_insert_self _ _)
    have hT' : ∀ q ∈ T, q.Prime := fun q hq => hT q (mem_insert_of_mem hq)
    set Mn := ∏ q ∈ T, q with hMn
    have hMpos : 0 < Mn := prod_pos fun q hq => (hT' q hq).pos
    have hcop : Nat.Coprime p Mn := by
      apply Nat.Coprime.prod_right
      intro q hq
      exact (Nat.coprime_primes hp (hT' q hq)).2 (fun h => hpT (h ▸ hq))
    rw [prod_insert hpT, prod_insert hpT, prod_insert hpT]
    set ρ := ∏ q ∈ T, (1 - 1 / (q : ℝ)) with hρ
    -- rewrite the event through the residues modulo `p` and modulo `Mn`
    have hev : ∀ v, (∀ j ∈ U, ¬ Nat.Coprime (v + j) (p * Mn)) ↔
        (∀ j ∈ U.filter (fun j => ¬ p ∣ v % p + j), ¬ Nat.Coprime (v % Mn + j) Mn) := by
      intro v
      have e1 : ∀ j, (p ∣ v + j ↔ p ∣ v % p + j) := by
        intro j
        have : v + j = (v % p + j) + p * (v / p) := by have := Nat.mod_add_div v p; omega
        rw [this]
        exact Nat.dvd_add_left (dvd_mul_right _ _)
      have e2 : ∀ j, (Nat.Coprime (v + j) Mn ↔ Nat.Coprime (v % Mn + j) Mn) := by
        intro j
        have : v + j = (v % Mn + j) + Mn * (v / Mn) := by have := Nat.mod_add_div v Mn; omega
        rw [this]
        exact Nat.coprime_add_mul_left_left _ _ _
      have hj : ∀ j, (¬ Nat.Coprime (v + j) (p * Mn) ↔
          (¬ p ∣ v % p + j → ¬ Nat.Coprime (v % Mn + j) Mn)) := by
        intro j
        rw [Nat.coprime_mul_iff_right, Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd hp, e1, e2]
        tauto
      constructor
      · intro h j hjf
        exact (hj j).1 (h j (mem_filter.1 hjf).1) (mem_filter.1 hjf).2
      · intro h j hjU
        exact (hj j).2 (fun hnd => h j (mem_filter.2 ⟨hjU, hnd⟩))
    have hcount : ((range (p * Mn)).filter (fun v => ∀ j ∈ U, ¬ Nat.Coprime (v + j) (p * Mn))).card
        = ∑ r ∈ range p, ((range Mn).filter (fun s =>
            ∀ j ∈ U.filter (fun j => ¬ p ∣ r + j), ¬ Nat.Coprime (s + j) Mn)).card := by
      rw [card_filter]
      simp_rw [hev]
      rw [sum_range_mul_crt (fun r s => if (∀ j ∈ U.filter (fun j => ¬ p ∣ r + j),
        ¬ Nat.Coprime (s + j) Mn) then 1 else 0) hcop hp.pos hMpos]
      refine sum_congr rfl fun r _ => ?_
      rw [card_filter]
    rw [hcount, Nat.cast_sum]
    -- apply the induction hypothesis to each residue class of the new prime
    have hIH : ∀ r ∈ range p, (((range Mn).filter (fun s =>
            ∀ j ∈ U.filter (fun j => ¬ p ∣ r + j), ¬ Nat.Coprime (s + j) Mn)).card : ℝ)
          ≤ (1 - ρ) ^ (U.card - (U.filter (fun j => p ∣ r + j)).card) * ∏ q ∈ T, (q : ℝ) := by
      intro r _
      have := ih hT' (U.filter (fun j => ¬ p ∣ r + j)) (by
        intro q hq j hj j' hj' hjj
        exact hsep q (mem_insert_of_mem hq) j (mem_filter.1 hj).1 j' (mem_filter.1 hj').1 hjj)
      have hc : (U.filter (fun j => ¬ p ∣ r + j)).card =
          U.card - (U.filter (fun j => p ∣ r + j)).card := by
        have := card_filter_add_card_filter_not (s := U) (fun j => p ∣ r + j)
        omega
      rw [hc] at this
      exact this
    refine (sum_le_sum hIH).trans ?_
    rw [← sum_mul]
    have hρ0 : 0 ≤ ρ := prod_nonneg fun q hq => by
      have := (hT' q hq).two_le
      have : (1 : ℝ) / q ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ q)
      linarith
    have hρ1 : ρ ≤ 1 := prod_le_one₀ (fun q hq => by
      have := (hT' q hq).two_le
      have : (1 : ℝ) / q ≤ 1 := by
        rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ q)
      linarith) (fun q hq => by
      have : (0 : ℝ) ≤ 1 / q := by positivity
      linarith)
    have hsum := sum_pow_sub_le p hp.pos (a := 1 - ρ) (by linarith) (by linarith) U.card
      (fun r => (U.filter (fun j => p ∣ r + j)).card)
      (by
        intro r _
        apply card_le_one.2
        intro j hj j' hj'
        rw [mem_filter] at hj hj'
        have e1 : r + j ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 hj.2
        have e2 : r + j' ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.2 hj'.2
        exact hsep p (mem_insert_self _ _) j hj.1 j' hj'.1
          (Nat.ModEq.add_left_cancel' r (e1.trans e2.symm)))
      (by
        simp_rw [card_filter]
        rw [sum_comm]
        simp_rw [← card_filter]
        rw [sum_congr rfl fun j _ => card_filter_dvd_add p j hp.pos]
        simp)
    have hpR : (0 : ℝ) < p := by exact_mod_cast hp.pos
    have e : 1 - (1 - 1 / (p : ℝ)) * ρ = (1 - ρ) + (1 - (1 - ρ)) / p := by
      field_simp; ring
    rw [e]
    have hM0 : (0 : ℝ) ≤ ∏ q ∈ T, (q : ℝ) := prod_nonneg fun q _ => by positivity
    calc (∑ r ∈ range p, (1 - ρ) ^ (U.card - (U.filter (fun j => p ∣ r + j)).card)) *
          ∏ q ∈ T, (q : ℝ)
        ≤ (p * ((1 - ρ) + (1 - (1 - ρ)) / p) ^ U.card) * ∏ q ∈ T, (q : ℝ) :=
          mul_le_mul_of_nonneg_right hsum hM0
      _ = _ := by ring

/-! ## Splitting the primes: early sieve (hypothesis input) and late sieve -/

lemma primorial_split {w n : ℕ} (hwn : w ≤ n) :
    primorial n = primorial w * ∏ p ∈ (Ioc w n).filter Nat.Prime, p := by
  unfold primorial
  rw [← prod_union]
  · congr 1
    ext p
    by_cases hp : p.Prime
    · simp only [mem_filter, mem_range, mem_union, mem_Ioc, hp, and_true]
      omega
    · simp [hp]
  · apply disjoint_left.2
    intro p h1 h2
    simp only [mem_filter, mem_range, mem_Ioc] at h1 h2
    omega

lemma coprime_primorial_prod_late (w n : ℕ) :
    Nat.Coprime (primorial w) (∏ p ∈ (Ioc w n).filter Nat.Prime, p) := by
  apply Nat.Coprime.prod_right
  intro p hp
  simp only [mem_filter, mem_Ioc] at hp
  apply Nat.Coprime.symm
  rw [Nat.Prime.coprime_iff_not_dvd hp.2, Nat.Prime.dvd_primorial_iff hp.2]
  omega

/-- The product `q = ∏_{w < p ≤ n} (1 - 1/p)` over the late primes. -/
noncomputable def lateProduct (w n : ℕ) : ℝ := ∏ p ∈ (Ioc w n).filter Nat.Prime, (1 - 1 / (p : ℝ))

lemma lateProduct_nonneg (w n : ℕ) : 0 ≤ lateProduct w n :=
  prod_nonneg fun q hq => by
    have := (mem_filter.1 hq).2.two_le
    have : (1 : ℝ) / q ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ q)
    linarith

lemma lateProduct_le_one (w n : ℕ) : lateProduct w n ≤ 1 :=
  prod_le_one₀ (fun q hq => by
    have := (mem_filter.1 hq).2.two_le
    have : (1 : ℝ) / q ≤ 1 := by
      rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ q)
    linarith) (fun q _ => by
    have : (0 : ℝ) ≤ 1 / q := by positivity
    linarith)

/-- `NoRough n H q`: none of `q+1, …, q+H` is `n`-rough (coprime to the primorial of `n`). -/
def NoRough (n H q : ℕ) : Prop := ∀ j ∈ Icc 1 H, ¬ Nat.Coprime (q + j) (primorial n)

instance (n H q : ℕ) : Decidable (NoRough n H q) := by unfold NoRough; infer_instance

/-- **Search failure probability, conditional form.** If the early sieve (primes `≤ w`) leaves
fewer than `s0` of the `y+1` sites with proportion at most `ε1`, then a window of length `y+1`
contains no `n`-rough number with proportion at most `ε1 + exp(-q s0)`. -/
theorem noRough_count_le {n w y : ℕ} (hwn : w ≤ n) (hyw : y ≤ w) (s0 ε1 : ℝ)
    (hB : (((range (primorial w)).filter (fun u =>
        (((Icc 1 (y + 1)).filter (fun j => Nat.Coprime (u + j) (primorial w))).card : ℝ)
          < s0)).card : ℝ) ≤ ε1 * primorial w) :
    (((range (primorial n)).filter (NoRough n (y + 1))).card : ℝ)
      ≤ (ε1 + Real.exp (-(lateProduct w n * s0))) * primorial n := by
  classical
  set T := (Ioc w n).filter Nat.Prime with hTdef
  set PT := ∏ p ∈ T, p with hPT
  set Pw := primorial w with hPw
  set ρ := lateProduct w n with hρ
  have hT : ∀ p ∈ T, p.Prime := fun p hp => (mem_filter.1 hp).2
  have hTw : ∀ p ∈ T, w < p := fun p hp => (mem_Ioc.1 (mem_filter.1 hp).1).1
  have hPTpos : 0 < PT := prod_pos fun p hp => (hT p hp).pos
  have hPwpos : 0 < Pw := primorial_pos w
  have hsplit : primorial n = Pw * PT := primorial_split hwn
  have hcop : Nat.Coprime Pw PT := coprime_primorial_prod_late w n
  set U : ℕ → Finset ℕ := fun u => (Icc 1 (y + 1)).filter (fun j => Nat.Coprime (u + j) Pw)
    with hU
  have hev : ∀ q, NoRough n (y + 1) q ↔ (∀ j ∈ U (q % Pw), ¬ Nat.Coprime (q % PT + j) PT) := by
    intro q
    have e1 : ∀ j, (Nat.Coprime (q + j) Pw ↔ Nat.Coprime (q % Pw + j) Pw) := by
      intro j
      have : q + j = (q % Pw + j) + Pw * (q / Pw) := by have := Nat.mod_add_div q Pw; omega
      rw [this]
      exact Nat.coprime_add_mul_left_left _ _ _
    have e2 : ∀ j, (Nat.Coprime (q + j) PT ↔ Nat.Coprime (q % PT + j) PT) := by
      intro j
      have : q + j = (q % PT + j) + PT * (q / PT) := by have := Nat.mod_add_div q PT; omega
      rw [this]
      exact Nat.coprime_add_mul_left_left _ _ _
    unfold NoRough
    rw [hsplit]
    simp only [hU, mem_filter, Nat.coprime_mul_iff_right, e1, e2, not_and]
    constructor
    · intro h j ⟨hj, hc⟩; exact h j hj hc
    · intro h j hj hc; exact h j ⟨hj, hc⟩
  have hcount : ((range (primorial n)).filter (NoRough n (y + 1))).card =
      ∑ u ∈ range Pw, ((range PT).filter (fun v => ∀ j ∈ U u, ¬ Nat.Coprime (v + j) PT)).card := by
    rw [card_filter, hsplit]
    simp_rw [hev]
    rw [sum_range_mul_crt (fun u v => if (∀ j ∈ U u, ¬ Nat.Coprime (v + j) PT) then 1 else 0)
      hcop hPwpos hPTpos]
    refine sum_congr rfl fun u _ => ?_
    rw [card_filter]
  rw [hcount, Nat.cast_sum]
  have hρ0 : 0 ≤ ρ := lateProduct_nonneg w n
  have hρ1 : ρ ≤ 1 := lateProduct_le_one w n
  have hPTR : (0 : ℝ) ≤ PT := by positivity
  have hE0 : 0 ≤ Real.exp (-(ρ * s0)) := (Real.exp_pos _).le
  have hpt : ∀ u ∈ range Pw,
      (((range PT).filter (fun v => ∀ j ∈ U u, ¬ Nat.Coprime (v + j) PT)).card : ℝ)
        ≤ (if ((U u).card : ℝ) < s0 then 1 else 0) * PT + Real.exp (-(ρ * s0)) * PT := by
    intro u _
    by_cases hc : ((U u).card : ℝ) < s0
    · simp only [hc, ↓reduceIte, one_mul]
      have : (((range PT).filter (fun v => ∀ j ∈ U u, ¬ Nat.Coprime (v + j) PT)).card : ℝ)
          ≤ PT := by
        have := card_filter_le (range PT) (fun v => ∀ j ∈ U u, ¬ Nat.Coprime (v + j) PT)
        rw [card_range] at this
        exact_mod_cast this
      nlinarith
    · simp only [hc, ↓reduceIte, zero_mul, zero_add]
      replace hc := not_lt.1 hc
      have hl := late_sieve T hT (U u) (by
        intro p hp j hj j' hj' hjj
        have hj1 := mem_Icc.1 (mem_filter.1 hj).1
        have hj2 := mem_Icc.1 (mem_filter.1 hj').1
        have hpw := hTw p hp
        apply Nat.ModEq.eq_of_abs_lt hjj
        have : (y : ℤ) < p := by exact_mod_cast (by omega : y < p)
        rw [abs_lt]
        constructor <;> omega)
      have hprodR : (∏ p ∈ T, (p : ℝ)) = (PT : ℝ) := by rw [hPT]; push_cast; rfl
      rw [hprodR] at hl
      refine hl.trans (mul_le_mul_of_nonneg_right ?_ hPTR)
      have h1 : (1 - ρ) ^ (U u).card ≤ Real.exp (-ρ) ^ (U u).card :=
        pow_le_pow_left₀ (by linarith) (Real.one_sub_le_exp_neg ρ) _
      rw [← Real.exp_nat_mul] at h1
      refine h1.trans (Real.exp_le_exp.2 ?_)
      nlinarith
  refine (sum_le_sum hpt).trans ?_
  rw [sum_add_distrib, ← sum_mul, ← sum_mul, sum_boole, sum_const, card_range, nsmul_eq_mul]
  have hfilt : (((range Pw).filter (fun u => ((U u).card : ℝ) < s0)).card : ℝ) ≤ ε1 * Pw := hB
  rw [hsplit]
  push_cast
  have hPwR : (0 : ℝ) ≤ Pw := by positivity
  nlinarith [mul_le_mul_of_nonneg_right hfilt hPTR]

/-! ## From starting points to residues (PROOF.md §1, CRT uniformity) and the mean -/

lemma noRough_add_primorial (n H q : ℕ) : NoRough n H (q + primorial n) ↔ NoRough n H q := by
  unfold NoRough
  have : ∀ j, (Nat.Coprime (q + primorial n + j) (primorial n) ↔
      Nat.Coprime (q + j) (primorial n)) := by
    intro j
    rw [show q + primorial n + j = (q + j) + primorial n by ring]
    exact Nat.coprime_add_self_left
  simp only [this]

/-- Sampling `m` over `[0, L^2)` makes `⌊m/d⌋` run over complete periods modulo the primorial. -/
lemma card_noRough_div {n H d : ℕ} (hd : d ∈ Icc 1 n) :
    ((range (Nat.lcmUpto n * Nat.lcmUpto n)).filter (fun m => NoRough n H (m / d))).card *
        primorial n
      = Nat.lcmUpto n * Nat.lcmUpto n * ((range (primorial n)).filter (NoRough n H)).card := by
  classical
  obtain ⟨a, ha⟩ := dvd_lcmUpto hd
  obtain ⟨b, hb⟩ := Nat.primorial_dvd_lcmUpto n
  have h1 : Nat.lcmUpto n * Nat.lcmUpto n = d * (a * Nat.lcmUpto n) := by
    rw [← mul_assoc, ← ha]
  have h2 : a * Nat.lcmUpto n = (a * b) * primorial n := by rw [hb]; ring
  have e1 : ((range (d * (a * Nat.lcmUpto n))).filter (fun m => NoRough n H (m / d))).card =
      d * ((range (a * Nat.lcmUpto n)).filter (NoRough n H)).card := by
    rw [card_filter, card_filter]
    have := sum_range_mul_div (fun q => if NoRough n H q then 1 else 0) d (a * Nat.lcmUpto n)
    simpa [smul_eq_mul] using this
  have e2 : ((range ((a * b) * primorial n)).filter (NoRough n H)).card =
      (a * b) * ((range (primorial n)).filter (NoRough n H)).card := by
    rw [card_filter, card_filter]
    have := sum_range_mul_periodic (fun q => if NoRough n H q then 1 else 0)
      (L := primorial n) (fun m => by simp only [noRough_add_primorial]) (a * b)
    simpa [smul_eq_mul] using this
  rw [h1, e1, h2, e2]
  ring

/-- The normalized count `β = #{q mod P : no n-rough number in q+1..q+H} / P`. -/
noncomputable def failProb (n H : ℕ) : ℝ :=
  (((range (primorial n)).filter (NoRough n H)).card : ℝ) / primorial n

lemma not_noRough {n H q : ℕ} (h : ¬ NoRough n H q) :
    ∃ j ∈ Icc 1 H, Nat.Coprime (q + j) (primorial n) := by
  by_contra hc
  apply h
  intro j hj hcop
  exact hc ⟨j, hj, hcop⟩

/-- Pointwise bound: `f ≤ nH` unless some search fails, and `f ≤ n²` always. -/
lemma f_le_pointwise (n H m : ℕ) :
    (f n m : ℝ) ≤ n * H + (n : ℝ) ^ 2 *
      ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0) := by
  classical
  have hS0 : 0 ≤ ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0) :=
    sum_nonneg fun d _ => by split_ifs <;> norm_num
  by_cases hall : ∀ d ∈ Icc 1 n, ¬ NoRough n H (m / d)
  · have := f_le (matchable_of_rough_search (fun d hd => not_noRough (hall d hd)) :
      Matchable n m (n * H))
    have : (f n m : ℝ) ≤ n * H := by exact_mod_cast this
    nlinarith [sq_nonneg (n : ℝ)]
  · push Not at hall
    obtain ⟨d, hd, hbad⟩ := hall
    have h1 : (1 : ℝ) ≤ ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0) := by
      have := single_le_sum (f := fun d => if NoRough n H (m / d) then (1 : ℝ) else 0)
        (fun d _ => by split_ifs <;> norm_num) hd
      simpa [hbad] using this
    have := f_le_sq n m
    have : (f n m : ℝ) ≤ n * n := by exact_mod_cast this
    have hH : (0 : ℝ) ≤ n * H := by positivity
    nlinarith [sq_nonneg (n : ℝ)]

lemma sum_indicator_noRough (n H : ℕ) :
    ∑ m ∈ range (Nat.lcmUpto n * Nat.lcmUpto n),
        ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0)
      = n * (Nat.lcmUpto n * Nat.lcmUpto n : ℝ) * failProb n H := by
  classical
  rw [sum_comm]
  have hP : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have : ∀ d ∈ Icc 1 n, ∑ m ∈ range (Nat.lcmUpto n * Nat.lcmUpto n),
      (if NoRough n H (m / d) then (1 : ℝ) else 0)
        = (Nat.lcmUpto n * Nat.lcmUpto n : ℝ) * failProb n H := by
    intro d hd
    rw [sum_boole]
    have := card_noRough_div (H := H) hd
    unfold failProb
    rw [mul_div_assoc', eq_div_iff hP.ne']
    exact_mod_cast this
  rw [sum_congr rfl this, sum_const, Nat.card_Icc, nsmul_eq_mul]
  simp only [add_tsub_cancel_right]
  ring

/-- **Mean bound, unconditional combinatorial form.** The mean of `f(n,·)` over a period is at
most `n H + n³ β(n,H)`, where `β` is the proportion of residues modulo the primorial for which a
window of length `H` contains no `n`-rough number. -/
theorem mean_le_of_failProb (n H : ℕ) :
    (∑ m ∈ Icc 1 (Nat.lcmUpto n), (f n m : ℝ)) / Nat.lcmUpto n
      ≤ n * H + (n : ℝ) ^ 3 * failProb n H := by
  classical
  have hsi := sum_indicator_noRough n H
  set L := Nat.lcmUpto n
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.lcmUpto_pos n
  have hper : ∀ m, (f n (m + L) : ℝ) = f n m := fun m => by rw [f_add_lcm]
  have hsumL : ∑ m ∈ Icc 1 L, (f n m : ℝ) = ∑ m ∈ range L, (f n m : ℝ) :=
    sum_Icc_eq_sum_range_of_periodic (fun m => (f n m : ℝ)) hper
  have hsumLL : ∑ m ∈ range (L * L), (f n m : ℝ) = L * ∑ m ∈ range L, (f n m : ℝ) := by
    rw [sum_range_mul_periodic (fun m => (f n m : ℝ)) hper L, nsmul_eq_mul]
  have hbound : ∑ m ∈ range (L * L), (f n m : ℝ) ≤
      (L * L : ℝ) * (n * H) + (n : ℝ) ^ 2 * (n * (L * L : ℝ) * failProb n H) := by
    calc ∑ m ∈ range (L * L), (f n m : ℝ)
        ≤ ∑ m ∈ range (L * L), ((n : ℝ) * H + (n : ℝ) ^ 2 *
            ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0)) :=
          sum_le_sum fun m _ => f_le_pointwise n H m
      _ = _ := by
          rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul, ← mul_sum, hsi]
          push_cast; ring
  rw [hsumL, div_le_iff₀ hL]
  have : L * ∑ m ∈ range L, (f n m : ℝ) ≤ L * (L * ((n : ℝ) * H + (n : ℝ) ^ 3 * failProb n H)) := by
    rw [← hsumLL]; refine hbound.trans (le_of_eq ?_); ring
  have := le_of_mul_le_mul_left this hL
  linarith

/-- **Upper tail, unconditional combinatorial form.** -/
theorem tail_le_of_failProb (n H : ℕ) :
    (((range (Nat.lcmUpto n)).filter (fun m => n * H < f n m)).card : ℝ)
      ≤ Nat.lcmUpto n * n * failProb n H := by
  classical
  have hsi := sum_indicator_noRough n H
  have hper0 : ∀ m, (if n * H < f n (m + Nat.lcmUpto n) then (1 : ℝ) else 0) =
      (if n * H < f n m then (1 : ℝ) else 0) := fun m => by rw [f_add_lcm]
  set L := Nat.lcmUpto n
  have hL : (0 : ℝ) < L := by exact_mod_cast Nat.lcmUpto_pos n
  set g : ℕ → ℝ := fun m => if n * H < f n m then 1 else 0 with hg
  have hper : ∀ m, g (m + L) = g m := hper0
  have hpt : ∀ m, g m ≤ ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0) := by
    intro m
    have hS0 : 0 ≤ ∑ d ∈ Icc 1 n, (if NoRough n H (m / d) then (1 : ℝ) else 0) :=
      sum_nonneg fun d _ => by split_ifs <;> norm_num
    by_cases hall : ∀ d ∈ Icc 1 n, ¬ NoRough n H (m / d)
    · have := f_le (matchable_of_rough_search (fun d hd => not_noRough (hall d hd)) :
        Matchable n m (n * H))
      simp only [hg, not_lt.2 this, ↓reduceIte]
      exact hS0
    · push Not at hall
      obtain ⟨d, hd, hbad⟩ := hall
      have := single_le_sum (f := fun d => if NoRough n H (m / d) then (1 : ℝ) else 0)
        (fun d _ => by split_ifs <;> norm_num) hd
      simp only [hbad, ↓reduceIte] at this
      simp only [hg]
      split_ifs <;> linarith
  have h1 : ∑ m ∈ range (L * L), g m = L * ∑ m ∈ range L, g m := by
    rw [sum_range_mul_periodic g hper L, nsmul_eq_mul]
  have h2 : ∑ m ∈ range (L * L), g m ≤ n * (L * L : ℝ) * failProb n H :=
    (sum_le_sum fun m _ => hpt m).trans (le_of_eq hsi)
  have h3 : ∑ m ∈ range L, g m = (((range L).filter (fun m => n * H < f n m)).card : ℝ) := by
    rw [hg, sum_boole]
  rw [← h3]
  have : L * ∑ m ∈ range L, g m ≤ L * (L * n * failProb n H) := by
    rw [← h1]; refine h2.trans (le_of_eq ?_); ring
  exact le_of_mul_le_mul_left this hL

/-! ## Analytic part (PROOF.md §2, choice of parameters) -/

/-- `Q(y) = y log log y / log y`. -/
noncomputable def Qf (y : ℝ) : ℝ := y * log (log y) / log y

/-- The target scale `(log n)^2 · log log n / log log log n`. -/
noncomputable def Yf (n : ℕ) : ℝ := (log n) ^ 2 * log (log n) / log (log (log n))

lemma log_le_two_sqrt {x : ℝ} (hx : 0 < x) : log x ≤ 2 * (sqrt x - 1) := by
  have hs : 0 < sqrt x := Real.sqrt_pos.2 hx
  have := Real.log_le_sub_one_of_pos hs
  rw [Real.log_sqrt hx.le] at this
  linarith

/-- Size of the search length `y = ⌈C · Y(n)⌉`. -/
lemma y_bounds {C : ℝ} (hC : 1 ≤ C) {n : ℕ} (h1 : 1 ≤ log (n : ℝ)) (h2 : 1 ≤ log (log (n : ℝ)))
    (h3 : 1 ≤ log (log (log (n : ℝ)))) (hs : (2 * C + 1) ^ 2 ≤ log (n : ℝ)) :
    (log (n : ℝ)) ^ 2 ≤ (⌈C * Yf n⌉₊ : ℝ) ∧ (⌈C * Yf n⌉₊ : ℝ) ≤ (log (n : ℝ)) ^ 3 ∧
      (⌈C * Yf n⌉₊ : ℝ) ≤ C * Yf n + 1 ∧
      2 * log (log (n : ℝ)) ≤ log (⌈C * Yf n⌉₊ : ℝ) ∧
      C * (log (n : ℝ)) ^ 2 / 3 ≤ Qf (⌈C * Yf n⌉₊ : ℝ) := by
  set ℓ := log (n : ℝ) with hℓ
  set ℓ2 := log ℓ with hℓ2
  set ℓ3 := log ℓ2 with hℓ3
  set y : ℕ := ⌈C * Yf n⌉₊ with hy
  have hY : Yf n = ℓ ^ 2 * ℓ2 / ℓ3 := rfl
  have hℓ3lt : ℓ3 ≤ ℓ2 - 1 := Real.log_le_sub_one_of_pos (by linarith)
  have hYge : ℓ ^ 2 ≤ Yf n := by
    rw [hY, le_div_iff₀ (by linarith)]
    have : 0 ≤ ℓ ^ 2 := by positivity
    nlinarith
  have hYle : Yf n ≤ ℓ ^ 2 * ℓ2 := by
    rw [hY, div_le_iff₀ (by linarith)]
    have : 0 ≤ ℓ ^ 2 * ℓ2 := by positivity
    nlinarith
  have hY0 : 0 ≤ Yf n := le_trans (by positivity) hYge
  have hyge : C * Yf n ≤ y := Nat.le_ceil _
  have hyle : (y : ℝ) ≤ C * Yf n + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have hy1 : ℓ ^ 2 ≤ y := le_trans (by nlinarith) hyge
  -- `C ℓ2 + 1 ≤ ℓ`
  have hsq : 2 * C + 1 ≤ sqrt ℓ := Real.le_sqrt_of_sq_le hs
  have hlog := log_le_two_sqrt (x := ℓ) (by linarith)
  have hsqsq : sqrt ℓ * sqrt ℓ = ℓ := Real.mul_self_sqrt (by linarith)
  have hkey : C * ℓ2 + 1 ≤ ℓ := by nlinarith
  have hy2 : (y : ℝ) ≤ ℓ ^ 3 := by
    have : C * Yf n ≤ C * (ℓ ^ 2 * ℓ2) := mul_le_mul_of_nonneg_left hYle (by linarith)
    have hl2 : 1 ≤ ℓ ^ 2 := by nlinarith
    nlinarith
  have hypos : (0 : ℝ) < y := lt_of_lt_of_le (by positivity) hy1
  have hlogy1 : 2 * ℓ2 ≤ log y := by
    have := Real.log_le_log (by positivity) hy1
    rwa [Real.log_pow] at this
  have hlogy2 : log y ≤ 3 * ℓ2 := by
    have := Real.log_le_log hypos hy2
    rwa [Real.log_pow] at this
  have hll : ℓ3 ≤ log (log y) := Real.log_le_log (by linarith) (by linarith)
  refine ⟨hy1, hy2, hyle, hlogy1, ?_⟩
  -- the lower bound for `Q(y)`
  have hlogypos : 0 < log y := by linarith
  have hQ : (y : ℝ) * ℓ3 / (3 * ℓ2) ≤ Qf y := by
    unfold Qf
    rw [div_le_div_iff₀ (by linarith) hlogypos]
    have : (y : ℝ) * ℓ3 * log y ≤ y * ℓ3 * (3 * ℓ2) :=
      mul_le_mul_of_nonneg_left hlogy2 (by positivity)
    have : (y : ℝ) * ℓ3 * (3 * ℓ2) ≤ y * log (log y) * (3 * ℓ2) := by
      apply mul_le_mul_of_nonneg_right _ (by linarith)
      exact mul_le_mul_of_nonneg_left hll hypos.le
    linarith
  refine le_trans ?_ hQ
  rw [le_div_iff₀ (by linarith)]
  have : C * Yf n * ℓ3 = C * ℓ ^ 2 * ℓ2 := by
    rw [hY]; field_simp
  nlinarith

/-! ## The two analytic inputs, as explicit hypotheses -/

/-- **Hypothesis (Banks–Ford–Tao random sieve).** The consequence of
Banks–Ford–Tao, *Large prime gaps and probabilistic models*, arXiv:1908.08613v3,
equations (1.11)–(1.12) (`W_y ≫ y log₂ y / (log y)²`) and Corollary 6.2 (with
`X = exp √(W_y log y)`), used in PROOF.md §2: sieve the `y + 1` sites `u+1, …, u+y+1` by one
uniform residue class for every prime `p ≤ y^8` (equivalently, take `u` uniform modulo the
primorial of `y^8`). Then, for large `y`, fewer than `c · Q(y) / log y` sites survive with
probability at most `K exp(-c √Q(y))`, where `Q(y) = y log log y / log y`.
The hypothesis includes the choice of scale and the transfer to the residue model used here. -/
def BFTSieveHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ K : ℝ, ∃ y0 : ℕ, ∀ y : ℕ, y0 ≤ y →
    (((range (primorial (y ^ 8))).filter (fun u =>
      (((Icc 1 (y + 1)).filter (fun j => Nat.Coprime (u + j) (primorial (y ^ 8)))).card : ℝ)
        < c * Qf y / log y)).card : ℝ)
      ≤ K * exp (-(c * sqrt (Qf y))) * primorial (y ^ 8)

/-- **Hypothesis (Mertens' product theorem, lower-bound form).**
`∏_{u < p ≤ v} (1 - 1/p) ≥ c · log u / log v` for `u₀ ≤ u ≤ v`. This classical consequence of
Mertens' third theorem is not in Mathlib and is **not** proved here. -/
def MertensProductHypothesis : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∃ u0 : ℕ, ∀ u v : ℕ, u0 ≤ u → u ≤ v →
    c * log (u : ℝ) / log (v : ℝ) ≤ ∏ p ∈ (Ioc u v).filter Nat.Prime, (1 - 1 / (p : ℝ))

lemma eventually_log_facts (M : ℝ) :
    ∀ᶠ n : ℕ in Filter.atTop, M ≤ log (n : ℝ) ∧ 1 ≤ log (n : ℝ) ∧ 1 ≤ log (log (n : ℝ)) ∧
      1 ≤ log (log (log (n : ℝ))) ∧ (log (n : ℝ)) ^ 24 < n := by
  have tl : Filter.Tendsto (fun n : ℕ => log (n : ℝ)) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have tl2 := Real.tendsto_log_atTop.comp tl
  have tl3 := Real.tendsto_log_atTop.comp tl2
  have t24 := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 24 one_ne_zero).comp
    tendsto_natCast_atTop_atTop
  have e24 := t24.eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [tl.eventually_ge_atTop M, tl.eventually_ge_atTop 1, tl2.eventually_ge_atTop 1,
    tl3.eventually_ge_atTop 1, e24, Filter.eventually_ge_atTop 1] with n h1 h2 h3 h4 h5 h6
  refine ⟨h1, h2, h3, h4, ?_⟩
  simp only [Function.comp, one_mul, add_zero] at h5
  have hn : (0 : ℝ) < n := by exact_mod_cast h6
  rwa [div_lt_one hn] at h5

/-- **Search failure is polynomially rare (conditional).** Under the two analytic inputs, for
every `A ≥ 0` there is `C > 0` such that, with `y = ⌈C · Y(n)⌉`, a window of length `y + 1`
contains no `n`-rough number with proportion `O(n^{-(A+1)})`. -/
theorem failProb_le (hB : BFTSieveHypothesis) (hM : MertensProductHypothesis) {A : ℝ}
    (hA : 0 ≤ A) :
    ∃ C : ℝ, 1 ≤ C ∧ ∃ K : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      failProb n (⌈C * Yf n⌉₊ + 1) ≤ K * exp (-((A + 1) * log (n : ℝ))) := by
  obtain ⟨c, hc, K, y0, hBF⟩ := hB
  obtain ⟨cM, hcM, u0, hMr⟩ := hM
  set C : ℝ := max 1 (max (3 * (A + 1) / (8 * cM * c)) (3 * ((A + 1) / c) ^ 2)) with hCdef
  have hC1 : 1 ≤ C := le_max_left _ _
  have hC2 : 3 * (A + 1) / (8 * cM * c) ≤ C := le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3 : 3 * ((A + 1) / c) ^ 2 ≤ C := le_trans (le_max_right _ _) (le_max_right _ _)
  refine ⟨C, hC1, |K| + 1, ?_⟩
  filter_upwards [eventually_log_facts (max ((2 * C + 1) ^ 2) (max y0 u0))] with n hn
  obtain ⟨hM0, hl1, hl2, hl3, h24⟩ := hn
  have hs : (2 * C + 1) ^ 2 ≤ log (n : ℝ) := le_trans (le_max_left _ _) hM0
  have hy0u0 : (max y0 u0 : ℝ) ≤ log (n : ℝ) := le_trans (le_max_right _ _) hM0
  obtain ⟨hy1, hy2, -, hlogy, hQ⟩ := y_bounds hC1 hl1 hl2 hl3 hs
  set ℓ := log (n : ℝ) with hℓ
  set y : ℕ := ⌈C * Yf n⌉₊ with hy
  have hℓsq : ℓ ≤ ℓ ^ 2 := by nlinarith
  have hyR1 : (1 : ℝ) ≤ y := by nlinarith
  have hy1N : 1 ≤ y := by exact_mod_cast hyR1
  have hyy8 : y ≤ y ^ 8 := Nat.le_self_pow (by norm_num) y
  have hy0 : y0 ≤ y := by
    have : (y0 : ℝ) ≤ y := le_trans (le_trans (le_trans (by exact_mod_cast le_max_left y0 u0)
      hy0u0) hℓsq) hy1
    exact_mod_cast this
  have hu0 : u0 ≤ y ^ 8 := by
    have : (u0 : ℝ) ≤ y := le_trans (le_trans (le_trans (by exact_mod_cast le_max_right y0 u0)
      hy0u0) hℓsq) hy1
    exact le_trans (by exact_mod_cast this) hyy8
  have hwn : y ^ 8 ≤ n := by
    have : ((y ^ 8 : ℕ) : ℝ) ≤ n := by
      push_cast
      have : (y : ℝ) ^ 8 ≤ (ℓ ^ 3) ^ 8 := pow_le_pow_left₀ (by positivity) hy2 8
      have e : (ℓ ^ 3) ^ 8 = ℓ ^ 24 := by ring
      linarith
    exact_mod_cast this
  -- parameters of the sieve
  set Q := Qf y with hQdef
  have hlogypos : 0 < log (y : ℝ) := by linarith
  have hQ0 : 0 ≤ Q := le_trans (by positivity) hQ
  set s0 := c * Q / log y with hs0
  have hs00 : 0 ≤ s0 := by positivity
  have hcount := noRough_count_le (n := n) (w := y ^ 8) (y := y) hwn hyy8 s0
    (K * exp (-(c * sqrt Q))) (hBF y hy0)
  have hP : (0 : ℝ) < primorial n := by exact_mod_cast primorial_pos n
  have hfp : failProb n (y + 1) ≤ K * exp (-(c * sqrt Q)) + exp (-(lateProduct (y ^ 8) n * s0)) := by
    unfold failProb
    rw [div_le_iff₀ hP]
    exact hcount
  refine hfp.trans ?_
  -- the early term
  have hE := Real.exp_pos (-((A + 1) * ℓ))
  have h1 : K * exp (-(c * sqrt Q)) ≤ |K| * exp (-((A + 1) * ℓ)) := by
    have hsq : (A + 1) / c * ℓ ≤ sqrt Q := by
      apply Real.le_sqrt_of_sq_le
      have : ((A + 1) / c * ℓ) ^ 2 = ((A + 1) / c) ^ 2 * ℓ ^ 2 := by ring
      rw [this]
      have : ((A + 1) / c) ^ 2 * ℓ ^ 2 ≤ C / 3 * ℓ ^ 2 :=
        mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      linarith
    have : (A + 1) * ℓ ≤ c * sqrt Q := by
      have := mul_le_mul_of_nonneg_left hsq hc.le
      rwa [show c * ((A + 1) / c * ℓ) = (A + 1) * ℓ by field_simp] at this
    calc K * exp (-(c * sqrt Q)) ≤ |K| * exp (-(c * sqrt Q)) :=
          mul_le_mul_of_nonneg_right (le_abs_self K) (Real.exp_pos _).le
      _ ≤ |K| * exp (-((A + 1) * ℓ)) :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by linarith)) (abs_nonneg K)
  -- the late term, via Mertens
  have h2 : exp (-(lateProduct (y ^ 8) n * s0)) ≤ exp (-((A + 1) * ℓ)) := by
    apply Real.exp_le_exp.2
    have hmert := hMr (y ^ 8) n hu0 hwn
    have hlog8 : log (((y ^ 8 : ℕ) : ℝ)) = 8 * log (y : ℝ) := by
      push_cast; rw [Real.log_pow]; norm_num
    rw [hlog8] at hmert
    change cM * (8 * log (y : ℝ)) / ℓ ≤ lateProduct (y ^ 8) n at hmert
    have hℓpos : 0 < ℓ := by linarith
    have : cM * (8 * log (y : ℝ)) / ℓ * s0 ≤ lateProduct (y ^ 8) n * s0 :=
      mul_le_mul_of_nonneg_right hmert hs00
    have e : cM * (8 * log (y : ℝ)) / ℓ * s0 = 8 * cM * c * Q / ℓ := by
      rw [hs0]; field_simp
    rw [e] at this
    have : (A + 1) * ℓ ≤ 8 * cM * c * Q / ℓ := by
      rw [le_div_iff₀ hℓpos]
      have h8 : 0 < 8 * cM * c := by positivity
      have hCc : 3 * (A + 1) ≤ C * (8 * cM * c) := by
        rw [div_le_iff₀ h8] at hC2; linarith
      have : 8 * cM * c * (C * ℓ ^ 2 / 3) ≤ 8 * cM * c * Q := mul_le_mul_of_nonneg_left hQ h8.le
      nlinarith
    linarith
  nlinarith

lemma Yf_ge_sq {n : ℕ} (h2 : 1 ≤ log (log (n : ℝ))) (h3 : 1 ≤ log (log (log (n : ℝ)))) :
    (log (n : ℝ)) ^ 2 ≤ Yf n := by
  have hℓ3lt : log (log (log (n : ℝ))) ≤ log (log (n : ℝ)) - 1 :=
    Real.log_le_sub_one_of_pos (by linarith)
  unfold Yf
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ (log (n : ℝ)) ^ 2 := by positivity
  nlinarith

lemma pow_mul_exp_neg_log {n : ℕ} (hn : 1 ≤ n) (k : ℕ) :
    (n : ℝ) ^ k * exp (-(k * log (n : ℝ))) = 1 := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.exp_log hn0, ← Real.exp_nat_mul, ← Real.exp_add, Real.exp_log hn0]
  simp

/-! ## Main theorems -/

/-- **Main theorem (conditional on the two analytic inputs).** The mean over a period of the
Erdős–Pomerance matching length satisfies
`(1/L) ∑_{m=1}^{L} f(n,m) ≤ C n (log n)² log log n / log log log n` for all large `n`, where
`L = lcm(1,…,n)`. The two analytic inputs `BFTSieveHypothesis` and `MertensProductHypothesis`
are explicit hypotheses; everything else (encoding, CRT uniformity, induction inequality,
union bound, `f ≤ n²`, parameter choice) is proved. -/
theorem mean_upper_bound_of_BFT_Mertens (hB : BFTSieveHypothesis)
    (hM : MertensProductHypothesis) :
    ∃ C : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (1 / (Nat.lcmUpto n : ℝ)) * ∑ m ∈ Icc 1 (Nat.lcmUpto n), (f n m : ℝ)
        ≤ C * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ))) := by
  obtain ⟨C, hC1, Kf, hev⟩ := failProb_le hB hM (A := 2) (by norm_num)
  refine ⟨C + 1, ?_⟩
  filter_upwards [hev, eventually_log_facts (max ((2 * C + 1) ^ 2) (2 + |Kf|)),
    Filter.eventually_ge_atTop 1] with n hfp hlf hn1
  obtain ⟨hM0, hl1, hl2, hl3, -⟩ := hlf
  have hs : (2 * C + 1) ^ 2 ≤ log (n : ℝ) := le_trans (le_max_left _ _) hM0
  have hK : 2 + |Kf| ≤ log (n : ℝ) := le_trans (le_max_right _ _) hM0
  obtain ⟨-, -, hyle, -, -⟩ := y_bounds hC1 hl1 hl2 hl3 hs
  have hY := Yf_ge_sq hl2 hl3
  have hmean := mean_le_of_failProb n (⌈C * Yf n⌉₊ + 1)
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have h3 : (n : ℝ) ^ 3 * failProb n (⌈C * Yf n⌉₊ + 1) ≤ Kf := by
    have := mul_le_mul_of_nonneg_left hfp (by positivity : (0 : ℝ) ≤ (n : ℝ) ^ 3)
    have e : (n : ℝ) ^ 3 * (Kf * exp (-((2 + 1) * log (n : ℝ)))) =
        Kf * ((n : ℝ) ^ 3 * exp (-((3 : ℕ) * log (n : ℝ)))) := by norm_num; ring
    rw [e, pow_mul_exp_neg_log hn1, mul_one] at this
    exact this
  have hrhs : (C + 1) * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ)))
      = (C + 1) * n * Yf n := by unfold Yf; ring
  rw [hrhs, one_div_mul_eq_div]
  refine hmean.trans ?_
  push_cast
  have hℓ : log (n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
  have hnY : (n : ℝ) * (2 + |Kf|) ≤ n * Yf n :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have : (n : ℝ) * (⌈C * Yf n⌉₊ + 1) ≤ n * (C * Yf n + 2) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  nlinarith [le_abs_self Kf, abs_nonneg Kf]

/-- **Upper tail (conditional on the two analytic inputs).** For every `A ≥ 0` there are
constants `C, K` such that for all large `n`, the proportion of starting points `m` modulo
`L = lcm(1,…,n)` with `f(n,m) > C n (log n)² log log n / log log log n` is at most `K n^{-A}`. -/
theorem upper_tail_of_BFT_Mertens (hB : BFTSieveHypothesis) (hM : MertensProductHypothesis)
    {A : ℝ} (hA : 0 ≤ A) :
    ∃ C K : ℝ, ∀ᶠ n : ℕ in Filter.atTop,
      (((range (Nat.lcmUpto n)).filter (fun m =>
          C * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ))) < f n m)).card
          : ℝ) / Nat.lcmUpto n ≤ K * (n : ℝ) ^ (-A) := by
  obtain ⟨C, hC1, Kf, hev⟩ := failProb_le hB hM hA
  refine ⟨C + 1, Kf, ?_⟩
  filter_upwards [hev, eventually_log_facts (max ((2 * C + 1) ^ 2) 2),
    Filter.eventually_ge_atTop 1] with n hfp hlf hn1
  obtain ⟨hM0, hl1, hl2, hl3, -⟩ := hlf
  have hs : (2 * C + 1) ^ 2 ≤ log (n : ℝ) := le_trans (le_max_left _ _) hM0
  have h2 : 2 ≤ log (n : ℝ) := le_trans (le_max_right _ _) hM0
  obtain ⟨-, -, hyle, -, -⟩ := y_bounds hC1 hl1 hl2 hl3 hs
  have hY := Yf_ge_sq hl2 hl3
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  have hn0 : (0 : ℝ) < n := by linarith
  have hL : (0 : ℝ) < Nat.lcmUpto n := by exact_mod_cast Nat.lcmUpto_pos n
  set H := ⌈C * Yf n⌉₊ + 1 with hH
  have hrhs : (C + 1) * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ)))
      = (C + 1) * n * Yf n := by unfold Yf; ring
  have hnH : ((n * H : ℕ) : ℝ) ≤ (C + 1) * n * Yf n := by
    rw [hH]; push_cast
    have hℓ : log (n : ℝ) ≤ (log (n : ℝ)) ^ 2 := by nlinarith
    have : (n : ℝ) * (⌈C * Yf n⌉₊ + 1) ≤ n * (C * Yf n + 2) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  have hsub : ((range (Nat.lcmUpto n)).filter (fun m =>
        (C + 1) * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ))) < f n m))
      ⊆ (range (Nat.lcmUpto n)).filter (fun m => n * H < f n m) := by
    intro m hm
    rw [mem_filter] at hm ⊢
    refine ⟨hm.1, ?_⟩
    rw [hrhs] at hm
    have : ((n * H : ℕ) : ℝ) < f n m := lt_of_le_of_lt hnH hm.2
    exact_mod_cast this
  have hcard := card_le_card hsub
  have htail := tail_le_of_failProb n H
  rw [div_le_iff₀ hL]
  have hcR : (((range (Nat.lcmUpto n)).filter (fun m =>
        (C + 1) * n * (log (n : ℝ)) ^ 2 * log (log (n : ℝ)) / log (log (log (n : ℝ))) < f n m)).card
        : ℝ) ≤ Nat.lcmUpto n * n * failProb n H :=
    le_trans (by exact_mod_cast hcard) htail
  refine hcR.trans ?_
  have hrp : (n : ℝ) ^ (-A) = exp (-(A * log (n : ℝ))) := by
    rw [Real.rpow_def_of_pos hn0]; ring_nf
  rw [hrp]
  have : (n : ℝ) * failProb n H ≤ Kf * exp (-(A * log (n : ℝ))) := by
    have := mul_le_mul_of_nonneg_left hfp hn0.le
    have e : (n : ℝ) * (Kf * exp (-((A + 1) * log (n : ℝ)))) =
        Kf * exp (-(A * log (n : ℝ))) * ((n : ℝ) ^ (1 : ℕ) * exp (-((1 : ℕ) * log (n : ℝ)))) := by
      have hx : exp (-((A + 1) * log (n : ℝ))) =
          exp (-(A * log (n : ℝ))) * exp (-((1 : ℕ) * log (n : ℝ))) := by
        rw [← Real.exp_add]; congr 1; push_cast; ring
      rw [hx]; ring
    rw [e, pow_mul_exp_neg_log hn1, mul_one] at this
    exact this
  calc (Nat.lcmUpto n : ℝ) * n * failProb n H = Nat.lcmUpto n * (n * failProb n H) := by ring
    _ ≤ Nat.lcmUpto n * (Kf * exp (-(A * log (n : ℝ)))) := mul_le_mul_of_nonneg_left this hL.le
    _ = _ := by ring

/-- The source definition used here for `f`, exactly: for every `h`, `f n m ≤ h` iff
there are distinct `x_d ∈ (m, m+h]` with `d ∣ x_d` for all `1 ≤ d ≤ n`. -/
theorem f_le_iff (n m h : ℕ) : f n m ≤ h ↔ Matchable n m h := by
  constructor
  · intro hle
    obtain ⟨x, hx, hinj⟩ := matchable_f n m
    exact ⟨x, fun d hd => ⟨(hx d hd).1, le_trans (hx d hd).2.1 (by omega), (hx d hd).2.2⟩, hinj⟩
  · exact f_le

end ErdosPomeranceMeanMatching

