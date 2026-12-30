import Conjectures.ErdosNathansonSimultaneousOrders.PilatteDigits
import Conjectures.ErdosNathansonSimultaneousOrders.Irreducibles
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Polynomial.UniqueFactorization
import Mathlib.RingTheory.IntegralDomain
import Mathlib.Data.Nat.Sqrt

/-!
# Pilatte's integers: injectivity and the Sidon property (`pilatte.md`, Lemmas 3.4 and 4.1)
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial

variable (q : ℕ) [Fact q.Prime]

/-- The level of an even degree `d`: the `k` with `c k ^ 2 ≤ d < c (k + 1) ^ 2`, `c = 7 / 20`. -/
def level (d : ℕ) : ℕ := Nat.sqrt (20 * d / 7)

lemma lt_level {d : ℕ} : 20 * d < 7 * (level d + 1) ^ 2 := by
  have := Nat.lt_succ_sqrt' (20 * d / 7)
  unfold level
  rw [Nat.succ_eq_add_one] at this
  omega

/-- Levels below this one are not used. -/
def K0 : ℕ := 1000

/-- The monic irreducible polynomials of even degree at a used level. -/
structure Idx where
  f : (ZMod q)[X]
  monic : f.Monic
  irr : Irreducible f
  even : Even f.natDegree
  large : K0 ≤ level f.natDegree

/-- A monic irreducible polynomial of degree `2 * i + 1`. -/
noncomputable def g (hq : 4 ≤ q) (i : ℕ) : (ZMod q)[X] :=
  Classical.choose (show ∃ f : (ZMod q)[X], f ∈ irreducibles (ZMod q) (2 * i + 1) by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact ⟨X, monic_X, irreducible_X, natDegree_X⟩
    refine Set.nonempty_of_ncard_ne_zero (s := irreducibles (ZMod q) (2 * i + 1)) fun h => ?_
    have := le_card_irreducibles q hq (d := 2 * i + 1) (by omega)
    rw [h, mul_zero, Nat.le_zero, pow_eq_zero_iff (by omega)] at this
    omega)

variable {q} (hq : 4 ≤ q)

lemma g_spec (i : ℕ) : (g q hq i).Monic ∧ Irreducible (g q hq i) ∧
    (g q hq i).natDegree = 2 * i + 1 := Classical.choose_spec (p := fun f =>
      f ∈ irreducibles (ZMod q) (2 * i + 1)) _

instance (i : ℕ) : Fact (Irreducible (g q hq i)) := ⟨(g_spec hq i).2.1⟩

lemma g_coprime {i j : ℕ} (h : i ≠ j) : IsCoprime (g q hq i) (g q hq j) := by
  refine (g_spec hq i).2.1.coprime_iff_not_dvd.2 fun hd => h ?_
  have := (g_spec hq i).2.1.associated_of_dvd (g_spec hq j).2.1 hd
  have := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated this)
  rw [(g_spec hq i).2.2, (g_spec hq j).2.2] at this
  omega

lemma natDegree_prod_g (a b : ℕ) : (∏ i ∈ Ico a b, g q hq i).natDegree = b ^ 2 - a ^ 2 := by
  rw [natDegree_prod_of_monic _ _ fun i _ => (g_spec hq i).1,
    sum_congr rfl fun i _ => (g_spec hq i).2.2]
  have key : ∀ n, ∑ i ∈ range n, (2 * i + 1) = n ^ 2 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [sum_range_succ, ih]; ring
  rcases le_total a b with h | h
  · have := sum_range_add_sum_Ico (fun i => 2 * i + 1) h
    rw [key, key] at this
    omega
  · rw [Ico_eq_empty_of_le h, sum_empty, Nat.sub_eq_zero_of_le (Nat.pow_le_pow_left h 2)]

/-- Congruences modulo each `g i` give one modulo their product, which for a polynomial of small
degree forces equality. -/
lemma eq_of_mk_eq {a b : ℕ} {u v : (ZMod q)[X]}
    (h : ∀ i ∈ Ico a b, AdjoinRoot.mk (g q hq i) u = AdjoinRoot.mk (g q hq i) v)
    (hdeg : (u - v).natDegree < b ^ 2 - a ^ 2) : u = v := by
  by_contra hne
  have hdvd : ∏ i ∈ Ico a b, g q hq i ∣ u - v :=
    prod_dvd_of_coprime (fun i _ j _ hij => g_coprime hq hij)
      fun i hi => AdjoinRoot.mk_eq_mk.1 (h i hi)
  have := natDegree_le_of_dvd hdvd (sub_ne_zero.2 hne)
  rw [natDegree_prod_g] at this
  omega

lemma card_adjoinRoot (i : ℕ) : Nat.card (AdjoinRoot (g q hq i)) = q ^ (2 * i + 1) := by
  have hm := (g_spec hq i).1
  have := (AdjoinRoot.powerBasis' hm).finite
  rw [Module.natCard_eq_pow_finrank (K := ZMod q), (AdjoinRoot.powerBasis' hm).finrank,
    AdjoinRoot.powerBasis'_dim, (g_spec hq i).2.2, Nat.card_zmod]

instance (i : ℕ) : Finite (AdjoinRoot (g q hq i)) :=
  Nat.finite_of_card_ne_zero (by
    rw [card_adjoinRoot hq]
    exact pow_ne_zero _ (by omega))

lemma card_units_g (i : ℕ) : Nat.card (AdjoinRoot (g q hq i))ˣ = B q i := by
  rw [Nat.card_units, card_adjoinRoot, B]

/-- A generator of the unit group modulo `g i`. -/
noncomputable def ω (i : ℕ) : (AdjoinRoot (g q hq i))ˣ :=
  Classical.choose (IsCyclic.exists_generator (α := (AdjoinRoot (g q hq i))ˣ))

lemma orderOf_ω (i : ℕ) : orderOf (ω hq i) = B q i := by
  unfold ω
  rw [orderOf_eq_card_of_forall_mem_zpowers
    (Classical.choose_spec (IsCyclic.exists_generator (α := (AdjoinRoot (g q hq i))ˣ))),
    card_units_g]

lemma mk_ne_zero (f : Idx q) (i : ℕ) : AdjoinRoot.mk (g q hq i) f.f ≠ 0 := by
  rw [Ne, AdjoinRoot.mk_eq_zero]
  intro h
  have := (g_spec hq i).2.1.associated_of_dvd f.irr h
  have hdeg := natDegree_eq_of_degree_eq (degree_eq_degree_of_associated this)
  rw [(g_spec hq i).2.2] at hdeg
  have := f.even
  rw [← hdeg, Nat.even_add_one] at this
  exact this (even_two_mul i)

lemma exists_log (f : Idx q) (i : ℕ) :
    ∃ e < B q i, (ω hq i : AdjoinRoot (g q hq i)) ^ e = AdjoinRoot.mk (g q hq i) f.f := by
  have h := Classical.choose_spec (IsCyclic.exists_generator (α := (AdjoinRoot (g q hq i))ˣ))
    (Units.mk0 _ (mk_ne_zero hq f i))
  obtain ⟨n, hn⟩ := mem_powers_iff_mem_zpowers.2 h
  refine ⟨n % B q i, Nat.mod_lt _ (le_B (by omega) i), ?_⟩
  have : ω hq i ^ (n % B q i) = Units.mk0 _ (mk_ne_zero hq f i) := by
    rw [← orderOf_ω hq i, pow_mod_orderOf]
    exact hn
  have := congrArg Units.val this
  rwa [Units.val_pow_eq_pow_val, Units.val_mk0] at this

/-- The discrete logarithm of `f` modulo `g i`. -/
noncomputable def elog (f : Idx q) (i : ℕ) : ℕ := Classical.choose (exists_log hq f i)

lemma elog_lt (f : Idx q) (i : ℕ) : elog hq f i < B q i :=
  (Classical.choose_spec (exists_log hq f i)).1

lemma pow_elog (f : Idx q) (i : ℕ) :
    (ω hq i : AdjoinRoot (g q hq i)) ^ elog hq f i = AdjoinRoot.mk (g q hq i) f.f :=
  (Classical.choose_spec (exists_log hq f i)).2

/-- Pilatte's integer of `f` for the random digits `r` and leading digit `s`. -/
noncomputable def nval (f : Idx q) (r : ℕ → ℕ) (s : ℕ) : ℕ :=
  lower q (elog hq f) r (level f.f.natDegree) + s * H q (level f.f.natDegree)

/-- The values that `f` can take. -/
def Val (f : Idx q) (v : ℕ) : Prop :=
  ∃ r s, (∀ i, r i ∈ digits) ∧ 1 ≤ s ∧ s ≤ q ^ (3 * level f.f.natDegree) ∧ v = nval hq f r s

/-- Lemma 3.4(i): the size of the integers. -/
lemma Val.bounds (hq103 : 103 ≤ q) {f : Idx q} {v : ℕ} (h : Val hq f v) :
    q ^ (level f.f.natDegree ^ 2) ≤ v ∧
      v ≤ q ^ (level f.f.natDegree ^ 2 + 5 * level f.f.natDegree) := by
  obtain ⟨r, s, hr, hs1, hs2, rfl⟩ := h
  have hk : K0 ≤ level f.f.natDegree := f.large
  set k := level f.f.natDegree with hkd
  have h2 := two_mul_lower_lt (q := q) (e := elog hq f) (r := r) (k := k)
    (fun i _ => elog_lt hq f i) fun i _ => (digits_range _ (hr i)).2
  rw [nval, ← hkd]
  refine ⟨?_, ?_⟩
  · exact (pow_le_H (by omega) k).trans
      ((Nat.le_mul_of_pos_left _ hs1).trans (Nat.le_add_left _ _))
  have h3 : lower q (elog hq f) r k + s * H q k ≤ (q ^ (3 * k) + 1) * H q k := by
    rw [add_mul, one_mul, add_comm (q ^ (3 * k) * H q k)]
    exact Nat.add_le_add (by omega) (Nat.mul_le_mul_right _ hs2)
  have h4 : q ^ (3 * k) + 1 ≤ q ^ (3 * k + 1) := by
    have : 1 ≤ q ^ (3 * k) := Nat.one_le_pow _ _ (by omega)
    rw [pow_succ]
    have := Nat.mul_le_mul_left (q ^ (3 * k)) (by omega : 2 ≤ q)
    omega
  refine h3.trans ((Nat.mul_le_mul h4 (H_le hq103 k)).trans ?_)
  rw [← pow_add]
  refine Nat.pow_le_pow_right (by omega) ?_
  have : 1 ≤ k := le_trans (by norm_num [K0]) hk
  omega

omit [Fact q.Prime] in
/-- Sizes within a factor allowed by the bounds force the levels to be close. -/
lemma level_close {a b : ℕ} (h : q ^ (a ^ 2) ≤ q ^ (b ^ 2 + 5 * b + 1)) (hq2 : 2 ≤ q)
    (hb : 10 ≤ b) : a ≤ b + 2 := by
  have h1 := (Nat.pow_le_pow_iff_right (by omega)).1 h
  by_contra h2
  have h3 := Nat.pow_le_pow_left (show b + 3 ≤ a by omega) 2
  nlinarith

/-- A degree at level `k`. -/
lemma natDegree_le (f : Idx q) : 20 * f.f.natDegree < 7 * (level f.f.natDegree + 1) ^ 2 :=
  lt_level

/-- Lemma 3.4(ii): the integers determine the polynomials. -/
lemma Val.inj (hq103 : 103 ≤ q) {f f' : Idx q} {v : ℕ} (h : Val hq f v) (h' : Val hq f' v) :
    f.f = f'.f := by
  have hb := h.bounds hq hq103
  have hb' := h'.bounds hq hq103
  have hl : K0 ≤ level f.f.natDegree := f.large
  have hl' : K0 ≤ level f'.f.natDegree := f'.large
  have hd := natDegree_le f
  have hd' := natDegree_le f'
  obtain ⟨r, s, hr, -, -, hv⟩ := h
  obtain ⟨r', s', hr', -, -, hv'⟩ := h'
  set k1 := level f.f.natDegree with hk1
  set k2 := level f'.f.natDegree with hk2
  unfold K0 at hl hl'
  have c1 : k1 ≤ k2 + 2 := level_close (q := q) (hb.1.trans (hb'.2.trans
    (Nat.pow_le_pow_right (by omega) (by omega)))) (by omega) (by omega)
  have c2 : k2 ≤ k1 + 2 := level_close (q := q) (hb'.1.trans (hb.2.trans
    (Nat.pow_le_pow_right (by omega) (by omega)))) (by omega) (by omega)
  set k := min k1 k2 with hk
  have hmod : lower q (elog hq f) r k = lower q (elog hq f') r' k := by
    have e1 : v % H q k = lower q (elog hq f) r k := by
      rw [hv, nval, ← hk1]
      exact mod_H (min_le_left _ _) (fun i _ => elog_lt hq f i) fun i _ =>
        (digits_range _ (hr i)).2
    have e2 : v % H q k = lower q (elog hq f') r' k := by
      rw [hv', nval, ← hk2]
      exact mod_H (min_le_right _ _) (fun i _ => elog_lt hq f' i) fun i _ =>
        (digits_range _ (hr' i)).2
    rw [← e1, e2]
  have hdig := digits_eq_of_lower_eq (q := q) (by omega) (fun i _ => elog_lt hq f i)
    (fun i _ => (digits_range _ (hr i)).2) (fun i _ => elog_lt hq f' i)
    (fun i _ => (digits_range _ (hr' i)).2) hmod
  refine eq_of_mk_eq hq (a := 0) (b := k) (fun i hi => ?_) ?_
  · rw [← pow_elog hq f, ← pow_elog hq f', (hdig i (mem_Ico.1 hi).2).1]
  have hsub := natDegree_sub_le f.f f'.f
  have hdk : f.f.natDegree < k ^ 2 ∧ f'.f.natDegree < k ^ 2 := by
    have hkk : k1 ≤ k + 2 ∧ k2 ≤ k + 2 := by omega
    have h3 : 998 ≤ k := by omega
    have a1 := Nat.pow_le_pow_left (show k1 + 1 ≤ k + 3 by omega) 2
    have a2 := Nat.pow_le_pow_left (show k2 + 1 ≤ k + 3 by omega) 2
    have e : (k + 3) ^ 2 = k ^ 2 + 6 * k + 9 := by ring
    have a3 : 998 * k ≤ k ^ 2 := by rw [sq]; exact Nat.mul_le_mul_right _ h3
    omega
  rw [Nat.pow_two 0, Nat.zero_mul, Nat.sub_zero]
  omega

/-- The pair of digits of `n` number `i`. -/
def dig (q n i : ℕ) : ℕ := n % H q (i + 1) / H q i

omit [Fact q.Prime] in
lemma dig_of_mod {n i l d : ℕ} (hq2 : 2 ≤ q) (h : n % H q (i + 1) = l + d * H q i)
    (hl : l < H q i) : dig q n i = d := by
  rw [dig, h, Nat.add_mul_div_right _ _ (H_pos hq2 i), Nat.div_eq_of_lt hl, Nat.zero_add]

omit [Fact q.Prime] in
/-- A lower part with all pairs of digits in range is smaller than its place value. -/
lemma lower_lt {e r : ℕ → ℕ} {k : ℕ} (he : ∀ i < k, e i < B q i)
    (hr : ∀ i < k, r i ≤ 102) : lower q e r k < H q k := by
  induction k with
  | zero => simp [lower, H]
  | succ k ih =>
    have h1 := ih (fun i hi => he i (by omega)) fun i hi => hr i (by omega)
    have h2 : e k + B q k * r k + 1 ≤ 103 * B q k := by
      have := he k (by omega)
      have := Nat.mul_le_mul_left (B q k) (hr k (by omega))
      omega
    have h3 := Nat.mul_le_mul_right (H q k) h2
    have e1 : H q (k + 1) = 103 * B q k * H q k := by rw [H]; ring
    have e3 : (e k + B q k * r k + 1) * H q k = (e k + B q k * r k) * H q k + H q k := by ring
    rw [lower_succ, e1]
    omega

omit [Fact q.Prime] in
lemma dig_lower (hq2 : 2 ≤ q) {e r : ℕ → ℕ} {k t i : ℕ} (hi : i < k) (he : ∀ j < k, e j < B q j)
    (hr : ∀ j < k, r j ≤ 102) : dig q (lower q e r k + t * H q k) i = e i + B q i * r i := by
  have h1 : lower q e r (i + 1) < H q (i + 1) :=
    lower_lt (fun j hj => he j (by omega)) fun j hj => hr j (by omega)
  have h2 : H q (i + 1) ∣ ∑ j ∈ Ico (i + 1) k, (e j + B q j * r j) * H q j :=
    Finset.dvd_sum fun j hj => (H_dvd (mem_Ico.1 hj).1).mul_left _
  obtain ⟨u, hu⟩ := Nat.dvd_add h2 ((H_dvd (q := q) (show i + 1 ≤ k by omega)).mul_left t)
  have h3 : lower q e r k = lower q e r (i + 1) +
      ∑ j ∈ Ico (i + 1) k, (e j + B q j * r j) * H q j :=
    (sum_range_add_sum_Ico _ (by omega)).symm
  refine dig_of_mod hq2 (l := lower q e r i) ?_
    (lower_lt (fun j hj => he j (by omega)) fun j hj => hr j (by omega))
  rw [h3, add_assoc, hu, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h1, lower_succ]

/-- The digits of a sum of two values, below both levels and well above the smaller one. -/
lemma Val.sum_digits {f1 f2 : Idx q} {r1 r2 : ℕ → ℕ} {s1 s2 : ℕ} (hr1 : ∀ i, r1 i ∈ digits)
    (hr2 : ∀ i, r2 i ∈ digits) (hs2 : s2 ≤ q ^ (3 * level f2.f.natDegree))
    (h12 : level f2.f.natDegree ≤ level f1.f.natDegree) :
    (∀ i < level f2.f.natDegree,
      dig q (nval hq f1 r1 s1 + nval hq f2 r2 s2) i =
        (elog hq f1 i + elog hq f2 i) % B q i +
          B q i * (r1 i + r2 i + (elog hq f1 i + elog hq f2 i) / B q i)) ∧
    ∀ i, level f2.f.natDegree + 3 ≤ i → i < level f1.f.natDegree →
      dig q (nval hq f1 r1 s1 + nval hq f2 r2 s2) i = elog hq f1 i + B q i * r1 i := by
  have hq2 : 2 ≤ q := by omega
  have hr1' : ∀ i, r1 i ≤ 50 := fun i => (digits_range _ (hr1 i)).2
  have hr2' : ∀ i, r2 i ≤ 50 := fun i => (digits_range _ (hr2 i)).2
  set k1 := level f1.f.natDegree with hk1
  set k2 := level f2.f.natDegree with hk2
  -- splitting off the places from `j` on
  have split : ∀ (e r : ℕ → ℕ) (k s j : ℕ), j ≤ k →
      ∃ t, lower q e r k + s * H q k = lower q e r j + t * H q j := by
    intro e r k s j hj
    have h1 : H q j ∣ ∑ i ∈ Ico j k, (e i + B q i * r i) * H q i :=
      Finset.dvd_sum fun i hi => (H_dvd (mem_Ico.1 hi).1).mul_left _
    obtain ⟨t, ht⟩ := Nat.dvd_add h1 ((H_dvd (q := q) hj).mul_left s)
    refine ⟨t, ?_⟩
    have h2 : lower q e r k = lower q e r j + ∑ i ∈ Ico j k, (e i + B q i * r i) * H q i :=
      (sum_range_add_sum_Ico _ hj).symm
    rw [h2, add_assoc, ht, mul_comm]
  refine ⟨fun i hi => ?_, fun i hi hi1 => ?_⟩
  · set E : ℕ → ℕ := fun j => (elog hq f1 j + elog hq f2 j) % B q j with hE
    set R : ℕ → ℕ := fun j => r1 j + r2 j + (elog hq f1 j + elog hq f2 j) / B q j with hR
    have hcar : ∀ j, (elog hq f1 j + elog hq f2 j) / B q j ≤ 1 := by
      intro j
      have h1 := elog_lt hq f1 j
      have h2 := elog_lt hq f2 j
      have : (elog hq f1 j + elog hq f2 j) / B q j < 2 :=
        Nat.div_lt_of_lt_mul (by omega)
      omega
    have hsum : lower q (elog hq f1) r1 k2 + lower q (elog hq f2) r2 k2 = lower q E R k2 := by
      rw [lower, lower, lower, ← sum_add_distrib]
      refine sum_congr rfl fun j _ => ?_
      rw [← add_mul]
      congr 1
      have := Nat.mod_add_div (elog hq f1 j + elog hq f2 j) (B q j)
      simp only [hE, hR]
      rw [mul_add, mul_add]
      omega
    obtain ⟨t, ht⟩ := split (elog hq f1) r1 k1 s1 k2 h12
    have htot : nval hq f1 r1 s1 + nval hq f2 r2 s2 = lower q E R k2 + (t + s2) * H q k2 := by
      rw [nval, nval, ← hk1, ← hk2, ht, ← hsum]
      ring
    rw [htot]
    refine dig_lower hq2 hi (fun j _ => Nat.mod_lt _ (le_B hq2 j)) fun j _ => ?_
    have := hr1' j
    have := hr2' j
    have := hcar j
    simp only [hR]
    omega
  · -- the smaller value only occupies the low places
    have hv2 : nval hq f2 r2 s2 ≤ H q (k2 + 2) := by
      have h1 := lower_lt (q := q) (e := elog hq f2) (r := r2) (k := k2)
        (fun j _ => elog_lt hq f2 j) fun j _ => (hr2' j).trans (by omega)
      have h2 : q ^ (3 * k2) + 1 ≤ 103 * B q k2 * (103 * B q (k2 + 1)) := by
        have hb : ∀ j, q ^ (2 * j + 1) ≤ 103 * B q j := by
          intro j
          have : 2 ≤ q ^ (2 * j + 1) := hq2.trans (Nat.le_self_pow (by omega) _)
          unfold B; omega
        have h3 := Nat.mul_le_mul (hb k2) (hb (k2 + 1))
        rw [← pow_add] at h3
        refine le_trans ?_ h3
        have h4 : q ^ (3 * k2) < q ^ (2 * k2 + 1 + (2 * (k2 + 1) + 1)) :=
          Nat.pow_lt_pow_right (by omega) (by omega)
        omega
      have h5 : H q (k2 + 2) = H q k2 * (103 * B q k2 * (103 * B q (k2 + 1))) := by
        rw [H, H]; ring
      have h6 := Nat.mul_le_mul_left (H q k2) h2
      have h7 := Nat.mul_le_mul_right (H q k2) hs2
      rw [nval, ← hk2]
      have e : H q k2 * (q ^ (3 * k2) + 1) = q ^ (3 * k2) * H q k2 + H q k2 := by ring
      omega
    have h2H : 2 * nval hq f2 r2 s2 ≤ H q i := by
      have h1 : 2 * H q (k2 + 2) ≤ H q (k2 + 3) := by
        rw [show k2 + 3 = k2 + 2 + 1 from rfl, H, mul_comm 2]
        refine Nat.mul_le_mul_left _ ?_
        have := le_B (q := q) hq2 (k2 + 2)
        omega
      have h2 := H_mono (q := q) hq2 hi
      omega
    obtain ⟨t, ht⟩ := split (elog hq f1) r1 k1 s1 (i + 1) hi1
    have hl := two_mul_lower_lt (q := q) (e := elog hq f1) (r := r1) (k := i)
      (fun j _ => elog_lt hq f1 j) fun j _ => hr1' j
    have hl1 := two_mul_lower_lt (q := q) (e := elog hq f1) (r := r1) (k := i + 1)
      (fun j _ => elog_lt hq f1 j) fun j _ => hr1' j
    have hbig : 2 * H q i ≤ H q (i + 1) := by
      rw [H, mul_comm 2]
      refine Nat.mul_le_mul_left _ ?_
      have := le_B (q := q) hq2 i
      omega
    refine dig_of_mod hq2 (l := lower q (elog hq f1) r1 i + nval hq f2 r2 s2) ?_ (by omega)
    have htot : nval hq f1 r1 s1 + nval hq f2 r2 s2 =
        (lower q (elog hq f1) r1 (i + 1) + nval hq f2 r2 s2) + t * H q (i + 1) := by
      rw [show nval hq f1 r1 s1 = lower q (elog hq f1) r1 (i + 1) + t * H q (i + 1) from ht]
      ring
    have hlt : lower q (elog hq f1) r1 (i + 1) + nval hq f2 r2 s2 < H q (i + 1) := by omega
    rw [htot, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hlt, lower_succ]
    ring

/-- The two degree estimates of Lemma 4.1 cannot both hold, since `c = 7 / 20` is small enough. -/
lemma level_contradiction {a b : ℕ} (ha : 1000 ≤ a) (hb : 1000 ≤ b)
    (g1 : 20 * (b - 5) ^ 2 ≤ 7 * (a + 3) ^ 2 + 7 * (b + 6) ^ 2)
    (g2 : 20 * (a - 2) ^ 2 ≤ 7 * (a + 3) ^ 2 + 20 * (b + 8) ^ 2) : False := by
  obtain ⟨x, rfl⟩ : ∃ x, a = x + 1000 := ⟨a - 1000, by omega⟩
  obtain ⟨y, rfl⟩ : ∃ y, b = y + 1000 := ⟨b - 1000, by omega⟩
  rw [show y + 1000 - 5 = y + 995 by omega] at g1
  rw [show x + 1000 - 2 = x + 998 by omega] at g2
  nlinarith

/-- Lemma 4.1 with the two values on each side ordered by level. -/
lemma Val.sidon_ordered (hq103 : 103 ≤ q) {f1 f2 f3 f4 : Idx q} {v1 v2 v3 v4 : ℕ}
    (h1 : Val hq f1 v1) (h2 : Val hq f2 v2) (h3 : Val hq f3 v3) (h4 : Val hq f4 v4)
    (hsum : v1 + v2 = v3 + v4) (h12 : level f2.f.natDegree ≤ level f1.f.natDegree)
    (h34 : level f4.f.natDegree ≤ level f3.f.natDegree) :
    f1.f = f3.f ∨ f1.f * f2.f = f3.f * f4.f := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨hne, hne2⟩ := hcon
  have hb1 := h1.bounds hq hq103
  have hb2 := h2.bounds hq hq103
  have hb3 := h3.bounds hq hq103
  have hb4 := h4.bounds hq hq103
  have d1 := natDegree_le f1
  have d2 := natDegree_le f2
  have d3 := natDegree_le f3
  have d4 := natDegree_le f4
  have l1 : 1000 ≤ level f1.f.natDegree := f1.large
  have l2 : 1000 ≤ level f2.f.natDegree := f2.large
  have l3 : 1000 ≤ level f3.f.natDegree := f3.large
  have l4 : 1000 ≤ level f4.f.natDegree := f4.large
  obtain ⟨r1, s1, hr1, -, hs1, e1⟩ := h1
  obtain ⟨r2, s2, hr2, -, hs2, e2⟩ := h2
  obtain ⟨r3, s3, hr3, -, hs3, e3⟩ := h3
  obtain ⟨r4, s4, hr4, -, hs4, e4⟩ := h4
  have A := Val.sum_digits hq (s1 := s1) hr1 hr2 hs2 h12
  have C := Val.sum_digits hq (s1 := s3) hr3 hr4 hs4 h34
  rw [← e1, ← e2] at A
  rw [← e3, ← e4, ← hsum] at C
  set k1 := level f1.f.natDegree with hk1
  set k2 := level f2.f.natDegree with hk2
  set k3 := level f3.f.natDegree with hk3
  set k4 := level f4.f.natDegree with hk4
  -- the two larger levels are close
  have close : ∀ a b : ℕ, 10 ≤ b → ∀ u v : ℕ, q ^ (a ^ 2) ≤ u →
      v ≤ q ^ (b ^ 2 + 5 * b) → u ≤ 2 * v → a ≤ b + 2 := by
    intro a b hb u v hu hv huv
    refine level_close (q := q) (hu.trans (huv.trans ?_)) (by omega) hb
    rw [pow_succ, mul_comm]
    exact Nat.mul_le_mul hv (by omega)
  have b2le : v2 ≤ q ^ (k1 ^ 2 + 5 * k1) := hb2.2.trans (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add (Nat.pow_le_pow_left h12 2) (Nat.mul_le_mul_left _ h12)))
  have b4le : v4 ≤ q ^ (k3 ^ 2 + 5 * k3) := hb4.2.trans (Nat.pow_le_pow_right (by omega)
    (Nat.add_le_add (Nat.pow_le_pow_left h34 2) (Nat.mul_le_mul_left _ h34)))
  have c13 : k1 ≤ k3 + 2 := by
    refine close k1 k3 (by omega) (v1 + v2) (q ^ (k3 ^ 2 + 5 * k3))
      (hb1.1.trans (Nat.le_add_right _ _)) le_rfl ?_
    have := hb3.2
    omega
  have c31 : k3 ≤ k1 + 2 := by
    refine close k3 k1 (by omega) (v3 + v4) (q ^ (k1 ^ 2 + 5 * k1))
      (hb3.1.trans (Nat.le_add_right _ _)) le_rfl ?_
    have := hb1.2
    omega
  -- the two smaller levels are close, because the digit set is sum-free
  have c24 : ∀ a b c d : ℕ → ℕ, (∀ i, a i ∈ digits) → (∀ i, b i ∈ digits) →
      (∀ i, c i ∈ digits) → ∀ (i x y : ℕ), 1 ≤ B q i → x < B q i → y < B q i → d i ≤ 1 →
      x + B q i * a i = y + B q i * (b i + c i + d i) → False := by
    intro a b c d ha hb hc i x y hB hx hy hd h
    have h5 := congrArg (· / B q i) h
    rw [Nat.add_mul_div_left _ _ hB, Nat.add_mul_div_left _ _ hB, Nat.div_eq_of_lt hx,
      Nat.div_eq_of_lt hy, Nat.zero_add, Nat.zero_add] at h5
    have h6 := digits_sumfree _ (hb i) _ (hc i)
    rcases (by omega : d i = 0 ∨ d i = 1) with h0 | h0 <;> rw [h0] at h5
    · exact h6.1 (by rw [add_zero] at h5; exact h5 ▸ ha i)
    · exact h6.2 (h5 ▸ ha i)
  have hcar : ∀ (f f' : Idx q) i, (elog hq f i + elog hq f' i) / B q i ≤ 1 := by
    intro f f' i
    have h1 := elog_lt hq f i
    have h2 := elog_lt hq f' i
    have : (elog hq f i + elog hq f' i) / B q i < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  have hq2 : 2 ≤ q := by omega
  have k42 : k4 ≤ k2 + 5 := by
    by_contra h
    have h5 := A.2 (k2 + 3) le_rfl (by omega)
    have h6 := C.1 (k2 + 3) (by omega)
    exact c24 r1 r3 r4 (fun i => (elog hq f3 i + elog hq f4 i) / B q i) hr1 hr3 hr4 (k2 + 3) _ _
      (le_B hq2 _) (elog_lt hq f1 _) (Nat.mod_lt _ (le_B hq2 _)) (hcar _ _ _) (h5.symm.trans h6)
  have k24 : k2 ≤ k4 + 5 := by
    by_contra h
    have h5 := C.2 (k4 + 3) le_rfl (by omega)
    have h6 := A.1 (k4 + 3) (by omega)
    exact c24 r3 r1 r2 (fun i => (elog hq f1 i + elog hq f2 i) / B q i) hr3 hr1 hr2 (k4 + 3) _ _
      (le_B hq2 _) (elog_lt hq f3 _) (Nat.mod_lt _ (le_B hq2 _)) (hcar _ _ _) (h5.symm.trans h6)
  -- first congruence: the products agree modulo the low moduli
  have hlow : (min k2 k4) ^ 2 ≤ (f1.f * f2.f - f3.f * f4.f).natDegree := by
    by_contra h
    refine hne2 (eq_of_mk_eq hq (a := 0) (b := min k2 k4) (fun i hi => ?_)
      (by rw [Nat.pow_two 0, Nat.zero_mul, Nat.sub_zero]; omega))
    have hi' := (mem_Ico.1 hi).2
    have h5 := (A.1 i (by omega)).symm.trans (C.1 i (by omega))
    have h6 := congrArg (· % B q i) h5
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_mod, Nat.mod_mod] at h6
    have h7 : ω hq i ^ (elog hq f1 i + elog hq f2 i) = ω hq i ^ (elog hq f3 i + elog hq f4 i) := by
      rw [pow_eq_pow_iff_modEq, orderOf_ω]
      exact h6
    have h8 := congrArg Units.val h7
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, pow_add, pow_elog] at h8
    rw [map_mul, map_mul]
    exact h8
  -- second congruence: the larger polynomials agree modulo the high moduli
  have hhigh : (min k1 k3) ^ 2 - (max k2 k4 + 3) ^ 2 ≤ (f1.f - f3.f).natDegree := by
    by_contra h
    refine hne (eq_of_mk_eq hq (a := max k2 k4 + 3) (b := min k1 k3) (fun i hi => ?_) (by omega))
    obtain ⟨hi1, hi2⟩ := mem_Ico.1 hi
    have h5 := (A.2 i (by omega) (by omega)).symm.trans (C.2 i (by omega) (by omega))
    have h6 := congrArg (· % B q i) h5
    rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (elog_lt hq f1 i),
      Nat.mod_eq_of_lt (elog_lt hq f3 i)] at h6
    rw [← pow_elog hq f1, ← pow_elog hq f3, h6]
  -- the degrees are too small for both
  have up1 := (natDegree_sub_le _ _).trans (max_le_max
    (natDegree_mul_le (p := f1.f) (q := f2.f)) (natDegree_mul_le (p := f3.f) (q := f4.f)))
  have up2 := natDegree_sub_le f1.f f3.f
  have m1 := Nat.pow_le_pow_left (show k3 + 1 ≤ k1 + 3 by omega) 2
  have m2 := Nat.pow_le_pow_left (show k4 + 1 ≤ k2 + 6 by omega) 2
  have m3 := Nat.pow_le_pow_left (show k1 + 1 ≤ k1 + 3 by omega) 2
  have m4 := Nat.pow_le_pow_left (show k2 + 1 ≤ k2 + 6 by omega) 2
  have m5 := Nat.pow_le_pow_left (show k2 - 5 ≤ min k2 k4 by omega) 2
  have m6 := Nat.pow_le_pow_left (show k1 - 2 ≤ min k1 k3 by omega) 2
  have m7 := Nat.pow_le_pow_left (show max k2 k4 + 3 ≤ k2 + 8 by omega) 2
  have g1 : 20 * (k2 - 5) ^ 2 ≤ 7 * (k1 + 3) ^ 2 + 7 * (k2 + 6) ^ 2 := by omega
  have g2 : 20 * (k1 - 2) ^ 2 ≤ 7 * (k1 + 3) ^ 2 + 20 * (k2 + 8) ^ 2 := by omega
  exact level_contradiction (by omega) (by omega) g1 g2

/-- Lemma 4.1: the Sidon property, for every choice of the random digits. -/
lemma Val.sidon (hq103 : 103 ≤ q) {f1 f2 f3 f4 : Idx q} {v1 v2 v3 v4 : ℕ}
    (h1 : Val hq f1 v1) (h2 : Val hq f2 v2) (h3 : Val hq f3 v3) (h4 : Val hq f4 v4)
    (hsum : v1 + v2 = v3 + v4) (hfun : ∀ f f' : Idx q, f.f = f'.f → ∀ v v' : ℕ,
      (v, f) ∈ [(v1, f1), (v2, f2), (v3, f3), (v4, f4)] →
      (v', f') ∈ [(v1, f1), (v2, f2), (v3, f3), (v4, f4)] → v = v') :
    (v1 = v3 ∧ v2 = v4) ∨ (v1 = v4 ∧ v2 = v3) := by
  -- order both sides by level
  have key : ∀ (g1 g2 g3 g4 : Idx q) (u1 u2 u3 u4 : ℕ), Val hq g1 u1 → Val hq g2 u2 →
      Val hq g3 u3 → Val hq g4 u4 → u1 + u2 = u3 + u4 →
      level g2.f.natDegree ≤ level g1.f.natDegree →
      level g4.f.natDegree ≤ level g3.f.natDegree →
      (g1.f = g3.f → u1 = u3) → (g1.f = g4.f → u1 = u4) → (g2.f = g3.f → u2 = u3) →
      (g2.f = g4.f → u2 = u4) → (u1 = u3 ∧ u2 = u4) ∨ (u1 = u4 ∧ u2 = u3) := by
    intro g1 g2 g3 g4 u1 u2 u3 u4 a1 a2 a3 a4 hs h12 h34 f13 f14 f23 f24
    rcases a1.sidon_ordered hq hq103 a2 a3 a4 hs h12 h34 with h | h
    · have := f13 h; omega
    have hp : Prime g1.f := g1.irr.prime
    rcases hp.dvd_or_dvd (h ▸ dvd_mul_right g1.f g2.f) with h' | h'
    · have := f13 (eq_of_monic_of_associated g1.monic g3.monic
        (g1.irr.associated_of_dvd g3.irr h'))
      omega
    · have := f14 (eq_of_monic_of_associated g1.monic g4.monic
        (g1.irr.associated_of_dvd g4.irr h'))
      omega
  have f13 := fun h => hfun f1 f3 h v1 v3 (by simp) (by simp)
  have f14 := fun h => hfun f1 f4 h v1 v4 (by simp) (by simp)
  have f23 := fun h => hfun f2 f3 h v2 v3 (by simp) (by simp)
  have f24 := fun h => hfun f2 f4 h v2 v4 (by simp) (by simp)
  rcases le_total (level f2.f.natDegree) (level f1.f.natDegree) with h12 | h12 <;>
    rcases le_total (level f4.f.natDegree) (level f3.f.natDegree) with h34 | h34
  · exact key f1 f2 f3 f4 v1 v2 v3 v4 h1 h2 h3 h4 hsum h12 h34 f13 f14 f23 f24
  · have := key f1 f2 f4 f3 v1 v2 v4 v3 h1 h2 h4 h3 (by omega) h12 h34 f14 f13 f24 f23
    omega
  · have := key f2 f1 f3 f4 v2 v1 v3 v4 h2 h1 h3 h4 (by omega) h12 h34 f23 f24 f13 f14
    omega
  · have := key f2 f1 f4 f3 v2 v1 v4 v3 h2 h1 h4 h3 (by omega) h12 h34 f24 f23 f14 f13
    omega

end ErdosNathansonSimultaneousOrders
