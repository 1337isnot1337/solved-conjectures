import Conjectures.ErdosNathansonSimultaneousOrders.PilatteRandom
import Mathlib.Data.Nat.Nth

/-!
# Representations by three elements in Pilatte's random set

The primes admissible here are those other than `103` which divide no `q ^ odd - 1`; there are
infinitely many. This module turns a triple of polynomials with a prescribed product into a
representation of a target by three values in prescribed residue classes, shows that triples sharing
a polynomial coincide, and bounds the probability of a representation from below (`pilatte.md`,
"Specifying the residues" and "Counting and reducing the size").
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial MeasureTheory Filter
open scoped ENNReal

variable {q : ℕ} [Fact q.Prime] (hq : 4 ≤ q)

variable (q) in
/-- The admissible primes of the construction for `w = 3`. -/
def pprimes : Set ℕ := {ℓ | ℓ.Prime ∧ ℓ ≠ 103 ∧ ∀ i, ¬ ℓ ∣ B q i}

omit [Fact q.Prime] in
lemma infinite_pprimes (hodd : Odd q) (hq2 : 2 ≤ q) : (pprimes q).Infinite := by
  have key : ∀ j : ℕ, 1 ≤ j → ∃ ℓ : ℕ, ℓ.Prime ∧ orderOf (q : ZMod ℓ) = 2 ^ (j + 1) := by
    intro j hj
    obtain ⟨N, hN⟩ : ∃ N, q ^ 2 ^ j = N := ⟨_, rfl⟩
    have hsq : ∃ m, q ^ 2 ^ j = (2 * m + 1) ^ 2 := by
      have h1 : Odd (q ^ 2 ^ (j - 1)) := hodd.pow
      obtain ⟨m, hm⟩ := h1
      refine ⟨m, ?_⟩
      rw [← hm, ← pow_mul, ← pow_succ, Nat.sub_add_cancel hj]
    obtain ⟨m, hm⟩ := hsq
    have hmpos : 1 ≤ m := by
      have h2 : 2 ≤ q ^ 2 ^ j := hq2.trans (Nat.le_self_pow (pow_ne_zero _ two_ne_zero) _)
      rw [hm] at h2
      rcases Nat.eq_zero_or_pos m with rfl | h
      · norm_num at h2
      · exact h
    -- half of `q ^ 2 ^ j + 1` is odd and larger than one
    set h := 2 * (m * m + m) + 1 with hh
    have h2h : q ^ 2 ^ j + 1 = 2 * h := by rw [hm, hh]; ring
    have h1 : h ≠ 1 := by
      have := Nat.mul_le_mul hmpos hmpos
      omega
    set ℓ := h.minFac with hℓ
    have hp : ℓ.Prime := Nat.minFac_prime h1
    have hℓ2 : ℓ ≠ 2 := by
      intro h2
      have : 2 ∣ h := h2 ▸ Nat.minFac_dvd h
      omega
    have : Fact ℓ.Prime := ⟨hp⟩
    have : Fact (2 < ℓ) := ⟨lt_of_le_of_ne hp.two_le hℓ2.symm⟩
    have hneg : (q : ZMod ℓ) ^ 2 ^ j = -1 := by
      have h0 : ((q ^ 2 ^ j + 1 : ℕ) : ZMod ℓ) = 0 := by
        rw [ZMod.natCast_eq_zero_iff, h2h]
        exact (Nat.minFac_dvd h).mul_left 2
      push_cast at h0
      exact eq_neg_of_add_eq_zero_left h0
    refine ⟨ℓ, hp, orderOf_eq_prime_pow ?_ ?_⟩
    · rw [hneg]
      exact ZMod.neg_one_ne_one
    · rw [pow_succ, pow_mul, hneg, neg_one_sq]
  choose! ℓ hℓp hℓo using key
  have hinj : Set.InjOn ℓ (Set.Ici 1) := by
    intro a ha b hb h
    have := hℓo a ha
    rw [h, hℓo b hb] at this
    have := Nat.pow_right_injective le_rfl this
    omega
  refine (((Set.Ici_infinite 1).image hinj).sdiff (Set.finite_singleton 103)).mono ?_
  rintro _ ⟨⟨j, hj, rfl⟩, h103⟩
  refine ⟨hℓp j hj, h103, fun i hd => ?_⟩
  have h1 : (q : ZMod (ℓ j)) ^ (2 * i + 1) = 1 := by
    have h0 : ((B q i : ℕ) : ZMod (ℓ j)) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 hd
    rw [B, Nat.cast_sub (Nat.one_le_pow _ _ (by omega))] at h0
    push_cast at h0
    exact sub_eq_zero.1 h0
  have h2 := orderOf_dvd_of_pow_eq_one h1
  rw [hℓo j hj] at h2
  have h3 : 2 ∣ 2 * i + 1 := (dvd_pow_self 2 (by omega)).trans h2
  omega

omit [Fact q.Prime] in
/-- Admissible moduli are prime to the place values. -/
lemma coprime_H {m : ℕ} (hm : Admissible (pprimes q) m) (k : ℕ) : Nat.Coprime (H q k) m := by
  induction k with
  | zero => simp [H]
  | succ k ih =>
    rw [H]
    refine ih.mul_left (Nat.coprime_of_dvd fun ℓ hℓ h1 h2 => ?_)
    obtain ⟨-, h103, hB⟩ := hm.2 ℓ hℓ h2
    rcases hℓ.dvd_mul.1 h1 with h | h
    · exact h103 ((Nat.prime_dvd_prime_iff_eq hℓ (by decide)).1 h)
    · exact hB k h

/-- Choosing a leading digit in a prescribed class. -/
lemma exists_lead {a m : ℕ} (hm : 0 < m) (h : Nat.Coprime a m) (l r : ℕ) :
    ∃ s, 1 ≤ s ∧ s ≤ m ∧ (l + s * a) % m = r % m := by
  have : NeZero m := ⟨hm.ne'⟩
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime a m).2 h
  set x : ZMod m := ((r : ZMod m) - l) * (u⁻¹ : (ZMod m)ˣ) with hx
  have key : ∀ s : ℕ, (s : ZMod m) = x → (l + s * a) % m = r % m := by
    intro s hs
    refine (ZMod.natCast_eq_natCast_iff _ _ _).1 ?_
    push_cast
    rw [hs, ← hu, hx, Units.inv_mul_cancel_right]
    ring
  by_cases h0 : x.val = 0
  · refine ⟨m, hm, le_rfl, key m ?_⟩
    rw [ZMod.natCast_self, (ZMod.val_eq_zero x).1 h0]
  · exact ⟨x.val, Nat.pos_of_ne_zero h0, (ZMod.val_lt x).le, key _ (ZMod.natCast_zmod_val x)⟩

omit [Fact q.Prime] in
/-- For the discrete logarithms of three polynomials whose sum reduces to the digits `x`, the
random digits can be chosen so that the lower parts add up to the prescribed expansion. -/
lemma exists_digits {k : ℕ} {e : Fin 3 → ℕ → ℕ} {x y : ℕ → ℕ}
    (he : ∀ j i, e j i < B q i) (hxy : ∀ i < k, x i < B q i ∧ 35 ≤ y i ∧ y i < 138)
    (hsum : ∀ i < k, (∑ j, e j i) % B q i = x i) :
    ∃ r : Fin 3 → ℕ → ℕ, (∀ j i, r j i ∈ digits) ∧
      ∑ j, lower q (e j) (r j) k = ∑ i ∈ range k, (x i + B q i * y i) * H q i := by
  have key : ∀ i, ∃ d : Fin 3 → ℕ, (∀ j, d j ∈ digits) ∧
      (i < k → (∑ j, e j i) + B q i * ∑ j, d j = x i + B q i * y i) := by
    intro i
    by_cases hi : i < k
    swap
    · exact ⟨fun _ => 10, fun _ => (by decide : 10 ∈ digits), fun h => absurd h hi⟩
    obtain ⟨-, hy1, hy2⟩ := hxy i hi
    set κ := (∑ j, e j i) / B q i with hκ
    have hκ2 : κ ≤ 2 := by
      have : κ < 3 := by
        refine Nat.div_lt_of_lt_mul ?_
        rw [Fin.sum_univ_three]
        have := he 0 i
        have := he 1 i
        have := he 2 i
        omega
      omega
    have h0 := Nat.mod_add_div (∑ j, e j i) (B q i)
    rw [hsum i hi, ← hκ] at h0
    clear_value κ
    obtain ⟨a, ha, b, hb, c, hc, habc⟩ := exists_three_digits (n := y i - κ) (by omega) (by omega)
    refine ⟨![a, b, c], fun j => by fin_cases j <;> assumption, fun _ => ?_⟩
    have h2 : ∑ j, ![a, b, c] j = y i - κ := by
      rw [Fin.sum_univ_three]
      simpa using habc
    rw [h2, ← h0, add_assoc, ← mul_add, Nat.add_sub_cancel' (by omega : κ ≤ y i)]
  choose d hd hsumd using key
  refine ⟨fun j i => d i j, fun j i => hd i j, ?_⟩
  unfold lower
  rw [sum_comm]
  refine sum_congr rfl fun i hi => ?_
  rw [← sum_mul, sum_add_distrib, ← mul_sum, hsumd i (mem_range.1 hi)]

/-- The even degree used at level `k`. -/
def deg (k : ℕ) : ℕ := 2 * ((7 * k ^ 2 + 39) / 40)

lemma deg_spec {k : ℕ} (hk : 1000 ≤ k) :
    Even (deg k) ∧ 7 * k ^ 2 ≤ 20 * deg k ∧ deg k ≤ k ^ 2 ∧ 2 * deg k < k ^ 2 ∧
      level (deg k) = k := by
  have h2 : 1000000 ≤ k ^ 2 := by
    have := Nat.pow_le_pow_left hk 2
    omega
  have h1 : 7 * k ^ 2 ≤ 20 * deg k := by unfold deg; omega
  have h3 : 20 * deg k < 7 * k ^ 2 + 40 := by unfold deg; omega
  refine ⟨even_two_mul _, h1, by omega, by omega, ?_⟩
  unfold level
  refine (Nat.eq_sqrt'.2 ⟨by omega, ?_⟩).symm
  have e : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
  omega

/-- The product of a triple determines the triple. -/
lemma triples_disjoint {k : ℕ} (hk : 1000 ≤ k) {a : (ZMod q)[X] ⧸ Ideal.span {modulus hq k}}
    {S T : Finset (ZMod q)[X]} (hS : S ∈ triples (ZMod q) (deg k) (modulus hq k) a)
    (hT : T ∈ triples (ZMod q) (deg k) (modulus hq k) a) {f : (ZMod q)[X]} (hfS : f ∈ S)
    (hfT : f ∈ T) : S = T := by
  obtain ⟨hS3, hSi, hSp⟩ := hS
  obtain ⟨hT3, hTi, hTp⟩ := hT
  have hf := hSi hfS
  obtain ⟨heven, -, -, h2d, -⟩ := deg_spec hk
  -- the other two members
  have hsplit : ∀ U : Finset (ZMod q)[X], U.card = 3 → f ∈ U →
      ∃ u v, u ≠ v ∧ U = {f, u, v} ∧ u ≠ f ∧ v ≠ f := by
    intro U hU hfU
    have h2 : (U.erase f).card = 2 := by rw [card_erase_of_mem hfU, hU]
    obtain ⟨u, v, huv, h⟩ := card_eq_two.1 h2
    have hu : u ∈ U.erase f := by rw [h]; simp
    have hv : v ∈ U.erase f := by rw [h]; simp
    refine ⟨u, v, huv, ?_, (mem_erase.1 hu).1, (mem_erase.1 hv).1⟩
    rw [← insert_erase hfU, h]
  obtain ⟨u, v, huv, rfl, huf, hvf⟩ := hsplit S hS3 hfS
  obtain ⟨u', v', huv', rfl, huf', hvf'⟩ := hsplit T hT3 hfT
  have hu : u ∈ irreducibles (ZMod q) (deg k) := hSi (by simp)
  have hv : v ∈ irreducibles (ZMod q) (deg k) := hSi (by simp)
  have hu' : u' ∈ irreducibles (ZMod q) (deg k) := hTi (by simp)
  have hv' : v' ∈ irreducibles (ZMod q) (deg k) := hTi (by simp)
  have hprod : ∀ b c : (ZMod q)[X], b ≠ f → c ≠ f → b ≠ c →
      ∏ x ∈ ({f, b, c} : Finset _), Ideal.Quotient.mk (Ideal.span {modulus hq k}) x =
        Ideal.Quotient.mk _ (f * (b * c)) := by
    intro b c hb hc hbc
    rw [prod_insert (by simp [hb.symm, hc.symm]), prod_pair hbc, map_mul, map_mul]
  rw [hprod u v huf hvf huv] at hSp
  rw [hprod u' v' huf' hvf' huv'] at hTp
  have hdvd := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 (hSp.trans hTp.symm))
  have hmul : u * v = u' * v' := by
    refine eq_of_mk_eq hq (a := 0) (b := k) (fun i hi => ?_) ?_
    · have hik : i < k := (mem_Ico.1 hi).2
      have h1 : g q hq i ∣ f * (u * v) - f * (u' * v') :=
        (dvd_prod_of_mem _ (mem_range.2 hik)).trans hdvd
      rw [← AdjoinRoot.mk_eq_mk, map_mul _ f, map_mul _ f] at h1
      refine mul_left_cancel₀ (a := AdjoinRoot.mk (g q hq i) f) ?_ h1
      have hlev : level f.natDegree = k := by
        rw [hf.2.2]
        exact (deg_spec hk).2.2.2.2
      exact mk_ne_zero hq ⟨f, hf.1, hf.2.1, hf.2.2 ▸ heven, by unfold K0; omega⟩ i
    · have h1 := natDegree_sub_le (u * v) (u' * v')
      have h2 := natDegree_mul_le (p := u) (q := v)
      have h3 := natDegree_mul_le (p := u') (q := v')
      rw [hu.2.2, hv.2.2] at h2
      rw [hu'.2.2, hv'.2.2] at h3
      rw [Nat.pow_two 0, Nat.zero_mul, Nat.sub_zero]
      omega
  have hmem : ∀ w ∈ irreducibles (ZMod q) (deg k), w ∣ u' * v' → w = u' ∨ w = v' := by
    intro w hw h
    rcases hw.2.1.prime.dvd_or_dvd h with h | h
    · exact Or.inl (eq_of_monic_of_associated hw.1 hu'.1 (hw.2.1.associated_of_dvd hu'.2.1 h))
    · exact Or.inr (eq_of_monic_of_associated hw.1 hv'.1 (hw.2.1.associated_of_dvd hv'.2.1 h))
  have h1 := hmem u hu (hmul ▸ dvd_mul_right _ _)
  have h2 := hmem v hv (hmul ▸ dvd_mul_left _ _)
  have hsub : ({u, v} : Finset (ZMod q)[X]) ⊆ {u', v'} := by
    intro w hw
    rw [mem_insert, mem_singleton] at hw ⊢
    rcases hw with rfl | rfl <;> assumption
  have heq := eq_of_subset_of_card_le hsub (by rw [card_pair huv, card_pair huv'])
  exact congrArg (insert f) heq

/-- The data of one representation: three polynomials and their parameters. -/
structure Rep (m z : ℕ) (r : Fin 3 → ℕ) (k : ℕ) where
  f : Fin 3 → Idx q
  p : ∀ j, Par (f j)
  inj : Function.Injective f
  lev : ∀ j, level (f j).f.natDegree = k
  mod : ∀ j, pval hq (f j) (p j) % m = r j % m
  sum : ∑ j, pval hq (f j) (p j) = z

/-- Lemma 5.3: a triple with the right product gives a representation of `z`. -/
lemma exists_rep {m z k s : ℕ} {r : Fin 3 → ℕ} {x y : ℕ → ℕ} (hm : Admissible (pprimes q) m)
    (hz : z ≡ ∑ j, r j [MOD m]) (hk : 1000 ≤ k) (hs : 3 * m ≤ s) (hsq : s ≤ q ^ (3 * k))
    (hxy : ∀ i < k, x i < B q i ∧ 35 ≤ y i ∧ y i < 138)
    (hexp : z = s * H q k + ∑ i ∈ range k, (x i + B q i * y i) * H q i) {u : (ZMod q)[X]}
    (hu : ∀ i < k, AdjoinRoot.mk (g q hq i) u = (ω hq i : AdjoinRoot (g q hq i)) ^ x i)
    {T : Finset (ZMod q)[X]} (hT : T ∈ triples (ZMod q) (deg k) (modulus hq k)
      (Ideal.Quotient.mk (Ideal.span {modulus hq k}) u)) :
    ∃ R : Rep hq m z r k, ∀ j, (R.f j).f ∈ T := by
  have hq2 : 2 ≤ q := by omega
  obtain ⟨hT3, hTi, hTp⟩ := hT
  obtain ⟨heven, -, -, -, hlev⟩ := deg_spec hk
  obtain ⟨F, hF, himg⟩ : ∃ F : Fin 3 → (ZMod q)[X], Function.Injective F ∧ univ.image F = T := by
    obtain ⟨a, b, c, hab, hac, hbc, rfl⟩ := card_eq_three.1 hT3
    refine ⟨![a, b, c], ?_, ?_⟩
    · intro i j h
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd h hab | exact absurd h hac | exact absurd h hbc |
          exact absurd h.symm hab | exact absurd h.symm hac | exact absurd h.symm hbc
    · rw [show (univ : Finset (Fin 3)) = {0, 1, 2} by decide]
      simp
  have hFT : ∀ j, F j ∈ T := fun j => himg ▸ mem_image_of_mem _ (mem_univ j)
  have hFi : ∀ j, F j ∈ irreducibles (ZMod q) (deg k) := fun j => hTi (hFT j)
  have hlv : ∀ j, level (F j).natDegree = k := fun j => by rw [(hFi j).2.2, hlev]
  set I : Fin 3 → Idx q := fun j => ⟨F j, (hFi j).1, (hFi j).2.1, (hFi j).2.2 ▸ heven, by
    have := hlv j
    unfold K0; omega⟩ with hI
  have hIlev : ∀ j, level (I j).f.natDegree = k := hlv
  -- the discrete logarithms add up to the required digits
  have hlog : ∀ i < k, (∑ j, elog hq (I j) i) % B q i = x i := by
    intro i hi
    have h1 : ∏ j, AdjoinRoot.mk (g q hq i) (F j) = AdjoinRoot.mk (g q hq i) u := by
      have h2 : Ideal.Quotient.mk (Ideal.span {modulus hq k}) (∏ j, F j) =
          Ideal.Quotient.mk _ u := by
        rw [map_prod, ← hTp, ← himg, prod_image hF.injOn]
      have h3 := Ideal.mem_span_singleton.1 (Ideal.Quotient.eq.1 h2)
      rw [← map_prod, AdjoinRoot.mk_eq_mk]
      exact (dvd_prod_of_mem _ (mem_range.2 hi)).trans h3
    rw [hu i hi] at h1
    have h4 : ω hq i ^ (∑ j, elog hq (I j) i) = ω hq i ^ x i := by
      refine Units.ext ?_
      rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, ← h1, ← prod_pow_eq_pow_sum]
      exact prod_congr rfl fun j _ => pow_elog hq (I j) i
    rw [pow_eq_pow_iff_modEq, orderOf_ω] at h4
    exact Eq.trans h4 (Nat.mod_eq_of_lt (hxy i hi).1)
  obtain ⟨d, hd, hdsum⟩ := exists_digits (e := fun j => elog hq (I j))
    (fun j i => elog_lt hq (I j) i) hxy hlog
  -- the leading digits
  set l : Fin 3 → ℕ := fun j => lower q (elog hq (I j)) (d j) k with hl
  have hcop := coprime_H hm k
  obtain ⟨s0, h01, h0m, h0r⟩ := exists_lead hm.1 hcop (l 0) (r 0)
  obtain ⟨s1, h11, h1m, h1r⟩ := exists_lead hm.1 hcop (l 1) (r 1)
  have hm1 := hm.1
  set lead : Fin 3 → ℕ := ![s0, s1, s - s0 - s1] with hlead
  have hlead1 : ∀ j, 1 ≤ lead j ∧ lead j ≤ q ^ (3 * k) := by
    intro j
    fin_cases j <;> simp [hlead] <;> omega
  have hleadsum : ∑ j, lead j = s := by
    rw [Fin.sum_univ_three]
    simp only [hlead, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    omega
  have htot : ∑ j, (l j + lead j * H q k) = z := by
    rw [sum_add_distrib, ← sum_mul, hleadsum, hdsum, hexp, add_comm]
  have hpar : ∀ j, ∃ p : Par (I j), pval hq (I j) p = l j + lead j * H q k := by
    intro j
    have hb : lead j - 1 < q ^ (3 * level (I j).f.natDegree) := by
      have := hlead1 j
      rw [hIlev]
      omega
    refine ⟨(fun i => ⟨d j i, hd j i⟩, ⟨lead j - 1, hb⟩), ?_⟩
    have h1 : lead j - 1 + 1 = lead j := Nat.sub_add_cancel (hlead1 j).1
    change lower q (elog hq (I j)) _ (level (I j).f.natDegree) +
      (lead j - 1 + 1) * H q (level (I j).f.natDegree) = _
    rw [h1, show l j = lower q (elog hq (I j)) (d j) (level (I j).f.natDegree) by rw [hIlev],
      show H q (level (I j).f.natDegree) = H q k by rw [hIlev]]
    congr 1
    refine sum_congr rfl fun i hi => ?_
    rw [rdig, dite_eq_left (mem_range.1 hi)]
  choose p hp using hpar
  have hsumv : ∑ j, pval hq (I j) (p j) = z := by
    rw [sum_congr rfl fun j _ => hp j, htot]
  have hmod : ∀ j, pval hq (I j) (p j) % m = r j % m := by
    have h0 : pval hq (I 0) (p 0) ≡ r 0 [MOD m] := by rw [hp]; exact h0r
    have h1 : pval hq (I 1) (p 1) ≡ r 1 [MOD m] := by rw [hp]; exact h1r
    have h2 : pval hq (I 2) (p 2) ≡ r 2 [MOD m] := by
      have h3 := (hsumv ▸ hz : (∑ j, pval hq (I j) (p j)) ≡ ∑ j, r j [MOD m])
      rw [Fin.sum_univ_three, Fin.sum_univ_three] at h3
      exact Nat.ModEq.add_left_cancel (h0.add h1) h3
    intro j
    fin_cases j <;> assumption
  refine ⟨⟨I, p, fun a b h => hF (congrArg Idx.f h), hIlev, hmod, hsumv⟩, hFT⟩

/-- The probability that three given polynomials take three given values. -/
lemma pμ_real_eq (γ : ℝ) (f : Fin 3 → Idx q) (hf : Function.Injective f) (v : Fin 3 → ℕ) :
    (pμ hq γ).real {ω | ∀ j, ω (f j) = v j} = ∏ j, (law hq γ (f j)).real {v j} := by
  classical
  have : Nonempty (Fin 3) := inferInstance
  set t : Idx q → Set ℕ := fun a => {v (Function.invFun f a)} with ht
  have hset : {ω : Idx q → ℕ | ∀ j, ω (f j) = v j} = Set.pi (univ.image f : Finset _) t := by
    ext ω
    simp [ht, Function.leftInverse_invFun hf _]
  rw [measureReal_def, hset, pμ, Measure.infinitePi_pi _ (fun _ _ => MeasurableSet.of_discrete),
    ENNReal.toReal_prod, prod_image hf.injOn]
  refine prod_congr rfl fun j _ => ?_
  rw [measureReal_def, ht]
  dsimp only
  rw [Function.leftInverse_invFun hf j]

/-- A lower bound for the probability that a polynomial takes one of its values. -/
lemma le_law_real (hq103 : 103 ≤ q) {γ : ℝ} (hγ : γ < 7 / 20) (f : Idx q) (p : Par f) {k : ℕ}
    (hk : level f.f.natDegree = k) :
    (q : ℝ) ^ ((γ - 7 / 20) * ((k : ℝ) ^ 2 + 5 * k)) / (15 ^ k * (q : ℝ) ^ (3 * k)) ≤
      (law hq γ f).real {pval hq f p} := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  set v := pval hq f p with hv
  have hv1 : 1 ≤ v := one_le_pval hq hq103 f p
  have hv0 : (0 : ℝ) < v := by exact_mod_cast hv1
  have hcard : Fintype.card (Par f) = 15 ^ k * q ^ (3 * k) := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      Fintype.card_coe, digits_card, hk]
  have h1 : keep γ v / Fintype.card (Par f) ≤ law hq γ f {v} := by
    rw [law_apply]
    refine le_trans ?_ (single_le_sum (fun _ _ => zero_le) (mem_univ p))
    rw [← hv, Set.indicator_of_mem (Set.mem_singleton v), Pi.one_apply, mul_one]
    exact le_self_add
  have h2 : keep γ v = ENNReal.ofReal ((v : ℝ) ^ (γ - 7 / 20)) := by
    refine min_eq_right (ENNReal.ofReal_le_one.2 ?_)
    exact Real.rpow_le_one_of_one_le_of_nonpos (by exact_mod_cast hv1) (by linarith)
  have h3 := ENNReal.toReal_mono (measure_ne_top _ _) h1
  rw [ENNReal.toReal_div, h2, ENNReal.toReal_ofReal (Real.rpow_nonneg hv0.le _),
    ENNReal.toReal_natCast, hcard] at h3
  push_cast at h3
  refine le_trans ?_ h3
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  have h4 := ((val_pval hq f p).bounds hq hq103).2
  rw [hk, ← hv] at h4
  have h5 : (v : ℝ) ≤ (q : ℝ) ^ (((k ^ 2 + 5 * k : ℕ)) : ℝ) := by
    rw [Real.rpow_natCast]
    exact_mod_cast h4
  have h6 := Real.rpow_le_rpow_of_nonpos hv0 h5 (show γ - 7 / 20 ≤ 0 by linarith)
  rw [← Real.rpow_mul hq0.le] at h6
  refine le_trans (le_of_eq ?_) h6
  push_cast
  ring_nf

end ErdosNathansonSimultaneousOrders
