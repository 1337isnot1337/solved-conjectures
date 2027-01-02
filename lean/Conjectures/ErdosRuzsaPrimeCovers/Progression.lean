import Conjectures.ErdosRuzsaPrimeCovers.Cube

/-!
# The class of a large prime (sparse-gaps, proof of (1))

The selected class of a prime `p > √N` has at most `N/p + 1` terms in the interval.  Indexing
them consecutively, each earlier class becomes one residue class of the index, because `p` is
invertible modulo every smaller prime.  The upper estimate (3) at the cube root, applied to the
index interval, then bounds the survivors in this class by `O(N V / p)` when `p ≤ N^{3/5}`.
-/

namespace ErdosRuzsaPrimeCovers

open Finset Real

/-- The survivors in the class of `p` of the selected classes at primes `≤ √N`. -/
noncomputable def classSurv (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (p : ℕ) : ℕ := by
  classical exact ((Ioc a (a + N)).filter
    (fun n => n ≡ r p [ZMOD p] ∧ Avoids P r (Real.sqrt N) n)).card

/-- The index reduction. -/
theorem classSurv_le_Acnt (N : ℕ) (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) {p : ℕ} (hp : p.Prime)
    (m : ℕ) (hm : ∀ q : ℕ, q.Prime → q < m → (q : ℝ) ≤ Real.sqrt N ∧ q ≠ p) :
    classSurv N a P r p ≤
      Acnt (N / p + 1) ((a - r p) / p) P (fun q => (r q - r p) * Int.gcdA p q) m := by
  classical
  unfold classSurv Acnt
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  set a1 := (a - r p) / (p : ℤ)
  refine card_le_card_of_injOn (fun n => (n - r p) / p) ?_ ?_
  · intro n hn
    have hn' := mem_filter.1 (mem_coe.1 hn)
    obtain ⟨⟨hlo, hhi⟩, hcl, hav⟩ := And.intro (mem_Ioc.1 hn'.1) hn'.2
    have hdvd : (p : ℤ) ∣ n - r p := (Int.ModEq.dvd hcl.symm)
    set k := (n - r p) / p
    have hk : k * p = n - r p := Int.ediv_mul_cancel hdvd
    refine mem_coe.2 (mem_filter.2 ⟨mem_Ioc.2 ⟨?_, ?_⟩, ?_⟩)
    · exact (Int.ediv_lt_iff_lt_mul hp0).2 (by rw [hk]; linarith)
    · have h1 : a - r p < (a1 + 1) * p := by
        have := Int.lt_ediv_add_one_mul_self (a - r p) hp0
        linarith
      have h2 : (k - a1 - 1) * p < N := by nlinarith
      have h3 : k - a1 - 1 ≤ (N : ℤ) / p := (Int.le_ediv_iff_mul_le hp0).2 h2.le
      have h4 : ((N / p + 1 : ℕ) : ℤ) = (N : ℤ) / p + 1 := by push_cast; rfl
      rw [h4]; linarith
    · intro q hq hqP hkq
      have hqp := Nat.prime_of_mem_primesBelow hq
      obtain ⟨hqz, hqne⟩ := hm q hqp (Nat.lt_of_mem_primesBelow hq)
      apply hav q hqP hqp hqz
      -- `n = r p + p k ≡ r p + p (r q - r p) u ≡ r q`
      have hcop : Int.gcd (p : ℤ) (q : ℤ) = 1 := by
        rw [Int.gcd_natCast_natCast]
        exact (Nat.coprime_primes hp hqp).2 hqne.symm
      have hb := Int.gcd_eq_gcd_ab (p : ℤ) (q : ℤ)
      rw [hcop] at hb
      have hpu : (p : ℤ) * Int.gcdA p q ≡ 1 [ZMOD q] := by
        rw [Int.modEq_iff_dvd]
        push_cast at hb
        exact ⟨Int.gcdB p q, by linarith⟩
      have hn : n = r p + p * k := by linarith
      rw [hn]
      calc r p + p * k ≡ r p + p * ((r q - r p) * Int.gcdA p q) [ZMOD q] :=
            Int.ModEq.add_left _ (Int.ModEq.mul_left _ hkq)
        _ = r p + (p * Int.gcdA p q) * (r q - r p) := by ring
        _ ≡ r p + 1 * (r q - r p) [ZMOD q] :=
            Int.ModEq.add_left _ (Int.ModEq.mul_right _ hpu)
        _ = r q := by ring
  · intro n hn n' hn' h
    have hd := Int.ModEq.dvd (Int.ModEq.symm (mem_filter.1 (mem_coe.1 hn)).2.1)
    have hd' := Int.ModEq.dvd (Int.ModEq.symm (mem_filter.1 (mem_coe.1 hn')).2.1)
    have e := Int.ediv_mul_cancel hd
    have e' := Int.ediv_mul_cancel hd'
    simp only at h
    rw [h] at e
    linarith

/-- `∏_{q ≤ √N} (1 - 1/q) ≤ V · Pim(m)` when `m ≤ ⌊√N⌋ + 1`. -/
theorem prod_le_Vsel_mul_Pim (P : Finset ℕ) {y : ℝ} {m : ℕ} (hm : m ≤ ⌊y⌋₊ + 1) :
    ∏ q ∈ primesLe y, (1 - 1 / (q : ℝ)) ≤ Vsel P y * Pim P m := by
  classical
  have hpr : ∀ q ∈ primesLe y, q.Prime := fun q hq => Nat.prime_of_mem_primesBelow hq
  have e : ∏ q ∈ primesLe y, (1 - 1 / (q : ℝ)) =
      Vsel P y * ∏ q ∈ (primesLe y).filter (· ∉ P), (1 - 1 / (q : ℝ)) := by
    unfold Vsel
    exact (prod_filter_mul_prod_filter_not _ _ _).symm
  rw [e]
  apply mul_le_mul_of_nonneg_left _ (Vsel_pos P y).le
  unfold Pim
  apply prod_one_sub_anti
  · intro q hq
    obtain ⟨h1, h2⟩ := mem_filter.1 hq
    refine mem_filter.2 ⟨?_, h2⟩
    unfold primesLe
    rw [Nat.mem_primesBelow] at h1 ⊢
    exact ⟨lt_of_lt_of_le h1.1 hm, h1.2⟩
  · intro q hq; exact hpr q (mem_filter.1 hq).1

/-- The arithmetic of the class bound. -/
theorem aux_class {A Pm V J L c0 Bv X : ℝ} (hA : 0 ≤ A) (hV : 0 ≤ V) (hL : 0 < L) (hc0 : 0 < c0)
    (hB : A * Pm = Bv) (hBX : Bv ≤ X) (hX : X ≤ 15 * J / (2 * L))
    (hprod : 2 * c0 / L ≤ V * Pm) : A ≤ 15 * J * V / (4 * c0) := by
  have h1 : A * (2 * c0 / L) ≤ A * (V * Pm) := mul_le_mul_of_nonneg_left hprod hA
  have h2 : A * (V * Pm) = V * Bv := by rw [← hB]; ring
  have h3 : V * Bv ≤ V * (15 * J / (2 * L)) := mul_le_mul_of_nonneg_left (hBX.trans hX) hV
  have h4 : A * (2 * c0 / L) ≤ V * (15 * J / (2 * L)) := by linarith
  rw [le_div_iff₀ (by positivity)]
  have e1 : A * (2 * c0 / L) = A * (4 * c0) / (2 * L) := by field_simp; ring
  have e2 : V * (15 * J / (2 * L)) = 15 * J * V / (2 * L) := by ring
  rw [e1, e2, div_le_div_iff_of_pos_right (by positivity)] at h4
  exact h4

/-- **The class of a large prime.**  For `√N < p ≤ N^{3/5}`, the survivors in the class of `p`
number `O(N V / p)`. -/
theorem classSurv_bound (hM : MertensProductTheorem) (hI : IwaniecLinearSieveCubeRoot) :
    ∃ CA NA : ℝ, 0 < CA ∧ ∀ N : ℕ, NA ≤ N → ∀ (a : ℤ) (P : Finset ℕ) (r : ℕ → ℤ) (p : ℕ),
      p.Prime → Real.sqrt N < p → (p : ℝ) ≤ (N : ℝ) ^ (3 / 5 : ℝ) →
        (classSurv N a P r p : ℝ) ≤ CA * (N / p) * Vsel P (Real.sqrt N) := by
  classical
  obtain ⟨c0, C0, hc0, _, hprod⟩ := primesLe_prod_bounds hM
  obtain ⟨Cb, Nb, hCb, hcube⟩ := cube_bounds hM hI
  set L0 := 5 / 2 * (max Cb (Real.log (max Nb 2)) + 10)
  refine ⟨8 / c0, Real.exp L0, by positivity, ?_⟩
  intro N hN a P r p hp hpl hpu
  have hL0 : 25 ≤ L0 := by
    have : 0 ≤ max Cb (Real.log (max Nb 2)) := le_trans hCb (le_max_left _ _)
    simp only [L0]; linarith
  have hNpos : (0 : ℝ) < N := lt_of_lt_of_le (exp_pos _) hN
  set L := Real.log N
  have hL : L0 ≤ L := by
    simp only [L]; rw [← Real.log_exp L0]; exact Real.log_le_log (exp_pos _) hN
  have hLpos : 0 < L := by linarith
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hlogp : Real.log p ≤ 3 / 5 * L := by
    have := Real.log_le_log hp0 hpu
    rwa [Real.log_rpow hNpos] at this
  have hN1 : (1 : ℝ) ≤ N := by
    have := Real.add_one_le_exp L0; linarith
  have hpN : (p : ℝ) ≤ N := by
    refine le_trans hpu ?_
    calc (N : ℝ) ^ (3 / 5 : ℝ) ≤ (N : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
      _ = N := Real.rpow_one _
  set J := N / p + 1
  have hJ1 : (N : ℝ) / p ≤ J := by
    simp only [J]; push_cast
    have := Nat.lt_div_mul_add (a := N) hp.pos
    rw [div_le_iff₀ hp0]
    have h : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast this
    nlinarith
  have hJ2 : (J : ℝ) ≤ 2 * (N / p) := by
    simp only [J]; push_cast
    have h1 : ((N / p : ℕ) : ℝ) ≤ N / p := Nat.cast_div_le
    have h2 : 1 ≤ (N : ℝ) / p := by rw [le_div_iff₀ hp0]; linarith
    linarith
  have hJpos : (0 : ℝ) < J := by simp only [J]; positivity
  have hlogJ : 2 / 5 * L ≤ Real.log J := by
    have h := Real.log_le_log (by positivity) hJ1
    rw [Real.log_div hNpos.ne' hp0.ne'] at h
    linarith
  have hJN : (J : ℝ) ≤ N := by
    have h2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
    have : (N : ℝ) / p ≤ N / 2 := div_le_div_of_nonneg_left hNpos.le (by norm_num) h2
    linarith
  -- the cutoff `m`
  set m := ⌈(J : ℝ) ^ (1 / 3 : ℝ)⌉₊
  have hxs : (J : ℝ) ^ (1 / 3 : ℝ) ≤ Real.sqrt N := by
    rw [Real.sqrt_eq_rpow]
    calc (J : ℝ) ^ (1 / 3 : ℝ) ≤ (N : ℝ) ^ (1 / 3 : ℝ) :=
          Real.rpow_le_rpow hJpos.le hJN (by norm_num)
      _ ≤ (N : ℝ) ^ (1 / 2 : ℝ) := Real.rpow_le_rpow_of_exponent_le hN1 (by norm_num)
  have hm : ∀ q : ℕ, q.Prime → q < m → (q : ℝ) ≤ Real.sqrt N ∧ q ≠ p := by
    intro q _ hq
    have hq' : (q : ℝ) < (J : ℝ) ^ (1 / 3 : ℝ) := Nat.lt_ceil.1 hq
    refine ⟨by linarith, fun h => ?_⟩
    rw [h] at hq'; linarith
  have hmle : m ≤ ⌊Real.sqrt N⌋₊ + 1 :=
    le_trans (Nat.ceil_le_floor_add_one _) (Nat.add_le_add_right (Nat.floor_le_floor hxs) 1)
  have hS := classSurv_le_Acnt N a P r hp m hm
  set A := Acnt J ((a - r p) / p) P (fun q => (r q - r p) * Int.gcdA p q) m
  -- the cube root upper bound on the index interval
  have hJNb : Nb ≤ J := by
    have h1 : Real.log (max Nb 2) ≤ Real.log J := by
      have : Real.log (max Nb 2) ≤ L0 * (2 / 5) := by
        have := le_max_right Cb (Real.log (max Nb 2)); simp only [L0]; linarith
      linarith
    have h2 := (Real.log_le_log_iff (by positivity) hJpos).1 h1
    exact le_trans (le_max_left _ _) h2
  have hB := (hcube J hJNb ((a - r p) / p) P (fun q => (r q - r p) * Int.gcdA p q)).2
  have hCbJ : Cb ≤ Real.log J := by
    have := le_max_left Cb (Real.log (max Nb 2)); simp only [L0] at hL; linarith
  have hX : (J : ℝ) / Real.log J * (2 + Cb / Real.log J) ≤ 15 * J / (2 * L) := by
    have hlJ : 0 < Real.log J := by linarith
    have h1 : Cb / Real.log J ≤ 1 := by rw [div_le_one hlJ]; exact hCbJ
    calc (J : ℝ) / Real.log J * (2 + Cb / Real.log J) ≤ J / Real.log J * 3 :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ ≤ J / (2 / 5 * L) * 3 := by
          apply mul_le_mul_of_nonneg_right _ (by norm_num)
          exact div_le_div_of_nonneg_left hJpos.le (by positivity) hlogJ
      _ = 15 * J / (2 * L) := by field_simp; ring
  -- the Euler product up to `√N`
  have hs2 : 2 ≤ Real.sqrt N := by
    rw [Real.le_sqrt (by norm_num) hNpos.le]
    have := Real.add_one_le_exp L0
    have : Real.exp L0 ≥ 4 := by linarith
    linarith
  have hprodA := (hprod _ hs2).1
  rw [Real.log_sqrt hNpos.le] at hprodA
  have hprod2 : 2 * c0 / L ≤ Vsel P (Real.sqrt N) * Pim P m := by
    have e : c0 / (Real.log N / 2) = 2 * c0 / L := by simp only [L]; field_simp
    rw [e] at hprodA
    exact le_trans hprodA (prod_le_Vsel_mul_Pim P hmle)
  have hA := aux_class (Nat.cast_nonneg A) (Vsel_pos P _).le hLpos hc0 rfl hB hX hprod2
  have hSA : (classSurv N a P r p : ℝ) ≤ A := by exact_mod_cast hS
  refine le_trans hSA (le_trans hA ?_)
  have hV := (Vsel_pos P (Real.sqrt N)).le
  have : 15 * (J : ℝ) * Vsel P (Real.sqrt N) / (4 * c0) ≤
      15 * (2 * (N / p)) * Vsel P (Real.sqrt N) / (4 * c0) := by
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply mul_le_mul_of_nonneg_right _ hV
    linarith
  refine le_trans this ?_
  have e : 15 * (2 * ((N : ℝ) / p)) * Vsel P (Real.sqrt N) / (4 * c0) =
      15 / (2 * c0) * (N / p) * Vsel P (Real.sqrt N) := by field_simp; ring
  rw [e]
  apply mul_le_mul_of_nonneg_right _ hV
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  rw [div_le_div_iff₀ (by positivity) hc0]; nlinarith

end ErdosRuzsaPrimeCovers
