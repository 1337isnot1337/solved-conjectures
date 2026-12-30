import Conjectures.ErdosNathansonSimultaneousOrders.PilatteSidon
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Triples of irreducibles with a prescribed product (`pilatte.md`, Pilatte's Lemmas 5.2 and 5.3)

Pilatte's Lemma 5.2, which rests on an equidistribution theorem of Sawin, is not proved here. It is
the hypothesis `PilatteEquidistribution`.
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial

/-- The sets of three monic irreducibles of degree `d` with product `a` modulo `G`. -/
def triples (F : Type) [Field F] (d : ℕ) (G : F[X]) (a : F[X] ⧸ Ideal.span {G}) :
    Set (Finset F[X]) :=
  {T | T.card = 3 ∧ ↑T ⊆ irreducibles F d ∧ ∏ f ∈ T, Ideal.Quotient.mk (Ideal.span {G}) f = a}

/-- **Pilatte, Lemma 5.2** (arXiv 2303.09659v3), stated and not proved: products of three distinct
monic irreducibles of degree `d` are equidistributed among the units modulo a squarefree `G` of
degree at most `3 θ d`. The constant depends on `θ` only, not on the finite field. The sum of the
source is read as running over unordered triples, as its main term `(|P_d| choose 3) / φ(G)`
requires. -/
def PilatteEquidistribution : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1 → ∃ C : ℝ, ∀ (F : Type) [Field F] [Finite F] (d : ℕ), 1 ≤ d →
    ∀ G : F[X], G.Monic → Squarefree G → 2 ≤ G.natDegree → (G.natDegree : ℝ) ≤ 3 * θ * d →
    ∀ a : F[X] ⧸ Ideal.span {G}, IsUnit a →
      |((triples F d G a).ncard : ℝ) -
          (Nat.choose (irreducibles F d).ncard 3 : ℝ) / Nat.card (F[X] ⧸ Ideal.span {G})ˣ| ≤
        Real.exp (C * d) * (Nat.card F : ℝ) ^ ((3 * (d : ℝ) - G.natDegree) / 2)

variable {q : ℕ} [Fact q.Prime] (hq : 4 ≤ q)

/-- The product of the first `k` moduli. -/
noncomputable def modulus (k : ℕ) : (ZMod q)[X] := ∏ i ∈ range k, g q hq i

lemma modulus_monic (k : ℕ) : (modulus hq k).Monic := monic_prod_of_monic _ _ fun i _ =>
  (g_spec hq i).1

lemma natDegree_modulus (k : ℕ) : (modulus hq k).natDegree = k ^ 2 := by
  rw [modulus, range_eq_Ico, natDegree_prod_g]
  simp

lemma squarefree_modulus (k : ℕ) : Squarefree (modulus hq k) := by
  refine Finset.squarefree_prod_of_pairwise_isCoprime (fun i _ j _ hij => ?_)
    fun i _ => (g_spec hq i).2.1.squarefree
  exact (g_coprime hq hij).isRelPrime

/-- The unit modulo the first `k` moduli with prescribed discrete logarithms. -/
lemma exists_unit (k : ℕ) (x : ℕ → ℕ) : ∃ u : (ZMod q)[X],
    IsUnit (Ideal.Quotient.mk (Ideal.span {modulus hq k}) u) ∧
      ∀ i < k, AdjoinRoot.mk (g q hq i) u = (ω hq i : AdjoinRoot (g q hq i)) ^ x i := by
  have hlift : ∀ i, ∃ v, AdjoinRoot.mk (g q hq i) v = (ω hq i : AdjoinRoot (g q hq i)) ^ x i :=
    fun i => AdjoinRoot.mk_surjective _
  choose v hv using hlift
  obtain ⟨u, hu⟩ := Ideal.exists_forall_sub_mem_ideal
    (I := fun i : Fin k => Ideal.span {g q hq (i : ℕ)}) (fun i j hij =>
      (Ideal.isCoprime_span_singleton_iff _ _).2 (g_coprime hq (Fin.val_ne_of_ne hij)))
    fun i => v i
  have h : ∀ i < k, AdjoinRoot.mk (g q hq i) u = (ω hq i : AdjoinRoot (g q hq i)) ^ x i := by
    intro i hi
    rw [← hv i, AdjoinRoot.mk_eq_mk]
    exact Ideal.mem_span_singleton.1 (hu ⟨i, hi⟩)
  refine ⟨u, ?_, h⟩
  have hcop : IsCoprime u (modulus hq k) := by
    refine IsCoprime.prod_right fun i hi => IsCoprime.symm ?_
    refine (g_spec hq i).2.1.coprime_iff_not_dvd.2 fun hd => ?_
    have h0 := AdjoinRoot.mk_eq_zero.2 hd
    rw [h i (mem_range.1 hi)] at h0
    exact ((ω hq i).isUnit.pow (x i)).ne_zero h0
  obtain ⟨s, t, hst⟩ := hcop
  refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk _ s) ?_
  rw [← map_mul, ← map_one (Ideal.Quotient.mk (Ideal.span {modulus hq k}))]
  refine Ideal.Quotient.eq.2 (Ideal.mem_span_singleton.2 ⟨-t, ?_⟩)
  linear_combination hst

/-- **Lemma 5.3, equation (9)**: many triples of degree `d` irreducibles have the prescribed
product, provided `q` is large in terms of the constant of Lemma 5.2. -/
lemma exists_many_triples (hE : PilatteEquidistribution) : ∃ C : ℝ, ∀ (q : ℕ) [Fact q.Prime]
    (hq : 4 ≤ q), Real.exp (14 * (|C| + 10)) ≤ q → ∀ k d : ℕ, K0 ≤ k → 7 * k ^ 2 ≤ 20 * d →
    ∀ x : ℕ → ℕ, ∃ u : (ZMod q)[X],
      (∀ i < k, AdjoinRoot.mk (g q hq i) u = (ω hq i : AdjoinRoot (g q hq i)) ^ x i) ∧
      q ^ (3 * d) ≤ 192 * d ^ 3 * q ^ (k ^ 2) *
        (triples (ZMod q) d (modulus hq k)
          (Ideal.Quotient.mk (Ideal.span {modulus hq k}) u)).ncard := by
  obtain ⟨C, hC⟩ := hE (24 / 25) (by norm_num) (by norm_num)
  refine ⟨C, fun q _ hq hbig k d hk hd x => ?_⟩
  obtain ⟨u, hunit, hu⟩ := exists_unit hq k x
  refine ⟨u, hu, ?_⟩
  unfold K0 at hk
  have hk2 : 1000000 ≤ k ^ 2 := by
    have := Nat.pow_le_pow_left hk 2
    omega
  have hd1 : 2 ≤ d := by omega
  set G := modulus hq k with hG
  set a := Ideal.Quotient.mk (Ideal.span {G}) u with ha
  have hdeg : G.natDegree = k ^ 2 := natDegree_modulus hq k
  have h1 := hC (ZMod q) d (by omega) G (modulus_monic hq k) (squarefree_modulus hq k)
    (by omega) (by
      rw [hdeg]
      have : 25 * k ^ 2 ≤ 72 * d := by omega
      have : (25 : ℝ) * (k : ℝ) ^ 2 ≤ 72 * d := by exact_mod_cast this
      push_cast
      linarith) a hunit
  rw [hdeg, Nat.card_zmod] at h1
  set N := (triples (ZMod q) d G a).ncard with hN
  set n := (irreducibles (ZMod q) d).ncard with hn
  set φ := Nat.card ((ZMod q)[X] ⧸ Ideal.span {G})ˣ with hφ
  have hqR : (0 : ℝ) < q := by exact_mod_cast (by omega : 0 < q)
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
  -- the number of irreducibles
  have hnd : q ^ d ≤ 2 * d * n := le_card_irreducibles q hq hd1
  have hn6 : 6 ≤ n := by
    by_contra h
    have h100 : 100 ≤ q := by
      have h1 : (100 : ℝ) ≤ q := by
        refine le_trans ?_ hbig
        have h2 := Real.add_one_le_exp (14 * (|C| + 10))
        have h3 := abs_nonneg C
        linarith
      exact_mod_cast h1
    have h3 : ∀ m, 1 ≤ m → 10 * m < 100 ^ m := by
      intro m hm
      induction m, hm using Nat.le_induction with
      | base => norm_num
      | succ m hm ih => rw [pow_succ]; omega
    have h2 : 100 ^ d ≤ q ^ d := Nat.pow_le_pow_left h100 d
    have h4 := h3 d (by omega)
    have h5 : 2 * d * n ≤ 2 * d * 5 := Nat.mul_le_mul_left _ (by omega)
    omega
  -- the number of units
  have hfin : Finite ((ZMod q)[X] ⧸ Ideal.span {G}) ∧
      Nat.card ((ZMod q)[X] ⧸ Ideal.span {G}) = q ^ (k ^ 2) := by
    have hm : G.Monic := modulus_monic hq k
    change Finite (AdjoinRoot G) ∧ Nat.card (AdjoinRoot G) = _
    have := (AdjoinRoot.powerBasis' hm).finite
    have hc : Nat.card (AdjoinRoot G) = q ^ (k ^ 2) := by
      rw [Module.natCard_eq_pow_finrank (K := ZMod q), (AdjoinRoot.powerBasis' hm).finrank,
        AdjoinRoot.powerBasis'_dim, hdeg, Nat.card_zmod]
    exact ⟨Nat.finite_of_card_ne_zero (hc ▸ pow_ne_zero _ (by omega)), hc⟩
  obtain ⟨_, hcard⟩ := hfin
  have hφle : φ ≤ q ^ (k ^ 2) := hcard ▸ Nat.card_le_card_of_injective _ Units.val_injective
  have hφ0 : 0 < φ := by
    have : Nonempty ((ZMod q)[X] ⧸ Ideal.span {G})ˣ := ⟨hunit.unit⟩
    exact Nat.card_pos
  -- the main term
  have hch : n ^ 3 ≤ 12 * n.choose 3 := by
    have h2 : n.descFactorial 3 = 6 * n.choose 3 := by
      rw [Nat.descFactorial_eq_factorial_mul_choose]; rfl
    have h3 : n.descFactorial 3 = (n - 2) * ((n - 1) * n) := by
      simp [Nat.descFactorial_succ]
    have h4 : n ^ 3 ≤ 2 * ((n - 2) * ((n - 1) * n)) := by
      obtain ⟨m, hm⟩ : ∃ m, n = m + 6 := ⟨n - 6, by omega⟩
      have e : 2 * ((m + 4) * ((m + 5) * (m + 6))) =
          (m + 6) ^ 3 + (m ^ 3 + 12 * m ^ 2 + 40 * m + 24) := by ring
      rw [hm, show m + 6 - 2 = m + 4 by omega, show m + 6 - 1 = m + 5 by omega, e]
      exact Nat.le_add_right _ _
    omega
  set M : ℝ := (q : ℝ) ^ (3 * d) / (96 * (d : ℝ) ^ 3 * (q : ℝ) ^ (k ^ 2)) with hM
  have hdR : (1 : ℝ) ≤ d := by exact_mod_cast (by omega : 1 ≤ d)
  have hmain : M ≤ (n.choose 3 : ℝ) / φ := by
    have h2 : q ^ (3 * d) ≤ 96 * d ^ 3 * n.choose 3 := by
      have h3 := Nat.pow_le_pow_left hnd 3
      rw [← pow_mul, mul_comm d] at h3
      have e : (2 * d * n) ^ 3 = 8 * d ^ 3 * n ^ 3 := by ring
      have h4 := Nat.mul_le_mul_left (8 * d ^ 3) hch
      have e' : 8 * d ^ 3 * (12 * n.choose 3) = 96 * d ^ 3 * n.choose 3 := by ring
      omega
    have h2' : (q : ℝ) ^ (3 * d) ≤ 96 * (d : ℝ) ^ 3 * n.choose 3 := by exact_mod_cast h2
    have h5 : (φ : ℝ) ≤ (q : ℝ) ^ (k ^ 2) := by exact_mod_cast hφle
    have h6 : (0 : ℝ) < φ := by exact_mod_cast hφ0
    rw [hM, div_le_div_iff₀ (by positivity) h6]
    calc (q : ℝ) ^ (3 * d) * φ ≤ 96 * (d : ℝ) ^ 3 * n.choose 3 * (q : ℝ) ^ (k ^ 2) :=
          mul_le_mul h2' h5 h6.le (by positivity)
      _ = n.choose 3 * (96 * (d : ℝ) ^ 3 * (q : ℝ) ^ (k ^ 2)) := by ring
  -- the error term is at most half of the main term
  have herr : Real.exp (C * d) * (q : ℝ) ^ ((3 * (d : ℝ) - ((k ^ 2 : ℕ) : ℝ)) / 2) ≤ M / 2 := by
    set e : ℝ := 3 * (d : ℝ) - ((k ^ 2 : ℕ) : ℝ) with he
    have hMe : M / 2 = (q : ℝ) ^ (e / 2) * ((q : ℝ) ^ (e / 2) / (192 * (d : ℝ) ^ 3)) := by
      have h2 : (q : ℝ) ^ (e / 2) * (q : ℝ) ^ (e / 2) =
          (q : ℝ) ^ (3 * d) / (q : ℝ) ^ (k ^ 2) := by
        rw [← Real.rpow_add hqR, add_halves, he, Real.rpow_sub hqR, Real.rpow_natCast,
          show (3 : ℝ) * d = ((3 * d : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      rw [mul_div_assoc', h2, hM]
      field_simp
      ring
    have h3 : Real.exp (C * d) * (192 * (d : ℝ) ^ 3) ≤ (q : ℝ) ^ (e / 2) := by
      have h4 : (d : ℝ) / 14 ≤ e / 2 := by
        have : 7 * k ^ 2 ≤ 20 * d := hd
        have : (7 : ℝ) * ((k ^ 2 : ℕ) : ℝ) ≤ 20 * d := by exact_mod_cast this
        rw [he]
        linarith
      have h5 : Real.exp ((|C| + 10) * d) ≤ (q : ℝ) ^ (e / 2) := by
        refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le hq1 h4)
        have h6 := Real.rpow_le_rpow (Real.exp_pos _).le hbig
          (show (0 : ℝ) ≤ d / 14 by positivity)
        rw [← Real.exp_mul] at h6
        refine le_trans (le_of_eq ?_) h6
        congr 1; ring
      refine le_trans ?_ h5
      have h7 : (d : ℝ) ≤ Real.exp d := by linarith [Real.add_one_le_exp (d : ℝ)]
      have h8 : (d : ℝ) ^ 3 ≤ Real.exp (3 * d) := by
        rw [show (3 : ℝ) * d = (3 : ℕ) * d by norm_num, Real.exp_nat_mul]
        exact pow_le_pow_left₀ (by positivity) h7 3
      have h9 : (192 : ℝ) ≤ Real.exp (7 * d) := by
        have h10 : (2 : ℝ) ^ 8 ≤ Real.exp 1 ^ 8 :=
          pow_le_pow_left₀ (by norm_num) (by linarith [Real.add_one_le_exp (1 : ℝ)]) 8
        rw [← Real.exp_nat_mul] at h10
        refine le_trans (by norm_num) (h10.trans (Real.exp_le_exp.2 ?_))
        have : (2 : ℝ) ≤ d := by exact_mod_cast hd1
        push_cast; linarith
      calc Real.exp (C * d) * (192 * (d : ℝ) ^ 3)
          ≤ Real.exp (|C| * d) * (Real.exp (7 * d) * Real.exp (3 * d)) :=
            mul_le_mul (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right (le_abs_self C)
              (by positivity))) (mul_le_mul h9 h8 (by positivity) (Real.exp_pos _).le)
              (by positivity) (Real.exp_pos _).le
        _ = Real.exp ((|C| + 10) * d) := by
            rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
    rw [hMe, mul_comm (Real.exp _)]
    refine mul_le_mul_of_nonneg_left ?_ (Real.rpow_nonneg hqR.le _)
    rw [le_div_iff₀ (by positivity)]
    exact h3
  have hfinal : M / 2 ≤ N := by
    have := (abs_sub_le_iff.1 h1).2
    linarith
  have h2 : (q : ℝ) ^ (3 * d) ≤ 192 * (d : ℝ) ^ 3 * (q : ℝ) ^ (k ^ 2) * N := by
    rw [hM, div_div, div_le_iff₀ (by positivity)] at hfinal
    linarith
  exact_mod_cast h2

end ErdosNathansonSimultaneousOrders
