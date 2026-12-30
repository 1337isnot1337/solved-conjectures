import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Minpoly.Field

/-!
# Counting monic irreducible polynomials over a finite field
-/

namespace ErdosNathansonSimultaneousOrders

open Finset Polynomial

variable (F : Type) [Field F]

/-- The monic irreducible polynomials of degree `d`. -/
def irreducibles (d : ℕ) : Set F[X] := {f | f.Monic ∧ Irreducible f ∧ f.natDegree = d}

variable [Finite F]

lemma finite_irreducibles (d : ℕ) : (irreducibles F d).Finite := by
  have h : {f : F[X] | f.natDegree ≤ d}.Finite := by
    have : Finite (degreeLT F (d + 1)) :=
      Finite.of_equiv _ (degreeLTEquiv F (d + 1)).toEquiv.symm
    refine (Set.toFinite (↑(degreeLT F (d + 1)) : Set F[X])).subset fun f hf => ?_
    rw [SetLike.mem_coe, mem_degreeLT]
    exact lt_of_le_of_lt (natDegree_le_iff_degree_le.1 hf) (by exact_mod_cast Nat.lt_succ_self d)
  exact h.subset fun f hf => hf.2.2.le

/-- There are at least `q ^ d / (2 * d)` monic irreducible polynomials of degree `d`. -/
theorem le_card_irreducibles (p : ℕ) [Fact p.Prime] (hp : 4 ≤ p) {d : ℕ} (hd : 2 ≤ d) :
    p ^ d ≤ 2 * d * (irreducibles (ZMod p) d).ncard := by
  classical
  have hp1 : 1 < p := by omega
  obtain ⟨K, _, _, _, hfr, hKn⟩ : ∃ (K : Type) (_ : Field K) (_ : Algebra (ZMod p) K)
      (_ : Finite K), Module.finrank (ZMod p) K = d ∧ Nat.card K = p ^ d :=
    ⟨GaloisField p d, inferInstance, inferInstance, inferInstance,
      GaloisField.finrank p (by omega), GaloisField.card p d (by omega)⟩
  have : Fintype K := Fintype.ofFinite K
  have hKc : Fintype.card K = p ^ d := by
    rw [← Nat.card_eq_fintype_card, hKn]
  have hint : ∀ α : K, IsIntegral (ZMod p) α := fun α => .of_finite _ _
  have hdeg : ∀ α : K, (minpoly (ZMod p) α).natDegree ≤ d := fun α =>
    (minpoly.natDegree_le α).trans_eq hfr
  -- elements of small degree are fixed by a small power of Frobenius
  set small := univ.filter fun α : K => (minpoly (ZMod p) α).natDegree ≠ d with hsmall
  have hsmallc : small.card ≤ ∑ e ∈ range (d / 2), p ^ (e + 1) := by
    have hsub : small ⊆ (range (d / 2)).biUnion fun e =>
        univ.filter fun α : K => α ^ p ^ (e + 1) = α := by
      intro α hα
      have hne := (mem_filter.1 hα).2
      set e := (minpoly (ZMod p) α).natDegree with he
      have he0 : 0 < e := minpoly.natDegree_pos (hint α)
      have hed : e ∣ d := (minpoly.degree_dvd (hint α)).trans (dvd_of_eq hfr)
      have he2 : e ≤ d / 2 := by
        obtain ⟨k, hk⟩ := hed
        have : 2 ≤ k := by
          rcases k with _ | _ | k
          · omega
          · omega
          · omega
        rw [Nat.le_div_iff_mul_le two_pos, hk]
        exact Nat.mul_le_mul_left _ this
      refine mem_biUnion.2 ⟨e - 1, mem_range.2 (by omega), mem_filter.2 ⟨mem_univ _, ?_⟩⟩
      rw [Nat.sub_add_cancel he0]
      set L := IntermediateField.adjoin (ZMod p) {α} with hL
      have hLf : Module.finrank (ZMod p) L = e := IntermediateField.adjoin.finrank (hint α)
      have : Fintype L := Fintype.ofFinite L
      have hLc : Fintype.card L = p ^ e := by
        rw [Module.card_eq_pow_finrank (K := ZMod p), ZMod.card, hLf]
      have := FiniteField.pow_card (⟨α, IntermediateField.mem_adjoin_simple_self _ α⟩ : L)
      rw [hLc] at this
      exact congrArg Subtype.val this
    refine (card_le_card hsub).trans (card_biUnion_le.trans (sum_le_sum fun e _ => ?_))
    have h1 : 1 < p ^ (e + 1) := Nat.one_lt_pow (by omega) hp1
    have hsub' : (univ.filter fun α : K => α ^ p ^ (e + 1) = α) ⊆
        (X ^ p ^ (e + 1) - X : K[X]).roots.toFinset := by
      intro α hα
      rw [Multiset.mem_toFinset, mem_roots (FiniteField.X_pow_card_sub_X_ne_zero K h1)]
      simp [(mem_filter.1 hα).2]
    refine (card_le_card hsub').trans ((Multiset.toFinset_card_le _).trans ?_)
    exact (card_roots' _).trans (FiniteField.X_pow_card_sub_X_natDegree_eq K h1).le
  have hgeom : ∀ n, (p - 1) * ∑ e ∈ range n, p ^ (e + 1) ≤ p ^ (n + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add]
      have e : p ^ (n + 1 + 1) = p ^ (n + 1) + (p - 1) * p ^ (n + 1) := by
        have h1 : p = 1 + (p - 1) := by omega
        rw [pow_succ']
        nth_rewrite 1 [h1]
        ring
      omega
  -- the remaining elements have minimal polynomials of degree `d`
  have hfin := finite_irreducibles (ZMod p) d
  have hbig : (univ \ small).card ≤ hfin.toFinset.card * d := by
    rw [mul_comm]
    refine card_le_mul_card_image_of_maps_to (f := fun α : K => minpoly (ZMod p) α)
      (fun α hα => ?_) d fun f hf => ?_
    · have h : (minpoly (ZMod p) α).natDegree = d := by
        by_contra h
        exact (mem_sdiff.1 hα).2 (mem_filter.2 ⟨mem_univ _, h⟩)
      exact hfin.mem_toFinset.2 ⟨minpoly.monic (hint α), minpoly.irreducible (hint α), h⟩
    · have hf' := hfin.mem_toFinset.1 hf
      have hmap : f.map (algebraMap (ZMod p) K) ≠ 0 := (hf'.1.map _).ne_zero
      have hsub : ((univ \ small).filter fun α : K => minpoly (ZMod p) α = f) ⊆
          (f.map (algebraMap (ZMod p) K)).roots.toFinset := by
        intro α hα
        rw [Multiset.mem_toFinset, mem_roots hmap, IsRoot.def, eval_map_algebraMap,
          ← (mem_filter.1 hα).2]
        exact minpoly.aeval _ _
      refine (card_le_card hsub).trans ((Multiset.toFinset_card_le _).trans ?_)
      exact (card_roots' _).trans (natDegree_map_le.trans hf'.2.2.le)
  have hsm : 2 * small.card ≤ p ^ d := by
    have h1 := hgeom (d / 2)
    have h2 : 3 * small.card ≤ p ^ (d / 2 + 1) :=
      (Nat.mul_le_mul (by omega : 3 ≤ p - 1) hsmallc).trans h1
    have h3 : p ^ (d / 2 + 1) ≤ p ^ d := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  have hcard := card_sdiff_add_card_eq_card (subset_univ small)
  rw [card_univ, hKc] at hcard
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have e : 2 * d * hfin.toFinset.card = 2 * (hfin.toFinset.card * d) := by ring
  omega

end ErdosNathansonSimultaneousOrders
