import Conjectures.SymmetricPowersFixedDegree.Spectral
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Order.Interval.Set.Infinite

/-!
# Finite search for a fixed exponent, and decidability in a fixed degree

For a monic `f` and a fixed exponent `m ≥ 1`, a symmetric integer realization of `f ^ m` has
order `m * deg f` and entries bounded by the Cauchy-type bound `rootBound f`.  Hence the
candidates form a finite set (`bounded_matrices_finite`), and with an exponent bound `B` in degree
`d` realizability of a monic polynomial of degree `d` is equivalent to a bounded search
(`realizable_iff_search`), or to a search at the single exponent `B !`
(`realizable_iff_search_factorial`).
-/

namespace SymmetricPowersFixedDegree

open Polynomial Matrix

/-- A Cauchy-type bound for the roots of `f`: `1 + ∑_{k < deg f} |coeff k|`. -/
def rootBound (f : ℤ[X]) : ℕ :=
  1 + ∑ k ∈ Finset.range f.natDegree, (f.coeff k).natAbs

/-- Every real root of a monic integer polynomial is at most `rootBound f` in absolute value. -/
theorem abs_root_le {f : ℤ[X]} (hf : f.Monic) {x : ℝ} (hx : aeval x f = 0) :
    |x| ≤ rootBound f := by
  set p := f.map (algebraMap ℤ ℝ)
  have hpm : p.Monic := hf.map _
  have hroot : p.IsRoot x := by
    rw [IsRoot, ← eval₂_eq_eval_map, ← aeval_def, hx]
  have h1 := IsRoot.norm_lt_cauchyBound hpm.ne_zero hroot
  have hdeg : p.natDegree = f.natDegree := hf.natDegree_map _
  have h2 : cauchyBound p ≤ (rootBound f : NNReal) := by
    rw [cauchyBound, hpm.leadingCoeff, nnnorm_one, div_one, rootBound, hdeg, add_comm]
    push_cast
    gcongr
    refine Finset.sup_le fun k hk ↦ ?_
    refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ ((f.coeff k).natAbs : NNReal))
      (fun _ _ ↦ zero_le) hk)
    rw [← NNReal.coe_le_coe]
    simp [p]
  have h3 : ‖x‖₊ < (rootBound f : NNReal) := h1.trans_le h2
  have h4 : (‖x‖₊ : ℝ) < ((rootBound f : NNReal) : ℝ) := by exact_mod_cast h3
  simp only [coe_nnnorm, Real.norm_eq_abs, NNReal.coe_natCast] at h4
  exact h4.le

/-- Integer matrices of a given order with entries bounded by `b` form a finite set. -/
theorem bounded_matrices_finite (n b : ℕ) :
    {A : Matrix (Fin n) (Fin n) ℤ | ∀ i j, |A i j| ≤ b}.Finite := by
  have h : ((Set.univ : Set (Fin n)).pi fun _ ↦
      (Set.univ : Set (Fin n)).pi fun _ ↦ Set.Icc (-(b : ℤ)) b).Finite :=
    Set.Finite.pi fun _ ↦ Set.Finite.pi fun _ ↦ Set.finite_Icc _ _
  refine h.subset fun A hA ↦ ?_
  simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, forall_const]
  exact fun i j ↦ abs_le.mp (hA i j)

/-- **Fixed exponent.**  For monic `f` and `m ≥ 1`, `f ^ m` is symmetrically realized iff some
symmetric integer matrix of order `m * deg f` with entries at most `rootBound f` in absolute value
has characteristic polynomial `f ^ m`. -/
theorem isSymmCharpoly_pow_iff {f : ℤ[X]} (hf : f.Monic) {m : ℕ} (hm : 1 ≤ m) :
    IsSymmCharpoly (f ^ m) ↔ ∃ A : Matrix (Fin (m * f.natDegree)) (Fin (m * f.natDegree)) ℤ,
      (∀ i j, |A i j| ≤ rootBound f) ∧ A.IsSymm ∧ A.charpoly = f ^ m := by
  constructor
  · rintro ⟨n, A, hA, hc⟩
    obtain rfl := order_eq hf hc
    refine ⟨A, fun i j ↦ ?_, hA, hc⟩
    have := abs_entry_le hA hm hc (fun x hx ↦ abs_root_le hf hx) i j
    exact_mod_cast this
  · rintro ⟨A, -, hA, hc⟩
    exact ⟨_, A, hA, hc⟩

/-- **Decidability in a fixed degree, given an exponent bound.**  If `B` is an exponent bound in
degree `d`, a monic `f` of degree `d` is realizable iff a finite search succeeds: some exponent
`1 ≤ m ≤ B` and some symmetric integer matrix of order `m * d` with entries at most `rootBound f`
has characteristic polynomial `f ^ m`. -/
theorem realizable_iff_search {d B : ℕ} (hB : HasExponentBound d B) {f : ℤ[X]} (hf : f.Monic)
    (hd : f.natDegree = d) :
    Realizable f ↔ ∃ m ∈ Finset.Icc 1 B, ∃ A : Matrix (Fin (m * d)) (Fin (m * d)) ℤ,
      (∀ i j, |A i j| ≤ rootBound f) ∧ A.IsSymm ∧ A.charpoly = f ^ m := by
  subst hd
  constructor
  · intro h
    obtain ⟨m, hm1, hmB, hm⟩ := hB f hf rfl h
    exact ⟨m, Finset.mem_Icc.mpr ⟨hm1, hmB⟩, (isSymmCharpoly_pow_iff hf hm1).mp hm⟩
  · rintro ⟨m, hm, A, -, hA, hc⟩
    exact ⟨m, (Finset.mem_Icc.mp hm).1, _, A, hA, hc⟩

/-- The single-exponent search: with an exponent bound `B` in degree `d`, a monic `f` of degree
`d` is realizable iff some symmetric integer matrix of order `B ! * d` with entries at most
`rootBound f` has characteristic polynomial `f ^ (B !)`. -/
theorem realizable_iff_search_factorial {d B : ℕ} (hB : HasExponentBound d B) {f : ℤ[X]}
    (hf : f.Monic) (hd : f.natDegree = d) :
    Realizable f ↔ ∃ A : Matrix (Fin (B.factorial * d)) (Fin (B.factorial * d)) ℤ,
      (∀ i j, |A i j| ≤ rootBound f) ∧ A.IsSymm ∧ A.charpoly = f ^ B.factorial := by
  rw [realizable_iff_factorial hB hf hd, isSymmCharpoly_pow_iff hf (Nat.factorial_pos B), hd]

/-- Under the fixed-degree theorem, realizability in each fixed degree `d ≥ 1` reduces to a
finite search (nonuniformly: the bound `B` is only asserted to exist). -/
theorem exists_search_of_fixedDegreeTheorem (hT : FixedDegreeTheorem) {d : ℕ} (hd : 1 ≤ d) :
    ∃ B : ℕ, ∀ f : ℤ[X], f.Monic → f.natDegree = d →
      (Realizable f ↔ ∃ A : Matrix (Fin (B.factorial * d)) (Fin (B.factorial * d)) ℤ,
        (∀ i j, |A i j| ≤ rootBound f) ∧ A.IsSymm ∧ A.charpoly = f ^ B.factorial) := by
  obtain ⟨B, hB⟩ := hT d hd
  exact ⟨B, fun f hf hfd ↦ realizable_iff_search_factorial hB hf hfd⟩

end SymmetricPowersFixedDegree
