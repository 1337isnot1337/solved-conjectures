import Mathlib.RingTheory.Depth.Basic
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.Ideal.AssociatedPrime.Localization
import Mathlib.LinearAlgebra.Matrix.Charpoly.LinearMap

/-!
# Dimensions of associated primes

If a module `M` over a Noetherian ring has depth at least `t` with respect to a prime ideal `𝔪`,
then `R ⧸ 𝔭` has Krull dimension at least `t` for every associated prime `𝔭 ⊆ 𝔪` of `M`.
-/

namespace BbkNonnegativeNumerators

open RingTheory.Sequence Pointwise

variable {R : Type*} [CommRing R]

theorem dim_quotient_succ_le {q p : Ideal R} [q.IsPrime] (h : q < p) :
    ringKrullDim (R ⧸ p) + 1 ≤ ringKrullDim (R ⧸ q) := by
  obtain ⟨hle, x, hxp, hxq⟩ := IsConcreteLE.lt_iff_le_and_exists.1 h
  refine ringKrullDim_succ_le_of_surjective (Ideal.Quotient.factor hle)
    (Ideal.Quotient.factor_surjective hle) (r := Ideal.Quotient.mk q x) ?_ ?_
  · rw [mem_nonZeroDivisors_iff_ne_zero, Ne, Ideal.Quotient.eq_zero_iff_mem]
    exact hxq
  · rw [Ideal.Quotient.factor_mk, Ideal.Quotient.eq_zero_iff_mem]
    exact hxp

variable [IsNoetherianRing R] {M : Type*} [AddCommGroup M] [Module R M]

/-- A minimal prime over the annihilator of an element is associated. -/
theorem exists_associatedPrime_of_annihilator_le {m : Ideal R} [m.IsPrime] (x : M)
    (h : ∀ r : R, r • x = 0 → r ∈ m) :
    ∃ q ∈ associatedPrimes R M, q ≤ m ∧ ∀ r : R, r • x = 0 → r ∈ q := by
  have hann : ∀ r : R, r ∈ Module.annihilator R (Submodule.span R {x}) ↔ r • x = 0 := by
    intro r
    exact (Submodule.mem_annihilator_span_singleton x r)
  obtain ⟨q, hq, hqm⟩ := Ideal.exists_minimalPrimes_le
    (I := Module.annihilator R (Submodule.span R {x})) (J := m) fun r hr => h r ((hann r).1 hr)
  refine ⟨q, ?_, hqm, fun r hr => hq.1.2 ((hann r).2 hr)⟩
  exact associatedPrimes.subset_of_injective (f := (Submodule.span R {x}).subtype)
    (Submodule.injective_subtype _)
    (Module.associatedPrimes.minimalPrimes_annihilator_subset_associatedPrimes R _ hq)

/-- Passing from `M` to `M ⧸ x M` for a regular element `x` strictly enlarges some associated
prime above a given one. -/
theorem exists_associatedPrime_quotSMulTop [Module.Finite R M] {m p : Ideal R} [hm : m.IsPrime]
    (hp : p ∈ associatedPrimes R M) (hpm : p ≤ m) {x : R} (hx : IsSMulRegular M x) (hxm : x ∈ m) :
    ∃ q ∈ associatedPrimes R (QuotSMulTop x M), q ≤ m ∧ p < q := by
  obtain ⟨hprime, e, he⟩ := (isAssociatedPrime_iff (R := R)).1 hp
  have hpe : ∀ r : R, r ∈ p ↔ r • e = 0 := by
    intro r
    rw [he, Submodule.mem_colon_singleton, Submodule.mem_bot]
  -- the submodule killed by `p`
  let N : Submodule R M :=
    { carrier := {n | ∀ r ∈ p, r • n = 0}
      add_mem' := fun ha hb r hr => by rw [smul_add, ha r hr, hb r hr, add_zero]
      zero_mem' := fun r _ => smul_zero r
      smul_mem' := fun c n hn r hr => by rw [smul_comm, hn r hr, smul_zero] }
  have heN : e ∈ N := fun r hr => (hpe r).1 hr
  have hxe : x ∉ p := fun h => by
    have h0 : e = 0 := hx (by simpa using (hpe x).1 h)
    exact hprime.ne_top ((Ideal.eq_top_iff_one _).2 ((hpe 1).2 (by simp [h0])))
  by_cases hall : ∀ n ∈ N, ∃ s ∉ m, ∃ n' : M, s • n = x • n'
  · exfalso
    obtain ⟨S, hS⟩ : N.FG := IsNoetherian.noetherian N
    have h1 : ∃ s ∉ m, ∀ n ∈ S, ∃ n' : M, s • n = x • n' := by
      have hSN : ∀ n ∈ S, n ∈ N := fun n hn => hS ▸ Submodule.subset_span hn
      clear hS
      classical
      induction S using Finset.induction_on with
      | empty => exact ⟨1, fun h => hm.ne_top ((Ideal.eq_top_iff_one _).2 h), by simp⟩
      | insert a S _ ih =>
        obtain ⟨s, hs, h⟩ := ih fun n hn => hSN n (Finset.mem_insert_of_mem hn)
        obtain ⟨s', hs', a', ha'⟩ := hall a (hSN a (Finset.mem_insert_self _ _))
        refine ⟨s * s', fun h => (hm.mem_or_mem h).elim hs hs', fun n hn => ?_⟩
        rcases Finset.mem_insert.1 hn with rfl | hn
        · exact ⟨s • a', by rw [mul_smul, ha', smul_comm]⟩
        · obtain ⟨n', hn'⟩ := h n hn
          exact ⟨s' • n', by rw [mul_comm, mul_smul, hn', smul_comm]⟩
    obtain ⟨s, hs, h1⟩ := h1
    have h2 : ∀ n ∈ N, ∃ n' ∈ N, s • n = x • n' := by
      have h3 : ∀ n ∈ N, ∃ n' : M, s • n = x • n' := by
        intro n hn
        rw [← hS] at hn
        induction hn using Submodule.span_induction with
        | mem n hn => exact h1 n hn
        | zero => exact ⟨0, by simp⟩
        | add a b _ _ ha hb =>
          obtain ⟨a', ha⟩ := ha
          obtain ⟨b', hb⟩ := hb
          exact ⟨a' + b', by rw [smul_add, smul_add, ha, hb]⟩
        | smul c a _ ha =>
          obtain ⟨a', ha⟩ := ha
          exact ⟨c • a', by rw [smul_comm, ha, smul_comm]⟩
      intro n hn
      obtain ⟨n', hn'⟩ := h3 n hn
      refine ⟨n', fun r hr => hx ?_, hn'⟩
      simp only [smul_zero]
      rw [smul_comm, ← hn', smul_comm, hn r hr, smul_zero]
    let f : Module.End R N := LinearMap.lsmul R N s
    have hf : LinearMap.range f ≤ Ideal.span {x} • (⊤ : Submodule R N) := by
      rintro _ ⟨n, rfl⟩
      obtain ⟨n', hn', h⟩ := h2 n n.2
      have : f n = x • (⟨n', hn'⟩ : N) := Subtype.ext h
      rw [this]
      exact Submodule.smul_mem_smul (Ideal.mem_span_singleton_self x) trivial
    obtain ⟨P, hPm, -, hPc, hP0⟩ :=
      LinearMap.exists_monic_and_natDegree_eq_and_coeff_mem_pow_and_aeval_eq_zero
        R f _ hf
    have h4 : ∀ (P : Polynomial R) (n : N), Polynomial.aeval f P n = P.eval s • n := by
      intro P n
      induction P using Polynomial.induction_on' with
      | add P Q hP hQ => rw [map_add, LinearMap.add_apply, hP, hQ, Polynomial.eval_add, add_smul]
      | monomial k c =>
        rw [Polynomial.aeval_monomial, Polynomial.eval_monomial, mul_smul]
        have : ∀ k : ℕ, (f ^ k) n = s ^ k • n := by
          intro k
          induction k with
          | zero => simp
          | succ k ih =>
            rw [pow_succ', Module.End.mul_apply, ih, pow_succ', mul_smul]
            rfl
        rw [Module.End.mul_apply, this, Module.algebraMap_end_apply]
    have h5 : P.eval s ∈ p := by
      rw [hpe]
      have := h4 P ⟨e, heN⟩
      rw [hP0] at this
      exact (congrArg Subtype.val this).symm
    have h6 : P.eval s - s ^ P.natDegree ∈ m := by
      rw [Polynomial.eval_eq_sum_range, Finset.sum_range_succ, hPm.coeff_natDegree, one_mul,
        add_sub_cancel_right]
      refine Ideal.sum_mem _ fun i hi => ?_
      refine Ideal.mul_mem_right _ _ ?_
      have h7 := hPc i
      have h8 : P.natDegree - i ≠ 0 := by have := Finset.mem_range.1 hi; omega
      have h9 : Ideal.span {x} ≤ m := (Ideal.span_singleton_le_iff_mem _).2 hxm
      exact h9 (Ideal.pow_le_self h8 h7)
    have h10 : s ^ P.natDegree ∈ m := by
      have := m.sub_mem (hpm h5) h6
      rwa [sub_sub_cancel] at this
    exact hs (hm.mem_of_pow_mem _ h10)
  · push Not at hall
    obtain ⟨n, hn, hall⟩ := hall
    have hzero : ∀ (r : R), r • (Submodule.Quotient.mk n : QuotSMulTop x M) = 0 ↔
        ∃ n' : M, r • n = x • n' := by
      intro r
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero,
        Submodule.mem_smul_pointwise_iff_exists]
      exact ⟨fun ⟨a, _, h⟩ => ⟨a, h.symm⟩, fun ⟨a, h⟩ => ⟨a, trivial, h.symm⟩⟩
    obtain ⟨q, hq, hqm, hall'⟩ := exists_associatedPrime_of_annihilator_le (m := m)
      (Submodule.Quotient.mk n : QuotSMulTop x M) fun r hr => by
        by_contra hrm
        obtain ⟨n', hn'⟩ := (hzero r).1 hr
        exact hall r hrm n' hn'
    refine ⟨q, hq, hqm, lt_of_le_of_ne (fun r hr => hall' r ((hzero r).2 ⟨0, ?_⟩)) ?_⟩
    · rw [hn r hr, smul_zero]
    · rintro rfl
      exact hxe (hall' x ((hzero x).2 ⟨n, rfl⟩))

/-- A regular sequence in `m` bounds the dimension of the associated primes below `m`. -/
theorem length_le_dim_of_isWeaklyRegular {m : Ideal R} [m.IsPrime] :
    ∀ (rs : List R) (M : Type*) [AddCommGroup M] [Module R M] [Module.Finite R M],
      IsWeaklyRegular M rs → (∀ r ∈ rs, r ∈ m) → ∀ p ∈ associatedPrimes R M, p ≤ m →
        (rs.length : WithBot ℕ∞) ≤ ringKrullDim (R ⧸ p)
  | [], M, _, _, _, _, _, p, hp, _ => by
    have := hp.isPrime
    exact ringKrullDim_nonneg_of_nontrivial
  | x :: rs, M, _, _, _, hreg, hrm, p, hp, hpm => by
    obtain ⟨h1, h2⟩ := (isWeaklyRegular_cons_iff M x rs).1 hreg
    obtain ⟨q, hq, hqm, hpq⟩ := exists_associatedPrime_quotSMulTop hp hpm h1
      (hrm x List.mem_cons_self)
    have h3 := length_le_dim_of_isWeaklyRegular rs (QuotSMulTop x M) h2
      (fun r hr => hrm r (List.mem_cons_of_mem _ hr)) q hq hqm
    have := hp.isPrime
    refine le_trans ?_ (dim_quotient_succ_le hpq)
    rw [List.length_cons]
    push_cast
    gcongr

end BbkNonnegativeNumerators
