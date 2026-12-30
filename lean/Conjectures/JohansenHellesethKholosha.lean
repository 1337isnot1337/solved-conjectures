import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.FieldTheory.Finite.Trace
import Mathlib.FieldTheory.Galois.Basic

/-!
# The Johansen–Helleseth–Kholosha Gold-sum conjecture (partial formalization)

For `n ≥ 1` and `k`, the Gold-type sum over `𝔽_{2^n}` with the absolute trace,
`G_n(k) = ∑_{x ≠ 0} (-1)^{Tr(x^{2^k+1} + x⁻¹)}`, should satisfy `G_n(k) = G_n(gcd(n,k))`
(`results/johansen-helleseth-kholosha/README.md`).

This file proves:

* `goldSum_eq_goldSum_gcd_of_generatorIndependence`: the full statement, **conditional** on
  `GeneratorIndependence`, the repository's own generator-independence theorem
  (`PROOF.md`, Theorem), which is stated as a `Prop` and *not* proved here. The reduction
  (choice of `E = 𝔽_{2^d}`, both `x ↦ x^{2^k}` and `x ↦ x^{2^d}` generate `Gal(L/E)`,
  transitivity of the trace) is fully formalized.
* `goldSum_eq_goldSum_gcd_of_quotient_mem`: the statement unconditionally whenever
  `n / gcd(n,k) ∈ {1,2,3,4,6}`; in particular `goldSum_eq_goldSum_gcd_of_n_mem` for
  `n ∈ {1,2,3,4,6}` and all `k`.
* `generatorIndependence_of_finrank_mem`: the abstract generator-independence statement for
  extensions of degree `1,2,3,4,6`.

* `companionSum_one`: the evaluation step of `COMPANION.md` (Section 4), proved unconditionally
  for every finite field `F` of characteristic two with `Algebra (ZMod 2) F`:
  the companion sum for `k = 1` equals the binary Kloosterman sum.
* `companionSum_eq_kloosterman`: the companion identity for all coprime `n, k` over
  `GaloisField 2 n`, **conditional** on `CompanionIndependence` (independence of `k`,
  `COMPANION.md` Sections 1-3), which is stated as a `Prop` and not proved here.

The algebro-geometric rotation lemma (`PROOF.md`, Sections 1–5: spectral curve, fractional
ideals, Picard group and Lang's theorem) is not formalized.
-/

namespace JohansenHellesethKholosha

open Finset

/-- The sign `(-1)^t` of an element `t` of `𝔽₂`. -/
def sgn (t : ZMod 2) : ℤ := (-1) ^ t.val

open scoped Classical in
/-- The Gold-type sum `G_n(k) = ∑_{x ∈ 𝔽_{2^n}^×} (-1)^{Tr(x^{2^k+1} + x⁻¹)}`, with `Tr` the
absolute trace `𝔽_{2^n} → 𝔽₂`. -/
noncomputable def goldSum (n k : ℕ) : ℤ :=
  haveI := Fintype.ofFinite (GaloisField 2 n)
  ∑ x : GaloisField 2 n, if x = 0 then 0 else
    sgn (Algebra.trace (ZMod 2) (GaloisField 2 n) (x ^ (2 ^ k + 1) + x⁻¹))

section Basic

variable {n : ℕ}

local notation "L" => GaloisField 2 n

theorem natCard_eq (hn : n ≠ 0) : Nat.card L = 2 ^ n := GaloisField.card 2 n hn

theorem pow_two_pow_n (hn : n ≠ 0) (x : L) : x ^ (2 ^ n) = x := by
  have := Fintype.ofFinite L
  have h := FiniteField.pow_card x
  rwa [Fintype.card_eq_nat_card, natCard_eq hn] at h

theorem pow_two_pow_mul (hn : n ≠ 0) (x : L) (q : ℕ) : x ^ (2 ^ (n * q)) = x := by
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, pow_add, pow_mul, ih, pow_two_pow_n hn]

theorem pow_two_pow_of_dvd (hn : n ≠ 0) (x : L) {j : ℕ} (h : n ∣ j) : x ^ (2 ^ j) = x := by
  obtain ⟨q, rfl⟩ := h
  exact pow_two_pow_mul hn x q

theorem pow_two_pow_mod (hn : n ≠ 0) (x : L) (j : ℕ) : x ^ (2 ^ j) = x ^ (2 ^ (j % n)) := by
  conv_lhs => rw [← Nat.mod_add_div j n, pow_add, pow_mul, pow_two_pow_mul hn]

/-- The absolute trace is invariant under the Frobenius `y ↦ y^2` and its iterates. -/
theorem trace_pow_two_pow (y : L) (j : ℕ) :
    Algebra.trace (ZMod 2) L (y ^ (2 ^ j)) = Algebra.trace (ZMod 2) L y := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) L ^ j) y
  rwa [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h

theorem goldSum_congr {k k' : ℕ}
    (h : ∀ x : L, x ≠ 0 → Algebra.trace (ZMod 2) L (x ^ (2 ^ k + 1)) =
      Algebra.trace (ZMod 2) L (x ^ (2 ^ k' + 1))) :
    goldSum n k = goldSum n k' := by
  unfold goldSum
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs with hx
  · rfl
  · rw [map_add, map_add, h x hx]

/-- `G_n(k)` depends only on `k` modulo `n`. -/
theorem goldSum_mod (hn : n ≠ 0) (k : ℕ) : goldSum n k = goldSum n (k % n) := by
  refine goldSum_congr fun x _ => ?_
  rw [pow_succ, pow_succ, pow_two_pow_mod hn x k]

theorem goldSum_of_mod_eq (hn : n ≠ 0) {k k' : ℕ} (h : k % n = k' % n) :
    goldSum n k = goldSum n k' := by
  rw [goldSum_mod hn k, goldSum_mod hn k', h]

/-- `G_n(k) = G_n(k')` whenever `k + k' ≡ 0 (mod n)`: the reflection `k ↦ -k`. -/
theorem goldSum_of_add_mod_eq_zero (hn : n ≠ 0) {k k' : ℕ} (h : (k + k') % n = 0) :
    goldSum n k = goldSum n k' := by
  refine goldSum_congr fun x _ => ?_
  rw [← trace_pow_two_pow (x ^ (2 ^ k + 1)) k', ← pow_mul, add_mul, one_mul, ← pow_add,
    pow_add x _ (2 ^ k'), pow_two_pow_of_dvd hn x (Nat.dvd_of_mod_eq_zero h),
    pow_succ' x (2 ^ k')]

end Basic

section Small

/-- For `m ∈ {1,2,3,4,6}` every unit modulo `m` is `±1`. -/
theorem unit_mod_eq_pm_one {m u : ℕ} (hm : m ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
    (hu : Nat.Coprime u m) : u % m = 1 % m ∨ (u + 1) % m = 0 := by
  have hm0 : 0 < m := by simp at hm; omega
  have hc : Nat.Coprime (u % m) m := by
    unfold Nat.Coprime at hu ⊢
    rw [← Nat.gcd_rec, Nat.gcd_comm, hu]
  rw [Nat.add_mod]
  obtain ⟨r, hr, hlt⟩ : ∃ r, u % m = r ∧ r < m := ⟨_, rfl, Nat.mod_lt _ hm0⟩
  rw [hr] at hc ⊢
  simp only [Finset.mem_insert, Finset.mem_singleton] at hm
  rcases hm with rfl | rfl | rfl | rfl | rfl <;> interval_cases r <;> revert hc <;> decide

/-- **Unconditional special case.** If `n / gcd(n,k) ∈ {1,2,3,4,6}`, then
`G_n(k) = G_n(gcd(n,k))`. This uses only the reflection `k ↦ -k` and periodicity modulo `n`. -/
theorem goldSum_eq_goldSum_gcd_of_quotient_mem {n k : ℕ} (hn : n ≠ 0)
    (hm : n / Nat.gcd n k ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) :
    goldSum n k = goldSum n (Nat.gcd n k) := by
  set d := Nat.gcd n k with hd
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  obtain ⟨m, hnm⟩ : d ∣ n := Nat.gcd_dvd_left n k
  obtain ⟨u, hku⟩ : d ∣ k := Nat.gcd_dvd_right n k
  have hmq : n / d = m := by rw [hnm, Nat.mul_div_cancel_left _ hd0]
  have hcop : Nat.Coprime u m := by
    have := Nat.coprime_div_gcd_div_gcd (m := n) (n := k) hd0
    rwa [← hd, hmq, hku, Nat.mul_div_cancel_left _ hd0, Nat.coprime_comm] at this
  rw [hmq] at hm
  rcases unit_mod_eq_pm_one hm hcop with h | h
  · apply goldSum_of_mod_eq hn
    rw [hnm, hku, Nat.mul_mod_mul_left, h, ← Nat.mul_mod_mul_left, mul_one]
  · apply goldSum_of_add_mod_eq_zero hn
    rw [hnm, hku, ← mul_add_one, Nat.mul_mod_mul_left, h, mul_zero]

/-- **Unconditional complete cases.** For `n ∈ {1,2,3,4,6}` and every `k`,
`G_n(k) = G_n(gcd(n,k))`. -/
theorem goldSum_eq_goldSum_gcd_of_n_mem {n : ℕ} (hn : n ∈ ({1, 2, 3, 4, 6} : Finset ℕ))
    (k : ℕ) : goldSum n k = goldSum n (Nat.gcd n k) := by
  have hn0 : n ≠ 0 := by simp at hn; omega
  apply goldSum_eq_goldSum_gcd_of_quotient_mem hn0
  have hdvd : n / Nat.gcd n k ∣ n := Nat.div_dvd_of_dvd (Nat.gcd_dvd_left n k)
  obtain ⟨m, hm, hmn⟩ : ∃ m, n / Nat.gcd n k = m ∧ m ∣ n := ⟨_, rfl, hdvd⟩
  rw [hm]
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn ⊢
  have hle : m ≤ n := Nat.le_of_dvd (by omega) hmn
  rcases hn with rfl | rfl | rfl | rfl | rfl <;> interval_cases m <;> simp_all

end Small

section Conditional

/-- **The repository's generator-independence theorem** (`PROOF.md`, Theorem, trace part):
for every extension `L/E` of finite fields of characteristic two and any two generators
`σ, σ'` of `Gal(L/E)`, the multisets `[(Tr_{L/E}(x σ x), Tr_{L/E}(x⁻¹)) : x ∈ L^×]` agree.
It is stated here as a `Prop`; it is **not** proved in this file (its proof is the
algebro-geometric rotation lemma of `PROOF.md`, Sections 1–5). -/
def GeneratorIndependence : Prop :=
  ∀ (E L : Type) [Field E] [Field L] [Finite L] [CharP E 2] [Algebra E L]
    (σ σ' : L ≃ₐ[E] L), (∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ) →
    (∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ') → ∀ a b : E,
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ x) = a ∧ Algebra.trace E L x⁻¹ = b} =
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ' x) = a ∧ Algebra.trace E L x⁻¹ = b}

theorem sum_eq_of_card_fiber_eq {L E : Type*} [Fintype L] [DecidableEq L] [Fintype E]
    [DecidableEq E] [Zero L] (f f' : L → E × E)
    (hf : ∀ p : E × E, Nat.card {x : L // x ≠ 0 ∧ f x = p} =
      Nat.card {x : L // x ≠ 0 ∧ f' x = p}) (g : E × E → ℤ) :
    ∑ x, (if x = 0 then 0 else g (f x)) = ∑ x, (if x = 0 then 0 else g (f' x)) := by
  have key : ∀ F : L → E × E, ∑ x, (if x = 0 then 0 else g (F x)) =
      ∑ p, (Nat.card {x : L // x ≠ 0 ∧ F x = p} : ℤ) * g p := by
    intro F
    have h0 : ∀ x, (if x = 0 then 0 else g (F x)) = if x ≠ 0 then g (F x) else 0 :=
      fun x => by split_ifs <;> simp_all
    simp_rw [h0]
    rw [← Finset.sum_filter, ← Finset.sum_fiberwise' _ F g]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [Finset.sum_const, Finset.filter_filter, nsmul_eq_mul, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  rw [key f, key f']
  exact Finset.sum_congr rfl fun p _ => by rw [hf p]

end Conditional

section Specialize

variable {n : ℕ}

local notation "L" => GaloisField 2 n

/-- The Frobenius `x ↦ x^2` as an element of `Gal(𝔽_{2^n}/𝔽₂)`. -/
noncomputable abbrev frob (n : ℕ) : GaloisField 2 n ≃ₐ[ZMod 2] GaloisField 2 n :=
  FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) (GaloisField 2 n)

theorem frob_pow_apply (j : ℕ) (x : L) : (frob n ^ j) x = x ^ (2 ^ j) := by
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card]

theorem frob_pow_n (hn : n ≠ 0) : frob n ^ n = 1 :=
  AlgEquiv.ext fun x => by rw [frob_pow_apply, pow_two_pow_n hn]; rfl

/-- The subfield `𝔽_{2^d} ⊆ 𝔽_{2^n}`, as the fixed field of `⟨φ^d⟩`. -/
noncomputable def subE (n d : ℕ) : IntermediateField (ZMod 2) (GaloisField 2 n) :=
  IntermediateField.fixedField (Subgroup.zpowers (frob n ^ d))

instance (d : ℕ) : CharP (subE n d) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (subE n d)).injective 2

theorem frob_pow_mem_fixingSubgroup {d k : ℕ} (hk : d ∣ k) :
    frob n ^ k ∈ (subE n d).fixingSubgroup := by
  rw [subE, IntermediateField.fixingSubgroup_fixedField]
  obtain ⟨u, rfl⟩ := hk
  exact ⟨(u : ℤ), by simp only [zpow_natCast, pow_mul]⟩

/-- The generator `x ↦ x^(2^k)` of `Gal(𝔽_{2^n}/𝔽_{2^d})` (when `gcd(n,k) = d`). -/
noncomputable def sigma (n : ℕ) {d k : ℕ} (hk : d ∣ k) :
    GaloisField 2 n ≃ₐ[subE n d] GaloisField 2 n :=
  (subE n d).fixingSubgroupEquiv ⟨frob n ^ k, frob_pow_mem_fixingSubgroup hk⟩

theorem sigma_apply {d k : ℕ} (hk : d ∣ k) (x : L) : sigma n hk x = x ^ (2 ^ k) := by
  rw [sigma, IntermediateField.coe_fixingSubgroupEquiv_apply, frob_pow_apply]

theorem sigma_generates (hn : n ≠ 0) {d k : ℕ} (hdn : d ∣ n) (hk : d ∣ k)
    (hcop : Nat.Coprime (k / d) (n / d)) (τ : GaloisField 2 n ≃ₐ[subE n d] GaloisField 2 n) :
    τ ∈ Subgroup.zpowers (sigma n hk) := by
  have hfix : (subE n d).fixingSubgroup = Subgroup.zpowers (frob n ^ d) :=
    IntermediateField.fixingSubgroup_fixedField _
  have hτ := (SetLike.ext_iff.mp hfix _).mp ((subE n d).fixingSubgroupEquiv.symm τ).2
  obtain ⟨j, hj⟩ := Subgroup.mem_zpowers_iff.mp hτ
  obtain ⟨u, hu⟩ := id hk
  obtain ⟨m, hm⟩ := id hdn
  have hd0 : 0 < d := Nat.pos_of_ne_zero (by rintro rfl; rw [zero_mul] at hm; exact hn hm)
  rw [hu, hm, Nat.mul_div_cancel_left _ hd0, Nat.mul_div_cancel_left _ hd0] at hcop
  have hgm : (frob n ^ d) ^ m = 1 := by rw [← pow_mul, ← hm, frob_pow_n hn]
  have hbez : ((Nat.gcd u m : ℕ) : ℤ) = u * Nat.gcdA u m + m * Nat.gcdB u m :=
    Nat.gcd_eq_gcd_ab u m
  rw [hcop, Nat.cast_one] at hbez
  have hgu : frob n ^ d = ((frob n ^ d) ^ u) ^ Nat.gcdA u m := by
    conv_lhs => rw [← zpow_one (frob n ^ d), hbez]
    rw [zpow_add, zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, hgm, one_zpow, mul_one]
  refine Subgroup.mem_zpowers_iff.mpr ⟨Nat.gcdA u m * j, ?_⟩
  apply (subE n d).fixingSubgroupEquiv.symm.injective
  rw [sigma, ← map_zpow, MulEquiv.symm_apply_apply]
  apply Subtype.ext
  rw [Subgroup.coe_zpow, ← hj]
  change (frob n ^ k) ^ (Nat.gcdA u m * j) = (frob n ^ d) ^ j
  rw [hu, pow_mul, zpow_mul]
  conv_rhs => rw [hgu]

open scoped Classical in
theorem goldSum_eq_sum_subE {d k : ℕ} (hk : d ∣ k) :
    letI := Fintype.ofFinite L
    goldSum n k = ∑ x : L, if x = 0 then 0 else
      sgn (Algebra.trace (ZMod 2) (subE n d)
        (Algebra.trace (subE n d) L (x * sigma n hk x) + Algebra.trace (subE n d) L x⁻¹)) := by
  unfold goldSum
  refine Finset.sum_congr rfl fun x _ => ?_
  split_ifs
  · rfl
  · rw [← map_add, Algebra.trace_trace, sigma_apply, ← pow_succ']

end Specialize

section SmallAbstract

variable {E L : Type} [Field E] [Field L] [Finite L] [Algebra E L]

omit [Finite L] in
/-- Replacing a generator `σ` by `σ⁻¹` does not change the pair of traces. -/
theorem card_fiber_inv (σ : L ≃ₐ[E] L) (a b : E) :
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ⁻¹ x) = a ∧ Algebra.trace E L x⁻¹ = b} =
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ x) = a ∧ Algebra.trace E L x⁻¹ = b} := by
  have : ∀ x : L, Algebra.trace E L (x * σ⁻¹ x) = Algebra.trace E L (x * σ x) := by
    intro x
    rw [← Algebra.trace_eq_of_algEquiv σ, map_mul, AlgEquiv.aut_inv, AlgEquiv.apply_symm_apply,
      mul_comm]
  simp_rw [this]

/-- **Unconditional abstract special case.** The repository's generator-independence statement
holds for every extension `L/E` of finite fields of degree `[L:E] ∈ {1,2,3,4,6}` (any
characteristic): there every generator of `Gal(L/E)` is `σ` or `σ⁻¹`. -/
theorem generatorIndependence_of_finrank_mem
    (hm : Module.finrank E L ∈ ({1, 2, 3, 4, 6} : Finset ℕ)) (σ σ' : L ≃ₐ[E] L)
    (hσ : ∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ)
    (hσ' : ∀ τ : L ≃ₐ[E] L, τ ∈ Subgroup.zpowers σ') (a b : E) :
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ x) = a ∧ Algebra.trace E L x⁻¹ = b} =
    Nat.card {x : L // x ≠ 0 ∧ Algebra.trace E L (x * σ' x) = a ∧ Algebra.trace E L x⁻¹ = b} := by
  have := Finite.of_injective _ (algebraMap E L).injective
  have hcard : Nat.card (L ≃ₐ[E] L) = Module.finrank E L := IsGalois.card_aut_eq_finrank E L
  have ho : orderOf σ = Module.finrank E L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ, hcard]
  have ho' : orderOf σ' = Module.finrank E L := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hσ', hcard]
  set m := Module.finrank E L with hmdef
  obtain ⟨j, hj⟩ := (mem_powers_iff_mem_zpowers.mpr (hσ σ'))
  replace hj : σ ^ j = σ' := hj
  have hpm : j % m = 1 % m ∨ (j + 1) % m = 0 := by
    by_cases hm1 : m = 1
    · left; rw [hm1, Nat.mod_one, Nat.mod_one]
    have hj0 : j ≠ 0 := by
      rintro rfl
      rw [pow_zero] at hj
      rw [← hj, orderOf_one] at ho'
      exact hm1 ho'.symm
    have hm0 : 0 < m := by simp at hm; omega
    have h := orderOf_pow' σ hj0
    rw [hj, ho', ho] at h
    have hg : Nat.gcd m j = 1 := by
      have hpos : 0 < Nat.gcd m j := Nat.gcd_pos_of_pos_left _ hm0
      by_contra hne
      have hlt : m / Nat.gcd m j < m := Nat.div_lt_self hm0 (by omega)
      omega
    exact unit_mod_eq_pm_one hm (by rw [Nat.coprime_comm]; exact hg)
  rcases hpm with h | h
  · have : σ' = σ := by
      rw [← hj, ← pow_mod_orderOf, ho, h, ← ho, pow_mod_orderOf, pow_one]
    rw [this]
  · have : σ' = σ⁻¹ := by
      rw [← hj, eq_inv_iff_mul_eq_one, ← pow_succ, ← pow_mod_orderOf, ho, h, pow_zero]
    rw [this, card_fiber_inv]

end SmallAbstract

section Main

/-- **Conditional main theorem.** The repository's reduction (`PROOF.md`, paragraph after the
statement of the conjecture): the generator-independence theorem implies
`G_n(k) = G_n(gcd(n,k))` for all `n ≥ 1` and all `k`. The hypothesis is the repository's own
(unformalized) core theorem, not an external published result. -/
theorem goldSum_eq_goldSum_gcd_of_generatorIndependence (hGI : GeneratorIndependence)
    {n : ℕ} (hn : n ≠ 0) (k : ℕ) : goldSum n k = goldSum n (Nat.gcd n k) := by
  classical
  set d := Nat.gcd n k with hd
  have hdk : d ∣ k := Nat.gcd_dvd_right n k
  have hdn : d ∣ n := Nat.gcd_dvd_left n k
  have hd0 : 0 < d := Nat.gcd_pos_of_pos_left _ (Nat.pos_of_ne_zero hn)
  have hcopk : Nat.Coprime (k / d) (n / d) := (Nat.coprime_div_gcd_div_gcd hd0).symm
  have hcopd : Nat.Coprime (d / d) (n / d) := by rw [Nat.div_self hd0]; exact Nat.coprime_one_left _
  rw [goldSum_eq_sum_subE hdk, goldSum_eq_sum_subE (dvd_refl d)]
  let := Fintype.ofFinite (GaloisField 2 n)
  let := Fintype.ofFinite (subE n d)
  refine sum_eq_of_card_fiber_eq
    (fun x => (Algebra.trace (subE n d) _ (x * sigma n hdk x),
      Algebra.trace (subE n d) _ x⁻¹))
    (fun x => (Algebra.trace (subE n d) _ (x * sigma n (dvd_refl d) x),
      Algebra.trace (subE n d) _ x⁻¹)) (fun p => ?_)
    (fun p => sgn (Algebra.trace (ZMod 2) (subE n d) (p.1 + p.2)))
  have h := hGI (subE n d) (GaloisField 2 n) (sigma n hdk) (sigma n (dvd_refl d))
    (sigma_generates hn hdn hdk hcopk) (sigma_generates hn hdn (dvd_refl d) hcopd) p.1 p.2
  convert h using 3 <;> simp [Prod.ext_iff]

end Main


section Companion

set_option linter.unusedSectionVars false

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]

theorem sgn_add (a b : ZMod 2) : sgn (a + b) = sgn a * sgn b := by
  revert a b; decide

/-- The additive character `ψ(x) = (-1)^{Tr x}`. -/
noncomputable def psi (x : F) : ℤ := sgn (Algebra.trace (ZMod 2) F x)

theorem psi_add (x y : F) : psi (x + y) = psi x * psi y := by
  simp [psi, sgn_add]

theorem psi_zero : psi (0 : F) = 1 := by simp [psi, sgn]

theorem psi_sq (x : F) : psi (x ^ 2) = psi x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F ^ 1) x
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h
  simpa [psi] using congrArg sgn h

theorem sum_psi : ∑ x : F, psi x = 0 := by
  obtain ⟨a, ha⟩ := Algebra.trace_surjective (ZMod 2) F 1
  have h1 : ∑ x : F, psi x = ∑ x : F, psi (x + a) :=
    (Equiv.sum_comp (Equiv.addRight a) psi).symm
  have h2 : psi a = -1 := by simp [psi, ha, sgn]; decide
  simp_rw [psi_add, ← Finset.sum_mul, h2] at h1
  linarith

theorem two_eq_zero : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2

/-- The Artin–Schreier map `v ↦ v² + v` as an additive homomorphism. -/
def asMap (F : Type*) [Field F] [CharP F 2] : F →+ F where
  toFun v := v ^ 2 + v
  map_zero' := by simp
  map_add' a b := by
    have h2 : (2 : F) = 0 := by simpa using CharP.cast_eq_zero F 2
    linear_combination (a * b) * h2

theorem asMap_apply (v : F) : asMap F v = v ^ 2 + v := rfl

theorem card_ker_asMap : Nat.card (asMap F).ker = 2 := by
  have hset : ((asMap F).ker : Set F) = {0, 1} := by
    ext v
    simp only [SetLike.mem_coe, AddMonoidHom.mem_ker, asMap_apply, Set.mem_insert_iff,
      Set.mem_singleton_iff]
    constructor
    · intro h
      have : v * (v + 1) = 0 := by rw [← h]; ring
      rcases mul_eq_zero.mp this with h | h
      · exact Or.inl h
      · right; linear_combination h - two_eq_zero (F := F)
    · rintro (rfl | rfl)
      · simp
      · linear_combination (1 : F) * two_eq_zero (F := F)
  have : Nat.card ((asMap F).ker : Set F) = Nat.card ({0, 1} : Set F) := by rw [hset]
  rw [show Nat.card (asMap F).ker = Nat.card ((asMap F).ker : Set F) from rfl, this,
    Nat.card_coe_set_eq, Set.ncard_pair zero_ne_one]

theorem trace_sq (x : F) :
    Algebra.trace (ZMod 2) F (x ^ 2) = Algebra.trace (ZMod 2) F x := by
  have h := Algebra.trace_eq_of_algEquiv
    (FiniteField.frobeniusAlgEquivOfAlgebraic (ZMod 2) F ^ 1) x
  rw [AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate, ZMod.card] at h
  simpa using h

/-- The trace as an additive homomorphism. -/
noncomputable def trHom (F : Type*) [Field F] [Algebra (ZMod 2) F] : F →+ ZMod 2 :=
  (Algebra.trace (ZMod 2) F).toAddMonoidHom

theorem trHom_apply (x : F) : trHom F x = Algebra.trace (ZMod 2) F x := rfl

theorem card_ker_trHom : Nat.card (trHom F).ker * 2 = Nat.card F := by
  have hs : Function.Surjective (trHom F) := Algebra.trace_surjective (ZMod 2) F
  have h := AddSubgroup.card_ker_mul_card_range (trHom F)
  rw [AddMonoidHom.range_eq_top_of_surjective _ hs, AddSubgroup.card_top] at h
  simpa using h

theorem range_asMap_eq : (asMap F).range = (trHom F).ker := by
  have hle : (asMap F).range ≤ (trHom F).ker := by
    rintro _ ⟨v, rfl⟩
    rw [AddMonoidHom.mem_ker, trHom_apply, asMap_apply, map_add, trace_sq]
    exact CharTwo.add_self_eq_zero _
  refine AddSubgroup.eq_of_le_of_card_ge hle ?_
  have h1 := AddSubgroup.card_ker_mul_card_range (asMap F)
  rw [card_ker_asMap] at h1
  have h2 := card_ker_trHom (F := F)
  omega

theorem card_fiber_asMap (y : F) :
    (univ.filter (fun v : F => v ^ 2 + v = y)).card =
      if Algebra.trace (ZMod 2) F y = 0 then 2 else 0 := by
  have hc : (univ.filter (fun v : F => v ^ 2 + v = y)).card = Nat.card {v : F // asMap F v = y} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; rfl
  split_ifs with hy
  · have hmem : y ∈ Set.range (asMap F) := by
      have : y ∈ (asMap F).range := by
        rw [range_asMap_eq, AddMonoidHom.mem_ker, trHom_apply]; exact hy
      exact this
    have := AddMonoidHom.card_fiber_eq_of_mem_range (asMap F) hmem (Set.mem_range_self 0)
    change #{g | asMap F g = y} = 2
    refine this.trans ?_
    have h0 : Nat.card {v : F // asMap F v = 0} = 2 := card_ker_asMap
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype] at h0
    rw [map_zero]; exact h0
  · have : IsEmpty {v : F // asMap F v = y} := by
      refine ⟨fun ⟨v, hv⟩ => hy ?_⟩
      have : y ∈ (trHom F).ker := by
        rw [← range_asMap_eq]; exact ⟨v, hv⟩
      rwa [AddMonoidHom.mem_ker, trHom_apply] at this
    rw [hc]; simp

theorem sum_asMap (g : F → ℤ) :
    ∑ v : F, g (v ^ 2 + v) = ∑ y : F, if Algebra.trace (ZMod 2) F y = 0 then 2 * g y else 0 := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun v : F => v ^ 2 + v) (t := univ)
    (fun _ _ => mem_univ _)]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_congr rfl (fun v hv => by rw [(Finset.mem_filter.mp hv).2] : ∀ v ∈ univ.filter
    (fun v : F => v ^ 2 + v = y), g (v ^ 2 + v) = g y), Finset.sum_const, card_fiber_asMap]
  split_ifs <;> simp

/-- The binary Kloosterman sum `∑_{x ≠ 0} ψ(x + 1/x)`. -/
noncomputable def kloosterman (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] : ℤ :=
  ∑ x : F, if x = 0 then 0 else psi (x + x⁻¹)

/-- The rational function `f_k` of `COMPANION.md`: `f_k(1) = 0` and
`f_k(v) = v^Q (v^Q + 1) / (v^Q + v)^(Q+1)` with `Q = 2^k` elsewhere. -/
noncomputable def fk (F : Type*) [Field F] [DecidableEq F] (k : ℕ) (v : F) : F :=
  if v = 1 then 0 else v ^ (2 ^ k) * (v ^ (2 ^ k) + 1) / (v ^ (2 ^ k) + v) ^ (2  ^ k + 1)

/-- The companion sum `∑_{v ∈ F^×} ψ(f_k(v))`. -/
noncomputable def companionSum (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] (k : ℕ) : ℤ :=
  ∑ v : F, if v = 0 then 0 else psi (fk F k v)

theorem fk_one_eq (v : F) (h0 : v ≠ 0) (h1 : v ≠ 1) : fk F 1 v = (v ^ 2 + v)⁻¹ := by
  have h2 := two_eq_zero (F := F)
  have hv1 : v + 1 ≠ 0 := fun h => h1 (by linear_combination h - h2)
  have e1 : v ^ 2 + 1 = (v + 1) ^ 2 := by linear_combination (-v) * h2
  have e2 : v ^ 2 + v = v * (v + 1) := by ring
  simp only [fk, h1, ite_false, pow_one, e1, e2]
  field_simp
  ring

theorem two_mul_ind (y : F) :
    (if Algebra.trace (ZMod 2) F y = 0 then (2 : ℤ) else 0) = 1 + psi y := by
  unfold psi sgn
  generalize Algebra.trace (ZMod 2) F y = t
  revert t; decide

/-- **The Kloosterman evaluation** (`COMPANION.md`, Section 4): for the first generator
`k = 1`, the companion sum equals the binary Kloosterman sum. -/
theorem companionSum_one : companionSum F 1 = kloosterman F := by
  set g : F → ℤ := fun y => psi y⁻¹ with hg
  have hpt : ∀ v : F, (if v = 0 then 0 else psi (fk F 1 v)) =
      g (v ^ 2 + v) - if v = 0 then 1 else 0 := by
    intro v
    by_cases h0 : v = 0
    · subst h0; simp [hg, psi_zero]
    by_cases h1 : v = 1
    · subst h1
      have h2 := two_eq_zero (F := F)
      have : (1 : F) ^ 2 + 1 = 0 := by linear_combination h2
      have h11 : (1 : F) + 1 = 0 := by linear_combination h2
      simp [hg, fk, h11, psi_zero]
    · simp [h0, fk_one_eq v h0 h1, hg]
  have hsum1 : ∑ y : F, psi y⁻¹ = 0 := by
    have h := Equiv.sum_comp (Function.Involutive.toPerm (fun x : F => x⁻¹) inv_inv) psi
    exact h.trans sum_psi
  have hsumK : ∑ y : F, psi (y + y⁻¹) = kloosterman F + 1 := by
    have : ∀ y : F, psi (y + y⁻¹) =
        (if y = 0 then 0 else psi (y + y⁻¹)) + if y = 0 then 1 else 0 := by
      intro y; by_cases h : y = 0 <;> simp [h, psi_zero]
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib]
    simp [kloosterman]
  unfold companionSum
  rw [Finset.sum_congr rfl (fun v _ => hpt v), Finset.sum_sub_distrib, sum_asMap]
  have hmain : ∑ y : F, (if Algebra.trace (ZMod 2) F y = 0 then 2 * g y else 0) =
      kloosterman F + 1 := by
    have : ∀ y : F, (if Algebra.trace (ZMod 2) F y = 0 then 2 * g y else 0) =
        psi y⁻¹ + psi (y + y⁻¹) := by
      intro y
      have h := two_mul_ind y
      have : (if Algebra.trace (ZMod 2) F y = 0 then 2 * g y else 0) =
          (if Algebra.trace (ZMod 2) F y = 0 then (2 : ℤ) else 0) * g y := by
        split_ifs <;> simp
      rw [this, h, psi_add]; simp only [hg]; ring
    rw [Finset.sum_congr rfl (fun y _ => this y), Finset.sum_add_distrib, hsum1, hsumK]
    ring
  rw [hmain]
  simp

end Companion

section CompanionMain

open scoped Classical in
/-- **The remaining step of the companion identity** (`COMPANION.md`, Sections 1-3, the
refinement of the rotation lemma and the count of lifts): for coprime `n, k` the companion sum
over `𝔽_{2^n}` does not depend on `k`. Stated as a `Prop`; it is **not** proved in this file. -/
def CompanionIndependence : Prop :=
  ∀ (n k : ℕ), n ≠ 0 → Nat.Coprime n k →
    haveI := Fintype.ofFinite (GaloisField 2 n)
    companionSum (GaloisField 2 n) k = companionSum (GaloisField 2 n) 1

open scoped Classical in
/-- **Conditional companion identity** (`COMPANION.md`, Theorem): given
`CompanionIndependence`, the companion sum equals the binary Kloosterman sum for all coprime
`n, k`. The evaluation at `k = 1` (`companionSum_one`) is fully proved. -/
theorem companionSum_eq_kloosterman (hC : CompanionIndependence) {n k : ℕ} (hn : n ≠ 0)
    (hk : Nat.Coprime n k) :
    haveI := Fintype.ofFinite (GaloisField 2 n)
    companionSum (GaloisField 2 n) k = kloosterman (GaloisField 2 n) := by
  let := Fintype.ofFinite (GaloisField 2 n)
  have h := hC n k hn hk
  exact h.trans companionSum_one

end CompanionMain


end JohansenHellesethKholosha
