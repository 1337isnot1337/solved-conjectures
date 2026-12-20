# Lean formalization of the simultaneous-congruence result

This page covers the Lean formalization of the [written proof](PROOF.md). The main module is [`Erdos789SimultaneousCongruences.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences.lean). It imports the supporting files in [`Erdos789SimultaneousCongruences/`](../../lean/Conjectures/Erdos789SimultaneousCongruences/). Everything is in the namespace `Erdos789SimultaneousCongruences`.

The main theorems of all four sections of the proof are formalized unconditionally; see [Scope](#scope) for the remarks that are not covered. Both directions of the order $k^2\log k/\log\log k$ are proved, and so is the soundness of the certificate method. No analytic fact enters as a hypothesis. The prime-sum estimates are derived from Mathlib's Chebyshev bounds (`Chebyshev.theta_le_log4_mul_x` and `Chebyshev.theta_ge`) by partial summation, in [`PrimeSums.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/PrimeSums.lean). [`Lower.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Lower.lean) bounds the logarithm of `Nat.lcmUpto` using `Chebyshev.psi_le_const_mul_self`. Mertens' theorems are not used. Every listed theorem depends only on `propext`, `Classical.choice` and `Quot.sound`.

## Definitions

These definitions are in [`Basic.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Basic.lean). A list is a function `b : ι → ℤ` on a finite type of positions, and a selection is a `Finset ι`. The function `resOrder q r` is $q/\gcd(q,r)$, the additive order of $r$ modulo $q$. A certificate for a selection $S$ consists of:

- a `Finpartition` of $S$ into groups;
- for each group $G$, a modulus $q_G\ge 2$ and a residue $r_G$.

Every member of $G$ is congruent to $r_G$ modulo $q_G$, and $\lvert G\rvert$ is less than the additive order of $r_G$. Every selected label outside $G$ is divisible by $q_G$. The moduli can be any integers at least 2, including composite ones. `IsAdmissible b S` says that two sub-selections with equal sums have equal sizes. `rho b` is the largest size of a selection that has a certificate. `CertFails b k` says that every certified selection has fewer than $k$ positions, and `rho_lt_iff` proves that it is equivalent to `rho b < k`.

**Lean excerpt**

```lean
def resOrder (q : ℕ) (r : ℤ) : ℕ := q / Int.gcd (q : ℤ) r

structure IsCertificate (b : ι → ℤ) (S : Finset ι) (P : Finpartition S)
    (q : Finset ι → ℕ) (r : Finset ι → ℤ) : Prop where
  two_le : ∀ G ∈ P.parts, 2 ≤ q G
  cong : ∀ G ∈ P.parts, ∀ i ∈ G, b i ≡ r G [ZMOD (q G : ℤ)]
  card_lt : ∀ G ∈ P.parts, G.card < resOrder (q G) (r G)
  dvd_out : ∀ G ∈ P.parts, ∀ j ∈ S, j ∉ G → (q G : ℤ) ∣ b j

def IsAdmissible (b : ι → ℤ) (S : Finset ι) : Prop :=
  ∀ A ⊆ S, ∀ B ⊆ S, ∑ i ∈ A, b i = ∑ i ∈ B, b i → A.card = B.card
```

The main theorem is stated in terms of the set of lengths at which the method can fail. `FailLengths k` is the set of $N$ for which some list of $N$ nonzero integers, each of absolute value at most $k^{2k}$, has $\rho<k$. `maxFailLen k` is its supremum.

**Lean excerpt**

```lean
def FailLengths (k : ℕ) : Set ℕ :=
  {N | ∃ b : Fin N → ℤ, (∀ i, b i ≠ 0) ∧ (∀ i, |b i| ≤ (k : ℤ) ^ (2 * k)) ∧ rho b < k}

noncomputable def maxFailLen (k : ℕ) : ℕ := sSup (FailLengths k)
```

## Main theorems

`HasCertificate.isAdmissible` covers Section 1: a selection with a certificate is admissible.

**Lean excerpt**

```lean
theorem HasCertificate.isAdmissible {b : ι → ℤ} {S : Finset ι} (hS : HasCertificate b S) :
    IsAdmissible b S
```

`maxFailLen_order` is the main theorem. For all large $k$, `FailLengths k` is bounded and `maxFailLen k` lies between two positive constant multiples of $k^2\log k/\log\log k$.

**Lean excerpt**

```lean
theorem maxFailLen_order : ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ k0 : ℕ, ∀ k ≥ k0,
    BddAbove (FailLengths k) ∧
    c * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) ≤ maxFailLen k ∧
    (maxFailLen k : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k)
```

It combines two theorems:

- `upper_bound` covers Section 3, with $C=1296$. It is proved in [`Upper.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Upper.lean) from `korsky_finite`, the finite form of Korsky's reduction in [`Korsky.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Korsky.lean). If $\rho<k$ and every prime of $P$ exceeds $k$, then $\prod_{p\in P}p^{\lfloor N/(2kp)\rfloor}\le X^2$.
- `lower_bound` covers Section 4, with $c=1/40000$. The lists it gives consist of distinct positive integers.

**Lean excerpt**

```lean
theorem upper_bound : ∃ C : ℝ, 0 < C ∧ ∃ k0 : ℕ, ∀ k ≥ k0, ∀ (N : ℕ) (b : Fin N → ℤ),
    (∀ i, b i ≠ 0) → (∀ i, |b i| ≤ (k : ℤ) ^ (2 * k)) → rho b < k →
    (N : ℝ) ≤ C * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k)

theorem lower_bound : ∃ c : ℝ, 0 < c ∧ ∃ k0 : ℕ, ∀ k ≥ k0, ∃ (N : ℕ) (b : Fin N → ℤ),
    Function.Injective b ∧ (∀ i, 0 < b i) ∧ (∀ i, b i ≤ (k : ℤ) ^ (2 * k)) ∧ rho b < k ∧
    c * (k : ℝ) ^ 2 * Real.log k / Real.log (Real.log k) ≤ N

theorem korsky_finite {N : ℕ} (b : Fin N → ℤ) (hb0 : ∀ i, b i ≠ 0) (X : ℕ) (hX1 : 1 ≤ X)
    (hX : ∀ i, (b i).natAbs ≤ X) {k : ℕ} (hk : CertFails b k) (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime ∧ k < p) :
    ∏ p ∈ P, p ^ (N / (2 * k * p)) ≤ X ^ 2
```

The obstruction behind `lower_bound` is built in [`Layers.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Layers.lean). The layer multiplier is $M_t=D^{4t}\prod_{k\lt p\le 2kF}p^{\lfloor 2kt/p\rfloor}$, where $D=\mathop{\mathrm{lcm}}(1,\dots,k)$. The units are the $k$-smooth integers in $[1,\lfloor k^2/16\rfloor]$. `LayeredList k F b tl ul` says that `b` takes the values $M_t u$ injectively, with $t\lt F$. [`Obstruction.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Obstruction.lean) proves that such a list has $\rho<k$ whenever $8F\le k$. [`Lower.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Lower.lean) counts the units and bounds the size of the labels. The top module then takes $F=\lfloor\log k/(20\log\log k)\rfloor$.

**Lean excerpt**

```lean
theorem layered_certFails {k F : ℕ} (hk : 2 ≤ k) (hF : 8 * F ≤ k) {b : ι → ℤ}
    {tl ul : ι → ℕ} (hL : LayeredList k F b tl ul) : CertFails b k
```

Section 2 is in [`Assign.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Assign.lean) and [`Thresholds.lean`](../../lean/Conjectures/Erdos789SimultaneousCongruences/Thresholds.lean):

- `sum_assigned_le` is the deterministic step. For any thresholds, at most $X(k-1)$ assignments are made in total.
- `threshold_inequality` is inequality (1), where $z_b=\sum_{p\in\mathcal P}w_p2^{-v_p(b)}$. The random thresholds of the written proof are replaced by an exact finite average.
- `card_comparable_le` is the corollary for comparable values. If every $z_b$ in a set $M$ lies in $[L,2L]$, then $\lvert M\rvert\le e^2Ck^2$.

**Lean excerpt**

```lean
theorem threshold_inequality (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ} (hk : CertFails b k)
    (C : ℝ) (PS : Finset ℕ) (hPne : PS.Nonempty)
    (hP : ∀ p ∈ PS, p.Prime ∧ k < p ∧ (p : ℝ) ≤ C * k)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (lam : ℝ) (hlam : 0 < lam) :
    ∑ i, lam * zval PS w (b i) * Real.exp (-(lam * zval PS w (b i))) ≤ 2 * C * (k : ℝ) ^ 2

theorem card_comparable_le (b : ι → ℤ) (hb0 : ∀ i, b i ≠ 0) {k : ℕ} (hk : CertFails b k)
    (C : ℝ) (PS : Finset ℕ) (hPne : PS.Nonempty)
    (hP : ∀ p ∈ PS, p.Prime ∧ k < p ∧ (p : ℝ) ≤ C * k)
    (w : ℕ → ℝ) (hw : ∀ p, 0 ≤ w p) (L : ℝ) (hL : 0 < L) (M : Finset ι)
    (hM : ∀ i ∈ M, L ≤ zval PS w (b i) ∧ zval PS w (b i) ≤ 2 * L) :
    (M.card : ℝ) ≤ Real.exp 2 * C * (k : ℝ) ^ 2
```

## Scope

The formalization covers the soundness of the method, both bounds of the order, the obstruction on distinct positive integers, inequality (1) and the criterion for comparable values. The constants are explicit, but they are not optimized.

It does not cover:

- the remark that the layered examples still contain admissible subsets of size $\gg kF$ by a separate argument;
- the permutation example in Section 2;
- the remark about preserving zero relations;
- the finite verifier [`check_extraction.py`](check_extraction.py) and its table.

[Elias disproved the general square-root lower bound](README.md). The exact order remains open. This development formalizes the partial result about the certificate method.

## Checks

The main module and every supporting file compile with `lake env lean -DwarningAsError=true`. `lake build Conjectures.Erdos789SimultaneousCongruences` succeeds with the default lakefile. [ProofAudit](../../lean/ProofAudit.lean) checks `HasCertificate.isAdmissible`, `sum_assigned_le`, `threshold_inequality`, `card_comparable_le`, `korsky_finite`, `upper_bound`, `layered_certFails`, `lower_bound` and `maxFailLen_order`. The allowed axioms are `propext`, `Classical.choice` and `Quot.sound`.

The module is imported by `lean/Conjectures.lean`, and its main theorems are registered in the axiom audit of `scripts/verify_lean.sh`. This page has not been independently reviewed.
