# Lean formalization of the short-interval bound

**Status: partial.** One claim of the written note, Theorem 2 (separation of the edited cores), is used as a hypothesis: `Erdos295UnitFractionLength.Theorem2`. Its proof rests on the sieve estimate (3). That estimate in turn uses van der Corput's exponential-sum bound, the Erdős–Turán inequality and Selberg's sieve weights, and none of these is in Mathlib. Sections 1 and 3 of the note were not formalized, so this note claim stays a hypothesis. Every other step from Theorem 2 to Theorem 1 is proved in Lean. That includes the two height bounds (9) and (10), which the note proves in Section 2. No published theorem enters as a hypothesis.

The main statement is `Erdos295UnitFractionLength.theorem1_of_theorem2`. Its conclusion `Theorem1` says this: for every real $`\theta>\theta_0=(4-\sqrt7)/3`$ there is a constant $`C`$ such that, for every $`X\ge1`$, the number of $`1\le N\le X`$ with $`k(N)\le h(N)+1`$ is at most $`C X^\theta`$. Here $`k(N)`$ is the least size of a finite set of integers at least $`N`$ whose reciprocals sum to one. $`h(N)`$ is the least $`m`$ with $`1/N+\dots+1/(N+m-1)\ge1`$. Neither definition bounds the denominators.

**Lean excerpt**

```lean
def recip (B : Finset ℕ) : ℚ := ∑ b ∈ B, (1 : ℚ) / b
def IsRep (N : ℕ) (D : Finset ℕ) : Prop := (∀ b ∈ D, N ≤ b) ∧ recip D = 1
noncomputable def k (N : ℕ) : ℕ := sInf {m | ∃ D, IsRep N D ∧ D.card = m}
noncomputable def h (N : ℕ) : ℕ := sInf {m | 1 ≤ recip (Ico N (N + m))}

def Theorem1 : Prop :=
  ∀ θ : ℝ, theta0 < θ → ∃ C : ℝ, ∀ X : ℕ, 1 ≤ X → ((shortStarts X).card : ℝ) ≤ C * (X : ℝ) ^ θ

theorem theorem1_of_theorem2 (h2 : Theorem2) : Theorem1
```

Here `shortStarts X` is the finset of $`N\in[1,X]`$ with `k N ≤ h N + 1`, and `theta0` is $`(4-\sqrt7)/3`$. The existence of representing sets is proved (`exists_rep`, by the greedy expansion), so `k` is not a vacuous infimum.

[Lean source](../../lean/Conjectures/Erdos295UnitFractionLength.lean)

## The hypothesis

`Theorem2` is stated in the note's generality. It covers every $`A>0`$ and every $`\theta_0\lt\theta\lt1/2`$, with constants $`c,\delta>0`$ and a threshold $`X_0`$. The statement holds for all starts $`X\le N\lt N+d\lt2X`$ with $`X^\theta\le d\le\delta X`$ and all representing sets of lengths at most $`(e-1)N+A\log X`$ and $`(e-1)(N+d)+A\log X`$. For these, the cores satisfy display (1), $`cF(d)\le H(s(B)-s(B'))`$. The core is the set of denominators at most $`N^2`$. $`H`$ is the logarithm of the reduced denominator and $`F(d)=d\log(eX/d)`$.

**Lean excerpt**

```lean
def ShortRep (A X : ℝ) (N : ℕ) (D : Finset ℕ) : Prop :=
  IsRep N D ∧ (D.card : ℝ) ≤ (Real.exp 1 - 1) * N + A * Real.log X

def Theorem2For (A θ : ℝ) : Prop :=
  ∃ c δ : ℝ, 0 < c ∧ 0 < δ ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X → ∀ N d : ℕ, X ≤ N →
    ((N + d : ℕ) : ℝ) < 2 * X → X ^ θ ≤ d → (d : ℝ) ≤ δ * X →
    ∀ D D' : Finset ℕ, ShortRep A X N D → ShortRep A X (N + d) D' →
      c * F X d ≤ logDen (recip (core N D) - recip (core (N + d) D'))

def Theorem2 : Prop := ∀ A : ℝ, 0 < A → ∀ θ : ℝ, theta0 < θ → θ < 1 / 2 → Theorem2For A θ
```

[Statements source](../../lean/Conjectures/Erdos295UnitFractionLength/Statements.lean)

## What is proved

**Basic bounds.** `h_le_k` gives $`h(N)\le k(N)`$. `h_lower` gives $`h(N)\ge(e-1)(N-1/2)`$ by the midpoint convexity comparison in the note, and `h_upper` gives $`h(N)\lt(e-1)N+1`$. Together they give $`h(N)=(e-1)N+O(1)`$.

[Basic source](../../lean/Conjectures/Erdos295UnitFractionLength/Basic.lean) · [`h_upper` source](../../lean/Conjectures/Erdos295UnitFractionLength/Crossing.lean)

**The README corollary.** `excess_count_of_theorem1` derives the same count for $`k(N)-(e-1)N\le C`$ at each fixed $`C\lt(5-e)/2`$ from `Theorem1`. `excess_count_of_theorem2` then states it with `Theorem2` as the only hypothesis.

**Lean excerpt**

```lean
theorem excess_count_of_theorem2 (h2 : Theorem2) {θ : ℝ} (hθ : theta0 < θ) {C : ℝ}
    (hC : C < (5 - Real.exp 1) / 2) :
    ∃ K : ℝ, ∀ X : ℕ, 1 ≤ X → ((excessStarts C X).card : ℝ) ≤ K * (X : ℝ) ^ θ
```

**Section 2.**

- `reciprocal_loss` is the exact identity (7) for $`\lvert D\rvert=\lvert J\rvert`$, $`J=[N,M]`$.
- `loss_lower` bounds the loss below by $`t(t-1)/(2M^2)`$ for $`t`$ omissions.
- `omissions_bound` combines this with the upper bound $`s(J)\le\log((2M+1)/(2N-1))`$ to get $`t^2\le144X(A\log X+1)`$. This is the count $`t\ll_A\sqrt{X\log X}`$ after (7).
- `core_edits_card` gives $`\lvert B\setminus J\rvert,\lvert J\setminus B\rvert\le t`$.

[Exact source](../../lean/Conjectures/Erdos295UnitFractionLength/Exact.lean) · [`loss_lower`, `omissions_bound`](../../lean/Conjectures/Erdos295UnitFractionLength/Bound9.lean) · [`core_edits_card`](../../lean/Conjectures/Erdos295UnitFractionLength/Bound10.lean)

**Display (9).** `bound9` proves (9) with $`\gamma=1/16`$: $`H(s(B))\ge X/16`$ for large $`X`$. The note uses the primes of $`[1.6N,1.8N]`$ and the prime number theorem. The Lean proof uses instead the primes of $`(n,2n]`$ with $`n=\lfloor M/2\rfloor`$. Each of them occurs once in $`J`$, and no two divide one integer at most $`N^2`$. Their number comes from the Chebyshev-type lower bound `eventually_bertrandPrimes_lower`, proved in Lean in [`PrimeCount.lean`](../../lean/Conjectures/Erdos295UnitFractionLength/PrimeCount.lean) from Erdős's proof of Bertrand's postulate. A prime that survives the edits divides the reduced denominator. This is `prime_dvd_den_residue`, the residue argument modulo a large prime that Section 3 also uses.

[Display (9) source](../../lean/Conjectures/Erdos295UnitFractionLength/Bound9.lean)

**Display (10).** `bound10` proves (10) with $`C_0=200(A+1)`$, where $`H_*=\sqrt X(\log X)^{3/2}`$.

- `core_symmDiff_subset` covers $`B\triangle B'`$ by the two uncancelled intervals and the edits.
- `den_sub_dvd_lcm` shows that the reduced denominator divides the lcm of $`B\triangle B'`$.
- `lcm_Ioc_dvd` is the divisibility in the note: the lcm of $`m`$ consecutive integers ending at $`b`$ divides $`\binom bm\mathop{\mathrm{lcm}}(1,\dots,m)`$.
- `log_lcm_Ioc_le` combines it with $`\binom bm\le(eb/m)^m`$ and Chebyshev's bound `Chebyshev.psi_le_const_mul_self` from Mathlib.
- The edits contribute at most $`144(A+1)H_*`$.

[Display (10) source](../../lean/Conjectures/Erdos295UnitFractionLength/Bound10.lean) · [Height lemmas](../../lean/Conjectures/Erdos295UnitFractionLength/Height.lean)

**Section 4.**

- `near_e_of_two_tails` is the crossing estimate. With two tail terms, $`\lvert 2M_h-1-e(2N-1)\rvert\le36/N`$.
- `e_approx_lower` proves $`\lVert de\rVert\ge c/(d\log 2d)`$ from Euler's continued fraction for $`e`$. It reuses the Legendre classification and convergent bounds of `HarmonicOvershoots.EulerExpansion`.
- `eq_zero_of_logDen_le` shows that a rational with small height and absolute value below $`e^{-H}`$ is zero.
- `dyadic_short_bound` counts the starts in $`[X,2X)`$.
- `count_of_dyadic` sums the dyadic ranges.
- `theorem1_of_bounds` assembles Theorem 1 from `Theorem2`, `Bound9` and `Bound10`.

[Section 4 source](../../lean/Conjectures/Erdos295UnitFractionLength/Section4.lean) · [Reduction source](../../lean/Conjectures/Erdos295UnitFractionLength/Reduction.lean) · [Crossing source](../../lean/Conjectures/Erdos295UnitFractionLength/Crossing.lean) · [Diophantine source](../../lean/Conjectures/Erdos295UnitFractionLength/Diophantine.lean)

**Display (4).** `exists_sieve_parameters` proves that the parameters of (4) exist for every $`\theta_0\lt\theta\lt1/2`$. It gives $`\rho,\beta`$ with $`0\lt\rho\lt(3\theta-1)/2`$, $`\beta>1-\theta`$, $`(3\beta-1)/2\lt\theta`$ and $`\theta+(\beta^2-\theta^2)/\rho\lt1`$. This is where $`\theta_0`$ enters.

## What is stated but not proved

- **Theorem 2 and display (1):** the hypothesis above.
- **The sieve estimate (3):** `LargePrimeProportion` and `SieveEstimate`. Theorem 1 does not use them, since Theorem 2 is taken whole.
- **Displays (5) and (6)**, the band count (8) and the tail counts after it ($`O_A(\log X)`$ tail terms, and $`O(T+1)`$ for length $`(e-1)N+T`$) are not formalized. They serve the proofs of Theorems 2 and 3.
- **Theorem 3 and display (2):** `Theorem3`, `Theorem3For` and `AvoidsIntermediate`. Its final assertion about lengths $`(e-1)N+b\log X`$ is `Theorem3Length`. Section 5, with displays (11) and (12), is not formalized, so none of these is proved.

The finite checks of `check_short_intervals.py` are not reproduced. The README's finite certificates by Bae and the subsequent work it cites are external claims and are not covered.

## Checks

The build target is `lake build Conjectures.Erdos295UnitFractionLength`. It was run under the pinned toolchain with a 4500 MB memory limit per Lean process and completed without errors. The new modules also compile with warnings treated as errors; the only build messages are Lake notices about importing module-system Mathlib files. `#print axioms` for `theorem1_of_theorem2`, `excess_count_of_theorem2`, `bound9`, `bound10` and `theorem1_of_bounds` reports only `propext`, `Classical.choice` and `Quot.sound`. There is no `sorry`, no custom axiom and no native computation.
