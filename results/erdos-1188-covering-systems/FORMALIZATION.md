# Lean formalization of the sharp constants for minimal distinct covering systems

The final statement is `Erdos1188CoveringSystems.main_theorem`. It proves the two asymptotic formulas
```math
\log F(x)\sim(1-\log 2)\,x\log x,\qquad k(x)\sim(1-\log 2)\,x
```
from one explicitly stated hypothesis, `MartinsUpper`, which is Martins's published upper bound. The lower-bound half, `lower_bound`, is proved unconditionally, including the two analytic estimates it needs. This is therefore a partial, conditional formalization of the asymptotic formulas (Lean status 🟡), not a complete one.

**Lean excerpt**
```lean
theorem main_theorem (hU : MartinsUpper) :
    Tendsto (fun x : ℕ => Real.log (F x) / (x * Real.log x)) atTop (𝓝 (1 - Real.log 2)) ∧
      Tendsto (fun x : ℕ => (k x : ℝ) / x) atTop (𝓝 (1 - Real.log 2))
```

## Definitions

A system with distinct moduli in $[2,x]$ is a function `Sys x` that assigns to each modulus $m$ with $2\le m\le x$ either no class or a residue in `ZMod m`. It is a covering system when every integer lies in one of its classes. It is minimal when every class contains an integer that lies in no other class of the system. The theorem `isMinimal_iff_deletion` shows that, for covering systems, this is the same as minimality under deleting classes. `F x` is the number of minimal covering systems, counted with their residues, and `k x` is the largest number of classes among them. Both are defined in [Basic.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Basic.lean).

## What is proved

- `Data.lower_bounds` in [Construction.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Construction.lean) gives the explicit construction. From selector primes, rough primes, binary rows with the distinguishing property, groups of moduli and a set of auxiliary divisors, it builds, for every choice of one bijection per group, a minimal covering system. It proves $(M!)^G\le F(x)$ and $GM\le k(x)$, where $M=2^{bJ}$ is the number of words. The local-to-global step through the Chinese remainder theorem, the enforcement classes for the smooth part, the auxiliary classes, the private integers and the injectivity of the encoding are all proved.
- `build` in [Build.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Build.lean) chooses these data for $h\ge 100$ and $u=\lfloor\log_2 x\rfloor/(2h^2)$. It uses the averaging argument over binary rows (`exists_good_rows`, in [Combinatorics.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Combinatorics.lean)) and the grouping lemma. It bounds the eligible moduli `E0 h u x` that remain outside the groups.
- `card_E0_ge` in [Count.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Count.lean) proves that all but a small proportion of $[1,x]$ is eligible. The exceptions are the integers that are small, have a prime factor above $Z$, have a square factor $p^2$ with $p>y$, have a large $y$-smooth part, or have every prime factor at most $V$.
- `hdiv_of_le` in [Analytic.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Analytic.lean) derives the needed supply of squarefree divisors from Mathlib's Chebyshev bound `Chebyshev.pi_ge` once $u\ge 8h^4$.
- `smoothPartBound` and `mertens_tail_proved` in [Mertens.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Mertens.lean) prove the two analytic estimates. `smoothPartBound` gives $\sum_{n\le x}\log s_v(n)\le 6x\log v$ for all $x$ and all $v\ge 2$, where $s_v(n)$ is the largest divisor of $n$ whose prime factors are all at most $v$. `mertens_tail_proved` states that for every $\eta>0$ there is $T$ with $\sum_{Z<p\le x}1/p\le\log\log x-\log\log Z+\eta$ whenever $T\le Z\le x$. The proofs use Legendre's formula, $x!\le x^x$, $x^x/x!\le e^x$ and Mathlib's bound `primorial_le_four_pow` to get Mertens's first theorem in the form $\log n-3\le\sum_{p\le n}\log p/p\le\log n+\log 4$ (`Sm_ge`, `Sm_le`), followed by discrete partial summation (`tail_partial`, `tail_bound`).
- `main_bound`, `lower_bound` and `main_theorem` in [Main.lean](../../lean/Conjectures/Erdos1188CoveringSystems/Main.lean) combine these results. `lower_bound` has no hypotheses. It states that for every $\varepsilon>0$, eventually $k(x)\ge(1-\log 2-\varepsilon)x$ and $\log F(x)\ge(1-\log 2-\varepsilon)x\log x$.

**Lean excerpt**
```lean
theorem lower_bound :
    ∀ ε > 0, ∀ᶠ x : ℕ in atTop,
      (1 - Real.log 2 - ε) * x ≤ k x ∧
        (1 - Real.log 2 - ε) * (x * Real.log x) ≤ Real.log (F x)
```

## Hypothesis

- `MartinsUpper`: for every $\varepsilon>0$, eventually $k(x)\le(1-\log 2+\varepsilon)x$ and $\log F(x)\le(1-\log 2+\varepsilon)x\log x$. These are Martins's published upper bounds (his Theorems 1.1 and 1.7). Section 1 of the written proof recalls Martins's argument, but it is not formalized here. `main_theorem` uses this hypothesis only for the upper halves of the two limits.

## Scope

The lower-bound half is formalized unconditionally. The upper-bound half is assumed from Martins through `MartinsUpper`, so the asymptotic formulas are formalized conditionally and the Lean status is partial. The written proof's final section, on prescribing subsets of moduli, is not formalized, and neither is the finite example in `check.py`. The development uses only the axioms `propext`, `Classical.choice` and `Quot.sound`. It has no `sorry` and no native computation.

[Lean source](../../lean/Conjectures/Erdos1188CoveringSystems.lean)
