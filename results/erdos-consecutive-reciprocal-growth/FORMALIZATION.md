# Lean formalization of the reciprocal growth theorem

The target is the theorem in [the written proof](reciprocal-growth.md). The module proves it in full, conditional on one explicit analytic hypothesis: the weakened form (1) of Ford's divisor estimate, which Mathlib does not contain. The final statements are `ErdosConsecutiveReciprocalGrowth.erdos_consecutive_reciprocal_growth` and its corollary `ErdosConsecutiveReciprocalGrowth.erdos_consecutive_reciprocal_growth_unbounded`. Both depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`. The module has no `sorry` and no custom axioms.

**Lean excerpt**

```lean
theorem erdos_consecutive_reciprocal_growth (hF : FordHypothesis) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ (∀ n, 0 < a n) ∧
      (∀ m s e : ℕ, s + 2 ≤ e → a m ≠ ∑ i ∈ Finset.Ico s e, a i) ∧
      ∃ c₁ c₂ x₀ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧ ∀ x : ℝ, x₀ ≤ x →
        c₁ * Real.log (Real.log x) ^ 2 ≤ recipSum (Set.range a) x ∧
        recipSum (Set.range a) x ≤ c₂ * Real.log (Real.log x) ^ 2
```

In words, the theorem says that there is a strictly increasing sequence $a$ of positive integers in which no term $a_m$ equals the sum of two or more consecutive terms $a_s+\dots+a_{e-1}$, for any indices. There are also constants $c_1,c_2>0$ and $x_0$ such that for every real $x\ge x_0$

```math
c_1(\log\log x)^2\le\sum_{a\in A,\ a\lt x}\frac1a\le c_2(\log\log x)^2 ,\qquad A=\{a_n\}.
```

Here `recipSum A x` is the sum of $1/m$ over the natural numbers $m\lt x$ that lie in $A$. It is a sum over the actual set $A\cap[0,x)$ and involves no truncation. The corollary states that the quotient of this sum by $\log\log x$ tends to infinity as $x\to\infty$, so Erdős's suggested order $\log\log x$ is exceeded by an unbounded factor.

## The hypothesis

`FordHypothesis` asserts that some $\delta>0$, $C$ and $y_0$ satisfy the following. For all natural numbers $y\ge y_0$ and $Z\ge y^2$, at most $CZ/(\log y)^\delta$ integers $m\in[1,Z]$ have a divisor $r$ with $y\lt r\le 8y$. This is display (1) of the written proof, which quotes [Ford, Corollary 2](https://arxiv.org/pdf/math/0401223v5#page=6) with $\delta=1-(1+\log\log 2)/\log 2$. The Lean hypothesis allows any positive $\delta$ and only needs natural $y$ and $Z$, so it is weaker than Ford's statement. Any bound with a power-of-logarithm saving suffices. The module uses no other unformalized fact.

## What is proved

The rest of the written proof is formalized, including the construction.

* `repair` is the symmetric-replacement lemma of Section 1. Take $N=2^m$ cells of four integers starting at $a$ and a forbidden set $T$ meeting $[a,a+4N)$ in at most $N/2$ points. Then there is an increasing list of $N$ allowed integers in that interval with the reference total. It also gives a set $E$ of at most $4\lvert T\cap[a,a+4N)\rvert$ indices outside which the prefix sums equal those of $a+1,a+5,\dots$.
* `core_count` is the counting step of Section 2. A window of such a core whose endpoints have reference prefix sums is divisible by its length. Every other window has an endpoint in $E$.
* `block_step`, `block_loop` and `stage` carry out Section 3. They choose the singleton $u$, define the forbidden set from window and suffix sums, apply the repair and prove admissibility. They also prove the recursive bound on forbidden values using Ford's estimate and the inequality `combine`.
* `exists_chain`, `Chain` and `seqOf` carry out Section 4. They concatenate the stages into one infinite sequence and prove the consecutive-sum condition for all indices. They also bound `recipSum` between the reciprocal sums of completed stages. `loglog_bounds` converts these bounds into the stated $(\log\log x)^2$ bounds.

The sequence is built by `Classical.choice` (via `choose!`), stage by stage. It is a genuine construction of the object that the theorem quantifies, but it is not a computable function.

## Differences from the written proof

The parameters differ from Section 2 but are of the same kind. Stage $t$ uses $X=2^{5^t}$ instead of $2^{3^t}$, $D=2^{4^t}$ instead of $2^{\lfloor\sqrt L\rfloor}$, intervals $[M_i,2M_i)$ with $M_i=X^2D^i$, and $\lfloor t/K\rfloor$ intervals, where $K$ is chosen from $\delta$ so that $17\le(2^\delta)^K$. This only changes constants. The crude separations simplify the counting of sums that cross pieces of the construction, and the factor $17$ in the recursive bound is the same as in the written proof. There the number of intervals is $k=\lfloor\delta\log L/(4\log 17)\rfloor$, so that $17^k\le L^{\delta/4}$; in the formalization the choice $17\le(2^\delta)^K$ plays the same role.

## Not covered

Ford's estimate itself is not proved and remains the explicit hypothesis `FordHypothesis`. Nothing else is assumed. The open questions listed in the [scope section](README.md#scope-and-verification), namely the optimal order and Erdős problem 839, are not addressed.

[Lean source](../../lean/Conjectures/ErdosConsecutiveReciprocalGrowth.lean)
