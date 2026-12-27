# Forced triples at an omitted four-term sum

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/1713>.
OpenAI Codex developed this argument for Cinna Davis's project.

Let $`A`$ be a set of nonnegative integers with $`3A`$ cofinite.
All sums allow repetitions. Suppose that for some fixed $`b\in A`$
there are arbitrarily large $`N\notin4(A\setminus\{b\})`$.
Write $`A(X)=|A\cap[0,X]|`$. Suppose the counting function is regularly
varying of exponent $`\alpha\gt0`$, meaning

```math
\frac{A(tX)}{A(X)}\longrightarrow t^\alpha
\quad\text{for every fixed }0\lt t\le1.
```

**Theorem.** If $`A`$ is Sidon, then $`\alpha\gt10/21`$. This applies
even when only one deletion is required to lose arbitrarily large
four-term sums.

More generally let $`M=N-b`$. Say that $`x\in A\cap[0,M]`$ is
counted in $`P_M`$ if

* $`x\lt M/3`$, and
* there is a pair $`x,z`$ in $`A`$ whose sum has a second unordered
  representation in $`A`$, with $`M-x-z\in A`$.

Write $`P_M`$ for the number of these elements. Along the indicated
omissions, for $`0\lt\alpha\le1/2`$ we have

```math
\liminf\frac{P_M}{A(M)}
\ge 1-\frac{3\alpha}{1+\alpha}
-3\int_{1/3}^{1/2}(t-1/3)\alpha t^{\alpha-1}\,dt.
```

In particular if $`\alpha=1/3`$ then more than a fifth of the
elements up to $`M`$ are counted in $`P_M`$ for every sufficiently
large omission. This conclusion does not assume any matching
condition on the repeated pairs.

## Selecting triples

Take a fixed $`n_0`$ with $`[n_0,\infty)\cap\mathbb Z\subseteq3A`$.
For any $`x\in A\cap[0,M]`$ other than $`b`$ with $`N-x\ge n_0`$,
every representation of $`N-x`$ by three elements of $`A`$ must
contain $`b`$. Otherwise adjoining $`x`$ contradicts the omission.
Removing one copy of $`b`$ gives a triple

```math
x+y+z=M,\qquad y,z\in A.
```

Thus all but at most $`n_0+1`$ elements of the prefix belong to some
triple. For a Sidon set any two such triples sharing an element agree
as multisets, since removing one common element leaves equal pair sums.

In general choose a maximal family of these triples with disjoint
supports. If $`x`$ lies outside the selected supports but belongs to
some triple, that triple meets a selected one at some $`y`$. Delete
one copy of $`y`$ from each. This leaves two different unordered pairs
of the same sum, since just one of them contains $`x`$. The pair
containing $`x`$ has sum $`M-y`$. Hence if $`x\lt M/3`$ it is
counted in $`P_M`$.

## A weight for repeated summands

For $`0\le t\le1`$ put

```math
w(t)=t-\frac13+(t-1/3)\mathbf 1_{[1/3,1/2]}(t).
```

For each selected triple the sum of $`w(x/M)`$ over the **distinct**
members of its support is nonnegative. For three distinct members the
linear parts sum to zero. A singleton has scaled value $`1/3`$.
For a double with scaled values $`t,t,1-2t`$, the linear parts on
the two distinct members sum to $`1/3-t`$. If this is negative,
the extra term at $`t\in(1/3,1/2]`$ cancels the deficit.

Each weight is at least $`-1/3`$ and only values below $`1/3`$
can have negative weight. By the selection argument,

```math
\sum_{x\in A\cap[0,M]}w(x/M)\ge -\frac{P_M+n_0+1}{3}.
```

Regular variation gives convergence of the empirical distributions
of $`x/M`$ on this prefix to the probability measure of distribution
function $`t^\alpha`$. This measure has no atom at the discontinuity
of $`w`$, so after division by $`A(M)`$ the left side tends to

```math
\frac{\alpha}{1+\alpha}-\frac13
+\int_{1/3}^{1/2}(t-1/3)\alpha t^{\alpha-1}\,dt.
```

This proves the lower bound.

## Numerical consequences

For $`1/3\le t\le1/2`$ and $`0\lt\alpha\le1/2`$ the density
$`\alpha t^{\alpha-1}`$ increases with $`\alpha`$, since
$`1+\alpha\log t\gt0`$. The integral is therefore at most

```math
\int_{1/3}^{1/2}\frac{t-1/3}{2\sqrt t}\,dt
=\frac{2}{9\sqrt3}-\frac{1}{6\sqrt2}\lt\frac1{93}.
```

For example $`\sqrt3\gt1.732`$ and $`\sqrt2\lt1.415`$ suffice.
For $`\alpha\le10/21`$ we have
$`\alpha/(1+\alpha)\le10/31=1/3-1/93`$,
so a positive fraction must be counted. In a Sidon set $`P_M=0`$,
proving the first assertion. At $`\alpha=1/3`$ the fraction has limit
inferior greater than $`1/4-3/93\gt1/5`$.

The argument allows strongly varying growth, and it also allows
regular growth with many repeated pairs. It does not decide whether
a set with cofinite triple sums can be minimal at order four.

## Review

A second Codex session independently checked this written argument
on 27 December 2026, including the overlap of triples with repeated
terms, the support weights and the bound on the integral. The review
did not assess priority. There is no formal verification.
