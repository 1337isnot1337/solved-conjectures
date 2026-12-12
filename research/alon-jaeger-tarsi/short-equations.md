# Transferring avoidance from short parity checks

[Alon–Jaeger–Tarsi research](README.md) · [Issue 303](https://github.com/1337isnot1337/solved-conjectures/issues/303)

Can one test solvability using only short linear relations among the input and output coordinates? [Wu and Peng, Theorem 4.1 and Table 1](https://doi.org/10.5281/zenodo.25063292) give sufficient cutoffs of 0.906, 0.479 and 0.310 times the matrix order at 23, 29 and 31 respectively. Here two weight enumerator bounds and a grid estimate improve all three cutoffs and also handle smaller fields. The argument transfers solvability even when new, independent equations are needed for the full relation space.

## A bound for restoring equations

Let $q\ge5$ be a prime power and $m=2n$ with $n\ge1$. Let $K$ be the space of linear relations on a labelled union of two bases of an $n$-dimensional vector space over $\mathbb F_q$. The possible lists of evaluations by one linear functional are precisely $K^\perp$. For the list $`(x,Mx)`$ the relations are $`(-M^{\mathsf T}y,y)`$. Projection of $K$ onto either basis block is a bijection.

Fix a forbidden vector $\tau$ and a subspace $U\le K$ of dimension $u$. Write $w(z)$ for the number of nonzero coordinates of $z$. Put

```math
 Z(U)=\left(\frac{q}{q-1}\right)^m
 \Pr_{a\in U^\perp}(a_i\ne\tau_i\text{ for every }i),
 \qquad A_q=\frac q{(q-1)^{1+1/(q-2)}} .
```

The probability is uniform. We have $`0\lt A_q\lt1`$ by taking logarithms.

**Theorem.** Suppose $U$ is proper in $K$ and $d$ is the minimum weight of a word in $K$ outside $U$. For every real $h>1$,

```math
 |Z(K)-Z(U)| \le \min\left\{q^{1-d}4^n,\quad
 h^{-d}\left(1+\frac{h^2}{q-1}\right)^n\right\}.
 \tag{1}
```

Also $Z(U)>0$ implies $Z(U)\ge A_q^u$. Thus if the right hand side of (1) is less than $A_q^u$, simultaneous avoidance in $U^\perp$ is equivalent to simultaneous avoidance in $K^\perp$. The solution may change when we restore the missing equations.

### Proof of the difference estimate

For any nontrivial additive character $\chi$ of the field, Fourier expansion of the coordinate tests gives

```math
 Z(U)=\sum_{z\in U} \frac{\chi(-z\cdot\tau)}{(1-q)^{w(z)}} .
```

Indeed before translation each normalized test has constant coefficient 1 and coefficient $1/(1-q)$ at every nonzero frequency. Averaging over $U^\perp$ retains exactly the frequencies in $U$, since any nonzero linear functional on that space takes every field value equally often.

It suffices to bound the sum of $`(q-1)^{-w(z)}`$ over words in $K$ outside $U$. Keep each coordinate independently with probability $1/(q-1)$ to obtain a random subset $S$. The sum is the expected number of outside words supported in $S$. Let $b$ be the dimension of the subspace of $K$ supported there. Whenever the count is positive, choose a basis of this subspace in systematic form on $b$ pivot coordinates. At least one basis vector is outside $U$. Every basis vector has weight at most $|S|-b+1$, so $b\le |S|-d+1$. Thus, including the case of zero count, the count is at most $`q^{|S|-d+1}`$. Its expectation is bounded by

```math
 q^{1-d}\left(1+\frac{q-1}{q-1}\right)^m=q^{1-d}4^n .
```

For the second bound put $s=h/(q-1)$ and write $z=(x,y)$ in the two blocks. Cauchy–Schwarz and the two bijections give

```math
 \sum_{z\in K}s^{w(z)}
 \le \left(\sum_{z\in K}s^{2w(x)}\right)^{1/2}
      \left(\sum_{z\in K}s^{2w(y)}\right)^{1/2}
 =\left(1+(q-1)s^2\right)^n .
```

Every outside word acquired a factor at least $h^d$. This proves (1).

### Lower bound in the solvable case

Choose $m-u$ information coordinates in $U^\perp$. They range freely over the field, and their own restrictions leave a grid with $r=q-1$ values per variable. The remaining restrictions ask that a product of $u$ affine linear forms be nonzero. If this product is nonzero anywhere on the grid, it is nonzero on at least a fraction $`r^{-u/(r-1)}`$ of the grid, by the [Alon–Füredi bound](https://cage.ugent.be/geometry/Files/421/AlonFuredi.pdf#page=3).

For completeness, reduce by each variable's monic grid polynomial, preserving evaluations and never increasing total degree. Take the highest exponent $a$ in the last variable with nonzero coefficient polynomial in the others. At each point where that coefficient is nonzero, a fraction at least $1-a/r$ of the last coordinates work. Iterate on the coefficient polynomial. The exponents sum to at most $u$ and lie in $[0,r-1]$. Concavity of the logarithm gives $`1-a/r\ge r^{-a/(r-1)}`$. Multiplying proves the claimed fraction. The normalization contributes the remaining factor $`(q/(q-1))^u`$. This proves the theorem.

## Explicit ranges

Take $U$ spanned by all relations of weight at most $L$. If $U=K$ the systems coincide. Otherwise $d\ge L+1$ and $u\le n-1$. The following cutoffs suffice.

| Field size | Maximum weight $L$ |
| --- | --- |
| 7 | $`\lceil 0.818n\rceil`$ |
| 11 | $`\lceil 0.646n\rceil`$ |
| 13 | $`\lceil 0.598n\rceil`$ |
| 17 | $`\lfloor 0.493n\rfloor`$ |
| 19 | $`\lfloor 0.449n\rfloor`$ |
| 23 | $`\lfloor 0.383n\rfloor`$ |
| 29 | $`\lfloor 0.314n\rfloor`$ |
| 31 | $`\lfloor 0.297n\rfloor`$ |

For coefficient $b$ of $n$ in the first three rows one has $`4q^{-b}\lt A_q`$. Use $1-d\le-L$ and round up. For the other rows take $h=57/25$. One has $`(1+h^2/(q-1))h^{-b}\lt A_q`$, and $d>bn$ even with downward rounding. Raising to $1000(q-2)$ makes the comparisons rational. At five one can also use $`L=\lceil0.996n\rceil`$ provided the short equations have rank at most $0.9n$, since $`4\cdot5^{-0.996}\lt A_5^{0.9}`$.

The retained equations can have large overlapping supports. A proof that these shorter systems are always solvable is missing. The original conjecture remains open here.

## Audit and checks

Cinna Davis directed this research. Codex derived and self-checked these estimates on 12 December 2026. No independent review or Lean verification. [The source and search receipt](https://github.com/1337isnot1337/solved-conjectures/issues/303#issuecomment-7653674808) identifies the remaining primes of [Alon and Tarsi's Conjecture 1](https://doi.org/10.1007/BF02125351). [Peng and Wu](https://doi.org/10.5281/zenodo.25056221) handle primes at least 37. The comparisons here concern the shorter-system test in the later paper linked above.

Run `python3 check_short_equations.py` in this directory. The [script](check_short_equations.py) verifies all nine rational inequalities. It checks every invertible matrix of order two over the field of five elements, all seven proper relation subspaces and all 25 forbidden output vectors after translation of the input. This gives 3,360 subspace tests and 84,000 direct normalized count comparisons. The finite checks exercise the expansion, the support count and the normalization. The general inequalities are proved above.
