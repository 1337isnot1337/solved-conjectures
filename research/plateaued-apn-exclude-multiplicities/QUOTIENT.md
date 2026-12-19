# Exclude multiplicities from fibre sizes modulo three

This gives a partial answer to [Mihaila and Thornburgh, Open Problem 8.2](https://arxiv.org/pdf/2509.02280v3#page=26) ([journal version](https://doi.org/10.1007/s12095-026-00908-9)). It applies to plateaued APN functions, including all quadratic APN functions. The general minimum is open.

Consider maps between binary vector spaces $`V,Y`$ of dimension $`n=2m`$, where $`m\ge 2`$. Put $`q=2^m`$, $`Q=q^2`$ and $`\sigma=(-1)^m`$. For an APN map, every derivative in a nonzero direction takes each value at most twice. For a plateaued map, the nonzero Walsh coefficients of each component have a common magnitude.

**Consequence.** Start with any map having one singleton fibre and all other nonempty fibres of size three. Relabel its inputs arbitrarily, change any $`d\le m-3`$ output bits by arbitrary functions of the input, and add any affine map. If the resulting map $`F`$ is plateaued APN, then for every $`x\in V`$ and nonzero $`t\in Y`$ the number $`\mu_t`$ of unordered triples of distinct graph points with sum $`(x,F(x)+t)`$ satisfies

```math
\mu_t\ge \frac{2^{2m-d-1}-1-2q}{3}
\ge \frac{2q-1}{3}.
```

There is no APN or plateaued hypothesis on the starting map. The changed coordinates can be taken in any fixed output basis. For fixed $`d`$ the first bound grows linearly in $`Q`$. [Lemma 3.1 of the same paper](https://arxiv.org/pdf/2509.02280v3#page=6) also gives a lower bound of one plus the minimum multiplicity for the distance from $`F`$ to any other APN map.

The main criterion only requires residues of fibre sizes in a quotient. A second estimate allows errors in those sizes when a plateaued reference is available.

## The quotient criterion

In the rest of the note $`F`$ is plateaued APN. We can add any affine map to $`F`$ before counting fibres. This shears and translates the graph, preserving triple counts at the corresponding offsets. It also preserves the APN and plateaued conditions. Suppose there is a subspace $`Z\le Y`$ such that in $`Y/Z`$ the number of inputs over every **nonzero** class is divisible by three. The count over zero is then one modulo three. A translation lets us put the exceptional class at zero.

For $`t\ne0`$, put $`R=Z+\langle t\rangle`$, $`a=|R|`$, $`b=Q/a`$ and $`\eta=(-1)^{\dim R}`$. Write $`N_j`$ for the number of inputs over the class $`j\in Y/R`$. The same residue condition holds in this coarser quotient. We have

```math
\begin{aligned}
3\mu_t &\ge b-1-\sigma q(N_0/a-1),
\\ 9a\mu_t &\ge 2(b-1)-\eta\sigma q-a.
\end{aligned}
```

In particular the first inequality gives at least $`(b-1-q)/3`$ for odd $`m`$ without any upper bound on $`N_0`$. For either parity the second gives order at least $`Q/a^2`$ when $`a=o(q)`$. Even without control of the exceptional fibre this beats the general bound $`q/2-1`$ when $`|Z|=o(\sqrt q)`$.

For the opening consequence take $`Z`$ to be the span of the changed output bits and undo the affine term. In each quotient the counts agree with those of the starting map. With the singleton over zero, $`1\le N_0\le3a-2`$. Thus the first inequality gives $`3\mu_t\ge b-1-2q`$, and $`a\le 2^{d+1}\le q/4`$.

### Proof

Use the [hyperplane formula](extremes.md) from [Mihaila and Thornburgh, Corollary 4.9](https://arxiv.org/pdf/2509.02280v3#page=13). For $`0\ne v\in Y^\vee`$ let $`\lambda_v`$ be the Walsh magnitude of the component $`v\circ F`$ and write

```math
w_v=\frac{\lambda_v^2/Q-1}{3},
\qquad
\mu_t=\sum_{v\ne0,\ v(t)=0} w_v.
```

By Parseval $`\lambda_v/q`$ is an integral power of two at least one. Indeed the number of nonzero coefficients times $`\lambda_v^2`$ is $`Q^2`$ and there are at most $`Q`$ coefficients. In particular all the weights are nonnegative.

Let $`B=R^\perp`$. For $`0\ne v\in B`$ define

```math
S_v=\sum_j N_j(-1)^{v(j)},
\qquad
r_v=\frac{S_v}{\sigma q}.
```

The congruences give $`S_v\equiv1\pmod3`$, so $`S_v`$ is a nonzero Walsh coefficient. Since $`\sigma q\equiv1\pmod3`$, the integer $`r_v`$ is also one modulo three. Consequently

```math
3w_v=r_v^2-1\ge1-r_v,\qquad
9w_v\ge(r_v-1)^2.
```

For the first estimate use $`(r_v-1)(r_v+2)\ge0`$. For the second, the difference is twice the same product. Orthogonality gives $`\sum_{0\ne v\in B}r_v=\sigma q(N_0/a-1)`$. Since $`B\subseteq H_t=\{v:v(t)=0\}`$, summing proves the first bound.

For the other bound set $`D_j=N_j-a`$. The vector $`D_j-\sigma q(1_{j=0}-1/b)`$ has sum zero and Fourier coefficients $`S_v-\sigma q`$ at all nonzero masks in $`B`$. Parseval gives

```math
\begin{aligned}
9a\mu_t
&\ge a\sum_{0\ne v\in B}(r_v-1)^2
\\ &=\sum_j \left(D_j-\sigma q(1_{j=0}-1/b)\right)^2
\\ &=(D_0-\sigma q)^2+\sum_{j\ne0}D_j^2-a .
\end{aligned}
```

For $`j\ne0`$ we have $`D_j\equiv-\eta\pmod3`$. Thus $`D_j^2\ge2+\eta D_j`$, from $`(D_j+\eta)(D_j-2\eta)\ge0`$. Summing and using $`\sum_jD_j=0`$ leaves the lower bound

```math
2(b-1)-\eta\sigma q-a
+(D_0-\sigma q)(D_0-\sigma q-\eta).
```

The last product is nonnegative since the factors are consecutive integers. This proves the claim. For odd $`m`$ one can also use the version with $`-\eta q`$ in place of $`-\eta\sigma q`$. If $`a\le q/2`$, the first bound gives $`9a\mu_t\ge3(Q-a-aq)\ge Q+q`$ since $`q\ge8`$ and $`a\ge2`$. This dominates the desired right side. Otherwise $`a\ge q`$ and the general bound $`\mu_t\ge q/2-1`$ suffices.

## Stability under changes of the histogram

Here the residue hypothesis on $`F`$ is dropped. Take another plateaued APN map $`G`$ and the same $`R`$, and suppose every nonzero component of $`G`$ indexed by $`B`$ is unbalanced. This means its Walsh coefficient at input frequency zero is nonzero. Write $`N^F,N^G`$ for the respective counts on $`Y/R`$ and put

```math
E_R=\sum_{j\in Y/R}(N^F_j-N^G_j)^2.
```

Then with superscripts indicating the map,

```math
\mu_t^F\ge\sum_{0\ne v\in B}w^G_v-\frac{E_R}{a}.
```

Indeed if $`w_v^G\gt w_v^F`$, then $`u=\lambda_v^G/q`$ and $`s=\lambda_v^F/q`$ satisfy $`u\ge2s`$. Hence

```math
w^G_v-w^F_v=\frac{u^2-s^2}{3}
\le (u-s)^2\le\frac{(S^G_v-S^F_v)^2}{Q}.
```

The last inequality uses $`|S^G_v|=qu`$ and $`|S^F_v|\le qs`$. If the left side is nonpositive the bound by the last square holds as well. Parseval on the quotient finishes the proof.

For a plateaued APN reference $`G`$ with one singleton over zero and all other nonempty fibres of size three, the needed unbalancedness follows by reduction modulo three. The first estimate in the quotient proof was proved for the mass inside $`B`$ itself. Thus

```math
3\mu_t^F\ge (Q-3E_R)/a-1-2q .
```

In particular, if $`|Z|\le q/8`$ and $`E_Z\le Q/96`$, then $`E_R\le2E_Z`$ by Cauchy–Schwarz on classes that merge. Every offset therefore gives $`3\mu_t^F\ge7q/4-1`$.

## Checks and limits

[The finite check](check_quotient.py) computes the table for $`x^3`$ in dimensions 4, 6, 8 and 10 and changes its low output bit by the absolute trace of $`x^9`$ plus the low input bit. The code checks quadraticity and the APN derivative condition directly for both tables. It counts triples at input zero independently, tests every nonzero offset, and uses all subspaces spanned by the low $`d`$ bits for $`0\le d\lt m`$. Run from the repository root with Python 3.12 or newer.

```bash
python3 -I -O -B research/plateaued-apn-exclude-multiplicities/check_quotient.py
```

The estimates concern arbitrary plateaued APN maps passing the stated tests. No assertion is made that every map admits such a quotient, or that arbitrary changes produce APN maps. In particular the minimum for unrestricted quadratic APN maps remains unresolved. The argument is a written proof with finite checks, without Lean verification.
