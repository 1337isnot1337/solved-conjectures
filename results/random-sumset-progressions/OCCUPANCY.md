# Transferring estimates from independent holes

Use the prime cyclic model in the [main statement](README.md), with $q=N^{-1/2+o(1)}$. A fixed sum has one repeated-summand representation and $(N-1)/2$ disjoint two-element representations. Its exact probability of being missing is

```math
 \delta=(1-q)(1-q^2)^{(N-1)/2}.
```

Put $b=1-\delta$, $H=N\delta$ and $F=\mathbb F_N\setminus(A+A)$.

The relative estimate below uses the finite expansion and signed summation method of [Talia’s November 2026 preprint](https://projectdiderot.com/papers/5d057251-728d-4e8b-924e-f2970a01c19d). Its supplement gives a comparison for positive marginals bounded away from zero and allows masking. Here we need a uniform error even for $b\to0$ with $b=N^{-o(1)}$. We give a short coefficient proof using deletion of one vertex. The total variation argument in Section 3 avoids expanding an event with a subpolynomial number of prescribed absences.

## 1. The coefficients of the absence probability

For $S\subseteq\mathbb F_N$ put $P_S(q)=\Pr(S\subseteq F)$. Uniformly for $|S|\le C\log N$,

```math
 P_S(q)=\delta^{|S|}(1+O(N^{-1/2+o(1)})).
```

We will need more precision than this relative bound. For each fixed $K>0$ there is a polynomial $R$ in the membership indicators of $S$ such that

```math
 P_S(q)=\delta^{|S|}\big(1+R(S)+O(N^{-K})\big)
```

in this range. Its degree is bounded in terms of $K$, it is multilinear, its constant term vanishes and each coefficient is $O(N^{-1/2+o(1)})$. The polynomial is common to all $S$ in the range.

To prove this, remove the $|S|$ sites whose doubles lie in $S$ and join two different remaining sites if their sum lies in $S$. The graph $G$ has maximum degree at most $|S|$. With $Z_G(w)$ the generating polynomial of independent sets by size,

```math
 P_S(z)=(1-z)^N Z_G(z/(1-z)).
```

We use the analytic logarithm near zero with constant term zero. For $D=\max(1,|S|)$ and $|w|\le1/(10D)$, each ratio $Z_U(w)/Z_{U-v}(w)$ for an induced subgraph $U$ is defined and within $1/(2D)$ of one. Indeed deletion of $v$ gives the ratio as one plus $w$ times a product of at most $D$ inverse ratios on smaller graphs, by deleting the neighbours one by one. Induction works since $(1-1/(2D))^{-D}\le2$. Thus on $|z|\le 1/(30D)$ the logarithm of $P_S(z)$ is analytic and bounded by $O(N)$, by telescoping and summing logarithms.

Cauchy's estimate shows that the tail after a sufficiently large fixed degree $d=d(K)$ at $z=q$ is $O(N^{-K-2})$, since $30Dq=N^{-1/2+o(1)}$. The same bound, allowing an extra factor $O(\log N)$, applies after subtracting $`|S|\log P_{\{0\}}(z)`$.

Each coefficient of $z^a$ in $\log P_S(z)$ is a multilinear polynomial of degree at most $a(a+1)/2$ in the membership indicators of $S$. Indeed in the direct sum over possible input sets $U$ the term is

```math
 z^{|U|}(1-z)^{N-|U|}\prod_{t\in U+U}(1-\mathbf 1_{t\in S}).
```

Only $|U|\le a$ can contribute. In the formal logarithm the degrees in $z$ add and the function $a(a+1)/2$ is superadditive. Reduce indicator powers using idempotence.

After subtracting the singleton logarithms the linear term in $z$ vanishes. At order two, writing $l=|S|$, the coefficient in $\log P_S$ is $-l/2-|E(G)|$. This follows by forcing the $l$ sites off and excluding the remaining edges, whose distinct pairwise intersections require at least three chosen sites. Before deleting sites there were $l(N-1)/2$ edges and deletion removes at most $l^2$. Thus the residual order-two coefficient is $O(l^2)$. At each fixed order from three through $d$ we have the bound $O_d(N)$ when $l$ is bounded.

For any single monomial, recover its coefficient by differences on subsets of its bounded set of variables. The order-two coefficients are consequently $O_d(1)$, and those at higher orders are $O_d(N)$. After evaluating at $q$, every coefficient of the truncated residual logarithm is $O_d(q^2+Nq^3)=O(N^{-1/2+o(1)})$. The constant term is zero. On sets of size $O(\log N)$ at most a fixed power of $\log N$ monomials contribute. Expand the exponential to sufficiently high fixed order and reduce powers of indicators again. Each monomial in a product receives contributions only from factors supported on its own variables, so its coefficient has the same bound. This proves both claims.

## 2. Mixed patterns of presence and absence

Suppose $b=N^{-o(1)}$. If $T,D$ are disjoint, $|D|$ is bounded and $|T|(-\log b)\le C\log N$, then uniformly

```math
 \Pr(D\subseteq F,\ T\cap F=\varnothing)
  =(1+o(1))\delta^{|D|} b^{|T|}.
```

Divide the inclusion–exclusion sum by $\delta^{|D|}$. Its terms for $U\subseteq T$ are $(-1)^{|U|} P_{U\cup D}/\delta^{|D|}$. Use the two Bonferroni bounds truncated at consecutive orders near $C'\log N$, or the full sum for smaller sets. We have $|T|\delta\le C\log N$ and $b^{|T|}\ge N^{-C}$. Choose $K>2C+5$ in Section 1. The total error after expansion is bounded by

```math
 O(N^{-K})(1+\delta)^{|T|}\le O(N^{-K+C}).
```

In the polynomial terms we can extend the truncated sums to the full set of subsets with error $o(N^{-C})$. Indeed for $u=|U|$ the absolute sum at level $u$ is bounded by $O((1+u)^{d'}) (e C\log N/u)^u$ for some fixed $d'$, by the polynomial degree and coefficient bounds. Take $C'$ sufficiently large. This also applies to the constant one.

The constant one yields $b^{|T|}$. A monomial requiring $J\subseteq U$ gives exactly $(-\delta)^{|J|}b^{|T|-|J|}$. There are only boundedly many choices for its other variables in $D$. Dividing by $b^{|T|}$, the contribution of all monomials of $R$ in absolute value is at most

```math
 N^{-1/2+o(1)}
 O\big((1+|T|\delta/b)^{d'}\big)=o(1).
```

This is where allowing subpolynomial growth of $1/b$ is useful. Both truncations give the claimed result.

## 3. A coupling when the expected number of holes is small

If $H\le N^{o(1)}$, the entire set $F$ is within $o(1)$ in total variation of independent holes of probability $\delta$. Indeed, for distinct $i,j$, Section 1 gives

```math
 0\le \mathop{\mathrm{Cov}}(\mathbf1_{i\in F},\mathbf1_{j\in F})
 \le \delta^2 N^{-1/2+o(1)} .
```

For the sign and the joint comparison, couple the input to its law given $i\in F$. Delete the diagonal site for $i$. On every pair summing to $i$ keep the sampled bits unless both are one, in which case redraw that pair from its law conditioned on avoiding two ones. Use independent redraws. The resulting input has the required conditional law and can only lose points. Every hole indicator therefore increases weakly in the coupling.

Order the hole indicators arbitrarily. Compare their joint law to the independent product by retaining a growing prefix of the actual joint law and completing the suffix independently. For an event on all coordinates, first average over the common independent suffix. At the step appending coordinate $i$, the difference in probabilities is $\delta$ times the change in the expectation of a function of the preceding coordinates valued in $[-1,1]$, between the law given $i\in F$ and its unconditional law. The function is the difference of the two tests with bit $i$ fixed to one or zero. By the coupling, the probability that a preceding coordinate changes is at most the sum of its marginal increases over all preceding coordinates. Multiplying by $2\delta$ and summing the steps bounds total variation by twice the sum of the covariances over unordered pairs. This is at most $H^2 N^{-1/2+o(1)}=o(1)$.

In particular one may generate the comparison model by first sampling $m$ from $\mathop{\mathrm{Bin}}(N,\delta)$ and then taking a uniform $m$-set. This approximation is for the joint experiment. It need not control conditioning on events of vanishing probability.
