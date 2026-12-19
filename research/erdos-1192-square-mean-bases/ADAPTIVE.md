# A limit on changing the order of the lifts in Erdős 1192

**Research result, 12 December 2026.** [Issue #802](https://github.com/1337isnot1337/solved-conjectures/issues/802) asks for a basis at every fixed order with a linear sum of squared representation counts. We show that a class of constructions still incurs a double logarithm even if every target can use a different order of the coordinates. We also obtain a necessary condition on the residue classes of an integer solution, simultaneously at all sufficiently small perfect-power moduli. The unrestricted problem is open here.

The order $r$ is fixed and at least three. Representations are ordered, with repetition. For a finite set $A$ in an abelian group, write $E_r(A)$ for the number of pairs of representations with equal sum. Thus the desired scale in a finite group $G$ is $E_r(A)=O_r(\lvert G\rvert)$. See the [reduction](README.md) and [transfer between groups](VECTOR-TRANSFERS.md).

## The pointwise test

Let

```math
 G=K\times\prod_{i=1}^k H_i,\qquad
 h_i=\lvert H_i\rvert,\quad
 N=\lvert G\rvert,\quad
 \alpha=1-1/r .
```

The groups are finite abelian. For $I\subseteq [k]$, let $\pi_I$ retain the seed coordinate in $K$ and the coordinates in $I$. Put

```math
 D_I=\lvert K\rvert\prod_{i\in I}h_i,
 \qquad
 w_I(a)=(D_I/N)^{1/r}\,
 \#\{b\in A:\pi_I(b)=\pi_I(a)\}.
```

The weight is one when the number of choices remaining at the point is the $r$-th root of the number of group elements remaining.

**Theorem 1.** For every $A\subseteq G$,

```math
 \sum_{(a_1,\ldots,a_r)\in A^r}\ \sum_{I\subseteq[k]}\prod_{j=1}^r w_I(a_j)
 \ \le\ \left(\prod_{i=1}^k(1+h_i^{-\alpha})\right)^r E_r(A).                 \qquad (1)
```

In particular take $h_i=p_i^r$ for distinct primes $p_i$. The product before raising to $r$ is at most $\zeta(r-1)$ by expanding it over squarefree integers. Suppose at least $\delta N$ target sums each have **one** representation and a permutation of $[k]$ such that at every prefix $I$ of that permutation

```math
 \prod_{j=1}^r\#\{b\in A:\pi_I(b)=\pi_I(a_j)\}\ \ge\ c\,N/D_I.                 \qquad (2)
```

Then

```math
 E_r(A)/N\ \ge\ \delta c (k+1)/\zeta(r-1)^r.                            \qquad (3)
```

Indeed the chosen representations are distinct for different targets, and each supplies $k+1$ summands of size at least $c$ in (1), including the empty and full prefixes. Even the nesting is dispensable if the number of qualifying subsets is known. There is no need to partition $A$ by the decoder or require a common order across targets.

### Proof of (1)

Use unnormalized Fourier sums $F(\chi)=\sum_{a\in A}\chi(a)$. Let $S(\chi)$ be the subset of indices $i$ on which $\chi$ is nontrivial, ignoring the seed. Define

```math
 u_J=D_J^{-\alpha}\sum_{S(\chi)=J}\lvert F(\chi)\rvert^2,
 \qquad v_I=\sum_{a\in A}w_I(a).
```

By orthogonality the number of ordered pairs agreeing after projection is $D_I^{-1}\sum_{S(\chi)\subseteq I}\lvert F(\chi)\rvert^2$. Hence

```math
 N^{1/r}v_I=\sum_{J\subseteq I} u_J\prod_{i\in I\setminus J} h_i^{-\alpha}.
```

For a fixed difference $L=I\setminus J$ the map sending the array $u$ to the array with entry $u_{I\setminus L}$ if $L\subseteq I$ and zero otherwise has $\ell^r$ norm at most one as an operator. The triangle inequality over $L$ gives

```math
 N^{1/r}\lVert v\rVert_r
 \le \prod_i(1+h_i^{-\alpha})\,\lVert u\rVert_r.
```

At most $D_J$ characters have support $J$. Hölder gives
$u_J^r\le\sum_{S(\chi)=J}\lvert F(\chi)\rvert^{2r}$
because $\alpha r=r-1$. Summing gives $\lVert u\rVert_r^r\le N E_r(A)$. The left side of (1) is $\sum_I v_I^r$, which proves the claim.

## Arbitrarily large jumps in a construction by lines

Assume $H_i=\mathbb F_{p_i}^r$ with distinct primes. Fix a seed group $K$. The next assertion gives a lower bound in terms of the **final size**, without bounding the prime at any step.

**Theorem 2.** Suppose a positive fixed fraction of targets have a representation and an order as in (2) with $c=1$. For at least one such representation, suppose one of its summands $a$ has the following property along this order. At every step, after fixing the seed and the previous coordinates to those of $a$, the projection of the available points of $A$ to the next coordinate contains an affine line of $p_i$ points, each with at least $\prod_{j\text{ later}}p_j$ continuations in $A$. Then, as $N$ grows,

```math
 E_r(A)\gg_{r,K,\delta} N\log\log N.
```

For example, these hypotheses hold for a construction in which each seed has its own ordering constraints on the coordinates. At each coordinate the free symbol ranges over a line chosen using only earlier symbols. If each covered target has a representation for which all participating seeds admit a common order, the orders may otherwise vary arbitrarily. Along any such order a point has at least the product of the later prime sizes as its number of continuations. The injectivity of the symbols on their lines ensures that different choices give distinct points. The proof only uses the stated line and prefix conditions, so extra points or additional representations do not invalidate the bound.

**Proof.** Set $L=E_r(A)/N$. Along the distinguished order let $P$ be the product of primes before a step, $p$ the current prime, and $T$ the product after it. The group retained through this step has size $D=\lvert K\rvert(Pp)^r$. Write $m$ for the projected multiplicity function. Restricting the Fourier sum of $\lvert F\rvert^{2r}$ to characters of this quotient gives

```math
 L\ge \frac{D}{N^2} E_r(m).
```

Here $E_r(m)$ counts equal-sum pairs on the quotient weighted by the product of all $2r$ multiplicities. The line above the fixed prefix already gives $E_r(m)\ge p^{2r-1}T^{2r}$, since any $2r-1$ points on the same affine line determine a last point on it. Thus

```math
 L\ge \frac{p^{r-1}}{\lvert K\rvert P^r}.                                \qquad (4)
```

Put $B=\max(2,\lvert K\rvert L)$ and $\beta=1+r/(r-1)$. Starting with $P=1$, each step satisfies $Pp\le B^{1/(r-1)}P^\beta$. Consequently $\log N\le\log\lvert K\rvert+(\beta^k-1)\log B$. By (3), $k=O_{r,\delta}(L)$ and $L$ is bounded away from zero. Taking a second logarithm gives $\log\log N=O_{r,K,\delta}(L)$.

This is the order of the loss in the [Vandermonde construction](https://github.com/conjectures-io/conjectures-contribution/blob/f09936831f1b892a09e0c2ce3325bcbcf7100545/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md#1-a-finite-lifting-lemma). That construction has a fixed order and an upper bound $O_r(N\log\log N)$ at its finite stages. Thus merely dropping the common order requirement across targets cannot improve the order of its energy within the class just described.

## An integer test using many unrelated moduli

**Theorem 3.** Let $X\ge 1$ be an integer, $A\subseteq[0,X]\cap\mathbb Z$, $b\ge 1$ an integer and $s\ge 2$ an integer. Put $q_d=b d^s$. Take all positive integers $d\le D$ with $b D^{2s}\le X$. Define

```math
 w_d(a)=(q_d/X)^{1/r}\,\#\{a'\in A:a'\equiv a\pmod {q_d}\}.
```

Then, with ordinary integer energy,

```math
 \sum_{d\le D}\left(\sum_{a\in A}w_d(a)\right)^r
 \le (1+4\pi r)\,\zeta(s\alpha)^r E_r(A).                             \qquad (5)
```

In particular, for an infinite basis satisfying the proposed square-mean bound and $A$ its truncation to $[0,X]$, let $t_q$ count the occupied residue classes modulo $q$. Uniformly in $b,s,D$ above,

```math
 \sum_{d\le D}\frac{b d^s}{t_{b d^s}^{\,r}}\ll 1.                         \qquad (6)
```

For example this controls **all squares up to $\sqrt X$ together**. Also, expanding the left side of (5) gives the same pointwise representation test as in (1). If a positive fraction of the targets in $[0,X]$ each have a representation whose product of weights is at least $c>0$ for at least $m$ moduli in the family, then $m$ is bounded uniformly as $X$ grows. The moduli can depend on the target.

**Proof.** Write $F(\theta)=\sum_{a\in A}\exp(2\pi i a\theta)$. Let $\Theta_d$ be the subgroup of the circle of order $q_d$ and let $\Theta$ be their union. Each $\theta\in\Theta$ belongs to $\Theta_d$ precisely when $e(\theta)\mid d$ for some least positive $e(\theta)$. Indeed for reduced denominator $v$, remove $\gcd(v,b)$ and round the exponent of each remaining prime upwards after division by $s$. The product of the resulting prime powers is $e(\theta)$.

Put $u_e=q_e^{-\alpha}\sum_{e(\theta)=e}\lvert F(\theta)\rvert^2$. As in (1), orthogonality gives

```math
 X^{1/r}\sum_{a\in A}w_d(a)
 =\sum_{e\mid d}(e/d)^{s\alpha}u_e .
```

For each fixed ratio $j=d/e$ the array $u_e$ is copied to the multiples of $j$ and truncated. Its $\ell^r$ norm cannot increase. Summing the bounds with weights $j^{-s\alpha}$ costs at most $\zeta(s\alpha)$ since $s\alpha\ge 4/3$. Hölder on each class of at most $q_e$ frequencies yields
$\sum_e u_e^r\le\sum_{\theta\in\Theta}\lvert F(\theta)\rvert^{2r}$.

To bound the last sum, distinct frequencies have circular separation at least $1/X$. Their difference has denominator dividing $`b\,\mathrm{lcm}(d,d')^s\le bD^{2s}`$. Let $P=F^r$. On an arc $J$ of length $1/X$ centered at $\theta$,

```math
 \lvert P(\theta)\rvert^2
 \le X\int_J\lvert P\rvert^2 + 2\int_J\lvert P P'\rvert .
```

This follows by integrating the derivative of $\lvert P\rvert^2$ from a point of at most the average value. The arcs have disjoint interiors. Sum the inequality, use Cauchy–Schwarz, and apply Parseval to $P$ and $P'$. The frequencies of $P$ lie in $[0,rX]$, so

```math
 \sum_{\theta\in\Theta}\lvert P(\theta)\rvert^2
 \le X\lVert P\rVert_2^2+2\lVert P\rVert_2\lVert P'\rVert_2
 \le (1+4\pi r)X E_r(A).
```

This proves (5). For the asserted basis, $\lvert A\rvert^r\gg X$ by counting represented targets and $E_r(A)\ll X$ by the square-mean estimate through $rX$. The number of pairs agreeing modulo $q$ is at least $\lvert A\rvert^2/t_q$ by Cauchy–Schwarz. Substituting this in (5) proves (6).

## Scope, priority and checks

[Erdős, 1980, p. 99 after (10)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=11) asks for all targets. The [modern version](https://www.erdosproblems.com/1192) requires coverage of all sufficiently large integers. Either version implies these necessary conditions. The arguments use classical Fourier orthogonality, Hölder, the triangle inequality and elementary large-sieve sampling.

The [10 December contribution, appendix](https://github.com/conjectures-io/conjectures-contribution/blob/f09936831f1b892a09e0c2ce3325bcbcf7100545/contributions/erdos-1192/da0f753c24cd3050928a0f61f595be5afc0a841ddcdcc5b2c66a3f57c95da24e/sources.md#fourier-bounds-for-finite-projections) already proves a projection bound on a chain and a double logarithmic cost for its own construction. Our proof follows its Fourier argument, replacing the chain by the subsets of coordinates in (1) and using a divisor sum and sampling in (5). The new applications are the target-dependent order test, including arbitrary jumps for line lifts, and simultaneous tests without a common modulus of size comparable to $X$. The [exact prime-power obstruction](EXACT-FACTORIZATIONS.md) concerns a different class of factorizations.

I checked the [earlier search](PRIOR.md), [signed coverage audit](SIGNED-REVIEW.md), both project branches and PR #1529, the source, the forum and its claims tab, recent work on log losses, the [12 December conditional reduction](https://github.com/lefttosolve2/open-math-agents/pull/261305), Ruzsa's 43 Semantic Scholar citation records, the project venue list and searches for additive bases, projection inequalities, power moduli and lifting. Some records had only title metadata. OpenAlex was rate limited. I found no general solution or statement of these specific tests in the material checked. No claim of priority for the analytic inequalities in isolation is intended.

The two orders in the [example](check_projections.py) really differ. For $r=3$ use the seed $C_2\times C_7$ and the groups $\mathbb F_2^3$ and $\mathbb F_3^3$. For even seed bit, a binary choice selects one of two disjoint ternary lines. For odd seed bit, a ternary choice selects one of three disjoint binary lines. In either case a reversed first step leaves only one continuation. Thus a representation satisfying (2) with $c=1$ must use just one seed bit, prescribed by the target. The two orders each cover 1,512 of the 3,024 targets. The checker computes the two sides of (1) from exact multiplicities and checks the projected second and sixth Fourier moments by subset inversion. It also checks 64 integer fixtures by divisor inversion.

The [finite checks](check_projections.py) are supplementary. Run `python3 research/erdos-1192-square-mean-bases/check_projections.py` at the repository root. Written proof with author checks only. No independent review, external refereeing or Lean verification.
