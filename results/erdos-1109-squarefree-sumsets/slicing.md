# An energy bound by recursive slicing, and an unrestricted saving in Erdős #1109

**Partial result, 12 December 2026.** Let $A\subseteq[1,N]$ be a set of integers such that $A+A$ consists of squarefree integers. Repetitions are allowed in the sum. Put $m=|A|$ and write $E(A)$ for the number of ordered quadruples in $A$ with $a+b=c+d$. For sufficiently large $N$ there are absolute positive constants $c_1,c_2$ such that

```math
 E(A)\le m^{3-c_1/\log\log N},
 \qquad
 m\le N^{11/15-c_2/\log\log N}.
```

The first assertion is elementary apart from an estimate for primes in a dyadic interval. The second uses [Yi Yu, 11 December version, Lemma 4, pp. 4–5](https://doi.org/10.5281/zenodo.25101048), a preprint estimate on four fractions, in addition to the first assertion. I use Yu's logarithmic loss in that lemma. The larger loss in [Konyagin's original count](https://doi.org/10.1070/IM2004v068n03ABEH000486) would swamp the saving.

There is no doubling or energy hypothesis on $A$. The second bound saves more than any fixed power of a logarithm against $N^{11/15}$. Its leading exponent is still $11/15$. The [Erdős–Sárközy conjecture after Theorem 2](https://static.renyi.hu/~p_erdos/1987-13.pdf) asks for $m=N^{o(1)}$ as an upper bound, and suggests a polylogarithmic upper bound as a stronger possibility. Both questions remain open in this work.

## 1. A gap in a finite convolution inequality

Let $G=\mathbb Z/p^2\mathbb Z$ for a prime $p$. Suppose $\mu$ is a probability mass function on $G$, supported on at most half the group, with at most $3/4$ of its mass in any residue class modulo $p$. Set $\eta=1/20000$. Then

```math
 \sum_{a+b=c+d}
 (\mu(a)\mu(b)\mu(c)\mu(d))^{3/4}\le 1-\eta . \tag{1}
```

For a shift $t$ put

```math
 B(t)=\sum_x\sqrt{\mu(x)\mu(x+t)},\qquad
 D(t)=\tfrac12\sum_x|\mu(x)-\mu(x+t)|.
```

In (1) write the summand as the geometric mean of

```math
 \mu(b)\mu(d)\sqrt{\mu(a)\mu(c)}
 \quad\text{and}\quad
 \mu(a)\mu(c)\sqrt{\mu(b)\mu(d)}.
```

The sums of these expressions are equal by relabelling, and the first sum equals $\mathbb E B(b-d)$ for independent $b,d$ of law $\mu$. Thus their arithmetic mean bounds the left side of (1) by this expectation. Cauchy–Schwarz applied to the difference and sum of the two square roots gives $D(t)\le\sqrt{1-B(t)^2}$.

If (1) fails, then $\mathbb E D(b-d)\lt\sqrt{2\eta}=1/100$. There is a fixed $d_0$ such that, with $`S=\{t:D(t)\le1/10\}`$,

```math
 \mu(d_0+S)>9/10 .
```

The set $S$ is symmetric and contains zero. The triangle inequality gives $D(t)\le 4/10$ for $t\in4S$. Thus both $d_0+S$ and its translate by $t$ have combined mass greater than one and intersect. It follows that $4S\subseteq 2S$, so $H=2S$ is a subgroup. A proper subgroup is contained in $pG$, contradicting the mass bound on a single class modulo $p$. If $H=G$, then every translate has distance at most $2/10$ from $\mu$. Their average, the uniform distribution, has distance at most $2/10$ as well, contradicting the support bound. This proves (1).

## 2. Adaptive choice of prime

It suffices to assume that $A$ occupies at most half the residues modulo $p^2$ for every prime $P\lt p\le2P$, where $P=100\log(2N)$. Squarefree sums have this property because occupied residues and their negatives are disjoint. All subsets inherit the property.

For any $U\subseteq A$ with $u=|U|\ge2$, choose a prime in this interval as follows. The prime number theorem gives at least $P/(2\log P)$ choices for large $N$. For distinct $x,y$ in $U$, at most $\log N/\log P$ choices divide $x-y$. On averaging the probability that independent uniform elements of $U$ agree modulo $p$, including coincidences, we obtain an upper bound

```math
 \frac1u+\frac{2\log N}{P}\le 0.52\lt(3/4)^2 .
```

Choose a prime for which the collision probability is at most this large. The masses $\mu(a)=|U_a|/u$ of the fibers $U_a$ modulo $p^2$ now satisfy both hypotheses of (1). Indeed the probability of collision modulo $p$ is at least the square of the mass of any one class modulo $p$. Every nonempty fiber is strictly smaller than $U$.

Fix

```math
 \delta=\frac{\eta}{6\log(2P)} .
```

I claim $E(U)\le u^{3-\delta}$ for every $U\subseteq A$. This holds for $u=0,1$. For the induction step, fix compatible residues $a+b=c+d$ in $G$. The number of **integer** solutions with the four entries in $U_a,U_b,U_c,U_d$ is at most

```math
 \big(E(U_a)E(U_b)E(U_c)E(U_d)\big)^{1/4}.
```

Indeed, integrate the product of the exponential sums of the four fibers over the circle, conjugating the last two, and apply Hölder's inequality. By induction, summing over compatible residues gives

```math
 \begin{aligned}
 \frac{E(U)}{u^{3-\delta}}
 &\le\sum_{a+b=c+d}(\mu(a)\mu(b)\mu(c)\mu(d))^{(3-\delta)/4}
 \\ &\le (1-\eta)^{1-\delta/3}(p^6)^{\delta/3}
 \le \exp(-\eta/3) \lt 1 .
 \end{aligned}
```

The middle step interpolates (1) with the count $|G|^3=p^6$ of all compatible tuples. In the last step use $\delta\le1$ and $2\delta\log p\le\eta/3$. The prime can change from one node of the induction to another. Only the exponent $\delta$ is held fixed. This proves the energy bound and also $|A+A|\ge m^{1+\delta}$ by Cauchy–Schwarz for $m>0$.

## 3. A fourth moment at crowded fractions

Write $S(t)=\sum_{a\in A}\exp(2\pi i a t)$ and suppose $m>0$. Take the sample points

```math
 \mathcal F=\{a/p^2:3\le p\le X,\ p\text{ prime},\ 1\le a\lt p^2\}.
```

Do not require reduced fractions. Distinct prime bases still give distinct points. For each $p$, if $m_r$ are the residue counts of $A$ modulo $p^2$, then

```math
 \sum_{a=1}^{p^2-1}|S(a/p^2)|^2=p^2\sum_r m_r^2-m^2\ge m^2,
```

by the half-support condition for that prime. We use this condition now for **all** odd primes up to $X$.

Partition $[0,1)$ into $N$ half-open intervals $I$ of equal length. Put $n_I=|\mathcal F\cap I|$ and $L_I=\sup_{t\in I}|S(t)|^2$. We have

```math
 \sum_I L_I\ll Nm,\qquad \sum_I L_I^2\ll N E(A). \tag{2}
```

For a trigonometric polynomial $T$ of degree at most $2N$, its squared supremum on $I$ is at most $N\int_I|T|^2+2\int_I|TT'|$. Sum and use $`\|T'\|_2\le 4\pi N\|T\|_2`$ by Parseval. Take $T=S,S^2$ in turn.

Set $Y=X^4/N$ and assume $X^{1/8}\le Y\le X^{1/2}$ and $X^2\lt N$. The four-fraction input used here is exactly the following statement.

> [Yu, Lemma 4](https://doi.org/10.5281/zenodo.25101048) bounds by $O(Y^4(\log(2X))^{C_0})$ the number of increasing quadruples $a_i/p_i^2$ in $\mathcal F$ on distinct prime bases with $0\lt p_i^2 a_j-p_j^2 a_i\le Y$ for every $i\lt j$, in this range of $Y$.

Four points of $\mathcal F$ in one $I$ satisfy these hypotheses. Their denominators are distinct since $1/p^2>1/N$, and each minor is the difference of the corresponding fractions times $p_i^2p_j^2\le X^4$. Consequently

```math
 \sum_{I:n_I\ge4} n_I^4
 \ll\sum_I\binom{n_I}{4}
 \ll Y^4(\log(2X))^{C_0}. \tag{3}
```

Here the restriction to $n_I\ge4$ in the first sum matters. There need be no bound of this size on the contribution of singletons. We retain the primes in crowded intervals and pay for those intervals by the fourth moment in (2). With logarithmic factors absorbed into an absolute power of $\log(2N)$, Hölder gives

```math
 \begin{aligned}
 \frac{X m^2}{\log X}
 &\ll \sum_I n_I L_I
 \\ &\le 3\sum_I L_I+
   \left(\sum_{n_I\ge4}n_I^4\right)^{1/4}
   \left(\sum_I L_I\right)^{1/2}
   \left(\sum_I L_I^2\right)^{1/4}
 \\ &\ll Nm+Y(\log(2N))^{C_0/4}(Nm)^{1/2}(NE(A))^{1/4}.
 \end{aligned}
```

## 4. Optimization

More generally suppose $E(A)\le m^{3-\beta}$ for $0\le\beta\le 1/4$. The preceding argument, distinguishing which term dominates and raising to the fourth power in the second case, yields

```math
 m\ll (N/X)\log(2N)
 \quad\text{or}\quad
 m^{3+\beta}\ll (X^{12}/N)(\log(2N))^{C_0+4}.
```

Take $X=N^{(4+\beta)/(15+\beta)}$. Then $X^2\lt N$ and $Y=X^{(1+3\beta)/(4+\beta)}$ is in the required range. Both alternatives imply

```math
 m\ll N^{11/(15+\beta)}(\log(2N))^C . \tag{4}
```

This gives a fixed improvement in the exponent for any fixed power saving in the normalized energy. Applying (4) with $\beta=\delta$ from Section 2 gives the unrestricted bound since

```math
 \frac{11}{15}-\frac{11}{15+\delta}=\frac{11\delta}{15(15+\delta)}
 \gg \frac1{\log\log N}
```

and $C\log\log(2N)=o(\log N/\log\log N)$.

## 5. Scope and limits

* The [previous doubling note](https://github.com/1337isnot1337/solved-conjectures/blob/28e8a21c6ea3e998deb1c74cd58f09322e18ce8f/research/erdos-1109-squarefree-sumsets/growing-doubling.md) forces a saving in normalized energy for polynomial-size examples using progression theorems. Sections 1–2 instead give a uniform recursive bound at all sizes, using only primes of order $\log N$. Neither argument establishes a fixed-power saving in the energy at polynomial sizes.
* The exclusion of opposite residues enters through the half-support condition. No estimate here uses which half is occupied. At the large primes the distinguishing step is interpolation between the two moments in (2) and the cluster count (3). A refinement using the signs of the occupied residues remains a possible route.
* Even the strongest case stated in (4) has a positive limiting exponent. The subpower question requires a further idea. See the [source and verification notes](slicing-audit.md) and [finite checks](check_slicing.py).
