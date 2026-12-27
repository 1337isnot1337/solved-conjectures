# A central interval of subset sums rules out some limits

OpenAI Codex and [Cinna Davis](https://itsdavis.com/), 27 December 2026

In [Erdős problem 876](https://www.erdosproblems.com/876), a finite prefix $`P`$ contributes all its subset sums as possible remainders in a representation of a later term. Write $`B`$ for the set of remainders, $`S=\max B`$. We allow any finite $`B`$ of nonnegative integers containing zero. A set $`Y`$ above $`S`$ is legal if no member equals a sum of distinct smaller members plus an element of $`B`$. As in the [interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md), put
```math
 R_B(N)=\sup_{Y\subseteq[N,\infty)\ {\rm legal}}\sum_{y\in Y}\frac1y,
 \qquad H_B=\lim_{N\to\infty}R_B(N).
```

Suppose for an integer $`D`$ with $`1\le D\le S/3`$ that
```math
 [D,S-D]\cap\mathbb Z\subseteq B .
```
Among subsets of $`\{0,\ldots,D-1\}`$ with no positive difference in $`B`$, let $`k`$ be the largest size and $`w`$ the smallest diameter at that size. Put $`c=2w+1`$.

**Theorem.** As $`S\to\infty`$, suppose $`D=o(S/\log S)`$ and
```math
 \limsup c\sqrt{\frac{\log S}{S}} \lt \sqrt{2e^{\gamma-1}},
 \tag{1}
```
where $`\gamma`$ is Euler's constant. Then for all sufficiently large $`S`$,
```math
 R_B(S+1)>H_B .
 \tag{2}
```
Thus these $`B`$ cannot come from finite limits of maximizing sequences in the nonattainment scenario of [Section 3 of the interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md). In particular this applies when $`D=o(\sqrt{S/\log S})`$. For $`\log D=o(\log S)`$ we also have
```math
 H_B\sim \frac{k\log S}{S},\qquad
 R_B(S+1)\sim \frac{2k\log S}{S}.
 \tag{3}
```
Here and below the hypotheses refer to families of finite sets. This criterion does not cover all prefixes. We give bounds usable at individual values of $`S`$ as well.

## 1. A weighted bound for arbitrary remainders

For this section no central interval is needed. Use
```math
 A=\{b\in B:S-b\in B\}.
```
Give each $`b\in A`$ a weight $`\rho_b\ge0`$. Suppose that every subset of $`A`$ with no positive difference in $`B`$ has total weight at most 1. Put $`d=\lfloor\sum_{b\in A}\rho_b\rfloor`$ and suppose $`d\ge1`$. Then
```math
 H_B\le C_d,\qquad C_d=\max_{j\ge1}\frac{\log(j+1)}{d-1+j}.
 \tag{4}
```
For actual subset sums $`A=B`$ by complementation. Maximizing the sum of the weights is the dual linear program for the fractional chromatic number of the graph on $`A`$ with an edge for every difference in $`B`$.

To prove (4), normalize any nonempty pattern of the [interval formula](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/ESCAPE.md) to start at 1. At time $`t`$ let $`Y_t`$ be the set of its active residues modulo the period $`q`$, and let $`f(t)=|Y_t|/q`$. The value of the pattern is $`\int_1^\infty f(t)\,dt/t`$. Take $`t_1\lt\cdots\lt t_m`$ away from all endpoints so that each gap is in the closed support of $`f`$. We claim
```math
 \sum_i f(t_i)+(d-1)\max_i f(t_i)\le1.
 \tag{5}
```

One may perturb the gaps independently into the open set of active times, keeping all the $`Y_{t_i}`$ unchanged. For each gap choose an active residue. Subtract the sum of the preceding chosen residues from every row $`Y_{t_i}`$ to obtain rows $`Z_i`$. For $`i\lt j`$, no difference $`Z_j-Z_i`$ can belong to $`B`$ modulo $`q`$. Otherwise a point of row $`j`$ would be a point of row $`i`$ plus one point per intervening gap and a remainder, contrary to the pattern exclusion. Within one row any two elements at a positive distance in $`B`$ modulo $`q`$ are also excluded, including a coincidence if the distance is a multiple of $`q`$.

Choose $`p`$ attaining the maximum in (5). Keep rows $`i\lt p`$ in place, shift rows $`i\gt p`$ by $`-S`$ and use the translates $`Z_p-b`$ with weights $`\rho_b`$. All collisions except those between translates of row $`p`$ are excluded by the differences $`0,S,b,S-b\in B`$. For any one output residue the values of $`b`$ placing a translate there have no positive difference in $`B`$. The total weight there is at most one. Counting all residues proves (5).

The [path estimate, Sections 3–5](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) now gives (4). Indeed it uses just (5), bounded support starting at 1 and nonnegativity. All marginal distributions used there have densities, so avoiding the finitely many endpoints costs nothing. Take the supremum over patterns.

## 2. A finite comparison

Return to the central interval. A subset of integers of diameter at most $`S-D`$ with no positive difference in $`B`$ has diameter less than $`D`$ and size at most $`k`$. Thus we may assign weight 1 to zero and $`1/k`$ throughout $`[D,S-D]\cap\mathbb Z`$, with the other weights zero. All positions used are in $`A`$, and zero conflicts with every other position used. Consequently
```math
 H_B\le C_{1+\lfloor(S-2D+1)/k\rfloor}.
 \tag{6}
```

Fix $`E\subseteq\{0,\ldots,w\}`$ realizing $`k,w`$ and put $`F=w+1+E`$. For any integer $`h\ge1`$ take
```math
 Q=S+hc-w,\qquad J=\sum_{i=1}^{h+1}\left\lceil i/k\right\rceil-1 .
```
Then
```math
 H_B\ge\frac{k\log(h+1)}{Q},\qquad
 R_B(S+1)\ge\sum_{j=1}^J\sum_{v\in F}\frac1{jQ+v}.
 \tag{7}
```

For the first bound take the residues in $`F`$ throughout $`(1,h+1)`$. Indeed $`F\subseteq[w+1,c]`$. A positive difference inside $`F`$ cannot belong to $`B`$ and differences across periods are at least $`Q-w>S`$. With two through $`h`$ summands the sum of representatives plus a remainder lies in $`[2w+2,hc+S]=[c+1,Q+w]`$, missing $`F`$ modulo $`Q`$. More than $`h`$ summands are too large in the real coordinate.

For the second bound take the displayed integers $`jQ+v`$. The same checks apply up to $`h`$ summands. With $`h+1`$ or more distinct terms, using at most $`k`$ terms in each group gives a sum of indices at least $`J+1`$. Its value exceeds every displayed integer. This proves (7).

We record another finite upper bound. Put $`M=(S-D+1)/k`$. In any legal tail above $`S`$, the $`i`$th term is at least $`Mi`$. Indeed each interval of $`S-D+1`$ consecutive integers holds at most $`k`$ terms, and terms start at $`S+1`$. Equivalently the terms at ranks $`i`$ and $`i+k`$ are at least $`S-D+1`$ apart. The [sparse estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md) gives
```math
 R_B(S+1)\le \frac{2\log M+4+\log10}{M}.
 \tag{8}
```

## 3. Comparing the two logarithms

Write $`\ell=\log S`$, $`\beta=(\log k)/\ell`$. Under (1) we have $`k\le w+1`$, hence $`0\le\beta\le1/2`$ eventually. Let $`a=\lfloor(S-2D+1)/k\rfloor-1`$. The continuous maximum of $`\log x/(x+a)`$ for $`x\ge1`$ and large $`a`$ is $`u/a`$, where $`u+\log u=\log a-1`$. This follows by differentiating and setting $`u=a/x`$. We have $`u=\log a-\log\log a-1+o(1)`$ by substitution, since the derivative of $`u+\log u`$ is at least one. Also $`a=(S/k)(1+o(1/\ell))`$. Thus (6) gives
```math
 \frac{S}{k}H_B
 \le (1-\beta)\ell-\log\ell-\log(1-\beta)-1+o(1).
 \tag{9}
```

In (7) choose $`h=\lfloor 2S/(c\ell)\rfloor`$. We have $`h\to\infty`$, $`h^2/k\to\infty`$ and $`S/Q=1-2/\ell+o(1/\ell)`$. Also $`J\ge h^2/(2k)`$. Replacing $`1/(j+v/Q)`$ by $`1/j`$ costs at most $`(c/Q)\sum_{j\ge1}j^{-2}=o(1)`$ in each such sum. Therefore
```math
 \frac{S}{k}R_B(S+1)
 \ge (1-2/\ell+o(1/\ell))
 \left(2\log\frac{2S}{c\ell}-\log(2k)+\gamma+o(1)\right).
 \tag{10}
```
If $`\log D=o(\log S)`$, this gives the lower estimate in (3) for $`R_B(S+1)`$, while (8) gives the upper one. The first estimate in (7) and (9) give the assertion for $`H_B`$.

For (2) choose a constant $`A_0`$ strictly between the limsup in (1) and $`\sqrt{2e^{\gamma-1}}`$. Replace $`c`$ inside the logarithm in (10) by $`A_0\sqrt{S/\ell}`$, decreasing the bound for large $`S`$. Subtracting (9) now gives
```math
 \frac{S}{k}\big(R_B(S+1)-H_B\big)
 \ge \log\frac{2e^{\gamma-1}}{A_0^2}
       +2\beta+\log(1-\beta)+o(1).
```
The last two explicit terms together are nonnegative on $`[0,1/2]`$, by differentiation. The logarithm preceding them is strictly positive. This proves (2).
