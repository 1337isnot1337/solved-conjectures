# How long the power Cayley walk can stay in a small set at a fixed algebraic unit

Let $`\alpha`$ be a nontorsion algebraic unit of degree $`d`$ and log Mahler measure $`H=\ln M(\alpha)`$. At any degree-one reduction $`x\in\mathbb F_p`$ of $`\alpha`$, retain any $`m\ge1`$ exponent positions from $`0,\ldots,N-1`$, where $`N=\lceil C\ln p\rceil`$ and $`C>0`$ is fixed. Use the powers at these positions as jump directions, with one label for each sign. For $`V\subseteq\mathbb F_p`$ let $`J_V`$ be the compression to $`V`$ of the sum of these $`2m`$ translations. Write $`\rho_m(k)=\max_{|V|\le k}\|J_V\|/(2m)`$ for the given list. This is the largest survival rate of the killed symmetric walk on at most $`k`$ vertices. The operator norm equals the largest eigenvalue because the symmetric kernel is nonnegative.

For every sufficiently large prime admitting the reduction, uniformly in the retained positions and $`k`$,
```math
 \rho_m(k)\asymp_{\alpha,C}
 \begin{cases}
     \sqrt{k-1}/m, & 1\le k\le m+1,\\[2pt]
     \displaystyle\min\!\left(1,\sqrt{\frac{1+\ln k/\ln(2+m/\ln k)}{m}}\right),
          &m+1\le k\le p .
 \end{cases}                                                              \tag{1}
```
The original list has $`m=N`$. The estimate applies to Salem units as well as hyperbolic units. For every fixed $`0<\delta<1`$, the factor $`\ln(2+m/\ln k)`$ is comparable to $`\ln m`$ between $`m+1`$ and $`\exp(m^{1-\delta})`$ as $`m\to\infty`$. A comparison for arbitrary multipliers at the same prime follows from estimates for sparse unit equations and dissociated sublists. [The multiplier-uniform small-set estimate](how-long-can-the-power-cayley-walk-stay-in-a-small-set.md)

## Freezing the sites used more than once

Call a list in an abelian group dissociated if all its binary subset sums are distinct. Let $`J`$ be the sum of its $`2M`$ signed translations compressed to a set of at most $`k`$ vertices. For an integer $`1\le t\le M`$,
```math
                k\le (M/t)^{t/4}\quad\Longrightarrow\quad
                \|J\|\le C_1\sqrt{tM}                                     \tag{1a}
```
with an absolute constant. Consider a path of length $`t`$. Mark the $`j`$ slots whose underlying site appears at least twice, regardless of sign. For prescribed marked slots, partition them into blocks of size at least two. Each block of size $`a`$ has at most $`2^a M`$ assignments. The exponential generating function for these partitions bounds their total number of assignments by
```math
 D_j=j!\,[z^j]\exp\{M(e^{2z}-1-2z)\}
          \le (C_2\sqrt{jM})^j,\qquad D_0=1 .                             \tag{1b}
```
Indeed evaluate at $`z=\tfrac12\sqrt{j/M}`$ for $`j\ge1`$ and use $`j!\le j^j`$. Allowing two different blocks to use the same site only enlarges the count.

Fix such an assignment. For given endpoints the residual $`\ell=t-j`$ singleton steps have a prescribed total and use distinct sites. Give each site one independent fair orientation. Flipping the sign of a site translates its set of binary sums, so every orientation still has distinct subset sums. An unordered signed representation on $`\ell`$ distinct sites respects the random orientations with probability $`2^{-\ell}`$. At most one subset can attain the target with those orientations. Thus each entry of the residual path kernel is at most $`2^\ell\ell!`$, counting the orders of steps and retaining both sign labels even at sites of order two.

Write $`\mu=\|J\|`$. The residual kernel is also bounded entrywise by the product of $`\ell`$ copies of $`J`$ interleaved with the fixed compressed translations, each of norm at most one. Positivity bounds the residual norm by $`\min(\mu^\ell,k\,2^\ell\ell!)`$. Take $`\mu_0=\max(2,C_2)\sqrt{tM}`$. When $`\ell\ge t/2`$, the hypothesis in (1a) gives $`k\,2^\ell\ell!\le(2\sqrt{tM})^\ell`$. Sum over the choices of marked positions and use $`D_j\le\mu_0^j`$. If $`\mu>16\mu_0`$, each summand for a fixed set of marked positions is at most $`4^{-t}\mu^t`$, using the first norm bound when $`\ell<t/2`$ and the second otherwise. The sum over the $`2^t`$ subsets falls short of $`\|J^t\|=\mu^t`$. This proves (1a).

## Applying the path bound at a reduction

Some conjugate of $`\alpha`$ has modulus $`R>1`$. Choose an integer $`g`$ with $`R^g\ge2`$ and divide the full exponent window into $`B`$ intervals of nearly equal length, where $`B>4(C+1)(H+1)`$ is fixed. Split each interval by exponent modulo $`g`$. Each resulting list is dissociated at $`\alpha`$: its greatest participating magnitude strictly exceeds the sum of all preceding magnitudes. After removing the initial exponent of the interval, a signed return from distinct sites of one list has nonzero integral norm at most $`m^d e^{(w-1)H}<p`$, where $`w\le\lceil N/B\rceil`$. It cannot vanish at $`x`$. This gives at most $`Bg`$ dissociated lists at the given prime, including for an arbitrary selection of the positions.

For $`m+1\le k\le\exp(c m)`$ take $`L=\ln k`$, $`D=\ln(m/L)`$ and $`t=\lceil32L/D\rceil`$, with an absolute $`c>0`$ small enough that $`D`$ is large. Here $`1\le L/D`$ and $`t\le33L/D`$. A list with $`M\le\sqrt{mt}`$ contributes norm at most $`2\sqrt{mt}`$. Otherwise $`\ln(M/t)>\tfrac12\ln(m/t)\ge D/4`$, so $`k\le(M/t)^{t/4}`$ and (1a) bounds its norm by $`C_1\sqrt{tm}`$. Summing the lists and dividing by $`2m`$ gives (1) on this range. The positive-subset ball below gives the corresponding lower bound. For $`k>\exp(c m)`$ use monotonicity at $`\lfloor\exp(c m)\rfloor`$ and the bound $`\rho_m(k)\le1`$. Bounded $`m`$ are covered by the two-vertex edge estimate.

For $`2\le k\le m+1`$, work first on one dissociated list. Signed neighbors are distinct since $`p`$ is odd and the list is dissociated. Thus the diagonal of $`J^2`$ is at most $`k-1`$. At a nonzero displacement, two distinct sites give at most $`2^2 2!`$ signed ordered representations by the orientation argument, and a repeated site gives at most one additional representation since doubling is injective. The maximum row sum of $`J^2`$ is at most $`10(k-1)`$. Sum the resulting norm bounds over the lists. In the largest list a star with $`\min(k-1,M)`$ positive leaves gives norm at least $`\sqrt{\min(k-1,M)}`$, and $`M\ge m/(Bg)`$. On one vertex every translation escapes. This completes the small-size part of (1).

## Counting integer exponent patterns

Write $`R_\sigma=|\sigma\alpha|`$ at each embedding. For $`s\ge1`$ put
```math
 g_s=1+\left\lceil\frac{d\ln(2s)}{H}\right\rceil,\qquad
 \Lambda_s(z)=\max_{R_\sigma>1}
                  \frac{\ln(|\sigma z|/s)}{\ln R_\sigma}
          \quad (0\ne z\in\mathbb Q(\alpha)).                              \tag{2}
```
Take a nonzero signed sum $`P(\alpha)`$ with at most $`s`$ terms and nonnegative exponents, allowing repetitions. At nonexpanding embeddings its modulus is at most $`s`$. At some expanding embedding one must have $`|P(\sigma\alpha)|\ge 2s R_\sigma^{-g_s}`$. Otherwise its nonzero integral norm is less than $`(2s)^d e^{-g_s H}<1`$.

Consider an ordered sum of $`s`$ signed powers at integer exponents, with some fixed value $`z\ne0`$ and no nonempty vanishing subsum. Sort its exponents in decreasing order and cut at gaps greater than $`g_s`$. Suppose the first cluster has $`a`$ terms, largest exponent $`j`$ and smallest exponent $`h`$. Its sum divided by $`\alpha^h`$ is a nonzero integral sum as in (2). At the indicated embedding, terms below the cluster have total modulus at most $`sR_\sigma^{h-g_s}`$. Thus $`|\sigma z|\ge sR_\sigma^{h-g_s}`$, including when there are no lower terms. At every expanding embedding $`|\sigma z|\le sR_\sigma^j`$. Consequently
```math
                  j-a g_s\le h-g_s\le\Lambda_s(z)\le j.                 \tag{3}
```
Once the cluster size is given, the largest exponent has at most $`a g_s+2`$ choices. Its $`a-1`$ internal gaps lie in $`[0,g_s]`$, and its signs have at most $`2^a`$ choices. Remove the cluster and apply the same rule with the resulting fixed target, still using the original $`s`$ throughout. Before the last cluster the new target is nonzero by the subsum condition. The number of ordered compositions of $`s`$ and the product of their parts are each at most $`2^s`$. Restoring the order costs at most $`s!`$.

It follows that the number $`U_s`$ of these ordered representations of any prescribed nonzero target, over all integer exponents, satisfies the first bound below. Let $`Z_s`$ count ordered minimal vanishing sums on a specified list of $`M`$ distinct exponents. Any such sum of $`s\ge2`$ terms has just one cluster: a higher proper cluster is nonzero and the same norm argument excludes cancellation by the lower part. Its largest exponent has at most $`M`$ choices. With $`A=C_0(1+d/H)`$ for an absolute $`C_0`$ we obtain
```math
             U_s\le s!\,[A\ln(2s)]^s,\qquad
             Z_s\le M\,s!\,[A\ln(2s)]^s.                                \tag{4}
```
This allows the detecting embedding to change between clusters. In particular the constants in (4) need no lower bound on the smallest $`\ln R_\sigma>0`$.

## Returning to the same prime and counting killed paths

Take $`M`$ distinct exponent positions contained in an interval of integer length $`w`$, and let $`J`$ denote their unnormalized symmetric adjacency compressed to any $`V`$ of size at most $`k`$. For an integer $`t\ge2`$ the following two tests suffice:
```math
 d\ln(2t)+(w-1)H<\ln p,\qquad
 k^{2/t}\ln(2t)\sqrt{t/M}\le\tfrac12
 \quad\Longrightarrow\quad
                     \|J\|\ll A\sqrt{tM}.                                \tag{5}
```
Subtract the interval start from the exponents and scale the target by the corresponding power of $`x`$. A difference of two sums of at most $`t`$ steps now has integral norm at most $`(2t)^d\exp((w-1)H)`$ if it is nonzero. Equality of its reductions forces a nonzero norm divisible by $`p`$. The first test therefore identifies the signed-sum equalities at the given mark with those at $`\alpha`$. For a prescribed nonzero modular target choose any one representation if it exists. Its native value is shared by every other representation, and the property of having no vanishing subsum agrees at the two scalars. This transfers (4) to the two counts needed at the given prime.

In a path of length $`t`$ delete disjoint minimal zero subsums until the remaining $`\ell`$ positions have no nonempty zero subsum. Count all choices to obtain an upper bound. For $`j=t-\ell`$ fixed deleted positions, their labelled assignments are at most
```math
 D_j=j!\,[z^j]\exp\!\left(\sum_{a=2}^j Z_a z^a/a!\right)
        \le (C_1 A\sqrt{jM})^j,\qquad D_0=1.                            \tag{6}
```
The exponential series counts unordered partitions of the positions into minimal zero subsums, with a selected signed step assignment in each block. For $`j\ge1`$ use positivity and evaluate at $`z=\sqrt{j/M}/A`$. By the second test in (5), $`Az\ln(2a)\le1/2`$ for $`2\le a\le j`$. Hence the exponent is at most $`MA^2 z^2\sum_{a\ge2}(\ln(2a))^2 2^{-(a-2)}=O(j)`$. Applying $`j!\le j^j`$ proves (6).

Write $`\mu=\|J\|`$. With the deleted positions and all their steps fixed, the kernel for the remaining choices is entrywise bounded by the product of $`\ell`$ copies of $`J`$ interleaved with fixed compressed translations, whose norms are at most one. Therefore its norm is at most $`\mu^\ell`$. This comparison retains the original constraint that each intermediate vertex belongs to $`V`$. For $`\ell>0`$ the residual total is the endpoint difference, because the deleted steps sum to zero. The kernel has zero diagonal and at most $`U_\ell`$ at each other entry. Its norm is consequently at most $`kU_\ell`$. Put $`\mu_0=C_1 A\sqrt{tM}`$ with $`C_1\ge1`$ increased if necessary. When $`\ell\ge t/2`$, the second test in (5) and (4) give $`kU_\ell\le\mu_0^\ell`$. Summing the kernels gives
```math
 \mu^t\le
 \sum_{\ell\lt t/2}\binom t\ell\mu_0^{t-\ell}\mu^\ell
 +\sum_{\ell\ge t/2}\binom t\ell\mu_0^t .                                \tag{7}
```
If $`\mu>16\mu_0`$ the right side is at most $`2^t4^{-t}\mu^t<\mu^t`$. This proves (5).

## The size of an extremal set

For an alternative upper bound from (5), take the full consecutive list $`m=N`$ and split it into $`B`$ intervals of nearly equal length, where $`B`$ is a fixed integer greater than $`4(C+1)(H+1)`$. In each interval $`w=M=m/B+O(1)`$ and $`(w-1)H<(\ln p)/2`$ for large $`p`$. Put $`L=\ln k`$, $`D=\ln(m/L)`$, and take $`t=\lceil K_\varepsilon L/D\rceil`$ for a sufficiently large constant $`K_\varepsilon`$. Throughout $`m+1\le k\le\exp(m/(\ln m)^{2+\varepsilon})`$, $`D\ge(2+\varepsilon)\ln\ln m`$, and $`\ln(M/t)\ge D-O_{\alpha,C,\varepsilon}(1)`$. Hence
```math
  \ln\!\left(k^{2/t}\ln(2t)\sqrt{t/M}\right)
 \le \left(\frac2{K_\varepsilon}+\frac1{2+\varepsilon}-\frac12\right)D
               +O_{\alpha,C,\varepsilon}(1).
```
Here $`\ln\ln(2t)\le\ln\ln m+O(1)`$, and $`d\ln(2t)=o(\ln p)`$ for the fixed source. Choose $`K_\varepsilon`$ to make the coefficient negative. Both tests in (5) then hold in every interval. The triangle inequality after dividing by $`2m`$ gives the upper bound.

For the reverse bound in (1) when $`m+1\le k\le\exp(c_0m)`$ with small fixed $`c_0>0`$, use the set of sums of at most $`r`$ distinct positively labelled directions, including the empty sum. Its cardinality is at most $`\sum_{h=0}^r\binom mh`$. For $`k\ge m+1`$ one may take
```math
       r=\max\left(1,\left\lfloor
                 \frac{c L}{\ln(2+m/L)}\right\rfloor\right)
```
with an absolute $`c>0`$ small enough that this cardinality is at most $`k`$. Indeed for a positive floor of at least two, $`r\ln(\mathrm em/r)\le L`$ for sufficiently small $`c`$, by monotonicity and substitution of $`cL/\ln(2+m/L)`$. In the remaining case use $`1+m\le k`$. Start from zero, take $`r`$ different positive labels in order, and then take their negatives in any order. All $`(m)_r\,r!`$ labelled paths stay in the same set and return to zero. Here $`(m)_r=m(m-1)\cdots(m-r+1)`$. The $`(0,0)`$ entry of the $`2r`$-th power of the compressed adjacency is at least this number. Since $`r\le m/2`$ in the stated range, taking $`2r`$-th roots and normalizing gives $`\rho_m(k)\gg\sqrt{r/m}`$. This ball construction applies even when two different subsets label the same vertex.

## Integer exponent spans when no conjugate lies on the unit circle

Call the fixed unit hyperbolic if $`|\sigma\alpha|\ne1`$ at every embedding. For the full consecutive list, counting representations on each reduction interval also proves the all-size profile directly:
```math
 \rho_m(k)\asymp_{\alpha,C}
    \min\!\left(1,\sqrt{\frac{1+\ln k/\ln(2+m/\ln k)}{m}}\right),
                  \qquad m+1\le k\le p.                                  \tag{8}
```

Consider a minimal vanishing signed list of $`s`$ labelled powers. Write $`c_i`$ for its collected coefficients, and $`a,b`$ for its least and greatest labelled exponents. For each integer $`a<j\le b`$ the algebraic integer
```math
          y_j=\sum_{i\ge j}c_i\alpha^{i-j}
                =-\sum_{i\lt j}c_i\alpha^{i-j}
```
is nonzero, because the nonempty upper sublist is proper. At each cut at least one conjugate of $`y_j`$ has modulus at least one, by its nonzero integral norm. At a contracting place the first sum and the geometric series give $`\sum_j|\sigma y_j|\le s/(1-R_\sigma)`$. At an expanding place the second gives $`\sum_j|\sigma y_j|\le s/(R_\sigma-1)`$. Consequently every such minimal relation obeys
```math
           b-a\le D_\alpha s,\qquad
           D_\alpha=\sum_\sigma \frac1{\big||\sigma\alpha|-1\big|}.       \tag{9}
```
The two cancelling labels at one site have span zero.

For a nonzero target admitting a nondegenerate $`s`$-step representation, fix one such reference list. Concatenate any other nondegenerate representation with the negated reference and partition the $`2s`$ labelled occurrences into minimal zero sublists. Every sublist meets both representations, since each is nondegenerate. Their integer exponent intervals contain altogether at most $`(2D_\alpha+1)s`$ sites counted with multiplicity, by (9) and the bound $`s`$ on the number of sublists. Merge intersecting or adjacent intervals. Each merged interval contains a reference site. Choose its leftmost reference site as anchor. There are at most $`2^s`$ possible anchor sets, and the two extents of each interval around its anchor have total sum at most $`(2D_\alpha+1)s`$. The number of such vectors of extents is at most $`\binom{\lceil(2D_\alpha+1)s\rceil+2s}{2s}\le C_\alpha^s`$. On any resulting union of $`O_\alpha(s)`$ sites the unordered multiset of $`s`$ signed steps has at most $`C_\alpha^s`$ possibilities by the same counting argument. Restoring its order proves $`U_s\le s!C_\alpha^s`$, after increasing the constant. For $`Z_s`$ fix the greatest exponent in at most $`M`$ ways. By (9) the entire signed multiset is chosen from an interval of $`O_\alpha(s)`$ sites, giving $`Z_s\le M s! C_\alpha^s`$.

Use (6)–(7) with these bounds in place of (4). Substituting $`z=\sqrt{j/M}/C_\alpha`$ in (6) now only requires $`\sqrt{t/M}\le1/2`$, and $`kU_\ell\le(C_\alpha\sqrt{tM})^\ell`$ for $`\ell\ge t/2`$ follows from $`k^{2/t}\sqrt{t/M}\le1/2`$. Thus (5) holds with this latter condition in place of its second test and an implied constant depending on $`\alpha`$.

Take the same $`B`$ reduction intervals as above and $`t=\lceil16L/\ln(m/L)\rceil`$. When $`m+1\le k\le\exp(c_{\alpha,C}m)`$, the logarithm of the new test quantity is at most $`-(3/8)\ln(m/L)+O_{\alpha,C}(1)`$. A sufficiently small fixed $`c_{\alpha,C}>0`$ therefore gives the claimed upper bound. The positive-subset ball gives the matching lower bound on this whole range. At larger sizes monotonicity preserves the positive constant already attained at its upper endpoint, and the norm of a compressed transition probability is at most one. This proves (8).
