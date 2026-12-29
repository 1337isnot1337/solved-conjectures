# Divisibility and residue rank of a shortest Salem interlacer

Let $`\lambda`$ be a Salem number, $`h=\log\lambda`$, $`t=\lambda+\lambda^{-1}`$, $`p`$ its monic trace polynomial of degree $`d`$, and $`R=\mathbb Z[t]`$. A strict integral interlacer $`A`$ with positive leading coefficient $`K`$ gives the totally positive trace-dual element $`\eta=A(t)/p'(t)`$ of trace $`K`$. Write $`I=I(p)`$ for the least such trace and $`\mu_i=\sigma_i(\eta)/K`$ for the normalized weights at all trace embeddings. Set $`C_j(z+z^{-1})=z^j+z^{-j}`$. [Trace dual and interlacers](interlacers-and-the-exact-cyclic-denominator-of-a-crossing.md).

**If $`K=I`$ and $`\lambda^k\le4/3`$, the coefficient content of the remainder of $`A(Y)(C_k(Y)-2)^2`$ modulo $`p(Y)`$ is at most four.** At the extreme value four the weighted powered angles converge to uniform measure as the powered Salem number tends to one. Both conclusions apply however large the least interlacing coefficient becomes. A separate finite estimate below gives lower bounds for the number of residue coordinates in which a shortest interlacer must remain active.

## A finite positive multiplier after division

Let $`q`$ be the positive coefficient content just defined for $`k\ge1`$. Its remainder is nonzero since $`C_k(t)>2`$ and $`A(t)\ne0`$. The monogenic trace dual is $`R^\vee=p'(t)^{-1}R`$. Thus $`\eta(C_k(t)-2)^2/q\in R^\vee`$. For positive integers $`j,l`$ set

```math
               H_{j,l}=(2-C_{jk}(t))(2-C_{lk}(t)).
```

Both factors are negative at the exterior embedding. They are positive at each compact embedding because no Salem conjugate is a root of unity. Since $`C_{jk}=C_j\circ C_k`$ and $`C_j(2)=2`$, the element $`H_{j,l}`$ is an integral polynomial multiple of $`(C_k(t)-2)^2`$. Consequently $`\eta H_{j,l}/q`$ is totally positive in $`R^\vee`$ and its trace is at least $`I`$. In terms of the probability weights this gives $`\int H_{j,l}\,d\mu\ge q I/K`$ for all $`j,l`$.

Use the weights $`w_j=(2/9)(1-j/10)`$ for $`j=1,\ldots,9`$, which sum to one. Averaging $`H_{j,l}`$ with product weights $`w_jw_l`$ gives the square of $`2-\sum w_j C_{jk}`$. At a compact phase $`z`$ of the powered Salem conjugate write $`c_j(z)=z^j+z^{-j}`$. The Fejér identity gives $`-2/9\le\sum w_j c_j(z)\le2`$, the lower bound following from $`|\sum_{l=0}^{9}z^l|^2/10\ge0`$. The averaged multiplier is at most $`400/81`$ there. At the exterior embedding the sum of the Chebyshev values increases with $`\lambda^k`$. At $`4/3`$ it is

```math
             \sum_{j=1}^{9}w_j\big((4/3)^j+(3/4)^j\big)
                      =927565880209/232190115840<4.
```

It is at least two, so the averaged exterior value is less than four. This proves

```math
                   qI\le(400/81)K,\qquad \lambda^k\le4/3.       \tag{1}
```

An index pair with trace no larger than this average can be found among the 45 unordered pairs. For a nonminimal interlacer, $`q\ge5`$ therefore constructs a strictly smaller one. For a minimizer $`q\le4`$. If $`k_1,k_2\mid k`$, their contents both divide the content at $`k`$ by Chebyshev composition.

For example, use the trace functional $`\eta=1`$, so $`A=p'`$ and $`K=d`$. Let $`q`$ divide every coefficient of the remainder of $`p'(Y)(C_k(Y)-2)^2`$ modulo $`p(Y)`$. In the range of (1), this gives $`I\le400d/(81q)`$. In particular along a sequence with $`h\to0`$ and such indices,

```math
 \liminf\frac{\log(d/q)}{h^{-1/3}\log(1/h)}
                  \ \ge\ \frac{2^{1/3}}{3}.
```

This uses the discriminant lower bound on $`I`$. It excludes near-one families for which the divisibility accounts for a fixed positive fraction of $`d`$. [Matveev's estimate in the unpadded trace order](frobenius-and-cyclotomic-padding-in-an-integral-moment-certificate.md#the-trace-measure-and-the-pisot-level).

For example, if $`|p(2)|=1`$, then $`t-2`$ is a unit of $`R`$. At $`k=1`$ its square preserves coefficient content, and a shortest interlacer has primitive numerator, so the content is exactly one. Lehmer’s degree-ten polynomial has $`p(2)=-1`$. Finding a suitable powered congruence for every putative small Salem number remains a separate arithmetic problem. [Lehmer’s trace polynomial](where-shortest-salem-interlacers-carry-their-mass.md#finite-bounds-and-an-explicit-test-for-descent).

## The extremal content forces angular equidistribution

Write $`\delta=kh`$ and $`\omega`$ for the exterior weight. At each compact place split the normalized weight equally between its two powered conjugate phases. Put the exterior weight at the circle point one to obtain a symmetric circle probability $`\nu`$. If $`qI/K\ge4`$ and $`N=\lfloor 1/(12\delta)\rfloor\ge1`$, then

```math
     \omega\le\frac{32}{21N},\qquad
     \left|\int(z^r+z^{-r})\,d\nu(z)\right|\le\frac{51}{N}
                    \quad(1\le r\le N).                       \tag{2}
```

In particular a sequence of shortest interlacers with content four and $`kh\to0`$ has normalized powered angular measures converging to Haar. For arcs the discrepancy is $`O(\delta\log(1/\delta))`$ by the Erdős–Turán inequality. Here the weights come from the interlacer, and may vary with the field. [Erdős–Turán discrepancy inequality for probability measures](https://math.iisc.ac.in/~manju/TA2019/Topicsinanalysis2019.pdf#page=24).

To prove (2), put $`F_j=\int c_j\,d\nu`$. For $`1\le r,s\le6N`$ the replacement of the exterior source by one removes at most $`e=\omega/4`$ from the integral of $`H_{r,s}`$, since $`6N\delta\le1/2`$ and $`(2\cosh(1/2)-2)^2<1/4`$. On the circle one therefore has $`\int(2-c_r)(2-c_s)\,d\nu\ge qI/K-e`$. The Fejér weights of order $`6N`$ have weighted average of $`c_s`$ at least $`-1/(3N)`$ pointwise. Since $`2-c_r\ge0`$, averaging in $`s`$ gives

```math
         4-e\le qI/K-e\le (2+1/(3N))(2-F_r),\qquad
               F_r\le u=e/2+1/(3N) \quad(1\le r\le6N).
```

The Fejér kernel $`|\sum_{j=0}^N z^j|^2/(N+1)`$ is nonnegative and equals $`N+1`$ at one. Its integral is at most $`1+Nu`$. Thus $`\omega\le1/(N+1)+u`$. Substituting $`e=\omega/4`$ gives the first bound of (2) and $`u\le11/(21N)`$.

The integral of the Fejér kernel of order $`6N`$ is also nonnegative. The weights $`1-j/(6N+1)`$ at $`j\le3N`$ are at least one half, and every positive $`F_j`$ is at most $`u`$ up to order $`6N`$. Hence $`\sum_{j=1}^{3N}|F_j|\le2+15Nu`$. Now fix $`r\le N`$ and average the tests with indices $`(s,s+r)`$ uniformly over $`s=1,\ldots,N`$. Using $`c_s c_{s+r}=c_{2s+r}+c_r`$ gives

```math
            qI/K-e\le 4+F_r+(5/N)(2+15Nu).
```

Together with $`qI/K\ge4`$, this implies $`F_r\ge-e-10/N-75u\ge-51/N`$. The two bounds on $`F_r`$ prove (2). They also give $`qI/K\le4+O(1/N)`$. In this way the asymptotic constant four and its equality law follow from the same integral divisibility test.

## The residue conditions on a square multiplier

At a prime $`\ell`$ factor $`\bar p=\prod_i f_i^{e_i}`$ over $`\mathbb F_\ell`$. Put $`a_i=\min(e_i,\mathop{\mathrm{ord}}_{f_i}\bar A)`$, using $`a_i=e_i`$ when $`\bar A=0`$, and define

```math
 B_\ell=\prod_i f_i^{\lceil(e_i-a_i)/2\rceil},
              \qquad b_\ell=\deg B_\ell .
```

For $`g\in R`$, the condition $`\eta g^2/\ell\in R^\vee`$ is equivalent to $`\bar p\mid \bar A\bar g^2`$, hence to $`B_\ell\mid\bar g`$. This holds without a separability hypothesis on $`\bar p`$. For $`A=p'`$, the polynomial $`B_\ell`$ is exactly the product of the distinct $`f_i`$ whose multiplicity is **indivisible** by $`\ell`$: at any such factor the derivative lowers multiplicity by exactly one, while for $`\ell\mid e_i`$ it does not lower it. Consequently (1) applies with any squarefree product of primes at which every such active factor divides $`C_k-2`$ in the residue field.


For any squarefree integer $`q\ge5`$ a shortest interlacer therefore satisfies

```math
          h\prod_{\ell\mid q}(\ell+1)^{b_\ell}>\log(4/3).
```

Indeed there exists $`k_\ell\le(\ell+1)^{b_\ell}`$ with $`B_\ell\mid C_{k_\ell}-2`$. For an irreducible factor of degree $`v`$ a root is $`z+z^{-1}`$ with the order of $`z`$ dividing $`\ell^v-1`$ or $`\ell^v+1`$. A factor of multiplicity $`u`$ is covered after multiplying this order by $`\ell^{\lceil\log_\ell u\rceil}`$ by Frobenius. The resulting integer is at most $`(\ell+1)^{uv}`$, and taking least common multiples over factors gives $`k_\ell`$ (take one for an empty product). At the common multiple of these indices the content is divisible by $`q`$. This contradicts (1) if that power has size at most $`4/3`$. Thus the residue dimension must diverge at every fixed prime at least five, even if all integral moments have diverging mass. [Chebyshev periods of modular recurrences](spectral-gaps-from-moment-hankel-rank-modulo-a-prime.md#a-chebyshev-polynomial-annihilating-the-recurrence).

For example, $`p=Y^2-Y-3`$ has the shortest interlacer $`A=Y+1`$. Modulo 13, $`p=(Y-7)^2`$ and $`A`$ is a unit at 7. Here $`B_{13}=Y-7`$ and $`(t-7)^2=13(4-t)`$. Its normalized squared moment is 26 because $`\int t\,d\mu=2`$. Testing the unsquared multiplier would require divisibility by the full quadratic. [The Salem polynomial for this trace](interlacers-and-the-exact-cyclic-denominator-of-a-crossing.md).

## How many residue coordinates must remain active

For a squarefree integer $`q>1`$ define $`L_q=\{g\in R:B_\ell\mid\bar g\text{ for every }\ell\mid q\}`$. It has index $`D_q=\prod_{\ell\mid q}\ell^{b_\ell}`$ in $`R`$ by the Chinese remainder theorem. For arbitrary $`q>1`$ the argument below also applies to the additive subgroup $`L_q=\{g\in R:\eta g/q\in R^\vee\}`$ with its actual index $`D_q`$. In either construction, for any distinct $`f,g\in R`$ in the same coset, $`\eta(f-g)^2/q`$ is totally positive in the dual, so

```math
                        \int(f-g)^2\,d\mu\ \ge\ qI/K .       \tag{3}
```

Take $`1\le s<N\le d`$, and let $`\omega`$ be the exterior weight. If $`qI/K>32s+1`$, then

```math
 \log D_q\ \ge\ \log {N\choose s}
       -\log\!\left[2\bigl(1+2s\sqrt{\omega}\,e^{(N-1)h}\bigr)\right]. \tag{4}
```

In particular the loss from the exterior embedding is at most $`(N-1)h+\log(2+4s)`$. To prove (4), consider the sums of $`s`$ distinct elements of $`C_0,C_1,\ldots,C_{N-1}`$. Their values in $`R`$ are distinct by linear independence in degree less than $`d`$. On the compact embeddings regard each element as a real vector with squared norm weighted by the corresponding $`\mu_i`$. Each norm is at most two. For a uniformly random $`s`$-subset the expected squared distance of its sum from the mean equals $`s(N-s)/(N-1)`$ times the average squared distance of a single vector from the single-vector mean. This follows by expanding the pairwise inner products of the sampled indicators. The expected squared distance is thus at most $`4s`$.

At least half of all subsets lie in the compact-coordinate ball of squared radius $`8s`$ about the mean. Divide their single exterior coordinates, multiplied by $`\sqrt\omega`$, into intervals of width one. They belong to $`[0,2s\sqrt{\omega}\,e^{(N-1)h}]`$. The largest bin therefore has at least the exponential of the right-hand side of (4) members. Within this bin every two vectors differ by at most $`32s+1`$ in squared norm. By (3) they lie in distinct cosets.

There is also a bound using all coefficient vectors in $`\{0,\ldots,L-1\}^N`$, for any integer $`L\ge2`$. If $`qI/K>1+8N(L^2-1)/3`$, then

```math
 \log D_q\ \ge\ N\log L
     -\log\!\left[2\bigl(1+2N(L-1)\sqrt{\omega}\,e^{(N-1)h}\bigr)\right].
                                                               \tag{5}
```

Indeed independent uniform coefficients have variance $`(L^2-1)/12`$. The compact variance of the sum is at most $`N(L^2-1)/3`$. The ball retaining half the vectors has squared radius at most twice this variance; its squared diameter is at most eight times the variance. Exterior binning as above proves (5).

In a hypothetical sequence with $`h\to0`$ take $`A`$ shortest and $`N=d`$; the degree tends to infinity. At every prime $`\ell`$ between fixed positive multiples of $`d`$, (4) gives $`b_\ell\gg d/\log d`$, with the implicit constant depending only on those multiples. In fact one can take $`s=\lfloor\min(d/2,\ell/64)\rfloor`$, obtaining a positive multiple of $`d`$ in the logarithm of the binomial coefficient and an $`o(d)`$ loss. At every prime $`\ell\ge d^{1+\varepsilon}`$ with fixed $`\varepsilon>0`$, (5) and $`L=\lfloor\sqrt{\ell/d}/3\rfloor`$ give uniformly

```math
                 \frac{b_\ell}{d}\ \ge\ \frac{\varepsilon}{2(1+\varepsilon)}-o(1).
```

These estimates allow the normalized weights and the shortest denominator to vary. They constrain the local factors of an interlacer in any putative near-one sequence. An unconditional bound on those factors in the opposite direction, or on $`I(p)`$ strong enough to obtain the full Salem gap, remains open.
