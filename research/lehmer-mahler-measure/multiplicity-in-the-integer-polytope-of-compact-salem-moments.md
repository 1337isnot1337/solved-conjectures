# Multiplicity in the integer polytope of compact Salem moments

Let $`\lambda=e^H\le B`$ be a Salem number of degree $`2n`$, let $`s_j`$ be the sum of the $`j`$th powers of its conjugates and put $`L=\log(3n)`$. For $`K\ge1`$, let $`m(K)`$ be the least possible maximum multiplicity of a cyclotomic factor in a product of degree exactly $`2n`$ having moments $`s_1,\ldots,s_K`$ and no real roots. Assign $`m(K)=+\infty`$ when there is no product. For every fixed $`0<a<1`$, uniformly at fixed $`B`$ as $`n\to\infty`$,

```math
 K=\lfloor a\log(n)/H\rfloor\qquad\Longrightarrow\qquad
 m(K)=n^{\max(0,2a-1)+o_B(1)}.
```

In particular, let $`K_*`$ be the last reproducible index when each multiplicity is at most $`\lceil L^{30}\rceil`$. Then

```math
                    K_* H=\tfrac12\log n+O_B(\log\log(3n)).             \tag{1}
```

With unrestricted multiplicities the leading coefficient of $`\log n`$ in (1) is one. The smaller cutoff measures when high multiplicities become arithmetically necessary. The constructions below also reproduce the integral trace pairing on the native rational polynomial span through degree $`\lfloor K/2\rfloor`$. [Unrestricted cutoff and native saturation](how-long-a-cyclotomic-trace-lattice-can-agree-with-a-salem-field.md).

## The integer points and a bound on their moments

Use one coordinate $`u_q`$ for each $`q>2`$ with $`\varphi(q)\le 2n`$. Write $`c_q(j)`$ for the sum of the $`j`$th powers of the primitive $`q`$th roots. The desired integer points satisfy

```math
 0\le u_q\le M,\qquad \sum_q\varphi(q)u_q=2n,\qquad
 \sum_q c_q(j)u_q=s_j\quad(1\le j\le K).
```

Their exact count is the coefficient at $`z^{2n}\prod_j x_j^{s_j}`$ in the product, over $`q`$, of $`\sum_{v=0}^M(z^{\varphi(q)}\prod_jx_j^{c_q(j)})^v`$. This is a finite Laurent polynomial in the moment variables. Integrality imposes all primitive-root orbit conditions at once. [Beck and Robins, *Computing the Continuous Discretely*](https://link.springer.com/book/10.1007/978-1-4939-2969-6).

There are $`O(X)`$ orders $`q`$ with $`\varphi(q)\le X`$, for $`X\ge1`$. Indeed $`\sum_{q\le Y}(q/\varphi(q))^2\ll Y`$ by expanding the product over primes dividing $`q`$. The resulting majorant is $`Y\prod_p(1+((1-1/p)^{-2}-1)/p)`$, which converges after division by $`Y`$. In $`2^iX<q\le2^{i+1}X`$ the totient condition requires $`q/\varphi(q)>2^i`$, leaving $`O(2^{-i}X)`$ possibilities.

In a product of degree $`D`$ with multiplicities at most $`M\le D`$, the number of factors with multiplicity is $`O(\sqrt{MD})`$. Split at $`\varphi(q)=\sqrt{D/M}`$ and use the order count below the split and the degree budget above it. Also $`|c_q(j)|\le\gcd(q,j)\le j`$, by the formula $`c_q(j)=\mu(r)\varphi(q)/\varphi(r)`$ with $`r=q/\gcd(q,j)`$. Consequently every feasible point satisfies

```math
                      |s_j|\ll j\sqrt{MD}.                              \tag{2}
```

[Ramanujan sums](https://dlmf.nist.gov/27.10).

## A construction with bounded multiplicity

This direction works for the first $`K`$ power sums of **any** monic integral polynomial. Put $`S=\max(1,|s_1|,\ldots,|s_K|)`$. Define integers $`a_d=d^{-1}\sum_{j\mid d}\mu(d/j)s_j`$ by the Euler product of the reversed monic polynomial at zero. Indeed successive division by integral powers of $`1-X^d`$ kills one coefficient at a time and logarithmic differentiation gives the formula. Write $`U=\sum_{d\le K}|a_d|`$. Divisor summation gives

```math
 U\le S(1+\log K)^2,\qquad
 \sum_{d\le K}d|a_d|\le SK(1+\log K).
```

Partition the $`|a_d|`$ copies at each $`d`$ into groups of size at most $`M`$. There are at most $`V=K+U/M`$ groups. Fix an odd prime $`q`$ between $`K+1`$ and $`2(K+1)`$, allowing the upper endpoint. Give every group a different prime $`p>q`$. By the prime number theorem these can all be taken $`\ll (K+V)\log(2K+2V)`$. [Prime number theorem](https://dlmf.nist.gov/25.16#i).

For a positive group use the primitive orders $`epq`$ for all $`e\mid d`$. For a negative group use the primitive orders $`ep`$ for all $`e\mid d`$. Give each of these factors the multiplicity of its group. Since $`p,q>K`$, multiplicativity of Ramanujan sums makes their total contribution per copy at time $`j\le K`$ equal to $`+\sum_{e\mid d}c_e(j)`$ or $`-\sum_{e\mid d}c_e(j)`$, respectively. This divisor sum is $`d`$ when $`d\mid j`$ and zero otherwise. Möbius inversion now gives every required moment. The private prime of each group precludes overlaps. Every factor has even degree and only nonreal roots.

The constructed degree $`D_0`$ is at most $`q\max p\sum d|a_d|`$, interpreted as zero if there are no groups. In particular

```math
 D_0\ll K^2(1+\log(2K))^3 S (K+S/M)\log(2KS).                         \tag{3}
```

For any even target degree $`D`$ with $`R=D-D_0>K`$, append $`X^R+1`$. It has only simple nonreal roots, has zero moments through $`K`$, and raises the maximum multiplicity by at most one. Its primitive $`2R`$th roots supply a real cyclotomic trace component of degree $`\varphi(2R)/2`$. In the application $`R\asymp n`$, so even the elementary $`\varphi(2R)\ge\sqrt R`$ suffices for this degree to exceed $`K`$. The powers of the trace generator through degree one less than the component degree form an integral basis there. Thus a rational polynomial of degree at most $`\lfloor K/2\rfloor`$ in the model trace is integral precisely when its coefficients are integers. Native denominator saturation gives the same statement in the Salem field. The degree and moments give the same trace form on both integral lattices. [Proof of the real cyclotomic basis and native comparison](how-long-a-cyclotomic-trace-lattice-can-agree-with-a-salem-field.md).

## The transition and the Salem gap

The uniform power-sum estimate for a bounded Salem number gives $`s_j=\lambda^j+O_B(\sqrt{nL})`$ for $`jH\le2L`$. Dobrowolski gives $`H\gg_B L^{-3}`$, so $`K\ll_B L^4`$ in this window. These estimates hold along a hypothetical sequence tending to one. [Reflected discriminant estimate](the-normalized-trace-of-every-short-power-and-positive-integral-operators.md). [Dobrowolski's inequality](https://doi.org/10.4064/aa-34-4-391-401).

Take $`K=\lfloor a\log(n)/H\rfloor`$. In (3) use $`M=\lceil L^{30}n^{\max(0,2a-1)}\rceil`$ and $`S\ll_B n^a+\sqrt{nL}`$. The term linear in $`S`$ is $`o(n)`$ for each fixed $`a<1`$ and the term quadratic in $`S`$ is also $`o(n)`$ by the logarithmic margin. The completed product has degree $`2n`$ and multiplicity at most $`M+1`$. For $`a>1/2`$ we have $`|s_K|\gg_B n^a`$. Applying (2) gives the matching exponent. For $`a\le1/2`$ the lower bound is $`m(K)\ge1`$.

For (1), use $`M=\lceil L^{30}\rceil-1`$ up to the last $`K`$ with $`\lambda^K\le\sqrt n`$. Again (3) costs $`o(n)`$. At the first $`K`$ with $`\lambda^K\ge\sqrt n L^{21}`$, the actual $`s_K`$ exceeds the upper bound (2) for $`D=2n`$ and $`M=\lceil L^{30}\rceil`$, for large $`n`$. Feasibility decreases with $`K`$ and rounding costs at most $`\log B`$ in $`KH`$. This proves (1).

Consequently a uniform Salem gap is equivalent to the existence of a constant $`C`$ such that these multiplicity-capped polytopes are empty at $`K=\lceil C\log n\rceil`$ for every sufficiently large degree and every Salem number at a fixed ceiling $`B>1`$. Numbers above the ceiling already have a gap. Equation (1) proves both implications. The missing assertion is emptiness within that uniform window. The argument here addresses the Salem subproblem of Lehmer's conjecture.

The same equivalence and cutoff (1) hold for the ordinary real linear program. The early construction already yields an integer point, while (2) also holds for real nonnegative multiplicities by the same degree split. More precisely, in a polylogarithmic moment window and below the indicated cap range, the minimum integer cap differs from the ceiling of the optimum real cap by at most one. [Rounding the real optimum at fixed degree](rounding-the-relaxed-polytope-of-compact-moments.md).

Throughout $`\lambda^K\le\sqrt n`$ the logarithm of the number of feasible integer points has the same leading term as the unrestricted count of all cyclotomic products of degree $`2n`$. [Counting the products with a prescribed moment prefix](counting-compact-products-with-prescribed-salem-power-sums.md).

## Reciprocal units with several expanding conjugates

Let $`P`$ now be the minimal polynomial of any nontorsion reciprocal unit of degree $`2n`$ with $`M(P)\le B`$. Assume distinct conjugates have no torsion quotient, so their positive powers remain distinct. Put $`H=\log M(P)`$, let $`u`$ be the logarithm of the largest conjugate modulus, and put $`R=H/u`$. Let $`p`$ count the roots with log modulus strictly greater than $`u/2`$, so $`1\le p\le 2R`$. Use the same $`L^{30}`$ cap rounded up and the same exact native degree. For either the integer or the real problem, the last feasible prefix, allowing index zero, satisfies

```math
 \begin{aligned}
 K_* u &\ll_B L+p &&\text{in every signature},
 \\ K_* u &=\tfrac12\log n+O_B\!\left(\log L+p\log(e+L/p)\right)
       &&\text{if }R\le L.
 \end{aligned}\tag{4}
```

In the second line the relative error tends to zero whenever $`p=o(L)`$. There is no bound on the number of roots just outside the unit circle. Throughout the whole range $`R\le L`$ the last index is comparable to $`L/u`$, with constants depending only on $`B`$. Thus a uniform Mahler gap in this range is equivalent to infeasibility of the real program by $`\lceil C R\log n\rceil`$ with one constant $`C`$. This follows by multiplying the two-sided bounds for $`K_*`$ by $`H/R=u`$. The unrestricted case includes units with $`R>L`$, where the matching lower bound for $`K_*u`$ is missing.

For the proof reflect each powered root $`z^j`$ into the disk by dividing it by $`\max(1,|z|^{2j})`$. The modulus of the sum of the reflected roots is $`O(\sqrt{n(L+jH)})`$ by the discriminant bound for the monic polynomial of the powered unit. Its degree stays $`2n`$ by the torsion hypothesis. A root $`z=e^{g+i\theta}`$ with $`g>0`$ contributes the correction $`2e^{ij\theta}\sinh(jg)`$. By convexity from zero, the sum of absolute corrections over $`0<g\le u/2`$ is at most $`2R e^{ju/2}`$. The same argument over all expanding roots bounds their combined correction by $`R e^{ju}`$. [Disk-kernel estimate in every reciprocal signature](two-moments-of-a-positive-mixture-in-every-reciprocal-signature.md#reflected-roots-and-the-trace-upper-bound).

When $`R\le L`$ and $`Ku\le\tfrac12\log n`$, these bounds give $`S\ll_B\sqrt n L`$. Dobrowolski gives $`K\ll_B R L^4\ll_B L^5`$. Thus (3) with $`M=\lceil L^{30}\rceil-1`$ gives $`D_0=o(n)`$ and hence an exact-degree integer point. This proves the lower estimate in (4).

To force infeasibility, put $`b=\max(1,\lfloor1/u\rfloor)`$, so $`bu`$ lies between two positive constants depending only on $`B`$. At an integer time horizon $`K`$, put $`Q=\lfloor K/b\rfloor`$. Apply Turán's second main theorem to the $`b`$th powers of the $`p`$ roots with $`g>u/2`$, using unit coefficients. For $`Q\ge p`$, at some $`j=bv`$ with $`Q-p<v\le Q`$ the modulus of their sum of $`j`$th powers is at least $`2e^{ju}(p/(8eQ))^p`$. Replacing the other roots by the reflected sum costs at most

```math
          O\!\left(\sqrt{n(L+KH)}+2R e^{Ku/2}+p\right).
```

The last term pays for the reflected copies of the $`p`$ selected roots. Also $`(K-j)u\le (p+1)bu`$. The lower bound for the selected sum is therefore at least $`\exp(Ku-C_B p\log(e+Ku/p))`$. [Turán's second main theorem, Corollary K.4](https://personal.science.psu.edu/rcv4/571s25/Vol3.pdf#page=342).

For $`R\le L`$, take the first $`K`$ with $`Ku\ge\tfrac12\log n+A(\log L+p\log(e+L/p))`$. Here $`p\le 2L`$, $`K\ll_{A,B} L^5`$ and $`KH\ll_{A,B}L^2`$. Increasing the fixed $`A=A_B`$ makes the selected sum dominate both the displayed error and the feasible bound $`O(K L^{15}\sqrt n)`$ from (2). Indeed $`\log(e+Ku/p)\le O_B(1)+\log(1+A)+\log(e+L/p)`$, so the loss in its exponent can use less than one quarter of the added term. This leaves more than $`Ku/2+\log(2R)`$ and more than $`\tfrac12\log n+21\log L`$ in that exponent. This proves the second line. For general $`R\le 2n`$, take instead $`Ku\ge A_B(L+p)`$ at the first crossing. The same choice with $`A_B`$ sufficiently large bounds the loss by $`Ku/4`$. Since $`K\ll_B (L+p) R L^3`$ and $`H\le\log B`$, the logarithms of $`K L^{15}\sqrt n`$ and $`\sqrt{n(L+KH)}`$ are $`O_B(L+\log(1+A_B))`$. Also $`R\le2n`$. The selected sum again dominates the feasible bound and all errors, yielding the first line.

The [exact checks](verify_compact_moment_multiplicity.gp) compare the primitive-order construction and its exact-degree padding against native Newton sums, and check a small capped-polytope count by two independent enumerations.
