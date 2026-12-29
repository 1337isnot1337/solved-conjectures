# How the last coordinate controls escape from a power box

Consider the fair arrows $`z\mapsto xz+e`$, $`e\in\{0,1\}`$, on $`\mathbb F_p`$, with $`x\ne0`$. Choose integers $`d,L\ge1`$ and $`1\le b\le L`$ with $`p\nmid b`$. Write $`[u](T)=\sum_{i=0}^{d-1}u_iT^i`$ and take the box $`A=b^{-1}\{[u](x):u\in[-L,L]^d\cap\mathbb Z^d\}`$. Assume doubled properness throughout, meaning that every nonzero integer vector of sup norm at most $`4L`$ has $`[u](x)\ne0`$. In any strongly connected component, let $`r`$ be its killed spectral radius and $`s`$ the number of distinct last coordinates $`u_{d-1}`$ of its vertices. At every prime, with an absolute $`c>0`$,

```math
                              r\le e^{-c/s^2}.                         \tag{1}
```

Thus a component with radius approaching one needs many different last coordinates, regardless of its rank. Those coordinates also determine how to lift the entire graph to characteristic zero.

## Reading a path from its last coordinates

For an internal edge $`u\to v`$ of label $`e`$, put $`t=u_{d-1}`$. The following vector is the same for every edge with that last coordinate.

```math
 t x^d=[f_t](x),\qquad
 f_t=(v_0-be,v_1-u_0,\ldots,v_{d-1}-u_{d-2}).                       \tag{2}
```

Each entry has magnitude at most $`2L`$, so properness makes any two candidates equal. Whenever $`t=0`$ occurs, $`f_0=0`$. Let $`t_j`$ be the last coordinate after $`j`$ steps. For $`0\le h\lt d`$, (2) gives $`t_h=u_{d-1-h}+\sum_{j=0}^{h-1}(f_{t_j})_{d-h+j}`$. This reconstructs the starting vector from $`t_0,\ldots,t_{d-1}`$. These symbols depend only on the start along surviving paths. The next one satisfies $`t_d=be_0+\sum_{j=0}^{d-1}(f_{t_j})_j`$, where $`e_0`$ is the first label. Each vertex of a component with a cycle has arbitrarily long internal continuations, so the component has at most $`s^d`$ vertices. An acyclic singleton has radius zero.

More generally, suppose each starting vertex at each time has at most $`S^d`$ possible surviving endpoints, with $`1\le S\le2L+1`$. Take $`h=\lceil16 S^2\rceil`$, $`D=4L+1`$. The first $`2hd`$ jumps split into $`2h`$ consecutive blocks of length $`d`$, each passing the $`D`$-digit injectivity test by doubled properness. The colored digit estimate bounds the largest unrestricted endpoint mass by $`B^d`$, with $`B=D^{-1}\sum_{j=0}^{D-1}\cos^{2h}(\pi j/D)\le D^{-1}+1/\sqrt{\pi h}`$. Thus $`SB\le3/5+1/(4\sqrt\pi)\lt3/4`$ and $`r^{2hd}\le(SB)^d`$. One can take $`c=\ln(4/3)/34`$ in (1) and in $`-\ln r\ge c/S^2`$. [Colored digit estimate, equation (1)](certifying-ordinary-binary-growth-by-digit-tests-on-the-original-powers.md#from-colored-digit-boxes-to-ordinary-bits)

## When every edge has one linear feedback rule

Assume $`[w](x)\ne0`$ for every nonzero integer $`w`$ of sup norm at most $`4L^2`$. If $`r>1/2`$ in any component, there is a monic integer polynomial $`P(T)=T^d-\sum_{i=0}^{d-1}c_iT^i`$ with $`P(0)=\pm1`$ and $`P(x)=0`$ such that **every internal edge of the full box** has $`f_t=t(c_0,\ldots,c_{d-1})`$. Its induced graph is exactly polynomial multiplication modulo $`P`$ on the same coefficient box, adding $`be`$ in coordinate zero.

Indeed some edge has $`t\ne0`$. Otherwise every edge is an ordinary polynomial shift with $`f_0=0`$. Distinct equal-length words have distinct endpoints from a fixed start in that model, so a finite graph has radius at most $`1/2`$. For any two occurring symbols $`s,t`$, the vector $`s f_t-t f_s`$ has norm at most $`4L^2`$ and evaluates to zero. Hence $`c=f_t/t`$ works for every edge. Also $`(f_t)_0\ne0`$ for $`t\ne0`$, since otherwise dividing (2) by $`x`$ gives a forbidden nonzero prefix vector of norm at most $`2L`$. This defines a monic rational $`P`$ with nonzero constant term. Polynomial division by $`P`$ gives the indicated updates exactly. For some start at least $`(2r)^m`$ words survive through time $`m`$. For large $`m`$ two end together, so $`P`$ divides their signed polynomial difference over the rationals. Strip its power of $`T`$ and normalize its sign. Gauss's lemma applied to the resulting monic integer polynomial with unit constant term gives the same properties for $`P`$. Conversely every edge in this model reduces to the original arrow.

Put $`C=\max_i|c_i|\ge1`$. On every internal edge, (2) forces $`|t|\le2L/C`$. From a fixed start, at each later time the coordinate vector has a predetermined residue modulo $`b`$ because the only random increment is $`be`$. The next $`d`$ last-coordinate residues are predetermined too. In a component with a cycle the number of possible endpoints from a given start is at most $`S^d`$, where

```math
 S=\min\{1+\lfloor2L/b\rfloor,\ 1+\lfloor4L/(bC)\rfloor\},
 \qquad -\ln r\ge c/S^2 .                                              \tag{3}
```

The first bound counts coordinate values of a fixed residue. The second uses path reconstruction and the interval $`[-2L/C,2L/C]`$ for each last symbol. Thus near radius one $`C\ll (L/b)\sqrt{-\ln r}`$. For $`x=-1`$, $`d=1`$ and sufficiently large $`p`$, the interval $`[-\lfloor L/b\rfloor,\lfloor L/b\rfloor]`$ is inside the box. Its radius is $`\cos(\pi/(4\lfloor L/b\rfloor+3))`$, attaining the exponent two in the dependence on $`L/b`$ across all orders. [Exact path eigenvalue](how-additive-doubling-limits-survival-in-the-affine-graph.md#bounded-side-length-gives-a-uniform-gap-at-every-prime)

## Allowing several feedback relations at the same prime

Return to doubled properness alone. Assume $`r>1/2`$ and

```math
                         p>[4L^2(d+1)]^d.                              \tag{4}
```

There is a monic irreducible integer unit polynomial $`P`$ of degree $`g\le d`$ with $`P(x)=0`$. For **every** integer polynomial $`F`$ of degree at most $`d`$ and coefficient height at most $`2L`$, one has $`F(x)=0`$ precisely when $`P\mid F`$. In particular evaluating the coordinates at a root $`\beta`$ of $`P`$ preserves the whole induced labeled graph. Even when $`g\lt d`$, the finite escape estimate holds with $`S=(2L+1)^{1-g/d}(1+\lfloor2L/b\rfloor)^{g/d}`$. In $`\mathbb Z[\beta]/b\mathbb Z[\beta]`$ the residue of $`[u](\beta)`$ is determined by the start and time. Fixing the last $`d-g`$ coordinates imposes one congruence on each of the first $`g`$ coefficients in the power basis.

To see the exact divisibility assertion, take all nonzero test polynomials $`F`$ that vanish at $`x`$. An edge with nonzero last symbol supplies one, and every member has degree $`d`$ by properness. Write $`G`$ for their primitive rational gcd, normalized to have positive leading coefficient. The shifts $`T^jF`$, $`0\le j\lt d`$, span the $`2d-\deg G`$ dimensional space of rational multiples of $`G`$ of degree below $`2d`$. Indeed modulo one degree-$`d`$ input they span the ideal generated by $`G`$, using multipliers of degree below $`d`$. The shifts of the chosen input supply the kernel of this quotient. Each row has Euclidean norm at most $`2L\sqrt{d+1}`$, so by Hadamard and (4) a nonzero maximal minor survives modulo $`p`$. The degree of $`G`$ survives since its leading coefficient divides a nonzero leading coefficient of magnitude at most $`2L`$. If $`G(x)\ne0`$, every reduced shift would be divisible by $`(T-x)G`$, contradicting the rank. Pick an irreducible factor $`P`$ of $`G`$ vanishing at $`x`$. It divides every vanishing test. Conversely any test divisible by $`P`$ vanishes at $`x`$ by Gauss's lemma.

In the quotient $`\mathbb Q[T]/(G)`$ all internal edges hold by (2). We have $`G(0)\ne0`$ since dividing a test with zero constant by $`T`$ would violate properness. Two surviving words with identical endpoints again show that the monic normalization of $`G`$ divides a monic signed polynomial with unit constant term. Thus $`G`$ itself and the normalized $`P`$ are monic integral units. Evaluation at $`\beta`$ preserves distinct vertices and missing arrows by the test equivalence, since vertex differences and edge tests have height at most $`2L`$.

Let $`M`$ denote Mahler measure. The largest fair width-$`m`$ atom modulo any monic unit polynomial $`G`$ is at most $`\exp[-mI(\ln M(G))]`$, where $`I(H)=v\,\mathop{\mathrm{arctanh}}(v)-H`$ and $`v=\sqrt{1-e^{-2H}}`$. Sending surviving paths into this quotient bounds $`r^m`$ by $`|A|\exp[-mI(\ln M(G))]`$. This controls the measure of the **whole gcd**, including multiplicities. The same argument applies to the full polynomial in the linear feedback case. As $`r\to1`$, it gives $`\ln M(G)\le(1+o(1))(-\ln r)`$. When $`\varphi(\mathop{\mathrm{ord}}_p x)>d`$, the marked factor is nontorsion because a root of a reduced cyclotomic polynomial of index $`j`$ has order dividing $`j`$. For $`M(G)`$ below the plastic number every nontorsion irreducible factor is reciprocal by Smyth's theorem. [Native atom bound](the-sharp-lehmer-bound-and-signed-polynomial-gcds.md#a-bound-on-the-largest-binary-word-fiber) · [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169)

If $`M(P)\lt2`$ and a test $`F`$ is nonzero at $`\beta`$, its nonzero resultant with $`P`$ has absolute value at most $`[2L(d+1)M(P)]^d\lt[4L^2(d+1)]^d`$. Hence every nonzero reduction of a conjugate at a prime satisfying (4) has the same labeled graph on these coefficient vectors. In particular for reciprocal $`P`$ this applies to $`x^{-1}`$ at the original prime.

## Restrictions that preserve the sharp Lehmer criterion

In the prescribed-box criterion choose any integer side $`L(d)\to\infty`$, however slowly, and its prescribed denominator $`b_d`$. For any $`C_0(d)\to\infty`$ one may require a monic **irreducible reciprocal** feedback polynomial of degree exactly $`d`$ and coefficient height at most $`C_0(d)`$. One may simultaneously require prefix separation through any prescribed finite coefficient bound $`R(d)\ge4L(d)^2`$. For any cutoff $`K(p)\to\infty`$ bounded above eventually by $`\lceil\ln\ln p\rceil`$, the limit superior of the largest eligible radius still equals $`e^{-e_*}`$ at marks of order above $`\sqrt p`$. Here $`e_*`$ is the infimum of the limiting native fair peak exponents over nontorsion units. In particular Lehmer's conjecture is equivalent to a positive uniform gap on this restricted family. [One prescribed box per rank and high-order prime quantifiers](how-additive-doubling-limits-survival-in-the-affine-graph.md#only-one-prescribed-box-per-rank-is-needed)

For the lower bound, the explicit Salem unit of measure below $`6/5`$ has native peak exponent at most its log measure, hence below $`1/5`$. Every nonreciprocal irreducible unit has measure at least the plastic number $`\theta>13/10`$ and native exponent at least $`I(\ln\theta)\ge(1-\theta^{-2})/2>69/338>1/5`$. The inequality for $`I`$ follows by integrating $`\mathop{\mathrm{arctanh}} v\ge v`$ in its binary entropy expression. Thus reciprocal units already approach $`e_*`$. Fix such a unit $`\beta`$ and a finite native trap approaching its rate. At arbitrarily large full-degree prime radicals $`\alpha^\ell=\beta`$ the rotating product of the trap has exactly the same radius. Its polynomial $`P_\beta(T^\ell)`$ stays irreducible reciprocal with the same height, and the coordinates retain their original numerator bound and denominator. Eventually the prescribed box contains it and the coefficient cap admits it. Fix this rank before choosing primes. The finitely many nonzero vectors through height $`R(d)`$ remain nonzero at every sufficiently large reduction, and a positive proportion of primes in each large dyadic interval admit a reduction of order above $`\sqrt p`$. The unrestricted upper bound persists on taking a subclass. [Radical product and fixed-source construction](how-additive-doubling-limits-survival-in-the-affine-graph.md#only-one-prescribed-box-per-rank-is-needed) · [Lehmer's Salem unit](when-random-interleaved-power-progressions-first-collide.md)
