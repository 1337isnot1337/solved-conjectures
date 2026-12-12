# Binary word fibers and the sharp Lehmer bound

For each monic irreducible $`P`$ with $`1<M(P)\le\sqrt3`$, there is an irreducible $`H`$ with $`1<M(H)\le M(P)`$ such that two polynomials with coefficients in $`\{-1,0,1\}`$ have noncyclotomic gcd part exactly $`H`$, of multiplicity one. When the input measure lies below the plastic number, $`H`$ is reciprocal. Thus even the proposed sharp Lehmer bound reduces to these isolated signed-polynomial factors across every signature. The single-polynomial construction in the reciprocal case yields a signed host with exactly one further noncyclotomic irreducible factor, simple and nonreciprocal. [Single-polynomial construction](isolating-a-small-reciprocal-factor-in-an-almost-littlewood-polynomial.md).

For a prescribed factor of degree $`d`$ and logarithmic measure $`m\le\log\sqrt3`$, the multilevel estimate below gives a height bound $`O(1+m\log\log(3d))`$ for a pair isolating that factor.

## A bound on the largest binary word fiber

Let $`F`$ be monic integral with unit constant coefficient. Write $`s=\log M(F)>0`$, $`a=e^{-s}`$ and $`\delta=\sqrt{1-a^2}`$. Set
```math
 I(s)=\delta\,\mathop{\mathrm{arctanh}}(\delta)-s
 =\tfrac12\big[(1+\delta)\log(1+\delta)+(1-\delta)\log(1-\delta)\big].
```
Every residue contains at most $`2^N e^{-NI(s)}`$ of the length-$`N`$ binary words. This gives a lower bound $`I(s)=s-\tfrac23s^2+O(s^3)`$ on every normalized Shannon word entropy. Multiplicities and unit-circle roots are allowed.

Use the normalized stable companion $`A`$ of $`F`$, with $`|\det A|=a`$ and $`AA^\mathsf T=I-\delta^2vv^\mathsf T`$ for a unit vector $`v`$. Take independent uniform signs in transitions $`y\mapsto Ay\pm hv`$, where $`h=a\delta k`$ and $`k^2=\mathop{\mathrm{arctanh}}(\delta)/\delta`$. The resulting one-step density from a standard Gaussian, divided by the original Gaussian density, equals
```math
 a^{-1}\exp(-\delta^2k^2/2)
 \exp\!\left(-\frac{z^2}{2k^2}\right)\cosh z,\qquad
 z=\frac{h\,v^\mathsf T y}{a^2}.
```
The transverse coordinates cancel. The maximum in $`z`$ occurs at $`|z|=\mathop{\mathrm{arctanh}}(\delta)`$, since $`\tanh z/z`$ strictly decreases for $`z>0`$ and the critical equation is $`\tanh z=z/k^2`$. Thus the ratio is at most $`K=a^{-1}e^{-I(s)}`$. Positivity gives density at most $`K^N`$ times standard Gaussian after $`N`$ steps. This density is a mixture over vector word sums, each component a translate of the Gaussian image under $`A^N`$. At its center a component of weight $`p`$ contributes $`p\,a^{-N}(2\pi)^{-r/2}`$ in stable dimension $`r`$. Therefore $`p\le(aK)^N`$. Each residue class modulo $`F`$ maps into a single vector word sum since $`F(A)=0`$. Uniform binary digits and signs have the same atom probabilities after an affine change. [Stable companion construction](binary-entropy-at-small-mahler-measure.md#stable-companion-and-entropy).

The function $`I`$ increases and is concave, since
```math
 I'(s)=(1-\delta^2)\frac{\mathop{\mathrm{arctanh}}(\delta)}{\delta}
       =\int_0^1\frac{1-\delta^2}{1-t^2\delta^2}\,dt
```
decreases with $`s`$. At $`s=\log3`$ we have $`\delta^2=8/9`$. The first five positive terms of $`\sum_{j\ge1}\delta^{2j}/(2j(2j-1))`$ give $`I(\log3)>551/1000>(\log3)/2`$. Hence $`I(s)>(1/2+1/2000)s`$ throughout $`0<s\le\log3`$, using $`\log3<11/10`$.

Choose a signed monic unit multiple $`U`$ of $`P`$ by the binary lattice collision, and choose its irreducible factor $`H`$ of least positive logarithmic measure $`m`$. Its signed gcd $`G_1(H)`$ divides $`U`$. Binary word collisions modulo $`H`$ and this gcd coincide, so the binary entropy rate modulo the gcd is at most $`m`$. If $`s=m(G_1(H))\ge2m`$, the atom bound and monotonicity give entropy rate at least $`I(2m)>m`$, since $`2m\le\log3`$. This gives $`s<2m`$, so the only positive-measure factor is a single copy of $`H`$. Two signed polynomials present the gcd by the block-packing construction. Smyth gives reciprocity when $`M(H)`$ is below the plastic number. [Gcd presentation and lattice bound](recovering-small-mahler-factors-from-bounded-digit-relations.md). [Smyth's theorem](https://arxiv.org/abs/math/0701397).

## Several consecutive digits

For a positive integer $`L`$, let $`b_{L+1}(F)`$ be the exponential growth rate in natural logarithms for distinct residues modulo $`F`$ of words over $`\{0,1,\ldots,L\}`$. For any monic integral unit polynomial $`F`$ of logarithmic measure $`s>0`$, write $`a=e^{-s}`$ and
```math
 h^2=\pi a(1-a)/L,\qquad
 B_L=Lh/(1-a),\qquad
 X=B_L^2/2=\frac{\pi L}{2(e^s-1)} .
```
We use the Gaussian routing construction with $`L+1`$ shifts $`-Lh,(-L+2)h,\ldots,Lh`$ in the defect direction. On each coset $`x_j=z+2hj`$, a source can use the slots $`x_j-Lh,\ldots,x_j+Lh`$ in steps of $`2h`$. The argument gives, for each fixed $`S>0`$ and $`0<s\le S`$,
```math
 b_{L+1}(F)\ge s-\log(1+\varepsilon),\qquad
 \varepsilon\le C_S(1+h^{-1})e^{-X}.
```
Moreover the same lower bound at any $`s_0\le s`$, with $`s_0`$ in place of $`s`$ in all expressions on the right, holds for $`F`$. Indeed, the actual one-coordinate source density is at most $`e^{s-s_0}\phi_{\exp(-s_0)}`$. Routing it by the probabilities for $`s_0`$ enlarges the output bound by this factor. It cancels $`s-s_0`$ in the translate-volume estimate. [Stable companion and volume argument](feedback-signs-and-exponential-recovery-of-prescribed-factors.md#volume-of-reachable-word-translates).

We detail the capacity bound. Write $`\phi=\phi_1`$ for the standard Gaussian and $`\phi_a`$ for its compression to standard deviation $`a`$. For an interval of sources $`l,\ldots,n`$, the target slots run from $`x_l-Lh`$ to $`x_n+Lh`$. If all sources satisfy $`x_j\ge Lh`$, use the inward slots $`x_j-Lh`$, since
```math
 \log\!\frac{\phi_a(x)}{\phi(x-Lh)}
 =s-\frac{x^2}{2a^2}+\frac{(x-Lh)^2}{2}
 \le s-\frac{(Lh)^2}{2a^2}\le0\quad(x\ge Lh).
```
The last inequality follows from $`(Lh)^2/(2a^2)=\pi L(e^s-1)/2`$. The negative side follows by reflection. Every other interval meets $`[-Lh,Lh]`$ in a source or crosses it between consecutive sources. In the crossing case the spacing $`2h\le2Lh`$ ensures an actual source there as well. Its target sum therefore includes a slot within distance $`h`$ of zero, with density at least $`\phi(h)`$.

For central intervals first compare the whole lattices by Poisson summation. The absolute discrepancy is at most
```math
 D=\frac1h\sum_{k\ge1}(e^{-Xk^2}+e^{-Xk^2/a^2}).
```
For an excluded right tail starting at $`x`$, pair its sources $`x+2hj`$ with slots $`x+2hj+Lh`$ for $`j\ge0`$. As a function of $`y`$, $`\phi(y+Lh)-\phi_a(y)`$ is positive outside two roots and negative between them, by the quadratic log-density ratio. The larger root is at least $`aLh/(1-a)`$, where $`y/a=y+Lh`$. If the tail starts below the smaller root its sum is bounded above by the whole-lattice discrepancy, since all preceding terms are positive. Otherwise any positive terms occur beyond the larger root. Dropping negative terms bounds the tail above by
```math
 E=\phi(B_L)\left(1+\frac{1}{2h B_L}\right).
```
This follows by monotonicity and the Gaussian tail integral bound. Reflection handles the left tail. The absolute excess on any central interval is at most $`D+2\max(D,E)`$ as an upper bound on source mass minus capacity before scaling. Here $`h B_L=\pi a`$, $`h\le\sqrt{\pi/4}`$, and $`X`$ has a positive lower bound depending on $`S`$. Dividing by $`\phi(h)`$ proves the stated relative estimate.

These interval tests give a measurable routing with all $`L+1`$ choices. Put $`u_i=\phi_a(x_i)`$ and $`v_i=(1+\varepsilon)\phi(x_i-Lh)`$, so source $`i`$ may use slots $`i`$ through $`i+L`$. Let $`U_i=\sum_{j\le i}u_j`$ and
```math
 A_j=\inf_{i\le j}\left(U_i+\sum_{k=i+1}^j v_k\right).
```
The recursion $`A_j=\min(U_j,A_{j-1}+v_j)`$ shows $`0\le A_j-A_{j-1}\le v_j`$. The interval tests give $`U_{j-L}\le A_j\le U_j`$: for $`i<j-L`$ use the test on $`[i+1,j-L]`$, and otherwise the comparison is immediate. Match the mass of $`(U_{i-1},U_i]`$ to its intersections with the intervals $`(A_{j-1},A_j]`$. All positive intersections use $`i\le j\le i+L`$, and all source mass is assigned. The formulas are measurable in $`z`$. The stable companion and volume proof applies since affine rescaling of all digits leaves the number of word values unchanged.

## Height for an individually prescribed input

Let $`G_L(P)`$ be the monic gcd of all multiples of $`P`$ of height at most $`L`$. For $`m=m(P)\le\log\sqrt3`$ write $`s=m(G_L(P))`$. The binary atom estimate gives $`m(G_1(P))<2m`$ by monotonicity of $`I`$, and $`G_L(P)\mid G_1(P)`$. Thus $`m\le s<2m`$. The word growth over $`L+1`$ consecutive digits agrees modulo $`P`$ and the gcd, hence is at most $`m`$. The multilevel estimate thus gives absolute $`c,C>0`$ with
```math
       0\le s-m\le C\exp(-cL/m)\qquad(L\ge1).
```
Indeed $`X\gg L/m`$ in this range and $`h^{-1}\ll\sqrt{L/m}`$, so the prefactor is absorbed by decreasing the exponential constant. Since $`m\le\log\sqrt3<\log2`$, the binary lattice count gives a signed collision polynomial of degree at most $`C d\log(2d)`$. Any extra noncyclotomic gcd factor has at most this degree and logarithmic measure $`\gg(\log(2d))^{-3}`$ by Dobrowolski. Choose $`L=\lceil C'(1+m\log\log(3d))\rceil`$ for a sufficiently large absolute $`C'`$. The excess estimate excludes every extra factor. The finite block-packing construction realizes this gcd by two actual polynomials, one of height one. [Dobrowolski's theorem](https://doi.org/10.4064/aa-34-4-391-401). [Degree and block-packing bounds](recovering-small-mahler-factors-from-bounded-digit-relations.md).

## Separating all competing factors with one binary word pair

For the selected $`H`$ the signed pair can have maximum degree
```math
 O\!\left(\frac{d\log^5(2d)}{(\log\log(3d))^3}\right),
```
where $`d=\deg P`$. Let the initial unit signed multiple $`U`$ have degree $`d_0=O(d\log(2d))`$ and put $`e=\deg H`$, $`m=m(H)`$. The bound on $`d_0`$ follows by comparing $`2^N`$ with $`e^{N m(P)}(CN)^d`$ and using $`m(P)\le\log\sqrt3`$. For each noncyclotomic irreducible $`J\mid U/H`$, include $`J=H`$ when appropriate. There are at most $`d_0`$ distinct competitors.

Take an independent uniform binary word $`W`$ of length $`N`$, and let $`Y`$ denote its residue modulo $`H`$. Given $`Y`$, draw another word $`W'`$ independently and uniformly from the same fiber. For any fixed $`J`$, denote residues modulo $`HJ`$ by $`Z,Z'`$. Since $`Y`$ is determined by $`Z`$, one has
```math
 \Pr(Z=Z')=
 \sum_y\frac{\sum_{z\mapsto y}\Pr(Z=z)^2}{\Pr(Y=y)}
 \le |\mathop{\mathrm{supp}}Y|\max_z\Pr(Z=z).
```
The sum runs over the support of $`Y`$. As $`m(HJ)\ge2m`$, every atom is at most $`\exp(-(1+1/1000)Nm)`$ by the binary bound, even for $`J=H`$. The lattice estimate gives $`|\mathop{\mathrm{supp}}Y|\le e^{Nm}(CN)^e`$ for $`N\ge e`$. Thus the same pair of words avoids all competitors with positive probability when $`d_0(CN)^e e^{-Nm/1000}<1`$. One can take $`N=O(d_0\log(2d_0)/m)`$, since Dobrowolski gives $`1/m\ll(\log(2e)/\log\log(3e))^3`$. The signed difference $`W-W'`$ is divisible by $`H`$ and by none of the competing products $`HJ`$. Its gcd with $`U`$ therefore has precisely the asserted noncyclotomic part. If the competitor list is empty take the second polynomial equal to $`U`$. Substituting the bounds on $`d_0`$ and $`1/m`$ proves the degree estimate. [Finite-dimensional lattice count](recovering-small-mahler-factors-from-bounded-digit-relations.md#bounding-the-degree-needed-to-isolate-the-reciprocal-factor).

The finite checks cover the interval routing, the conditional collision inequality, and the margin at $`s=\log3`$. [Exact rational checks](verify_feedback_word_bounds.py).

## Simultaneous power substitutions and units on the same rational line

For $`0<m(P)\le\log\sqrt3`$ the selected factor $`H`$ can additionally be required to satisfy all of the following. Its root $`\alpha`$ generates the same field $`K`$ as every positive power of $`\alpha`$. Its class is primitive in the unit group of $`K`$ modulo roots of unity. For every $`k\ge1`$, the polynomial $`H(X^k)`$ is irreducible and is the only noncyclotomic factor, simple, in a signed gcd. The positive logarithmic measures of **all** algebraic numbers $`y`$ with $`y^a=\zeta\alpha^b`$ for nonzero integers $`a,b`$ and a root of unity $`\zeta`$ are exactly the positive integer multiples of $`m(H)`$.

To enforce these properties together, allow three types of descent. If some distinct conjugates have a root-of-unity ratio, partition them by this equivalence and replace the root by the product of the members of its class. Products from distinct classes have nontorsion ratio: for class size $`r`$ the product is its representative to power $`r`$ times a root of unity, and all classes have the same size by transitivity. Thus the new distinct conjugates are the class products, its degree falls strictly, its logarithmic measure stays the same and every power of the new root generates its field.

Once every power of the current root generates its field $`K`$, if its class is divisible by a prime $`p`$ in $`\mathcal O_K^\times/\mu(K)`$, write the root as $`\zeta\beta^p`$ in $`K`$. Taking a power that kills $`\zeta`$ proves $`\mathbb Q(\beta)=K`$. The logarithmic measure falls by the factor $`p`$. Finally, if the signed gcd has an extra noncyclotomic factor, replace the root by that factor's root. When the current measure is $`m`$, the atom bound above gives $`s=m(G_1)\le (2000/1001)m`$ since $`s<2m\le\log3`$. Thus the new measure is at most $`(999/1001)m`$ and its degree is at most $`Cd\log(2d)`$ in terms of the current degree $`d`$. Repeat. Between strict measure drops, torsion-class compression reduces degree. After $`j`$ strict drops the logarithm of the degree is $`O_P((j+1)^2)`$ by the degree recurrence, whereas the measure is at most $`(999/1001)^jm(P)`$. Dobrowolski excludes an infinite sequence of strict drops. This proves termination. The elementary norm proof gives irreducibility for every substitution and Bézout preserves the signed gcd on substituting. [Norm induction and the signed presentation](binary-entropy-at-small-mahler-measure.md#forcing-even-degree-and-keeping-the-signed-presentation).

For the last assertion write $`y^a=\zeta\alpha^b`$ with $`a>0`$. The number $`y`$ is an algebraic unit. A power killing $`\zeta`$ shows $`K\subseteq E=\mathbb Q(y)`$. Write $`r=[E:K]`$. In the free abelian group of units of $`K`$ modulo torsion, the norm of this identity gives $`a[N_{E/K}y]=br[\alpha]`$. Here $`\zeta\in E`$ by the identity, and its norm is torsion. Primitivity implies $`a\mid br`$. Since absolute logarithmic height is invariant under torsion and scales under powering,
```math
 \log M(y)=[E:\mathbb Q]\,\mathrm h(y)
          =\frac{r|b|}{a}\,m(H).
```
Every positive integer multiple is attained by an ordinary positive power of $`\alpha`$, which keeps full field degree. This calculation distinguishes additional small factors on other unit lines from factors on the chosen line. It supplies no lower bound uniform over the lines.
