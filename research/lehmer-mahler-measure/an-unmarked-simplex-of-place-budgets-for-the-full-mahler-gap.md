# How often a fixed total ellipse budget contains a noncompact integral trace

Let $`F`$ be any number field of degree $`n`$. Use one coordinate for each of its $`m=r_1+r_2`$ archimedean places, with weight $`d_v=1`$ at real places and $`d_v=2`$ at complex places. The underlying lattice is the image of $`\mathcal O_F`$ in $`\mathbb R^{r_1}\times\mathbb C^{r_2}`$. No unit or distinguished embedding is specified.

Let $`E_b`$ be the closed ellipse with foci $`\pm2`$ and semiaxes $`2\cosh b,2\sinh b`$ for $`b>0`$, and take $`E_0=[-2,2]`$. At real places intersect with the real line. Give the masses $`x_v=d_v b_v\ge0`$ a uniform distribution on the simplex $`\sum_v x_v=T`$. Count lattice points of $`K(b)=\prod_v E_{b_v}`$ outside $`K(0)`$. For a trace coordinate $`z`$ put
```math
 g(z)=\log\max\{|w|:w+w^{-1}=z\},\qquad
 h_F=\min_{y\in\mathcal O_F,\ \sigma(y)\notin K(0)}
                  \sum_v d_v g(\sigma_v y).
```
The minimum exists by lattice discreteness and compactness of the bounded sublevel sets. For instance the rational integer three is admissible. Fix $`T>0`$. In all sufficiently large degrees the probability of finding at least one such point is **exactly**
```math
          p_T(F)=\big(1-h_F/T\big)_+^{\,m-1},\qquad u_+=\max(u,0).       \tag{1}
```
There is an arithmetic reason that a union of point events has this simple volume: throughout a much larger window, the nonzero vectors of placewise escape widths are successive multiples of a single vector. This is uniform over fields and over signatures. The previous [fixed trace window](integral-splittings-of-a-salem-trace-and-the-number-of-relative-traces.md#counting-distinct-levels-for-the-full-lehmer-problem) starts with a marked power-reduced reciprocal unit. Here the field can have split lifts, nonprimitive lifts, or no noncompact point in the window.

In particular the full Lehmer conjecture is equivalent to the existence of $`\rho<1`$ such that $`p_{\log2}(F)\le\rho^{m-1}`$ in every sufficiently large degree. At the same fixed budget, the mean count for a uniformly translated lattice is already exponentially small in every signature. For fields normal over a base of bounded absolute degree, the minimum budget grows at the sharp square-root rate proved in the [normal-extension descent theorem](descent-of-native-trace-budgets-in-normal-extensions-and-towers.md). The required uniform bound at the actual ring of integers in general remains open. A finite version below replaces the ellipses and the continuous probability by polytopes and a count of ordinary integer compositions.

## The common unit line over an arbitrary field

For each $`y\in\mathcal O_F`$ choose a root $`\beta`$ of $`Z^2-yZ+1`$. It is a unit and $`g(\sigma_v y)`$ is the absolute log radius of either lift at $`v`$. Write $`G(y)=\sum_v d_v g(\sigma_v y)`$. Then
```math
                        G(y)=2n h(\beta)
```
for the absolute logarithmic Weil height. In a quadratic extension of $`F`$ each embedding gives an inverse pair. If the quadratic splits in $`F`$, the identity follows by summing the positive and negative logarithms of the unit over $`F`$. In either case the compact points are exactly the roots-of-unity traces.

Two such lifts have joint degree at most $`4n`$. If they are multiplicatively independent, Pontreau's explicit height-product bound gives
```math
             G(y_1)G(y_2)\ge
             \frac{(2\cdot10^{-21})^2 n}{\log^{26}(12n)}.             \tag{2}
```
Thus for a ceiling $`U`$ satisfying $`U^2`$ strictly less than the right side, any two noncompact lifts in the window $`G\le U`$ are dependent. This eventually includes every fixed $`U`$, and even $`U=o(\sqrt n/\log^{13}n)`$. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

If any noncompact point occurs, choose one lift $`\alpha`$. For any other such lift, after killing torsion there is an equality $`\beta^a=\alpha^c`$ with $`ac\ne0`$. Every automorphism over $`F`$ acts on either lift by fixing or inverting it. The signs agree in this equality since its value is nontorsion. The characters therefore have the same kernel. All lifts are in one field $`E=F(\alpha)`$ and either all split in $`F`$ or share the same quadratic extension. In the nonsplit case take the group of relative norm-one units of $`E/F`$, and in the split case take the unit group of $`F`$. Let $`w`$ denote the order of its torsion subgroup $`\mu`$. The saturation of the line of $`\alpha`$ in this finitely generated group has the form $`\mu\langle\eta\rangle`$.

Put $`a_v=d_v g(\sigma_v(\eta+\eta^{-1}))`$. The primitive trace belongs to $`\mathcal O_F`$ and occurs in the window since the original lift is a torsion twist of its nonzero power. Its mass is $`\sum_v a_v=h_F`$. Indeed any smaller positive mass would already be in the same window and have to be a positive integer multiple of this mass. At level $`l\ge1`$ with $`lh_F\le U`$, the placewise masses are exactly $`l a_v`$. There are precisely $`w`$ traces on that level, namely $`\zeta\eta^l+(\zeta\eta^l)^{-1}`$ for $`\zeta\in\mu`$. Equal traces give equal or inverse lifts, and inversion reverses a nonzero exponent.

## Exact simplex volumes and faces

For $`T\le U`$ the event of observing at least $`l`$ distinct positive levels in one box is $`x_v\ge l a_v`$ for every place. Translate the simplex by $`la`$. The remaining simplex has total mass $`T-lh_F`$, which proves (1) and gives the exact mean count outside the compact set:
```math
                   w\sum_{l\ge1}(1-lh_F/T)_+^{m-1}.                 \tag{3}
```
If the window is empty the probability and mean are zero. The formulas use $`m\ge2`$; for one place use the closed endpoint test directly.

Write $`k`$ for the number of positive coordinates of $`a`$. Choose uniformly a set of $`j`$ places, set all other radii to zero, and choose uniformly on that face. The probability of observing at least $`l`$ levels for $`j\ge2`$ is
```math
       \frac{\binom{m-k}{j-k}}{\binom mj}\,(1-lh_F/T)_+^{j-1}.
```
It vanishes for $`j\lt k`$. For $`j=1`$ replace the last factor by the indicator of $`lh_F\le T`$. The binomial factor counts exactly the faces containing the active places. In particular the same field can be very unlikely to give a point on a full-dimensional sample even when a sample restricted to its expanding places finds many levels.

For the Lehmer equivalence, a uniform gap $`\log M(\beta)\ge c>0`$ for nontorsion units gives $`G(y)\ge c`$, as $`[\mathbb Q(\beta):\mathbb Q]\le2n`$. Conversely a hypothetical sequence with $`M(\alpha)\to1`$ consists eventually of units and has unbounded degree by Northcott's finiteness theorem. Put $`F=\mathbb Q(\alpha+\alpha^{-1})`$. Its degree $`n`$ lies between half the degree of $`\alpha`$ and that degree. The native test point gives $`h_F\le2n h(\alpha)\le2\log M(\alpha)\to0`$. Equation (1) then has $`p_T(F)^{1/(m-1)}\to1`$ for each fixed $`T>0`$. This argument needs no reduction of the signature and no chosen presentation of the polynomial.

## A finite polyhedral test at total budget log two

The exponential rate in (1) can be recovered, uniformly to an error tending to zero, using only tests of lattice membership in real polytopes with algebraic coefficients. Take $`T=\log2`$, $`B=n^2`$ and draw uniformly from the weak integer compositions $`\sum k_v=B`$. Assign $`b_v=T k_v/(B d_v)`$. At real places take the exact interval. At complex places take the circumscribed polygons described below. Their product has $`O(n\log^2(2n))`$ facets. Let $`\widehat p(F)`$ be the fraction of these compositions giving a native lattice point outside $`K(0)`$. For large degree,
```math
       \left|\widehat p(F)^{1/(m-1)}
              -(1-h_F/T)_+\right|\ll\frac1{\log^2(2n)}+\frac1n.       \tag{4}
```
Consequently the same strict exponential-rate bound on this finite proportion is equivalent to the full Mahler gap. Each count for a specified field is a finite exact problem.

Here are the polygon and the rounding estimates. Put $`J=\lceil\log_2(2\pi n^3)\rceil`$, $`q=\lceil\log(2n)\rceil`$, $`\epsilon=4/q^2`$, and $`\delta=n^{-2}`$. On a quadrant of the unit disk take tangent lines at zero and at the dyadic angles $`(\pi/2)2^{-j}`$ for $`0\le j\le J`$, subdividing every interval between consecutive **positive** dyadic angles into $`q`$ equal subintervals. Reflect this system through both axes. Scale the circumscribed polygon by the ellipse semiaxes. The result $`P_b`$ satisfies
```math
                     E_b\subseteq P_b\subseteq E_{(1+\epsilon)b+\delta}.
```
At $`b=0`$ the affine image is the exact segment. For $`b>0`$, the intersection of two adjacent unit tangents is $`\sec h\,(\cos t,\sin t)`$ for their midpoint angle $`t`$ and half-gap $`h`$. Write $`A=\cosh((1+\epsilon)b+\delta)/\cosh b`$, $`C=\sinh((1+\epsilon)b+\delta)/\sinh b`$. It suffices to show
```math
          \sin^2 h\le(1-A^{-2})\cos^2 t+(1-C^{-2})\sin^2 t .
```
Here $`A\ge\cosh\delta`$ and $`C\ge1+\epsilon`$. For the first gap $`t=h\lt \delta/4`$ and the first term suffices. For every other gap $`h\le t/(2q)`$; hence $`\sin h/\sin t\le\pi/(4q)`$, which is absorbed by $`1-(1+\epsilon)^{-2}`$ for large $`q`$. All tangent directions are rational multiples of $`\pi`$. The ellipse semiaxes at the mesh values are algebraic because $`\exp b_v=2^{k_v/(Bd_v)}`$.

For mass requirements $`z_v\ge0`$ let $`C_0=\sum_v\lceil B z_v/T\rceil`$. The fraction of compositions satisfying all requirements is zero for $`C_0>B`$ and otherwise equals
```math
                      \frac{\binom{B-C_0+m-1}{m-1}}
                           {\binom{B+m-1}{m-1}} .
```
Its $`(m-1)`$th root differs from $`(1-\sum z_v/T)_+`$ by $`O(m/B)`$, uniformly. For $`C_0\le B`$ this follows by bounding each factor $`1-C_0/(B+i)`$, $`1\le i\le m-1`$; for $`C_0>B`$ use the rounding error of less than $`m`$. Apply the lower bound with $`z_v=a_v`$. Any polygon witness has true mass at most $`(1+\epsilon)T+n\delta`$ and hence belongs to the single line for that larger fixed ceiling. Its presence forces the weaker criteria $`z_v=(a_v-d_v\delta)_+/(1+\epsilon)`$ at every place. These have total at least $`(h_F-n\delta)_+/(1+\epsilon)`$. If the larger window is empty, both sides of (4) vanish. Otherwise these lower and upper comparisons prove (4).

## What volume alone predicts

For **every** budget allocation, translating the lattice uniformly modulo itself gives expected total number of points equal to $`\mathrm{vol}(K(b))/\mathrm{covol}(\mathcal O_F)`$. Even before averaging over the simplex this is at most $`(0.513+o(1))^n`$ at fixed $`T`$ across all signatures. Indeed the ordinary Minkowski covolume is $`2^{-r_2}\sqrt{|\Delta_F|}`$. At a real place the length is $`4\cosh b`$, and at a complex place the area is $`4\pi\cosh b\,\sinh b`$. Writing $`s=r_2`$, the product bound $`\cosh b\le e^b`$, $`\sinh b\le b e^b`$ and the arithmetic-geometric mean give
```math
 \frac{\mathrm{vol}(K(b))}{\mathrm{covol}(\mathcal O_F)}
 \le \frac{e^T4^n}{\sqrt{|\Delta_F|}}
           \left(\frac{\pi T}{4s}\right)^s .
```
The last factor is one for $`s=0`$. Odlyzko's unconditional discriminant estimate is $`\log|\Delta_F|\ge n\log(4\pi e^\gamma)+r_1-o(n)`$. Substitute $`r_1=n-2s`$. The remaining factor $`(e\pi T/(4s))^s`$ is bounded for fixed $`T`$, giving the exponential base $`4/\sqrt{4\pi e^{1+\gamma}}<0.513`$. Thus a sequence violating Lehmer would have a native hit probability of size $`\exp(-o(n))`$ in (1), while the mean on random translates is exponentially small on every allocation. A bound at the native position needs arithmetic information beyond this volume. [Odlyzko, discriminant survey, equation (2.5)](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.22/).

The [exact verifier](verify_native_trace_budget_sections.py) independently extracts the face volumes from integer composition counts, including complex weights and closed zero-dimensional faces. In the cubic trace field of discriminant 229, enumeration in its maximal order gives exactly two noncompact levels at budget $`\log2`$, both at the same place. The small quadratic controls include a field with two different lines at one budget, outside the degree range of (2).
