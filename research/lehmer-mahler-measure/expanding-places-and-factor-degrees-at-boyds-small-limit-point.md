# Expanding places and factor degrees at Boyd's small limit point

Let $`B(X,Y)=(1+X)(1+XY^2)+(1+X+X^2)Y`$ and $`P_n(X)=B(X,X^n)`$. Write $`m(B)=\log M(B)`$ for its logarithmic measure in two variables. Boyd and Mossinghoff computed $`M(B)=1.255433866\ldots`$. Take **any** monic noncyclotomic irreducible factor $`f_n`$ of $`P_n`$ and put $`d_n=\deg f_n`$. Such factors exist for all sufficiently large $`n`$. Uniformly over their choice,
```math
 \frac{(2n+1)\log M(f_n)}{d_n}\longrightarrow m(B),\qquad
 \frac{r(f_n)}{d_n}\longrightarrow
       \frac1{2\pi}\arcsin\!\left(\frac{\sqrt2-1}{2}\right)>0 .
```
Here $`r`$ counts real expanding roots and conjugate pairs of nonreal expanding roots. Each $`f_n`$ eventually has $`1<M(f_n)<1.256`$. Its logarithmic measure requires **exactly $`r(f_n)`$ simultaneous hyperbolic factors** even in rational linear combinations of individual arithmetic factor lengths. The slit estimate gives growth proportional to $`n`$. Thus infinitely many distinct irreducible measures below $`1.256`$ cannot all be realized with a fixed number of expanding places. The same holds below every ceiling strictly greater than $`M(B)`$. [Boyd and Mossinghoff, *Small Limit Points of Mahler's Measure*](https://doi.org/10.1080/10586458.2005.10128936). [Exact geometric factor count](the-exact-number-of-hyperbolic-factors-in-every-signature.md).

The first limit gives a concrete factorization criterion. A degree-independent Lehmer gap for all noncyclotomic factors in this explicit family is equivalent to a constant $`c>0`$ such that $`d_n\ge cn`$ for every such factor at sufficiently large $`n`$. A sequence of these factors of degree $`o(n)`$ would disprove the full Lehmer conjecture. The unmodified house estimate gives $`d_n\gg n/\log n`$. The slit argument gives a linear lower bound, and the last section sharpens its limiting degree fraction to strictly more than one seventh. [Proof of the linear bound](a-uniform-mahler-gap-for-boyds-primitive-specializations.md).

## The two arcs for the specialized roots

For a nonzero root $`z`$ use any consistent square root and set $`w=z^n\sqrt z`$. The root equation gives
```math
 w+w^{-1}=-Q(z),\qquad Q(z)=\frac{1+z+z^2}{\sqrt z(1+z)} .
```
The point $`-1`$ is never a root since $`P_n(-1)=(-1)^n`$. For sufficiently large $`n`$ the seven exponents are distinct, $`P_n`$ is monic reciprocal with coefficients zero or one, and its roots have modulus at most two by the geometric series bound. For $`R=|z|>1`$ we have $`R^{n+1/2}\le1+|Q(z)|\le1+7/(R-1)`$. Splitting at $`R=1+1/n`$ proves $`|\log|z||=O(\log n/n)`$ by reciprocity. All roots converge uniformly toward the unit circle in radial distance. The house bound of Dimitrov applied to each noncyclotomic factor, or its reversal, gives $`d_n\gg n/\log n`$. The Boyd–Lawton limit $`M(P_n)\to M(B)`$ and multiplicativity give existence and the upper measure ceiling. Smyth's theorem makes every noncyclotomic factor reciprocal for large $`n`$. [Dimitrov's house bound](https://arxiv.org/abs/1912.12545). [Boyd–Lawton convergence](https://arxiv.org/abs/2203.12259). [Smyth's bound](https://doi.org/10.1112/blms/3.2.169).

For $`-\pi<\theta<\pi`$, put $`u=2\cos(\theta/2)`$. On the unit circle $`Q(e^{i\theta})=u-1/u`$. On a closed subarc with $`|u-1/u|<2`$ the two local branches solving $`w+w^{-1}=-Q(z)`$ are simple, analytic and of modulus one on the arc. In a sufficiently small neighborhood their radial log-moduli have bounded derivatives. Consequently at any specialized root in this sector close to the circle,
```math
       (n+1/2)|\log|z||=|\log|w||\le C|\log|z|| .
```
Thus every such root is exactly on the circle for large $`n`$. On a closed subarc with $`|u-1/u|>2`$ a root on the circle is impossible. The latter region has normalized angular length $`\delta=(2/\pi)\arcsin((\sqrt2-1)/2)`$. Both arcs have positive length.

Every large-order primitive root of unity has conjugates in the second arc, by equidistribution of primitive roots as their orders tend to infinity. Thus only finitely many cyclotomic polynomials can occur among all $`P_n`$. Each occurs with multiplicity at most six for large $`n`$. A root of a polynomial with seven terms cannot annihilate its first seven Euler derivatives of orders zero through six, since their coefficient matrix is Vandermonde on distinct exponents. The total cyclotomic degree is bounded.

For $`P_n`$ the cyclotomic part is explicit. Each of the following factors occurs once exactly in the stated residue classes, and no other cyclotomic factor occurs.

| Factor | Condition |
| --- | --- |
| $`\Phi_7`$ | $`n\equiv 2,4 \pmod 7`$ |
| $`\Phi_{12}`$ | $`n\equiv 4,7 \pmod {12}`$ |
| $`\Phi_{30}`$ | $`n\equiv 11,18 \pmod {30}`$ |

Indeed there is a primitive $`m`$th root whose argument is within $`4\pi/m`$ of $`\pi`$. For odd $`m`$ use exponent $`(m-1)/2`$, for $`4\mid m`$ use $`m/2-1`$, and for $`m\equiv2\pmod4`$ use $`m/2-2`$. At $`m\ge31`$ this yields $`u\le4\pi/m<\sqrt2-1`$, in the forbidden arc for a unit-circle root. For $`m\le30`$ one reduces $`B(\zeta,\zeta^k)`$ modulo $`\Phi_m`$ for $`0\le k<m`$. At each of the six surviving pairs the residue of $`-\zeta B_X/(\zeta^k B_Y)`$ is well-defined and nonrational. A multiple root would equate it to the integer $`n`$ by differentiating $`B(T,T^n)`$. [Exact cyclotomic and multiplicity calculation](verify_boyd_cyclotomic_factors.gp).

This isolates a sharper finite test. For sufficiently large $`n`$, any splitting of the remaining part into at least two nonconstant factors, counted with multiplicity, would yield an individual measure under $`\sqrt{1.256}<1.121`$, below Lehmer's degree-ten example. Exact rational irreducibility tests after these divisions for $`3\le n\le256`$ found 253 nonconstant remaining polynomials, each irreducible. Irreducibility of the noncyclotomic part for all sufficiently large indices remains open.

## Each irreducible factor and each oriented block sees both arcs

The factors are eventually reduced, in the sense that distinct conjugates have nontorsion ratio. In fact distinct nontorsion roots of $`P_n`$ cannot be root-of-unity multiples for large $`n`$. The curve $`B=0`$ is absolutely irreducible. Its discriminant as a quadratic in $`Y`$ is $`X^4-2X^3-5X^2-2X+1`$, a monic real polynomial which is negative at one. A polynomial square over $`\mathbb C(X)`$ would be the square of a monic real polynomial. The three coefficients of $`B`$ in $`Y`$ have no common factor, proving the assertion. Its stabilizer under torus translations is trivial, since comparing the coefficients at $`1,X,Y`$ of two proportional translates determines both coordinates.

If $`z`$ and $`\zeta z`$ were both roots with $`\zeta\ne1`$ a root of unity, then $`(z,z^n)`$ would lie on $`B=0`$ and its distinct translate by $`(\zeta,\zeta^n)`$ or its inverse. Bézout's theorem bounds the number of geometric intersection points by sixteen. Taking the orbit over $`\mathbb Q(\zeta)`$ gives $`[\mathbb Q(\zeta,z):\mathbb Q(\zeta)]\le16`$. Amoroso and Zannier's relative height theorem gives a fixed positive lower bound for the absolute height of any such nontorsion $`z`$, since $`\mathbb Q(\zeta)`$ is abelian over $`\mathbb Q`$. The uniform house bound makes this impossible. [Amoroso and Zannier, Theorem 1.1](https://www.numdam.org/item/ASNSP_2000_4_29_3_711_0/).

The conjugates of a root of $`f_n`$ become angularly equidistributed. We need the same conclusion inside **every oriented block** in the block-constant sign action. The individual halves each contain $`b`$ roots, and their $`2t`$ signed translates partition the roots of $`f_n`$. The block theorem gives $`t\ll(\log(3d_n))^{212}`$ and $`d_n=2tb`$, so $`t\log b/b\to0`$. For one half $`A`$ its monic factor has algebraic integer coefficients and nonzero discriminant $`\Delta_A`$. The product of the discriminants over all halves is a nonzero rational integer by Galois invariance. Hadamard on the Vandermonde rows gives
```math
    |\Delta_A|\le b^b\prod_{z\in A}\max(1,|z|)^{2b-2},\qquad
    \frac{\log|\Delta_A|}{b^2}
      \ge-\frac{(2t-1)b\log b+(2b-2)\log M(f_n)}{b^2}= -o(1).
```
The second inequality uses the upper bound on every other half and their disjointness. For all the roots of $`f_n`$ together the ordinary integral discriminant directly gives the lower bound zero.

Along any sequence of such sets whose sizes grow, their counting probability measures have subsequential limits on the circle by radial concentration. Truncating $`\log|z-z'|`$ below at $`-T`$ bounds the energy of the distinct pairs from above. Including the diagonal changes the truncated average by at most $`O(T/b)`$. Passage to the limit followed by $`T\to\infty`$ shows that every limit has logarithmic pair integral at least zero. On the unit circle zero is the maximum, uniquely attained by normalized arclength. This proves angular equidistribution, uniformly over which factor and which half was selected. [Logarithmic energy and the equilibrium measure of the disk](https://pages.cs.wisc.edu/~deboor/sat/papers/14/14.pdf#page=9).

Since the arc endpoints and $`-1`$ have zero angular measure, a proportion $`\delta+o(1)`$ of all the roots of $`f_n`$ have non-unit modulus. The proportion of real roots tends to zero. Reciprocity divides the noncompact embeddings equally between expansion and contraction, and conjugation pairs the nonreal embeddings. This proves $`r(f_n)/d_n\to\delta/4`$. In the block-constant action every half contains both unit-circle and off-circle roots, so the signed exterior vector has nonconstant coordinates on each block. Its projection onto the irreducible blockwise sum-zero space survives in $`W(M(f_n))`$, since that space occurs once and injects into the module of a reduced root. This constituent is faithful: an element fixing every coordinate difference in each block fixes every index and its sign. In the independent-sign action the full signed space is already irreducible and faithful. Thus the normal closures of a root and its measure agree in both cases. The exact geometric theorem applies to each factor with this $`r(f_n)`$. Since these counts tend uniformly to infinity, the individual measures cannot range through a finite set.

## The share of the measure carried by one factor

For $`w+w^{-1}=v`$ define $`G(v)=|\log|w||`$. This is independent of the chosen root and continuous, with $`G(v)-\log|v|\to0`$ as $`|v|\to\infty`$. It is also even. Consequently the function
```math
            H(z)=G(-Q(z))+\log|1+z|
```
is single-valued on an annulus around the unit circle and extends continuously at $`-1`$. Indeed the pole cancels, since $`|Q(z)(1+z)|=|(1+z+z^2)/\sqrt z|\to1`$. On every specialized root $`G(-Q(z))=(n+1/2)|\log|z||`$. The factor $`f_n`$ has $`|f_n(-1)|=1`$ because it divides $`P_n`$ over the integers. Its roots are units, so their total absolute log-modulus equals twice their logarithmic Mahler measure. Hence the following is an exact identity without a singular test function:
```math
       \frac{(2n+1)\log M(f_n)}{d_n}
                =\frac1{d_n}\sum_{f_n(z)=0} H(z).
```
Equidistribution now gives convergence to the circle average of $`H`$. For fixed $`X=e^{i\theta}`$ the leading coefficient of $`B(X,Y)`$ as a polynomial in $`Y`$ has modulus $`|1+X|`$, and its two roots have reciprocal moduli. Jensen's formula in $`Y`$ identifies the circle average with $`m(B)`$. This proves the first limit and the factor-degree criterion, since $`m(B)>0`$.

For the numerical threshold an exact bound suffices. For $`\theta\in(-\pi,\pi)`$ the integrand $`G(-Q)`$ is positive precisely when $`|u-1/u|>2`$, and the mean of $`\log|1+X|`$ vanishes. For $`v\ge0`$ the arclength proportion with $`G(-Q)>v`$ is
```math
 \frac{2}{\pi}\arcsin\!\left(\frac{1}{2(\cosh v+\sqrt{1+\cosh^2 v})}\right).
```
This follows by solving $`1/u-u>2\cosh v`$ and substituting $`u=2\cos(\theta/2)`$. Integrating this decreasing function gives $`m(B)`$. Upper rectangles through twelve and an exponential tail bound certify $`m(B)<\log(157/125)`$ in rational arithmetic. [Exact certificate for the integral](verify_boyd_curve_measure.py).

## A uniform lower bound away from the three edge directions

Consider all primitive substitutions $`B(T^a,T^b)`$ with coprime integers $`a,b`$. After removing a Laurent monomial, the exponent set is determined by $`0,\pm a,\pm b,\pm(a+b)`$. Excluding the finitely many primitive directions with one of these three linear forms zero, the three positive absolute values can be ordered as $`u,v,u+v`$ with $`1\le u\le v`$. The normalized polynomial $`F`$ is monic reciprocal of degree $`L=2(u+v)`$ and coefficient sum seven. For every noncyclotomic irreducible factor $`f`$ of degree $`d>304`$,
```math
       \log M(f)\ \ge
       \ \frac{\log(19/7)\log 2}{304\,\log(10v/u)} .
```
In particular whenever $`u/v`$ stays bounded below there is a uniform Mahler gap for **all** noncyclotomic irreducible factors of these Boyd specializations. The remaining bounded degrees have a gap by the coefficient bound. This result concerns any direction, including sequences converging to an irrational slope. The earlier sequence with $`(a,b)=(1,n)`$ has $`u/v=1/n`$.

For a root $`x`$ of $`f`$ put $`(X,Y)=(x^a,x^b)`$. The curves $`B(X,Y)=0`$ and $`B(X^{19},Y^{19})=0`$ have no common component. The first is absolutely irreducible, and at $`X=1`$ its two $`Y`$ values are the inverse roots of $`2Y^2+3Y+2`$. Neither is torsion, since its reciprocal trace $`-3/2`$ is not an algebraic integer. Its nineteenth power cannot be either root. Bézout bounds the number of common points by $`4\cdot76=304`$. Since the exponents are coprime, $`\mathbb Q(X,Y)=\mathbb Q(x)`$. Thus $`F(x^{19})`$ is nonzero for $`d>304`$. Frobenius and $`F(x)=0`$ put this algebraic integer in $`19\mathcal O_{\mathbb Q(x)}`$. For each embedding we have $`|F((\sigma x)^{19})|\le7\max(1,|\sigma x|)^{19L}`$. Taking norms gives
```math
            \log M(f)\ \ge\ \frac{d}{19L}\log(19/7).
```

For any exterior root of modulus $`R`$, the gaps below the top two exponents are controlled by $`u`$ and $`v`$. More precisely the top is $`L`$, the second is $`L-u`$, and each of the other five monomials has exponent at most $`L-v`$, counted with multiplicity. The triangle inequality gives $`R^v(1-R^{-u})\le5`$. Set $`s=v\log R`$. If $`u\log R\ge1`$, then $`e^s\le5/(1-e^{-1})<10`$. Otherwise $`1-R^{-u}\ge u\log R/2`$, so $`se^s\le10v/u`$. Both cases give $`s\le\log(10v/u)`$. By Dimitrov there is a conjugate with $`\log R\ge(\log2)/(4d)`$, since $`f`$ is a noncyclotomic monic unit polynomial (apply his disk form to its normalized reversal). Hence $`d\ge v\log2/(4\log(10v/u))`$. Insert this estimate and $`L\le4v`$ into the norm inequality to get the stated gap. A related comparison between slopes, houses and factor degrees occurs for Dehn-filling polynomials. [Garoufalidis and Jeon, Sections 2–4](https://doi.org/10.1112/blms.13059).

## The same criterion for every primitive specialization

In fact the factor-degree criterion extends to the **whole** family $`B(T^a,T^b)`$. The uniform gap for its noncyclotomic irreducible factors holds if and only if every sufficiently large specialization has $`d\ge cv`$ for all those factors, with one constant $`c>0`$. A failure must have $`v/u\to\infty`$. In every sequence with $`v/u\to\infty`$, uniformly for every choice of factor, one has
```math
        \frac{(2v+u)\log M(f)}{d}\ \longrightarrow\ m(B),\qquad
        \frac{r(f)}d\ \longrightarrow\ \delta/4 .
```
Every such factor eventually requires exactly $`r(f)`$ hyperbolic factors.

Indeed the normalized polynomial agrees with the normalization of $`B(T^u,T^v)`$ by the displayed symmetry of its exponent set. For $`z=x^u`$ and $`w=x^v\sqrt z`$ the same equation $`w+w^{-1}=-Q(z)`$ holds. The house estimate gives $`\max_\sigma |\log|\sigma z||\le (u/v)\log(10v/u)\to0`$ using reciprocity of the full polynomial. All large factorizations in these unbalanced directions have total measure tending to $`M(B)`$ by Boyd–Lawton, as the shortest nontrivial integral relation between $`u,v`$ tends to infinity in maximum norm. Thus Smyth gives reciprocity of each noncyclotomic factor. The absolute height of $`z`$ tends to zero, while $`z`$ is nontorsion, so its degree tends to infinity by bounded-degree finiteness. Its conjugates equidistribute by the same integral discriminant argument. Repetition across the embeddings of $`\mathbb Q(x)`$ is uniform.

Moreover $`1+z`$ is a unit: modulo any prime dividing it the equation $`B(z,x^v)=0`$ reduces to $`x^v=0`$, impossible for the unit $`x`$. Thus in the continuous-function identity one has exactly $`(2v+u)\log M(f)/d`$ equal to the average of $`H(z)`$ over these embeddings. On a compact subarc of the unit-modulus band, the radial derivative argument now has the coefficient $`v/u+1/2`$ tending to infinity, and applies without choosing compatible arguments for fractional powers. Every real $`x`$ has real $`z`$, a proportion tending to zero. These facts give both limits.

The translated-curve argument gives reducedness as before. For two roots differing by $`\zeta`$, the translating pair is now $`(\zeta^u,\zeta^v)`$, nontrivial by coprimality, and $`(x^u,x^v)`$ generates $`\mathbb Q(x)`$. Thus distinct nontorsion roots retain distinct $`u`$th powers. In the block-constant action consider the discriminants of the $`u`$th powers in each half. Their product is a nonzero rational integer. Choose **one** half with absolute discriminant at least one. Its $`b`$ distinct powered points approach the circle uniformly, and the pair integral argument gives equidistribution in this half as $`b\to\infty`$. It contains a powered point in each of the compact and noncompact arcs, which forces both types among the original roots in that half. One such half already puts the faithful sum-zero constituent in the module of the measure. The independent-sign case is immediate. This proves the geometric assertion for all the indicated slopes.

Finally, if $`d/v`$ tends to zero, the house bound and Dimitrov force $`v/u\to\infty`$, so the first limit makes $`M(f)\to1`$. Conversely $`M(f)\to1`$ forces $`d\to\infty`$ by bounded-degree finiteness, and then $`d/v\to0`$ by the nineteenth-power norm inequality. This establishes the stated equivalence for the whole family.

A repeated root also has uniformly bounded degree, in every primitive direction. At its torus point the two equations are $`B=0`$ and $`aXB_X+bYB_Y=0`$. The latter polynomial is nonzero of degree at most four. It has zero constant coefficient and cannot be a scalar multiple of the absolutely irreducible $`B`$. Bézout and coprimality thus give degree at most sixteen for the root. The house estimate and Dimitrov exclude such a noncyclotomic factor for sufficiently large $`v`$. In the family $`P_n`$, two distinct indices cannot share any nontorsion root at all: at fixed $`X=x`$ the two possible values of $`Y`$ have product $`1/x`$. If $`x^n`$ and $`x^{n'}`$ are both roots in $`Y`$, their equality forces $`x^{n-n'}=1`$ and their inequality forces $`x^{n+n'+1}=1`$.

## Arbitrary power substitutions

Let $`x`$ be a nontorsion root of $`F(T^h)`$ for any $`h\ge1`$ and put $`D=[\mathbb Q(x):\mathbb Q]`$. For every nondegenerate primitive direction,
```math
 D\ge hv/35,\qquad \log M(x)\ge\log(19/7)/2660.
```
In particular there are at most $`140`$ noncyclotomic irreducible factors counted with multiplicity. The measure bound holds also for the degenerate directions. [Conformal slit estimate for the primitive sections](a-uniform-mahler-gap-for-boyds-primitive-specializations.md).

Put $`\alpha=x^h`$. A primitive section has no pair of nontorsion roots $`\alpha,-\alpha`$, as shown in the slit estimate. If $`x`$ and $`-x`$ are conjugate, then $`h`$ is even. Replacing $`(x,h)`$ by $`(x^2,h/2)`$ halves both the degree and the exponent and preserves the measure, since the two opposite roots above every square have identical modulus. Repeat until the conjugate squares are distinct. The slit proof now applies with parameters $`hu,hv`$. The curve equation, the house bound, and the count of slits depend only on these exponents. Coprimality was used to rule out conjugate opposites, which the descent has already done. This gives $`D\ge hv/35`$, and doubling back gives the same inequality at the original degree. The total degree $`2h(u+v)\le4hv`$ gives the factor count.

For $`[\mathbb Q(\alpha):\mathbb Q]>304`$ we have $`F(\alpha^{19})\ne0`$ by the primitive intersection calculation. Its absolute value at each embedding of $`\mathbb Q(x)`$ is at most $`7\max(1,|\sigma x|)^{19hL}`$, and it belongs to $`19\mathcal O_{\mathbb Q(x)}`$. The norm inequality gives $`\log M(x)\ge D\log(19/7)/(19hL)`$. In the remaining degrees let $`e=[\mathbb Q(x):\mathbb Q(\alpha)]`$ and $`b=N_{\mathbb Q(x)/\mathbb Q(\alpha)}x`$. This unit satisfies $`b^h=\alpha^e`$. For absolute logarithmic height $`\mathrm h`$, we obtain $`[\mathbb Q(\alpha):\mathbb Q]\mathrm h(b)=\log M(x)`$. Thus $`\log M(x)\ge\log M(b)`$. The unit $`b`$ is nontorsion and has degree at most $`304`$, so Dimitrov gives $`\log M(b)\ge(\log2)/1216>\log(19/7)/2660`$. For a degenerate primitive direction the normalized polynomial is $`2T^2+3T+2`$. All its roots and their radicals lie on the unit circle and are nontorsion, since their reciprocal trace before extraction is $`-3/2`$. Every irreducible factor after substitution therefore has leading coefficient of absolute value at least two by Kronecker's theorem. [Dimitrov's house bound](https://arxiv.org/abs/1912.12545).

### The limiting degree fraction

As $`v/u\to\infty`$, every such factor, uniformly in $`h`$, satisfies
```math
 \liminf\frac{D}{hv}>\frac17,\qquad \liminf M(x)>M(B)^{1/14}.
```
Consequently there are at most thirteen noncyclotomic factors, counted with multiplicity, for every sufficiently unbalanced primitive direction and all its power substitutions.

After removing conjugate opposites, put $`m=hu`$ and $`V=hv`$. For a conjugate $`y`$ write $`z=y^m`$ and $`R=|y|`$. Uniformly $`|\log|z||\le(u/v)\log(10v/u)\to0`$. In the slit proof take the exponent $`\varepsilon=6/(V+6m)`$ on $`1-Z^{-m}`$. The endpoint expression $`|\Phi(y^j)|^{1/\varepsilon}=R^{jV/6}|z^j-1|`$ for $`j=2,4`$ is at most two when $`R\le1`$. For $`R>1`$ it is bounded by $`A(z)^{j/6}|z^j-1|`$ with $`A(z)=e^{G(-Q(z))}=R^{V+m/2}`$. For both $`j`$ this function extends continuously at $`z=-1`$ with value zero since $`A(z)|1+z|\to1`$. It suffices to bound its maximum on the circle.

On the arc with $`G=0`$ the bound is two. On the complementary arc put $`t=|1+z|<\sqrt2-1`$. The real trace equation yields $`A+A^{-1}=1/t-t`$, so $`A^{-1}\ge t`$ and $`A\le t^{-1}-2t`$. For $`j=2`$ we obtain $`A^{1/3}|z^2-1|\le 2t^{2/3}\le2`$. For $`j=4`$, the identity $`|z^4-1|=4t(1-t^2/2)\sqrt{1-t^2/4}`$ gives
```math
 (A^{2/3}|z^4-1|)^3\le64t(1-2t^2)^2(1-t^2/2)^3(1-t^2/4)^{3/2}.
```
The weighted arithmetic-geometric mean bounds the product following $`64t`$ by $`(1-47t^2/52)^{13/2}`$. The maximum of $`s(1-47s/52)^{13}`$ on $`[0,52/47]`$ occurs at $`s=26/329`$. The square of the displayed upper bound is therefore at most $`64^2(26/329)(13/14)^{13}<128`$, since $`832\cdot13^{13}<329\cdot14^{13}`$. Set
```math
 C=\max\!\left(2,\left(64^2(26/329)(13/14)^{13}\right)^{1/6}\right)<2^{7/6}.
```
Continuity and the uniform approach to the circle bound the endpoint expressions by $`C+o(1)`$. The capacity inequality yields
```math
 \frac{\log4}{2(D+m)}\le\frac{6\log(C+o(1))}{V+6m},
 \qquad \liminf\frac{D}{hv}\ge\frac{\log4}{12\log C}>\frac17.
```
The ratio in the lower limit is unchanged by the descent. Finally $`\mathrm h(x)=\mathrm h(\alpha)/h`$, so the primitive factor asymptotic gives $`h(2v+u)\log M(x)/D\to m(B)`$. This proves the lower limit on measures. The total degree ratio $`2h(u+v)/(hv)`$ tends to two. Fourteen factors would exceed it since the uniform limiting lower bound exceeds one seventh.
