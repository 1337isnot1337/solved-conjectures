# Bounded Gaussian measures requiring unboundedly many expanding places

For $`k\ge1`$, put $`n=5^{2k}+1`$, $`m=n/2`$ and
```math
 F(X)=X^n+iX^{n-1}+5X^m-iX+1,\qquad
 P(X)=F(X)\overline F(X)=X^{2n}+X^{2n-2}+10X^{3m}+25X^n+10X^m+X^2+1 .
```
The polynomial $`P`$ is monic, irreducible and reciprocal. Its roots are nonreal and off the unit circle. Every root has norm one to every proper subfield of its root field, and the maximum modulus of the roots tends to one. Nevertheless its measure $`U=M(P)`$ has degree $`\binom{n}{m}`$ and satisfies $`9/4\le U<25`$.

Any nonzero integer polynomial of measure $`U`$, even a reducible one, has an irreducible factor with at least $`m`$ expanding archimedean places. The minimum is attained by $`P`$. The least number of real hyperbolic factors required to represent $`\log U`$ by rational linear combinations of individual arithmetic translation lengths is also exactly $`m`$, allowing different arithmetic products in the same expression. In particular proper norms and an absolute ceiling on the measure permit every complex place of the trace field to expand. The sequence converges to a constant greater than one computed below.

A final Gaussian family in this note gives the same proper-norm and full Galois-group conclusions at every ceiling strictly above an explicit algebraic limit of approximately 2.0810189966. Its exact minimum number of expanding places still tends to infinity.

## Irreducibility and the signed permutation group

Let $`E=\mathbb Q(i)`$. The reversal of $`F`$ is its coefficientwise conjugate $`\overline F`$. On writing $`X=e^{i\theta}`$, the function
```math
 e^{-im\theta}F(e^{i\theta})
   =5+2\cos(m\theta)-2\sin((m-1)\theta)
```
is real and at least one. Thus $`F`$ has no root on the unit circle. It has no Gaussian linear factor, since any Gaussian rational root of a monic integral polynomial with unit constant term is a Gaussian unit.

Consider the prime of $`E`$ above five for which $`i\equiv7\bmod25`$. Its residue field is $`\mathbb F_5`$. In that field,
```math
 F(X)=(X^{n-1}-2)(X-3)=(X-2)^{n-1}(X-3).
```
Here $`n\equiv6\bmod20`$ and $`m\equiv13\bmod20`$, since $`5^{2k}\equiv25\bmod40`$. Hence
```math
 F(2)\equiv 2^6+7\cdot2^5+5\cdot2^{13}-14+1
         \equiv10\pmod{25}.
```
Hensel factorization gives a linear local factor reducing to $`X-3`$ and a monic factor of degree $`n-1`$ reducing to $`(X-2)^{n-1}`$. At $`X=2`$ the first value is a unit, so the second has valuation one. Translation by 2 makes this second factor Eisenstein. The local Galois action therefore fixes one root and is transitive on the others. The global action is transitive since otherwise the remaining singleton would give a Gaussian linear factor. Its point stabilizer is transitive on the other roots, so it is doubly transitive.

At the inert Gaussian prime three, the residue field is $`\mathbb F_9`$. We have $`n\equiv2\bmod3`$ and $`m\equiv1\bmod3`$, giving $`F-XF'=1-X^n`$ in the residue field. A common root of $`F,F'`$ has $`X^m=\pm1`$. If $`X^m=-1`$, the equation $`F=0`$ reduces to $`i(X^{-1}-X)=0`$, forcing $`X=-1`$ since $`m`$ is odd. If $`X^m=1`$, it reduces to $`X^2+iX-1=(X-i)^2=0`$, incompatible with $`i^m\ne1`$. The second derivative at $`-1`$ is 2 modulo three, and $`F(-1)=-3`$. Hensel factorization thus separates a quadratic factor reducing to $`(X+1)^2`$ from a factor with separable reduction. The translated quadratic is Eisenstein. Its two roots are exchanged by inertia, while the other roots are unramified. The doubly transitive group contains a transposition and hence all transpositions. Over $`E`$ the splitting group is $`S_n`$.

The polynomials $`F,\overline F`$ are distinct irreducibles over $`E`$. Their union of root sets is transitive over $`\mathbb Q`$ because complex conjugation exchanges them. This proves irreducibility of $`P`$. Their difference is $`2i(X^{n-1}-X)`$, so a real root would be $`0`$ or $`\pm1`$, all excluded. Label the roots of $`F`$ by $`u_j`$. Those of $`\overline F`$ are the $`u_j^{-1}`$. The splitting field $`D`$ of $`P`$ contains $`E`$, since $`F(u_j)=0`$ expresses $`i`$ in terms of $`u_j`$ with nonzero denominator. The signed action above the two orientation halves is therefore
```math
             \mathrm{Gal}(D/\mathbb Q)=S_n\times\{+1,-1\},
 \qquad (\pi,\epsilon)(u_j)=u_{\pi(j)}^\epsilon .
```
Indeed the positive half already gives all ordinary permutations and there is an automorphism with negative sign.

## Proper subfields and expanding places

Fix $`u=u_1`$ and $`K=\mathbb Q(u)`$. Its subgroup is $`S_{n-1}\times\{+1\}`$. An overgroup projects onto either $`S_{n-1}`$ or $`S_n`$, since the point stabilizer is maximal. In the former case the only larger possibility is $`S_{n-1}\times\{\pm1\}`$. In the latter case an overgroup either contains the full central sign or is the graph of a homomorphism $`S_n\to\{\pm1\}`$ trivial on $`S_{n-1}`$. Such a homomorphism is trivial because the transpositions in $`S_{n-1}`$ generate $`S_n`$ by conjugation. The proper subfields are consequently $`E`$, $`L=\mathbb Q(u+u^{-1})`$ and $`\mathbb Q`$. The root has norm one to $`L`$ by inversion, and to $`E`$ by the constant coefficient and even degree of $`F`$. It generates $`K`$ after any nonzero power. A power in $`L`$ would equal its inverse, and a unit in $`E`$ would be torsion.

In the rational multiplicative group modulo torsion write $`[v]`$ for the vector of $`v`$. The homomorphism $`e_j\mapsto[u_j]`$ from $`\mathbb Q^n`$ has kernel exactly the constants. The product of all $`u_j`$ is one, and the standard sum-zero representation of $`S_n`$ is irreducible, with nonzero image since the roots are nontorsion. In particular, all $`2n`$ conjugate vectors $`\pm[u_j]`$ are distinct, so no two distinct roots of $`P`$ have torsion ratio. The action on the resulting standard module $`V`$, with central sign acting by negation, is faithful. A coordinate permutation cannot induce minus the identity in the sum-zero space for $`n\ge3`$, as seen from two differences with a common endpoint.

Complex conjugation acts as minus a product of $`m`$ disjoint transpositions. Its permutation has no fixed label since a fixed label would give $`\overline{u_j}=u_j^{-1}`$ and a unit-circle root. Let $`I`$ be the indices of the exterior members of $`F`$. Conjugation pairs them with inverses of the interior members, giving $`|I|=m`$. Thus $`P`$ has $`n`$ exterior roots in $`m`$ conjugate pairs, and every embedding of $`L`$ is nonreal. Its measure is the actual unit
```math
 U=\prod_{j\in I}u_j\prod_{j\notin I}u_j^{-1}
     =\prod_{j\in I}u_j^2 .
```
Its conjugates are precisely the products on all $`m`$-subsets. A change of sign takes a subset to its complement. Distinct subsets give distinct vectors in $`V`$ since their indicator difference is nonconstant. In particular $`\deg U=\binom{n}{m}`$, all the values in this family are distinct, and $`U^{-1}`$ is conjugate to $`U`$. The vectors of its conjugates span $`V`$, so faithfulness gives the equality of the normal closures of $`U`$ and $`u`$. Finally $`\dim V^c=m`$, since the negative eigenspace of the permutation of the $`m`$ transposed pairs consists of their independent coordinate differences.

## Minimum over all polynomial realizations

Let $`Q`$ be any integer polynomial of measure $`U`$. Discard powers of $`X`$, primitive factors of measure one, and the sign. Every remaining factor is the minimal polynomial of a unit. To verify this also for nonmonic inputs, take a primitive irreducible factor with positive leading coefficient $`a`$, nonzero constant coefficient $`a_0`$, degree $`d`$ and $`h`$ exterior roots. In a common normal field of degree $`N`$, the absolute norm of its measure is
```math
                      a^{N(1-h/d)}|a_0|^{Nh/d}.
```
This follows by transitivity on the roots in the signed exterior product defining the measure. All such norms are integers at least one, and their product, including the contribution of the integer content, is one. If $`h=0`$ or $`h=d`$ the factor's measure is itself a rational integer and must equal one. Otherwise $`a=|a_0|=1`$ follows.

The rational module spanned by the conjugates of $`U`$ is contained in the sum of the modules spanned by the conjugates of the roots of the remaining factors. Indeed the exterior product identity expresses the vector of the measure as a sum of root vectors with multiplicities. By semisimplicity at least one irreducible factor has a root $`v`$ for which $`W(v)`$ maps equivariantly onto $`V`$, working in the common normal field.

If this factor is reciprocal, every conjugate log-modulus of $`v`$ equals zero or equals a signed logarithm from an expanding place. Their rational span has dimension $`\dim W(v)^c`$, by applying $`1+c`$ to the unit vectors and taking the injective real logarithm on positive real units. Since $`\dim W(v)^c\ge m`$, this factor has at least $`m`$ expanding places. [Fixed spaces and logarithmic rank](expanding-places-and-rational-sums-of-arithmetic-geodesic-lengths.md#the-constituent-carrying-all-expanding-places).

If the factor is nonreciprocal, none of its roots lies on the unit circle, as an irreducible polynomial with a unit-circle root also has its inverse as a root. Choose an automorphism of the common normal field taking $`U`$ to $`1/U`$. For every unit factor $`f`$ we have $`|gM(f)|\ge1/M(f)`$. The latter is the product of all the contracting moduli, and $`g`$ selects a subset of all roots. Equality holds in the product across the factors, so it holds separately for each one. On the given nonreciprocal factor the selected exterior set must therefore map exactly to the contracting set. Its degree is twice its number of exterior roots.

The projection of $`[v]`$ into $`V`$ is nonzero, since the orbit of $`[v]`$ spans $`W(v)`$. Every nonzero vector orbit of $`S_n\times\{\pm1\}`$ on $`V`$ has at least $`2n`$ members. For coordinate multiplicities $`(n-1,1)`$ the permutation orbit and its negative are disjoint, supplying $`2n`$. For every other nonconstant pattern the multinomial coefficient is at least $`\binom n2\ge2n`$, since $`n\ge5`$. Thus $`v`$ has degree at least $`2n`$ and at least $`n`$ exterior roots. They make at least $`n/2=m`$ archimedean places. Together with $`P`$ this proves the asserted minimum for all polynomial realizations.

For the geometric statement, each individual factor length from an arithmetic product of at most $`s`$ real hyperbolic spaces lies in the rational span of logarithms of units whose conjugate log-moduli span at most $`s`$ dimensions. This follows by evaluating root-lattice characters, since at each noncompact real factor all logarithmic absolute values are rational multiples of its translation length, including the dimension-three and triality cases. A rational expression for $`\log U`$ in such lengths therefore puts $`V`$ in a sum of modules of units with at most $`s`$ fixed dimensions. Semisimplicity gives $`s\ge\dim V^c=m`$. Conversely the trace field $`L`$ has exactly $`m`$ complex places and no real place. A norm-one element from $`K/L`$ gives a quaternion realization with $`m`$ hyperbolic three-space factors whose individual lengths sum to $`\log U`$ after rescaling by a positive rational if necessary. Thus the geometric count is exact in every degree of this family. [Character argument for arithmetic products](the-exact-number-of-hyperbolic-factors-in-every-signature.md). [Quaternion realization](expanding-places-and-rational-sums-of-arithmetic-geodesic-lengths.md#individual-factor-lengths-and-the-converse-construction).

## Measure and house

The positive function $`e^{-im\theta}F(e^{i\theta})`$ on the unit circle has mean five and is nonconstant. Jensen's formula and strict concavity of the logarithm give $`M(F)<5`$, hence $`U=M(F)^2<25`$. For an exterior root of modulus $`R`$, the defining equation gives
```math
              5R^m\le R^{2m}+R^{2m-1}+R+1
                    \le 2R^{2m}+2R^m .
```
Thus $`R^m\ge3/2`$, giving $`M(F)\ge3/2`$ from its $`m`$ exterior roots. For the other direction write $`F(X)=X^{2m-1}(X+i)+5X^m-iX+1`$. It follows that $`R^{m-1}(R-1)\le7`$. With $`y=(m-1)\log R`$, we obtain $`ye^y\le7(m-1)`$ since $`R-1\ge\log R`$. Thus the house is $`1+O((\log n)/n)`$. The same bound holds for the conjugate polynomial by complex conjugation.

In fact the distinct values have the common limit
```math
 \lim_{k\to\infty} U
  =\exp\left(\frac2{2\pi}\int_0^{2\pi}
        \mathop{\mathrm{arcosh}}\!\left(\frac{5+2\cos t}{2}\right)\,dt\right)
  \simeq20.408780084576665 .
```
Integrate the continuous function $`\log(5+2\cos s-2\sin t)`$ along $`(s,t)=(m\theta,(m-1)\theta)`$. Its averages tend to its two-torus average. For any fixed trigonometric polynomial this follows by integration of its characters, since the shortest nonzero integer relation between the two frequencies has coefficient sum in absolute value $`2m-1`$. Uniform trigonometric approximation gives the claim for the logarithm. The inner average of $`\log(a-2\sin t)`$ for $`a>2`$ is $`\log((a+\sqrt{a^2-4})/2)`$ by the quadratic case of Jensen's formula. This proves the limit and places the unbounded number of required factors at an explicit finite accumulation point. A uniform gap at one remains open.

## A ceiling of thirteen with unit-circle conjugates

Replacing the central coefficient by three gives a related family
```math
 F_3(X)=X^n+iX^{n-1}+3X^m-iX+1,\qquad
 n=3^{4k}+1,\quad m=n/2,\quad P_3=F_3\overline{F_3}.
```
Here $`M(P_3)\le13`$ by the squared coefficient norm and Jensen's inequality. The signed group is again $`S_n\times\{\pm1\}`$, every proper norm is one, and the root field is unchanged upon taking powers. There are now both compact and noncompact trace places. If $`r_n`$ is the number of expanding places, then
```math
 \lim_{k\to\infty}\frac{r_n}{n}
 = \frac14+\frac{\arcsin(1/8)}{2\pi}.
```

For the group calculation, at the inert Gaussian prime three the reduction is $`(X-i)^{n-1}(X+i)`$ and $`F_3(i)=3i^m`$. The degree-$`n-1`$ local factor is Eisenstein after translation. None of the four Gaussian units is a zero, since $`F_3(1)=5`$, $`F_3(-1)=-1`$ and $`F_3(\pm i)=3(\pm i)^m`$. This gives double transitivity as before. At either prime over five we again have $`F_3-XF_3'=1-X^n`$ in the residue field. A repeated root with $`X^m=1`$ must satisfy $`X=\pm1`$, hence $`X=1`$. A repeated root with $`X^m=-1`$ would satisfy $`X^2+4iX-1=0`$. Its discriminant is $`3\bmod5`$, so the fifth power exchanges its two roots and their product is $`-1`$. Thus $`X^6=-1`$, giving order 4 or 12, incompatible with $`X^m=-1`$ for odd $`m`$. Finally $`F_3''(1)=2\bmod5`$ and $`F_3(1)=5`$, which gives the required transposition. The argument for the first family now gives the signed group, all proper norms and the distinct signed conjugate vectors. There are no real roots, by subtracting the conjugate polynomial as above.

For every exterior modulus $`R`$ we have $`R^{m-1}(R-1)\le5`$ by the same triangle inequality as before. The roots of $`F_3`$ are invariant under $`z\mapsto1/\bar z`$, so all their moduli tend uniformly to one. For fixed $`j\ge1`$ and $`m>j`$, Newton's identities give $`\sum_{F_3(z)=0}z^j=(-i)^j`$ from the leading coefficients. The normalized $`j`$-th Fourier moment of the arguments consequently tends to zero for each positive $`j`$, giving uniform angular distribution by trigonometric approximation.

On the circle the real function $`e^{-im\theta}F_3(e^{i\theta})`$ equals
```math
       3+2\mathop{\mathrm{Re}}\bigl(e^{im\theta}(1+i e^{-i\theta})\bigr).
```
Throughout the open arc $`\sin\theta<1/8`$ the amplitude $`2|1+i e^{-i\theta}|`$ is below three, so every root of $`F_3`$ with argument in that arc lies off the circle. Such roots pair by reciprocal conjugation at their common argument. This arc has angular proportion $`1/2+\arcsin(1/8)/\pi`$, giving the lower bound for the stated limit. On any closed interval of length $`d>0`$ inside the complementary open arc the amplitude exceeds three. There the phase $`m\theta+\arg(1+i e^{-i\theta})`$ traverses $`md/\pi+O(1)`$ successive multiples of $`\pi`$ as $`m\to\infty`$. The displayed function alternates in sign at those points, giving at least $`md/\pi-O(1)`$ distinct unit-circle roots. Exhausting the complementary arc by such intervals yields the matching upper bound on $`r_n/n`$.

Complex conjugation now acts by minus a permutation with $`r_n`$ transpositions and $`n-2r_n`$ fixed labels. Its fixed space on the standard module has dimension $`r_n`$. The vector of the exterior product has entries one on the exterior roots of $`F_3`$, minus one on the interior roots and zero elsewhere. Its orbit spans the standard module, so the two normal closures agree. Its degree is $`n!/((r_n!)^2(n-2r_n)!)`$. Permuting the three sets gives all such products, inversion just interchanges the two sets of size $`r_n`$, and distinct exponent vectors give distinct products. Hence the measures have unbounded degree. The geometric and all-polynomial lower bounds above apply with $`r_n`$ in place of $`m`$. Indeed a reciprocal source factor carrying the standard module has at least $`r_n`$ expanding places, and a nonreciprocal one has at least $`n/2\ge r_n`$ by the orbit-size argument. The reciprocal polynomial $`P_3`$ realizes the minimum.

In this second family the shortest integer relation between the two frequencies again tends to infinity. The Boyd–Lawton theorem applies to the fixed Laurent polynomial even in the presence of torus zeros. Its inner logarithmic average for $`a=3+2\cos t`$ equals zero for $`1\le a\le2`$ and equals $`\mathop{\mathrm{arcosh}}(a/2)`$ for $`a>2`$ by Jensen's formula. Consequently
```math
 \lim_{k\to\infty}M(P_3)
  =\exp\left(\frac{2}{\pi}\int_0^{2\pi/3}
      \mathop{\mathrm{arcosh}}\left(\frac{3+2\cos t}{2}\right)\,dt\right)
  \simeq 4.900929573291241 .
```
In particular every fixed ceiling strictly above this constant admits infinitely many distinct such measures of unbounded minimum geometric rank. [Lawton's theorem](https://doi.org/10.1016/0022-314X%2883%2990063-X).

## A Gaussian limit of 2.0810189966

A different choice of six Gaussian coefficients gives the same proper-norm and full Galois properties with a smaller explicit accumulation point. Put $`m=64^k`$, $`n=2m+1`$, $`k\ge1`$, and write
```math
 \begin{aligned}
 A(Y)&=Y^2+Y+i, & B(Y)&=1+Y-iY^2,
 \\ G(X,Y)&=XA(Y)+B(Y), & F(X)&=G(X,X^m).
 \end{aligned}
```
Then $`F`$ is conjugate reciprocal and $`P=F\overline F`$ is monic integral with $`M(P)\le6`$ by the squared coefficient norm. Use the roots of $`P(-X)`$ when specifying norms, so that the norm to $`E=\mathbb Q(i)`$ in odd relative degree is $`+1`$. This sign change preserves the measure and the fields. In this family
```math
 \lim_{k\to\infty}M(P)=M(A)^2
 =\frac{1+\sqrt{17}+2\sqrt{(\sqrt{17}+1)/2}}4
 \simeq2.081018996624536.
```
Indeed Lawton's theorem for the frequencies $`(1,m)`$ gives the two-variable measure of $`G`$ as the limit of $`M(F)`$. At $`|Y|=1`$, the values $`A(Y)`$ and $`B(Y)=Y^2\overline{A(Y)}`$ have equal modulus. Since $`G`$ is linear in $`X`$, its average logarithmic measure in that variable is exactly $`\log|A(Y)|`$. The quadratic formula gives the displayed value.

Here are the local certificates for $`\mathrm{Gal}(F/E)=S_n`$. At $`\pi=1+i`$ the reduction is $`(X+1)(X^2+X+1)^m`$. Pass locally to the unramified quadratic extension and take a primitive cube root $`\omega`$. As $`m\equiv1\bmod3`$, we have $`F(\omega)/\pi=i\omega-\omega^2`$, which reduces to one. The same applies at $`\omega^2`$. After splitting the three coprime residue factors by Hensel, the two degree-$`m`$ factors become Eisenstein after translation by their respective residue lifts. The unramified Frobenius interchanges their residue roots, so over the original local field the group has an orbit of size $`2m=n-1`$ and one fixed root. No Gaussian unit $`\xi`$ can be a root, since $`\xi^m=1`$ and $`F(\xi)=\xi(2+i)+(2-i)`$. This proves double transitivity.

At the inert prime seven compute in $`\mathbb F_{49}=\mathbb F_7(i)`$, with $`w=1+i`$. The exponents satisfy $`m\equiv1\bmod7`$ and $`m\equiv16\bmod48`$. Write $`H=XG_X+YG_Y`$ and $`J=XH_X+YH_Y`$. Direct polynomial multiplication gives the following monic resultant and tests, with $`R`$ denoting the monic normalization of $`\mathop{\mathrm{Res}}_Y(G,H)`$:
```math
 \begin{aligned}
 R(X)&=(X+1)(X+2w)(X+3w)(X+6w),
 \\ \mathop{\mathrm{gcd}}\big(R(X),G(X,X^{16}),H(X,X^{16})\big)&=X-5w,
 \\ J(5w,(5w)^{16})&=3i+5 .
 \end{aligned}
```
Every repeated root is nonzero and satisfies $`G(X,X^m)=H(X,X^m)=0`$. All four candidates from $`R`$ lie in $`\mathbb F_{49}^\times`$, so their $`m`$-th powers are their sixteenth powers. At the unique repeated root the nonzero value of $`J`$ shows that the multiplicity is exactly two, since $`(X\,d/dX)^2F=J(X,X^m)`$ in this residue field. Finally $`m\equiv64\bmod336`$ and $`F(5+5i)\equiv7+14i\bmod49`$. The latter is a calculation at exponent 64, since the units modulo 49 have exponent dividing $`7(49-1)=336`$. The local quadratic factor is therefore ramified and inertia supplies a transposition. This proves the group assertion.

The two irreducibles $`F,\bar F`$ are distinct. Their difference is a nonzero scalar multiple of $`X^{2m}-X`$, so a common real root could only be zero or one, and both are excluded. As in the first construction, the rational signed group is $`S_n\times\{\pm1\}`$ and the only proper subfields are $`E`$, the trace field, and $`\mathbb Q`$. The orientation product of the roots of $`-F(-X)`$ equals one. Thus all proper norms of each of these roots equal one.

For $`\lvert X\rvert=1`$, $`X\ne i`$, the equation $`G(X,Y)=0`$ with $`Y=e^{im\theta}`$, $`X=e^{i\theta}`$, becomes
```math
 2\cos(m\theta-\pi/4)
      =-e^{-i\pi/4}\frac{X+1}{X-i}.
```
The right side is real. Its absolute value exceeds two on the arc $`\cos\theta+4\sin\theta>3`$, where there can be no unit-circle root. The missing point $`X=i`$ is not a root either. Exterior moduli satisfy $`R^{m-1}(R-1)\le4`$ by writing $`F=(X-i)X^{2m}+(X+1)X^m+iX+1`$. Hence all root moduli tend uniformly to one, and the fixed Newton sums $`i^j`$ for $`j<m`$ give uniform angular distribution as above. On each closed interval inside the complementary open arc, the cosine alternates between $`2`$ and $`-2`$ after multiplication by two, forcing zeros between consecutive extrema. Counting them and exhausting that arc gives
```math
       \lim_{k\to\infty}\frac{r_n}{n}
           =\frac1{2\pi}\arccos\!\left(\frac3{\sqrt{17}}\right)>0 .
```
The sum-zero module and exterior products therefore give $`\dim V^c=r_n`$, equality of the two normal closures and measure degree $`n!/((r_n!)^2(n-2r_n)!)`$ as before. In particular the measures take infinitely many distinct values. Every ceiling strictly above the displayed algebraic limit admits measures with all proper norms of the chosen polynomial root equal to one, this full signed permutation group, and unbounded exact minimum number of expanding places and hyperbolic factors.
