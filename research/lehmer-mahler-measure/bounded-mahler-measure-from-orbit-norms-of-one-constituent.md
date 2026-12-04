# Recovering a bounded period from one constituent of the unit module

Let $`x`$ be a nontorsion algebraic unit with $`h=\log M(x)`$. In a normal closure form the rational vector space $`W(x)`$ spanned by its conjugates in the multiplicative group of units modulo torsion. Suppose that **some** rational irreducible constituent $`V`$ has exactly one dimension fixed by complex conjugation $`c`$. The other constituents, the number of exterior roots of $`x`$ and the degree of $`x`$ are unrestricted. The simply laced root-system components of $`V`$, formed from the fixed lines of the conjugates of $`c`$, have a common type. Write $`\varphi=(1+\sqrt5)/2`$.

* In type $`A_1`$, for $`1<M(x)<\sqrt\varphi`$ there is a Salem number at most $`M(x)`$.
* In types $`A_l`$ for $`l\ge2`$ and $`D_l`$ for $`l\ge5`$, in the same interval there is a reciprocal unit $`a`$ with just one expanding place and $`1<M(a)\le M(x)^2`$. One expanding place means a single real exterior root or one conjugate pair of nonreal exterior roots.
* If the type is $`D_4,E_6,E_7`$ or $`E_8`$, then $`h>5\cdot10^{-8}`$. At every fixed measure ceiling only finitely many isomorphism classes of these constituents can occur, even as the original root fields vary. Here the action is that of the absolute Galois group.

Consequently the Lehmer gap on inputs whose conjugate unit module contains any such constituent is equivalent to the weak Lehmer gap for monic reciprocal irreducibles with at most one expanding place. For the converse inclusion, the conjugate log-moduli of a nontorsion root with one expanding place have rational span of dimension one. Its module is itself irreducible and has one fixed dimension. This isolates the remaining part of the full conjecture on unit modules in which every irreducible constituent has at least two fixed dimensions. Smyth's theorem handles nonreciprocal irreducibles near one, and multiplicativity handles an arbitrary integer polynomial. [Reflection systems and the fixed-space criterion](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md#reflections-from-complex-conjugation). [Smyth's theorem](https://doi.org/10.1112/blms/3.2.169).

## A product over distinct conjugates

Work in a finite normal field $`D`$ containing all conjugates of $`x`$, with group $`G`$. Choose an equivariant projection $`\pi:W(x)\to V`$ and a positive definite $`G`$-invariant rational inner product on $`V`$. Let $`\omega`$ be any nonzero rational vector in $`V`$ such that $`-\omega`$ belongs to its $`G`$-orbit. Set $`H`$ equal to the stabilizer of $`\omega`$ and $`J`$ equal to the stabilizer of $`\{\omega,-\omega\}`$. Then $`H`$ is normal of index two in $`J`$, and $`E=D^H`$ is quadratic over $`K=D^J`$. Choose $`\tau\in J\setminus H`$. Some conjugate $`y`$ of $`x`$ satisfies $`\langle\pi([y]),\omega\rangle\ne0`$ because the projected conjugates span $`V`$. The brackets denote the unit class. Put
```math
             A=Hy,\qquad a=\prod_{z\in A}z,\qquad
             v=a/(\tau a),\qquad b=a\,\tau a .
```
Take each distinct member of the orbit exactly once. The units $`a,v`$ lie in $`E`$, and $`b`$ lies in $`K`$. The projection of $`[a]`$ pairs with $`\omega`$ by $`|A|\langle\pi([y]),\omega\rangle`$, and the projection of $`[v]`$ pairs by twice this nonzero number. Thus $`a`$ and $`v`$ are nontorsion. The sets $`A,\tau A`$ are distinct $`H`$-orbits and hence disjoint. In particular $`b`$ is itself a product of a subset of the distinct conjugates of $`x`$.

For a unit the sum of all positive conjugate log-moduli is $`h`$, and the sum of all negative log-moduli is $`-h`$. At every embedding the log-modulus of any subproduct lies in $`[-h,h]`$. We obtain
```math
        |\log|\sigma a||,\ |\log|\sigma b||\le h,\qquad
        |\log|\sigma v||\le 2h .
```
The unit $`v`$ always has relative norm one. At a real place of $`K`$ with complex fiber over it, its modulus is exactly one. If the pair of fields has $`p`$ real split places and $`q`$ complex places, its absolute measure therefore satisfies $`0<\log M(v)\le2(p+2q)h`$. Counting with embedding multiplicity over $`E`$ only increases the upper bound. If $`b=1`$ then $`a`$ already has relative norm one and $`0<\log M(a)\le(p+2q)h`$. These estimates apply to a constituent of any rational unit representation, independently of the degree of its splitting field.

For a reciprocal input $`x`$ the inverse of each conjugate is again a conjugate. Inversion commutes with the group action, so $`A^{-1}`$ and $`\tau A`$ are actual $`H`$-orbits in the same set. If these orbits coincide, $`\tau a=a^{-1}`$ and use $`w=a`$. Otherwise $`A`$ and $`(\tau A)^{-1}`$ are disjoint, and $`w=v`$ is itself the product of their union, with each conjugate occurring once. In both cases $`w`$ is a nontorsion unit of relative norm one and every embedded log-modulus has absolute value at most $`h`$. Thus
```math
                       0<\log M(w)\le (p+2q)h .
```
The estimate holds at every measure ceiling for reciprocal inputs. Smyth's theorem makes it applicable to every input strictly below the plastic number. In particular the classical type $`A_l,D_l`$ one-place bound $`M(w)\le M(x)^2`$ holds throughout that larger interval, and for every reciprocal input. In type $`A_1`$ the bound is $`M(w)\le M(x)`$, with a Salem or a reciprocal real quadratic unit. Indeed the unique exterior real embedding forces $`w`$ to generate $`E`$, and if $`d>1`$ there are also unit-circle conjugates. Replacing the exterior real root by its absolute value preserves the degree and those moduli.

There is an aggregate version. Partition the $`H`$-orbits of the conjugates of a reciprocal $`x`$ under the two commuting involutions induced by inversion and $`\tau`$. Call a class active when a representative pairs nontrivially with $`\omega`$ after projection. Choose the preceding unit $`w_i`$ from one orbit of each active class. It is a subproduct on a set $`B_i`$ disjoint from $`B_i^{-1}`$ in the same class, by the sign of that pairing. At each embedding the absolute log-modulus of $`w_i`$ is consequently bounded by the sum of positive log-moduli over the image of its entire class, using $`B_i`$ or $`B_i^{-1}`$ according to sign. The classes are disjoint. Choose one extension to $`E`$ of each of the $`p+2q`$ noncompact embeddings of $`K`$. Relative norm one computes the full exterior sum over $`E`$ from the absolute log-moduli at these choices. Hence $`\sum_i\log M(w_i)\le(p+2q)h`$. In particular the exponent for the smallest of these witnesses can be divided by the number of active classes.

## Real places of the intermediate field

Write $`d=[K:\mathbb Q]`$ and let $`d_{\mathbb R}`$ count its real embeddings. Unless $`b=\pm1`$, the nonzero integer norm of $`b-b^{-1}`$ gives
```math
 1\le |N_{K/\mathbb Q}(b-b^{-1})|
       \le (2\sinh h)^{d_{\mathbb R}}(2\cosh h)^{d-d_{\mathbb R}} .
```
At a real embedding use the bound on the absolute logarithm and the real sign. At any other embedding the triangle inequality suffices. At a real place with complex fiber, $`b`$ is a product of complex conjugates and is positive. Consequently whenever the displayed upper bound is less than one, even a single such place forces $`b=1`$.

Complex conjugation acts on the active component as minus the reflection in a root $`\alpha`$ and negates the other components. In type $`A_1`$ take a root for the signed vector. Its unoriented lines give a totally real $`K`$, with $`E/K`$ split at one real place. For $`M(x)<\sqrt\varphi`$, $`2\sinh h<1`$ and $`b=\pm1`$. If $`d=1`$, the unit $`a`$ would be a nontorsion real quadratic unit with $`M(a)\le M(x)<\sqrt\varphi`$, impossible since such units have measure at least $`\varphi`$. For $`d>1`$ some place is compact and $`b=1`$. The nontorsion $`a`$ has exactly one exterior real conjugate and generates $`E`$ since this exterior value occurs at just one embedding of $`E`$. Its positive exterior modulus is a Salem number bounded by $`M(x)`$.

For $`A_l`$ with $`l\ge2`$ take the usual coordinate weight minus the mean of the coordinates, and for $`D_l`$ with $`l\ge5`$ take a coordinate weight. The signed orbit is stable, with the two orientations present. Indeed the negatives of all the root reflections act on $`V`$, and each chosen weight is perpendicular to some root. Projectively the full Weyl group acts within each component. On the unoriented weights $`c`$ exchanges two labels and fixes the others, negating the oriented weights there. Hence $`K`$ has one complex place, $`d\ge3`$, and all its real places have complex fibers. [Weight orbits and their signs](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md#counting-expanding-places).

If $`d\ge4`$, the norm bound is at most $`(2\sinh h)^2(2\cosh h)^2<1`$ for $`h<\tfrac12\log\varphi`$. Indeed $`4\sinh h\cosh h=2\sinh(2h)<\varphi-\varphi^{-1}=1`$. If $`d=3`$ and $`b`$ is nonrational, its real log-modulus $`L`$ and the two equal complex log-moduli $`-L/2`$ give $`\log M(b)=|L|\le h`$. A nonrational unit in the cubic field generates it. Its odd-degree minimal polynomial cannot be reciprocal, and Smyth's lower bound contradicts $`M(b)<\sqrt\varphi`$. Thus in either case $`b=\pm1`$, and positivity at a real place gives $`b=1`$. The resulting $`a`$ is conjugate to its inverse. Its exterior conjugates occur only over the one complex place, and contribute at most $`2h`$ in total. This proves the classical bound.

## An absolute bound in the four remaining types

Take $`\omega`$ to be the fixed root $`\alpha`$ in a component. The signed orbit contains every root of the component, including both orientations, since there is a perpendicular root and the projective orbit is Weyl invariant. On the lines of the active component the following counts give the place data for the corresponding fields. Every line in an inactive component adds a real place of $`K`$ with compact fiber.

| Type | Lines in the component | Real places on those lines | Split real places | Complex places |
| --- | ---: | ---: | ---: | ---: |
| $`D_4`$ | 12 | 4 | 1 | 4 |
| $`E_6`$ | 36 | 16 | 1 | 10 |
| $`E_7`$ | 63 | 31 | 1 | 16 |
| $`E_8`$ | 120 | 64 | 1 | 28 |

Indeed $`c`$ fixes the root line and the perpendicular root lines. The perpendicular root systems are respectively $`A_1^3,A_5,D_6,E_7`$. At least one third of the embeddings of $`K`$ are real, and there is at least one compact real place. Hence $`b=1`$ as soon as $`h\le\log(11/10)`$: here $`(2\sinh h)(2\cosh h)^2\le(21/110)(221/110)^2<1`$. It follows that $`a`$ has $`\log M(a)\le57h`$. At arbitrary $`h`$ one can use $`v`$ with $`\log M(v)\le114h`$. [Explicit root coordinates and orbit counts](reflection-groups-and-the-sharp-rank-one-unit-generator-bound.md#counting-expanding-places).

The $`H`$-fixed space in $`V`$ is the root line of $`\omega`$. For every root $`\beta`$, the operator $`-s_\beta`$ of the negative reflection belongs to the image of $`G`$. Products of two root reflections in a component other than that of $`\omega`$ are therefore represented in $`H`$. The same holds for products of two root reflections perpendicular to $`\omega`$ in its own component. A vector fixed by all these products is fixed by each individual reflection on the indicated subsystem: all individual reflections send the vector to the same image, and their displacements lie on distinct root lines, hence vanish. Each subsystem used here contains nonparallel roots and has full rank in its claimed span. The vector consequently vanishes on all the other components and is perpendicular to the perpendicular roots in the distinguished one. This proves the fixed-space assertion.

Let $`z=a`$ when $`b=1`$, and otherwise $`z=v`$. Its projection is a nonzero multiple of $`\omega`$. It generates $`E`$, since any automorphism fixing $`z`$ must preserve that actual vector, and every member of $`H`$ fixes $`z`$. The degree $`n=[E:\mathbb Q]`$ is the number of signed weights in the component orbit. Choose two nonparallel conjugates of $`\omega`$ in its component. The corresponding conjugates of $`z`$ are multiplicatively independent by projection, and their joint degree is at most $`240n`$. A choice for the image of the first leaves at most 240 possibilities for the second in the same component. Pontreau gives
```math
       (\log M(z))^2\ge
       \frac{4\cdot10^{-42}\,n}{240(\log(720n))^{26}} .
```
When $`h\le\log(11/10)`$, inserting $`\log M(z)\le57h`$ gives the claimed absolute gap. For $`4\le n\le e^{220}`$, Voutier gives $`h>(5/220)^3/(4\cdot57)>5\cdot10^{-8}`$. Here $`\log\log n/\log n\ge5/220`$ throughout this interval. For $`n\ge e^{220}`$ the right side of the display increases with $`n`$. At the endpoint $`e^{220}>10^{95}`$, $`220+\log720<227`$, and $`227^{26}<3\cdot10^{61}`$, giving $`h^2>(5\cdot10^{-8})^2`$. Larger $`h`$ already meets the bound. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3). [Voutier's degree bound](https://arxiv.org/abs/1211.3110).

At a fixed ceiling on $`h`$, use $`\log M(z)\le114h`$ to bound $`n`$ by the displayed inequality. The degree and coefficient bounds for $`z`$ now give only finitely many possible $`z`$. Since $`W(z)`$ maps onto the irreducible $`V`$ by projection, only finitely many such absolute Galois constituents occur. This finiteness applies even to inputs of unbounded degree that also carry other kinds of constituents.

## Transfer between two conjugate unit modules

Fix a positive integer $`s`$. Let $`z`$ be a nontorsion reciprocal algebraic unit with at most $`s`$ expanding archimedean places. Count a pair of nonreal conjugate exterior roots as one place. Suppose $`W(x)`$ and $`W(z)`$ have an isomorphic rational irreducible constituent in a common normal field. There exists a reciprocal nontorsion unit $`v\in\mathbb Q(z)`$ with at most $`s`$ expanding places and
```math
                       1\lt M(v)\le M(x)^{4s}.
```
Thus a uniform gap for reciprocal units with at most $`s`$ expanding places is equivalent to a uniform gap for **all** units sharing a rational constituent with even one such unit. The degree, measure and signature of the witness $`z`$ can vary.

Take equivariant surjections from each of the two modules onto the same irreducible $`V`$. The image $`\omega`$ of $`[z]`$ is nonzero because the conjugates of $`z`$ span its module. Use the actual stabilizers $`H=\mathop{\mathrm{Stab}}(z)`$ and $`J=\mathop{\mathrm{Stab}}(\{z,z^{-1}\})`$. Every member of $`H`$ fixes $`\omega`$, and the other coset in $`J`$ negates it. These are the only stabilizer properties used in the orbit-product calculation. Here $`E=\mathbb Q(z)`$ and $`K=\mathbb Q(z+z^{-1})`$. If $`p`$ is the number of real split places of $`K`$ and $`q`$ its number of complex places, then $`p+q\le s`$. Above a split real place the two roots are real inverses distinct from $`\pm1`$. Above a complex embedding the nonreal trace forces both roots off the unit circle. At every other place the roots have modulus one.

Apply the orbit product to $`x`$. Its quotient $`v`$ is nontorsion and conjugate to its inverse. Over the embeddings of $`E`$ there are at most $`p`$ exterior real roots and $`q`$ exterior nonreal pairs. Passing to distinct conjugates of $`v`$ also preserves the bound on expanding places, since every exterior archimedean place of $`\mathbb Q(v)`$ has an exterior extension to $`E`$. We have $`\log M(v)\le 2(p+2q)h\le4sh`$. Conversely every eligible $`z`$ shares a constituent with itself. A lower bound $`C>1`$ on the smaller family supplies $`C^{1/(4s)}`$ on the larger family.

For every reciprocal input the inverse-orbit argument gives a unit $`w`$ with $`1<M(w)\le M(x)^{p+2q}\le M(x)^{2s}`$, with no restriction on the trace degree or the measure. Writing $`\theta`$ for the plastic number, the resulting lower bound on all inputs sharing the constituent is $`\min(\theta,C^{1/(2s)})`$. If the target trace field is totally real, replace $`2s`$ by $`s`$ in both conclusions. These improve the small-measure transfer while allowing arbitrary reciprocal signatures on the input side.

Write $`t=p+2q`$, $`d=[K:\mathbb Q]`$ and $`k=d-t`$ for the number of compact real places. For $`M(x)<\sqrt\varphi`$ and $`2k\ge t`$, the exponent improves from $`2t`$ to $`t`$. Indeed, if $`b\ne1`$ the integral norm and $`|N_{K/\mathbb Q}(b)|=1`$ imply
```math
  1\le\prod_{\sigma:K\hookrightarrow\mathbb C}
       \frac{|\sigma b-1|}{|\sigma b|^{1/2}}
     \le (2\sinh(h/2))^k (2\cosh(h/2))^t .
```
At the compact real places $`\sigma b`$ is positive. At the remaining embeddings use the triangle inequality. Set $`h_0=(\log\varphi)/2`$. The square of $`(2\sinh(h_0/2))(2\cosh(h_0/2))^2`$ is $`(\sqrt5-2)(2+\sqrt{2+\sqrt5})<1`$, using $`\sqrt5<2.24`$ and $`\sqrt{2+\sqrt5}<2.1`$. Thus the norm upper bound is less than one when $`2k\ge t`$. This forces $`b=1`$ and the direct orbit product $`a`$ has $`\log M(a)\le th`$. The criterion holds whenever $`d\ge3s`$. For each fixed $`s`$ the exponent $`2s`$ consequently works for all sufficiently small positive $`h`$, independently of $`d`$. When $`d<3s`$ the original quotient $`v`$ has degree less than $`6s`$, and bounded-degree algebraic integers have a positive logarithmic Mahler gap by the elementary coefficient bound. If $`K`$ is totally real with a compact real place, the earlier norm of $`b-b^{-1}`$ gives the exponent $`p\le s`$ whenever $`2\sinh h<1`$.

## When two independent units can be transferred

Let $`x`$ be reciprocal. In the notation of the previous section set $`N=[E:\mathbb Q]`$, $`t=p+2q`$, and let
```math
 U=\{u\in W(x):gu=u \text{ for all }g\in H,\ \tau u=-u\},\qquad m=\dim_{\mathbb Q}U.
```
The classes of the orbit products span $`U`$. Indeed apply the $`H`$-average followed by $`(1-\tau)/2`$ to each conjugate class of $`x`$. These images span $`U`$ and the images from a single class of orbits under $`\tau`$ and inversion are equal up to sign. For every nonzero image choose the unit $`w_i`$ as in the inverse-orbit construction. Its class is a nonzero scalar multiple of that image. The disjointness proof uses only the nonzero image, since $`\tau`$ and inversion both negate it. Write $`h_{\rm abs}`$ for absolute logarithmic height. The argument summing at the $`t`$ embeddings actually proves $`N\sum_i h_{\rm abs}(w_i)\le th`$, since heights of these units can all be computed over $`E`$. One may choose $`m`$ multiplicatively independent units from these classes.

If $`m\ge2`$, choose the two smallest heights among the $`m`$ independent units selected above. Their joint degree is at most $`N`$ and their mean height is at most $`th/(mN)`$. By the arithmetic-geometric mean inequality and Pontreau's lower bound this implies
```math
             h\ge \frac{2\cdot10^{-21}m\sqrt N}{t(\log(3N))^{13}} .
```
In particular, for bounded $`s`$ a sequence of input measures decreasing to one cannot keep two independent directions in this relative unit space. At any fixed ceiling on $`M(x)`$ and $`s`$, the displayed inequality bounds $`N`$ whenever $`m\ge2`$. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

For $`z=x`$, the singleton orbit of $`x`$ and its inverse give $`w_1=x`$ and consume exactly $`h`$ of the aggregate budget $`th`$. Choose $`m-1`$ further independent units, extending this first one. One of them has absolute height at most $`(t-1)h/((m-1)N)`$. Applying the same inequality to it and $`x`$, which generates $`E`$, gives
```math
      h\ge \frac{2\cdot10^{-21}}{(\log(3N))^{13}}
                    \sqrt{\frac{(m-1)N}{t-1}}\qquad (m\ge2).
```
Here $`t>1`$ follows already from the aggregate budget and positivity of both heights. For example, in any sequence with $`M(x)\to1`$ and $`t\le N/(\log(3N))^{26}`$, all sufficiently late terms have $`m=1`$. In particular this holds for bounded $`t`$.

For $`z=x`$ this dimension-one condition has a rational representation-theoretic meaning. The signed permutation module $`P=\mathop{\mathrm{Ind}}_J^G\chi`$, where $`\ker\chi=H`$ and $`\chi(\tau)=-1`$, surjects onto $`W(x)`$ by the orbit of $`[x]`$. Frobenius reciprocity gives $`\dim_{\mathbb Q}\mathop{\mathrm{Hom}}_G(P,W(x))=m`$. As $`P`$ is semisimple, $`m=1`$ implies that $`W(x)`$ is absolutely irreducible and occurs with multiplicity one in $`P`$. Indeed any second simple summand of the quotient gives another independent homomorphism. For a simple quotient the Hom dimension is its multiplicity in $`P`$ times the rational dimension of its endomorphism algebra. Both must be one. Scalar extension of the endomorphism algebra in characteristic zero then gives absolute irreducibility. A single signed constituent can still have several dimensions fixed by complex conjugation.
