# One short unit line over a fixed totally real field

Let $`F`$ be totally real of degree $`d`$, and write $`\varphi=(1+\sqrt5)/2`$. For a nonempty proper set $`S`$ of its real places let $`L_S`$ be the compositum of all quadratic extensions of $`F`$ split at every place of $`S`$ and complex at every other real place. Consider the **union** of the Mahler measures of algebraic integers in these $`L_S`$ as $`S`$ ranges over sets of size at most $`s<d`$. A single element must belong to one $`L_S`$. The fixed integer $`s=2`$ includes fields with two expanding real pairs.

Write $`c=4\cdot10^{-42}`$. If
```math
               \frac{cd}{(\log(12d))^{26}}>s^2(\log\varphi)^2,             \tag{UL1}
```
then the union of measure values in $`(1,\varphi)`$ is either empty or consists exactly of the positive integer powers of **one** value $`M(w)`$ lying in that interval. The unit $`w`$ generates a primitive line, modulo torsion, in the norm-one units of a single quadratic field $`K/F`$. Every reduced representative of such a value in any of the $`L_S`$ is itself on this line. In particular two different choices of $`S`$ cannot both contribute. More generally a fixed ceiling $`B>1`$ can replace $`\varphi`$ in (UL1), with a finite exceptional set of values depending only on $`B`$. For fixed $`s`$, condition (UL1) eventually holds as $`d`$ grows.

When $`S`$ has exactly two places, the primitive unit in the theorem either has two expanding pairs or has a Salem measure. In the former case a collision between distinct conjugates under powering also makes its measure Salem. Thus all remaining non-Salem values for this base arise on a single reduced two-pair line. The estimate bounds the size of a *second* independent unit and leaves the minimum on the first line open as $`F`$ varies. [Earlier one-place character calculation](small-mahler-measures-in-composita-of-salem-quadratic-fields.md).

## A norm-one representative and its absolute degree

Replace an integer of measure $`M>1`$ by the product $`u`$ of its conjugates whose ratios to it are roots of unity. This preserves its measure: all members of a class have the same modulus, and products of distinct classes still have nontorsion ratio. The product belongs to the field of the original element, since every automorphism fixing that element preserves its class. The conjugates of $`u`$ now have nontorsion pairwise ratios. This is the meaning of reduced here. [Measure-preserving reduction](mahler-measures-in-composita-of-salem-splitting-fields.md#finding-a-small-orbit-or-a-multiplicative-dependence).

Put $`E=F(u)`$, $`G=\mathop{\mathrm{Gal}}(E/F)`$, and $`n=[\mathbb Q(u):\mathbb Q]`$. The extension is elementary abelian of exponent two. At the places in $`S`$ every embedding of $`E`$ is real. All places outside $`S`$ induce the same complex conjugation $`c_0\in G`$, possibly trivial: on each of the original quadratic generators the conjugation negates its square root at every such place. The restrictions to $`E`$ still agree. Thus $`z=u\,c_0(u)`$ is totally real, is positive at a place outside $`S`$, and has absolute logarithmic height $`h(z)\le2h(u)`$. If $`z\ne1`$, Schinzel's bound gives $`\log M(u)\ge (n/4)\log\varphi`$. For $`n\le3`$ the integer $`u`$ itself is totally real: its orbit over a split place has size $`[E:F]`$, a power of two at most three. If this size is one then $`u\in F`$; if it is two, at least two of its absolute conjugates are real, hence all are real. In degrees two and three Schinzel now gives $`M(u)\ge\varphi`$, and a rational integer of measure above one has measure at least two. Consequently $`M(u)<\varphi`$ forces $`z=1`$. At a general ceiling $`B`$, the measures lost by imposing this condition come from degrees $`n\le4\log B/\log\varphi`$ and form a finite set independent of $`F,S`$. [Schinzel's totally real height bound](https://doi.org/10.4064/aa-24-4-385-399).

We may now assume $`c_0(u)=u^{-1}`$, so $`u`$ is a unit. All its conjugates above the compact places have modulus one. Fix an expanding absolute conjugate. It occurs exactly $`k=[E:\mathbb Q(u)]`$ times among the embeddings of $`E`$. Over any one place of $`F`$ it can occur only once because $`E=F(u)`$. It can occur only above $`S`$. Hence $`k\le |S|`$, which controls the multiplicity in the following norm calculation.

## Bounding all the quadratic norms at once

For each character $`\chi:G\longrightarrow\{\pm1\}`$ with $`\chi(c_0)=-1`$, let $`K_\chi=E^{\ker\chi}`$ and $`\delta_\chi=N_{E/K_\chi}(u)`$. It is a relative norm-one unit of $`K_\chi/F`$, since $`c_0`$ inverts it. The field $`K_\chi`$ splits at exactly $`S`$. At a split place $`v`$, choose a real embedding $`\sigma_v`$ over it and put $`x_{v,g}=\log|\sigma_v(g u)|`$. These sums satisfy $`x_{v,g c_0}=-x_{v,g}`$. With $`a_{v,\chi}=\log|\sigma_v(\delta_\chi)|`$, the finite character transform gives
```math
  a_{v,\chi}=\sum_{g\in\ker\chi}x_{v,g}
             =\tfrac12\sum_{g\in G}\chi(g)x_{v,g}.
```
All transforms at characters with $`\chi(c_0)=1`$ vanish. At least one of the remaining character norms is nontorsion, by inversion of the transform and the existence of an expanding conjugate. Its full logarithmic length in the quadratic field is
```math
  P(\delta_\chi)=\sum_{v\in S}|a_{v,\chi}|
                 =2d\,h(\delta_\chi)
                 \le \tfrac12\sum_{v\in S,\, g\in G}|x_{v,g}|
                 =k\log M(u)\le s\log M(u).
```
The equality with height uses the two opposing logarithms at each split place and modulus one everywhere else. The inequality follows since $`c_0`$ exchanges $`\ker\chi`$ with its complement and preserves the absolute logarithms.

For any two independent relative norm-one units $`\delta,\delta'`$ in quadratic extensions of $`F`$, even with different split places, their joint degree is at most $`4d`$. Thus Pontreau gives
```math
              P(\delta)P(\delta')\ge
                   \frac{cd}{(\log(12d))^{26}}, \qquad
              P(v)=2d\,h(v).                                      \tag{UL2}
```
Units in different quadratic fields are independent: a common nontorsion power, obtained after killing any torsion in a relation, would lie in $`F`$, where its relative norm is its square. By (UL1), all nontrivial character norms coming from the full union of measures below the ceiling must therefore lie on the same rational unit line in the same $`K`$. Within a single $`G`$ the distinct characters give distinct quadratic fields. [Pontreau, Corollary I.1](https://www.impan.pl/shop/en/publication/transaction/download/product/82160#page=3).

For a contributing $`u`$, precisely one character $`\chi`$ survives. Inverting the finite transform shows $`x_{v,g}`$ is a scalar multiple of $`\chi(g)`$ at every split place. At any one of these real embeddings $`|\sigma_v(gu)|=|\sigma_v(u)|`$ for all $`g\in\ker\chi`$. Thus $`gu=\pm u`$. Reducedness gives $`gu=u`$, and since $`E=F(u)`$ the kernel is trivial. We obtain $`E=K`$ and $`\delta_\chi=u`$. In particular the compact norm, the field $`K`$, and its set of split places are now intrinsic to every surviving representative over $`F`$.

## Passing from a unit line to exact values

The only roots of unity of $`K`$ are $`\pm1`$, since it has a real embedding. In its free norm-one unit group modulo torsion, the intersection with the rational line is generated by a primitive element. Choose a lift $`w`$ of that generator. Then every surviving $`u`$ equals $`\pm w^j`$ for some nonzero integer $`j`$.

For $`w`$ choose an absolute embedding of modulus greater than one. All conjugates of that same modulus are real, because the compact places give modulus one. A conjugate with torsion ratio at this embedding must be the value itself or its negative. Therefore the torsion-ratio classes of the absolute conjugates have size one or two. If they have size one, $`M(w^j)=M(w)^{|j|}`$. If they have size two, $`-w`$ is a conjugate. Odd powers still have full degree and even powers have exactly half the degree. Using $`h(w^j)=|j|h(w)`$ gives $`M(w^j)=M(w)^{|j|}`$ for odd $`j`$ and $`M(w^j)=M(w)^{|j|/2}`$ for even $`j`$. All positive integer powers of $`M(w)`$ are realized in either case. This proves the claimed exact spectrum.

For the expanding-pair count, an embedding at a split place sends a nontorsion relative norm-one unit to a real number different from $`\pm1`$. The $`2|S|`$ corresponding embeddings of $`K`$ comprise $`|S|`$ exterior occurrences and their inverses. Each absolute occurrence is repeated $`[K:\mathbb Q(w)]`$ times. When $`|S|=2`$, the number of expanding pairs in the absolute minimal polynomial is either one or two. There are compact places because $`|S|<d`$, so a single pair gives a Salem measure. If there are two pairs and torsion-ratio classes of size two, the two exterior conjugates differ by sign. Their squares coincide and the measure $`M(w)=M(w^2)`$ is Salem. This proves the stated two-place alternative.

## Which expanding ranks occur as the base field varies

Fix an exact number $`s\ge1`$ of split places. Over all choices of $`F`$ and $`|S|=s<d`$, the bounded spectrum of the $`L_S`$ differs by at most finitely many values from that of reciprocal units of totally real trace with a compact place and with expanding rank a positive divisor of $`s`$. The latter spectrum is contained in the former. In particular the existence of a gap at one is equivalent for these two spectra.

For large $`d`$ the preceding argument at ceiling $`B`$ gives a reduced unit $`u`$ in a quadratic $`E=F(u)`$ with precisely the given split set, outside a fixed finite exceptional set. Its number of expanding pairs is $`s/[E:\mathbb Q(u)]`$, a divisor of $`s`$. All its conjugates are real or on the unit circle. Also $`u`$ is reciprocal, since the involution of $`E/F`$ inverts it.

The remaining degrees $`d`$ are bounded in terms of $`s,B`$. After the same norm-one reduction, all nontorsion $`\delta_\chi`$ have degree at most $`2d`$ and full logarithmic length at most $`s\log B`$. There are only finitely many such algebraic integers across all these $`F,S`$. Write $`h`$ for the number of nontrivial character norms for a particular $`u`$. Distinct contributing characters give distinct $`F(\delta_\chi)=K_\chi`$, so $`h`$ is bounded by the size of that finite list. The $`h`$ characters separate $`G`$: for $`g`$ in their common kernel, inversion of the transform again gives $`x_{v,g}=x_{v,1}`$ at a split place. Reducedness forces $`g(u)=u`$ and hence $`g=1`$. Thus $`[E:F]\le2^h`$. All these reduced representatives have bounded degree and measure, so they contribute only finitely many values.

Conversely let $`u`$ be a reciprocal unit of totally real trace field $`F_0`$ with $`r`$ expanding pairs and a compact place, with $`r\mid s`$. The quadratic extension $`F_0(u)/F_0`$ splits at exactly $`r`$ real places. Take a totally real extension $`F/F_0`$ of degree $`k=s/r`$. For $`k>1`$ one can construct it using a rational prime $`p`$ unramified in $`F_0`$. For any sufficiently large integer $`m`$ the polynomial
```math
                          \prod_{j=1}^k (X-pmj)+p
```
is Eisenstein at any prime of $`F_0`$ above $`p`$ and has $`k`$ distinct real roots. For the latter assertion, rescale $`X=pmY`$ and let $`m`$ tend to infinity, preserving the simple real roots near $`1,\ldots,k`$. The field $`F_0(u)`$ has a complex embedding, so it cannot be contained in $`F`$. Its compositum with $`F`$ is quadratic over $`F`$ with exactly $`kr=s`$ split places. Thus $`u`$ belongs to the corresponding $`L_S`$ and its absolute Mahler measure is preserved.

## Shape of a two-place unit lattice

For a quadratic field with exactly two split places, write $`\Lambda`$ for its relative-unit logarithmic lattice in those two coordinates and $`R`$ for its covolume. Endow the plane with the norm $`\|(x,y)\|_1=|x|+|y|`$. If $`P_1,P_2`$ are its successive minima, two independent units in the *same* field have joint degree at most $`2d`$. Hence the argument for (UL2) and Minkowski's second theorem for the diamond of area two give
```math
 P_1P_2\ge \frac{2cd}{(\log(6d))^{26}},
 \qquad R\ge \frac{P_1P_2}{2}\ge \frac{cd}{(\log(6d))^{26}}.
```
In particular the unit ray of length $`P_1`$ has transverse spacing $`R/\|v_1\|_2\ge cd/(P_1(\log(6d))^{26})`$, where $`v_1`$ is its primitive lattice vector. If a family admits a second independent unit with $`P_2\le A d/(\log(6d))^{26}`$ for a fixed $`A`$, then $`P_1\ge 2c/A`$ and each absolute measure has logarithm at least $`P_1/2`$ because its expanding multiplicity is at most two. Along a sequence with $`P_1\to0`$, the aspect ratio must satisfy
```math
                \frac{P_2}{P_1}\ge
                  \frac{2cd}{P_1^2(\log(6d))^{26}} .
```
The second independent direction can be arbitrarily long even at fixed degree and fixed first minimum. Let $`K_0/F_0`$ be a Salem field over its trace field, split at just one real place, and choose the primitive norm-one generator $`\lambda_0>1`$ there. For positive rational primes $`p`$ unramified in $`K_0`$, put
```math
                     F_p=F_0(\sqrt p),\qquad K_p=K_0(\sqrt p).
```
The trace base $`F_p`$ is totally real. The quadratic extension $`K_p/F_p`$ splits at the two places over the original split place, and its other real places are compact. With consistent orientations the logarithms of $`\lambda_0`$ are $`(\log\lambda_0,\log\lambda_0)`$.

Write $`K_0=F_0(\sqrt a)`$ with $`a\in O_{F_0}`$ positive only at the split place and put $`d_0=[F_0:\mathbb Q]`$, $`t=\log\lambda_0`$. Omit the finitely many primes dividing $`2N_{F_0/\mathbb Q}(a)`$. Let $`\sigma`$ change the sign of $`\sqrt p`$ and fix $`K_0`$. The involution $`\iota`$ of $`K_p/F_p`$ commutes with $`\sigma`$. For a relative unit $`u`$ with coordinates $`(x,y)`$, the unit $`\delta=u/\sigma u`$ is fixed by $`\sigma\iota`$ and has norm one in its fixed field $`J_p=F_0(\sqrt{pa})`$ over $`F_0`$. Its single split length is $`|x-y|`$. If $`x=y`$, then $`\sigma u=\pm u`$ by realness. The minus sign would make $`u=\sqrt p\,b`$ for some $`b\in K_0`$, impossible since the valuation of the unit $`u^2=p b^2`$ at a prime of $`K_0`$ over $`p`$ would be odd. Thus the diagonal lattice is exactly the line generated by $`(t,t)`$.

At all primes of $`F_0`$ over $`p`$ the extension $`J_p/F_0`$ is ramified because $`pa`$ has valuation one. A nontorsion $`\delta`$ as above generates $`J_p/F_0`$, since a relative norm-one element of $`F_0`$ has square one. Writing $`b=\delta+\delta^{-1}`$, the quadratic order $`O_{F_0}[\delta]`$ has basis $`1,\delta`$ and defining polynomial $`X^2-bX+1`$. Its order discriminant $`b^2-4`$ is divisible by the relative field discriminant. The split absolute value of $`b^2-4`$ is $`(e^{|x-y|}-e^{-|x-y|})^2`$ and each compact absolute value is at most four. The product of the norms of the primes above $`p`$ is $`p^{d_0}`$, since $`p`$ is unramified in $`F_0`$. Therefore
```math
          p^{d_0}\le |N_{F_0/\mathbb Q}(b^2-4)|
            \le4^{d_0-1}e^{2|x-y|}.
```

Let $`\Delta_p`$ be the least positive difference $`|x-y|`$ in the relative lattice of $`K_p/F_p`$. The map $`u\mapsto u/\sigma u`$ contains the squares of the relative norm-one units of $`J_p`$, since $`\sigma`$ restricts to the involution of $`J_p/F_0`$. That group has rank one. Consequently $`\Delta_p`$ equals one or two times its primitive positive logarithmic period, and
```math
           \Delta_p\ge \tfrac{d_0}{2}\log p-(d_0-1)\log 2 .
```
The projection of the lattice to the perpendicular to $`(t,t)`$ has spacing $`\Delta_p/\sqrt2`$. Hence the covolume is exactly $`t\Delta_p`$. Once $`\Delta_p>2t`$, every off-diagonal vector has length at least $`\Delta_p`$. A vector attaining this difference can be translated by multiples of $`(t,t)`$ until $`|x+y|\le t`$. Since $`|x|+|y|=\max\{|x+y|,|x-y|\}`$, its length after translation is exactly $`\Delta_p`$. We have proved
```math
        P_1(K_p/F_p)=2t,\qquad P_2(K_p/F_p)=\Delta_p,\qquad
        R(K_p/F_p)=t\Delta_p .
```
This example has two ambient split places and a first unit in the proper Salem subfield $`K_0`$. It rules out a bound for the second minimum solely in terms of the first length and the degree across all two-place models. For a genuine two-pair first unit of degree $`[K:\mathbb Q]`$, a uniform lower bound for its first minimum remains open.
