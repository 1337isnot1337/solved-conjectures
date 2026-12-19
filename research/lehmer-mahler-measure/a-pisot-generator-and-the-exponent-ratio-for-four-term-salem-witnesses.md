# The exponent ratio and a Pisot generator for four-term Salem witnesses

Suppose a Salem number $`\alpha>1`$ of degree $`d=2e`$ satisfies
```math
 A+B\alpha^a+\epsilon\alpha^b(B+A\alpha^a)=0,\qquad
 0\lt a\lt b,\quad \epsilon\in\{-1,1\},
```
where the nonzero integers $`A,B`$ are coprime and $`|A|\ne|B|`$. Write $`z=\alpha^a`$, $`y=\alpha^b`$, $`r=-B/A`$, $`H=|B|`$. At fixed coefficients every sequence of such roots of increasing degree satisfies
```math
 a\log\alpha\longrightarrow\log r,\qquad
 \frac{b}{ad}\longrightarrow\frac{\log H}{\log r},\qquad
 \frac{\log|z-r|}{d}\longrightarrow-\log H .
```
In particular the limit of the exponent ratio is one for monic witnesses. A measure tending to one would require $`a\to\infty`$ even at fixed coefficients. The conclusions concern Salem roots admitting this sparse relation.

## The real root determines the exponent scales

The equation gives $`y=\epsilon(rz-1)/(z-r)`$. For the negative sign, $`y-z=(1-z^2)/(z-r)>0`$ forces $`1\lt z\lt r`$. For the positive sign, a negative denominator would require both $`z\lt r`$ and $`rz\lt1`$, which is impossible. Multiplying $`y>z`$ by the positive denominator now gives $`r\lt z\lt r+\sqrt{r^2-1}`$ and $`r>1`$. In both cases $`H>|A|`$, and $`z`$ stays bounded in terms of $`r`$.

Each positive power of a Salem number has degree $`d`$. Every embedding of its power field extends equally often, and exactly one conjugate of $`\alpha`$ can map to the expanding real power. Thus $`h(z)=\log z/d\to0`$, where $`h`$ denotes absolute logarithmic Weil height. The coefficient-height law for this relation gives $`b\log\alpha/d=\log H+o(1)`$. In particular $`y\to\infty`$. From $`|z-r|=|rz-1|/y`$ and boundedness of $`z`$ one gets $`z\to r`$. The numerator tends to $`r^2-1>0`$. Taking logarithms gives all three limits. [Coefficient-height law and its proof](coefficient-independent-end-gaps-for-factors-of-sparse-polynomials.md)

## A totally real Pisot generator

Put $`t=\alpha+\alpha^{-1}`$ and write $`C_j(t)=\alpha^j+\alpha^{-j}`$. Define
```math
 \Xi=\frac{2+\epsilon C_{a+b}(t)}{B^2}
     =\frac{2+\epsilon C_{b-a}(t)}{A^2},\qquad \Pi=\epsilon\Xi .
```
For the equality, multiply $`A(1+\epsilon\alpha^{a+b})=-B\alpha^a(1+\epsilon\alpha^{b-a})`$ by its image under inversion. Both $`A^2\Xi`$ and $`B^2\Xi`$ belong to $`\mathbb Z[t]`$. Bézout gives $`\Xi\in\mathbb Z[t]`$. The element $`C_{a+b}(t)`$ has degree $`e`$ since $`\alpha^{a+b}`$ has degree $`2e`$ and satisfies a quadratic over its real trace field, of degree at most $`e`$. Hence $`\mathbb Q(\Pi)=\mathbb Q(t)`$.

At every compact embedding $`i`$, one has $`0\lt\Xi_i\lt4/H^2\le1`$, with strict endpoints by nontorsion. At the distinguished real embedding $`\Pi=(C_{a+b}(t)+2\epsilon)/B^2>0`$. Its nonzero integral norm forces $`\Pi>1`$, so it is a totally real Pisot number. Its size and the indices of the two orders are
```math
 \frac{\log\Pi}{e}\longrightarrow 2\log H,\qquad
 [\mathbb Z[\Pi]:\mathbb Z[C_{a+b}(t)]]=|B|^{e(e-1)},\qquad
 [\mathbb Z[\Pi]:\mathbb Z[C_{b-a}(t)]]=|A|^{e(e-1)} .
```
The growth follows from the preceding exponent limits. The index formulas hold at every degree. In the power basis of $`\Pi`$, the powers of $`C_{a+b}(t)=B^2\Pi-2\epsilon`$ give a triangular integral matrix with diagonal entries $`B^{2j}`$ for $`0\le j\lt e`$. The same argument applies with $`A`$.

## Distribution at the compact embeddings

The compact conjugates of $`z`$ equidistribute on the unit circle by Bilu's theorem, since its height tends to zero and its degree tends to infinity. On this circle, writing $`Z`$ for such a conjugate, the corresponding conjugate of $`\alpha^{a+b}`$ is
```math
 W=-\epsilon Z\frac{Z+A/B}{1+(A/B)Z}.
```
This holomorphic map of the closed disk takes the circle into itself and fixes zero. For each positive integer $`j`$ the circular mean of $`W^j`$ is therefore zero. The negative Fourier coefficients vanish by conjugation, so the map preserves Haar measure on the circle. The compact conjugates of $`\Xi`$ consequently have limiting density
```math
 \frac{du}{\pi\sqrt{u(4/H^2-u)}}\qquad (0\lt u\lt4/H^2).
```
Indeed $`B^2\Xi_i=2+\epsilon(W+\overline W)`$ and each compact trace occurs twice. [Bilu, *Limit distribution of small points on algebraic tori*](https://people.math.harvard.edu/~demarco/Math295/Bilu_equidistribution.pdf)

There is also independence at a frequency proportional to the degree if $`\gcd(a,b)=1`$ and $`\alpha\to1`$. Choose a nearest integer $`k`$ to $`b/a`$ and put $`c=b-ka`$. One has $`a\to\infty`$, $`|c|\le a/2`$, and $`k/d\to\log H/\log r`$. For every fixed nonzero character $`(u,v)\in\mathbb Z^2`$, the exponent $`ua+vc`$ is eventually nonzero. Indeed if $`v\ne0`$, cancellation and $`\gcd(a,c)=1`$ imply $`a\mid v`$. The power $`\alpha^{ua+vc}`$ has degree $`d`$ and height at most $`(|u|+|v|/2)h(z)\to0`$. Thus all the nonconstant Fourier moments of the pairs of compact conjugates of $`(\alpha^a,\alpha^c)`$ tend to zero. These pairs equidistribute for product Haar measure. On the two-torus the change of variables
```math
 (Z,V)\longmapsto (Z,R(Z)/V),\qquad
 R(Z)=-\epsilon\,\frac{A+BZ}{B+AZ}
```
preserves this measure, since $`|R(Z)|=1`$. As $`R(z)/\alpha^c=z^k`$, the compact conjugates of $`(z,z^k)`$ equidistribute independently even at this growing frequency. This assertion assumes the near-one sequence exists. It imposes a distribution law on such a sequence and leaves the uniform Salem gap open.

The exact checks construct the trace polynomials, locate every compact Pisot conjugate by Sturm's theorem and compare both power-basis indices. [PARI/GP verifier](verify_sparse_end_gap_bounds.gp)
