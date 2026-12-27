# Marcus's block inequality with repeated orthogonal directions

Research note by OpenAI Codex and Cinna Davis, 27 December 2026. Partial work on <https://github.com/1337isnot1337/solved-conjectures/issues/351>.

**Theorem.** Let $`A`$ be a complex Gram matrix with $`n`$ blocks of size $`k\ge3`$. Within each block, assume any two vectors are either parallel or orthogonal. The directions and multiplicities may vary between blocks. For $`G_{ij}=\operatorname{per} A_{ij}`$,

```math
 \operatorname{per} A\ge \operatorname{per}|G|\ge\operatorname{per}G .
 \tag{1}
```

Here $`|G|`$ means entrywise modulus. If there are no zero vectors, the first inequality is strict whenever some off-diagonal block is nonzero.

The case of three vectors allows an orthonormal triple, a repeated direction and one orthogonal direction, or a single direction used three times, in any combination across the list. The previous [orthogonal-block proof](https://github.com/1337isnot1337/solved-conjectures/blob/800cf1204e0077069cdaf7890d0164b43ca8c1ef/research/minc/marcus-interpolation/README.md) needs all directions to be distinct within a block. The new steps below are a weighted scaling and a radial comparison for arbitrary multiplicity. A simple row bound suffices at $`k\ge3`$. We use the Gaussian method of [Teng Zhang](https://arxiv.org/pdf/2612.07595v1) and the interpolation method of the orthogonal-block proof. The general triple problem in the [subgroup reduction](https://doi.org/10.5281/zenodo.25438560) allows nonorthogonal, nonparallel pairs.

A zero vector makes each permanent in (1) vanish. Otherwise individual nonzero rescalings multiply all three expressions by the same positive factor. In block $`i`$ write the distinct unit directions as $`w_a`$ for $`a\in I_i`$, using disjoint index sets, and use each one $`m_a`$ times. Thus $`\sum_{a\in I_i}m_a=k`$. Write $`P_i=\prod_{a\in I_i} m_a!`$ and put $`C_{ij}=|G_{ij}|/\sqrt{P_iP_j}`$. This is symmetric with diagonal one. We compare

```math
 R=\frac{\operatorname{per}A}{\prod_i P_i}
   =\mathbb E\prod_a\frac{|w_a^* Z|^{2m_a}}{m_a!},
 \qquad Z_0=\operatorname{per} C .
```

The equality uses the complex Gaussian moment formula, with $`Z`$ standard circular complex Gaussian. Also $`G`$ is the Gram of symmetrized tensors multiplied by $`k!`$, so its permanent is nonnegative. The second inequality of (1) follows by the triangle inequality.

## Scaling a block with multiplicities

Fix distinct blocks $`i,j`$ and write $`U=(w_a^* w_b)_{a\in I_i,b\in I_j}`$. It is a contraction. Write $`M_i=\operatorname{diag}(m_a:a\in I_i)`$, and similarly for $`M_j`$. Let $`D,E`$ be positive diagonal matrices with entries $`d_a,e_b`$ satisfying $`\prod_a d_a^{m_a}=\prod_b e_b^{m_b}=1`$ on the respective blocks. We claim

```math
 k C_{ij}\le
 \sum_{a\in I_i,b\in I_j}\sqrt{m_a m_b}\, d_a^2 e_b^2 |U_{ab}|^2 .
 \tag{2}
```

In each abstract coordinate space let $`v_i`$ be the normalized sum of the distinct ordered words having $`m_a`$ copies of each coordinate. Then $`C_{ij}=|\langle v_i,U^{\otimes k}v_j\rangle|`$ by expanding the words. The one-position density of $`v_i`$ is $`M_i/k`$. Indeed the single-letter frequencies give its diagonal, and the other letters determine the missing one, so off-diagonal terms vanish.

Consider the scalar obtained by putting a separately scaled copy of $`U`$ into each slot of this tensor contraction. In two different slots put respectively

```math
 M_i^{-1/4}D U E M_j^{1/4},
 \qquad
 M_i^{1/4}D U E M_j^{-1/4}.
```

In every other slot put $`U`$. Arbitrary diagonal unitary factors on either side of every matrix are allowed. Move the first displayed matrix by adjunction to the tensor $`v_i`$, leave the second on $`v_j`$ and use Cauchy–Schwarz with the remaining contractions. Each of the two squared norms is exactly the right side of (2) divided by $`k`$, by the one-position densities.

Take the average over the choices of the ordered pair of slots in the **logarithms of the diagonal scales**. The same bound holds there by the three-lines theorem. Indeed, on a linearly parametrized segment of real log scales, allow complex parameters in the closed strip of real parts from zero to one. Imaginary translations contribute only the permitted diagonal unitaries. The scalar contraction is holomorphic and bounded on the strip. The bound on a segment therefore follows from the bounds at its endpoints, including all imaginary translates. Repeating this gives the bound at any finite convex combination. At the average each slot has matrix $`D^{2/k} U E^{2/k}`$. Its tensor contraction is unchanged from the original by the two product constraints. This proves (2).

## A radial comparison

Write $`Y`$ for a mean-one exponential variable. Given $`r>0`$ define $`x>0`$ by $`r=x^2/(1+x)`$. Set

```math
 \theta=\frac{r}{1+r},\qquad D_0(t)=t-\log(1+t),
 \qquad E_x(z)=x e^{-z}-\int_z^\infty \frac{e^{-s}}s\,ds,
 \qquad \psi(r)=\theta D_0(x)-E_x\left(\frac1{x(1+x)}\right).
```

For an integer $`m\ge1`$ let $`y>0`$ be the unique solution of $`\mathbb E(1+yY)^m=1+mx`$. Put $`b=mx`$, $`\tau=1/y`$, $`z_m=\tau/(1+b)`$. Define

```math
 B_{m,x}(t)=\frac1{1+b}
 \begin{cases}
  \exp(bt/(1+b)),&0\le t\le\tau,\\
  \exp(b\tau/(1+b))(t/\tau)^m,& t\ge\tau .
 \end{cases}
```

The mean $`\mathbb E B_{m,x}(Y)`$ is one. The lower branch contributes $`1-e^{-z_m}`$ and the upper branch contributes $`e^{-z_m}\mathbb E(1+yY)^m/(1+b)`$. Integration by parts gives

```math
 \frac xy=\mathbb E(1+yY)^{m-1}\le(1+mx)^{1-1/m}.
 \tag{3}
```

In particular $`x z_m\le1`$. Thus $`\log B_{m,x}(e^s)`$ is increasing and convex in $`s`$, with slope at most $`m`$. Also $`B_{m,x}(t)/(t^m/m!)`$ is nonincreasing. Under variance $`1+b`$ the mean log is

```math
 \Phi_m=\mathbb E\log B_{m,x}((1+b)Y)=D_0(b)-m E_x(z_m) .
```

Indeed extending the lower branch to the entire line gives $`D_0(b)`$, and the loss beyond $`Y=z_m`$ is the mean there of $`b(Y-z_m)-m\log(Y/z_m)`$.

We claim the following comparison with multiplicity one,

```math
 \Phi_m-\frac{D_0(mx)}{1+r}\ge m\psi(r).
 \tag{4}
```

To see it, put $`H=\log(1+x)-m^{-1}\log(1+mx)\ge0`$. By (3),

```math
 \frac{z_m}{z_1}=\frac{x(1+x)}{y(1+mx)}\le e^H .
```

Since $`E_x'(z)=e^{-z}(1/z-x)`$ in its argument, we have $`E_x(z_m)\le E_x(z_1)`$ if $`z_m\le z_1`$. Otherwise integrate in $`\log z`$ from $`z_1`$ to $`z_m`$. The derivative is at most

```math
 e^{-z_1}(1-xz_1)
 \le \frac{x}{(1+x)(1+z_1)}=\theta .
```

Hence $`E_x(z_m)-E_x(z_1)\le\theta H`$ in either case. Since $`D_0(mx)/m-D_0(x)=H`$, this proves (4).

## A scalar bound without a mesh

For $`r>0`$ we have

```math
 \psi(r)>\frac16\log(1+r^2).
 \tag{5}
```

Write $`B=1+x+x^2`$, $`C_0=(1+x)^2+x^4`$ and $`z=1/(x(1+x))`$. In the following derivative computation all quantities are functions of $`x`$. Since $`d E_x(z)/dx=x^2 e^{-z}/(1+x)^2`$ and $`\theta'=x(2+x)/B^2`$, we get

```math
 \frac{(d/dx)\psi(r)}{r\theta'}
 =\frac{D_0(x)}r+
 \frac{x}{(1+x)r\theta'}
 \left(\theta-\frac{x}{1+x}e^{-z}\right)
 \ge \frac{6+5x}{6(x+2)}
   +\frac{B}{(x+2)(1+2x(1+x)B)} .
```

The first bound uses $`\log(1+x)=2\operatorname{arctanh} u\le 2u+2u^3/(3(1-u^2))`$ at $`u=x/(2+x)`$ by the power series. The second uses $`e^{-z}\le 1/(1+z+z^2/2)`$.

The derivative of the right side of (5), divided by $`r\theta'`$, is $`B^2/(3C_0)`$. Subtracting it from the last lower bound and multiplying by $`6(x+2)C_0(1+2x(1+x)B)`$ gives

```math
 8+29x+46x^2+45x^3+24x^4-17x^5-32x^6-14x^7+8x^8+6x^9.
```

On $`0\le x\le1`$ the terms of degrees three and four cover the three negative terms. At $`x=1+t`$ this polynomial becomes

```math
 (103-179t^2+285t^4)+t(95-207t^2+701t^4)
   +598t^6+266t^7+62t^8+6t^9 .
```

Both quadratics in $`t^2`$ have negative discriminant and positive leading coefficient. The derivative comparison is therefore strict for every $`x>0`$. Both sides of (5) tend to zero at zero, proving (5).

## Choosing the covariance

Remove a block orthogonal to all the others, if present. This leaves both $`R`$ and $`Z_0`$ unchanged. More generally, a block with $`C_{ij}=0`$ for all $`j\ne i`$ can be removed from $`Z_0`$. Deleting it only decreases $`R`$ weakly by Lieb's product inequality. Strictness holds if it has any nonorthogonal contact with another block. Indeed in the two-block Gaussian product, the term with one exchanged position is $`\sum_{a,b}m_a m_b |w_a^*w_b|^2`$ above the constant one. The other terms are nonnegative squared contraction norms, by grouping Gaussian pairings according to the number of positions exchanged. Equivalently, expand the first multiplication operator in normal order as in the [orthogonal-block proof](https://github.com/1337isnot1337/solved-conjectures/blob/800cf1204e0077069cdaf7890d0164b43ca8c1ef/research/minc/marcus-interpolation/README.md). For strictness against the entire complement, the linear term of that expansion tests the derivatives of the complementary product in the directions $`w_a`$ with weights $`m_a`$. At least one derivative is nonzero, since restriction to a generic line parallel to such a direction gives a polynomial of positive degree. We can thus assume every block has at least one positive off-diagonal entry in $`C`$. In particular each individual direction meets some direction in another block, since otherwise its row in every cross block vanishes.

Set $`u(r)=x/(1+r)=1-1/(1+x+x^2)`$, with $`x`$ as above. Choose $`r_a>0`$ for each direction, writing $`u_a=m_a u(r_a)`$, so that

```math
 r_a u_a=\sum_{b\ne a}|w_a^*w_b|^2 u_b .
 \tag{6}
```

For existence start every $`r_a`$ at the minimum over $`a`$ of $`\sum_{b\ne a}|w_a^*w_b|^2 m_b/m_a`$. At each step use the current right sides to solve (6) for the new left parameters. The iterates are nondecreasing and bounded by the maximum of the same row sums since $`u`$ and $`r u(r)`$ are increasing. Their limits solve (6).

Put $`T=\sum_a u_a w_a w_a^*`$ and write $`x_a=x(r_a)`$. Then $`w_a^*Tw_a=(1+r_a)u_a=m_a x_a`$. Replace the normalized powers in $`R`$ one at a time by $`B_{m_a,x_a}(|w_a^* Z|^2)`$. Each step weakly decreases the integral. Indeed, conditional on the coordinates perpendicular to $`w_a`$, the remaining product has nondecreasing circular averages in that coordinate. Its logarithm is subharmonic by the increasing convex composition property proved above, and hence the product is subharmonic, with identically vanishing slices harmless. Both radial factors have mean one and their difference, old minus new, changes sign only from negative to positive. This proves the comparison by integration against the circular averages.

Change the Gaussian covariance to $`I+T`$ and use Jensen's inequality. The entropy cost is $`\operatorname{tr} T-\log\det(I+T)`$. Integrating the log determinant derivative and using $`w_a^*(I+sT)^{-1}w_a\ge1/(1+s m_a x_a)`$ gives

```math
 \operatorname{tr}T-\log\det(I+T)
 \le \sum_a \frac{D_0(m_a x_a)}{1+r_a}.
```

Thus (4) and (5) imply

```math
 \log R\ge\sum_a m_a\psi(r_a)>
   \frac16\sum_a m_a\log(1+r_a^2).
 \tag{7}
```

## Comparing the row sums

Write $`l_a=u_a/\sqrt{m_a}`$, $`v_i=\prod_{a\in I_i}l_a^{m_a/k}`$ and $`R_i=\sum_{j\ne i} C_{ij} v_j/v_i`$. For a fixed pair of groups with $`C_{ij}>0`$, take

```math
 h_a=\sum_{b\in I_j}|w_a^*w_b|^2 u_b/u_a,\qquad
 \bar h=\prod_{a\in I_i} h_a^{m_a/k}.
```

All $`h_a`$ are positive. In (2) use $`d_a^2=(v_i/l_a)(\bar h/h_a)`$ and $`e_b^2=l_b/v_j`$. The two product constraints hold. The sum on the right is $`k\bar h\, v_i/v_j`$. Thus $`C_{ij} v_j/v_i\le\bar h`$, also trivially for a vanishing contact. Sum over the other groups and use Hölder with weights $`m_a/k`$, then (6), to obtain

```math
 R_i\le \prod_{a\in I_i} r_a^{m_a/k}.
```

For any nonnegative matrix with diagonal one and off-diagonal row sums $`R_i`$, its permanent is at most $`\prod_i\sqrt{1+R_i^2}`$. Indeed by multilinearity in the rows it suffices to concentrate the off-diagonal mass of each row at one position. The directed cycles of length at least two in this graph are vertex-disjoint. The permanent is the product of $`1+\prod_{i\in C'} R_i`$ over these cycles $`C'`$. Each factor is bounded by $`\prod_{i\in C'}\sqrt{1+R_i^2}`$ by Hölder and comparison of the two-coordinate norms of orders $`|C'|`$ and two.

Apply this bound after diagonal similarity by the weights $`v_i`$. Convexity of $`t\mapsto\log(1+e^{2t})`$ gives

```math
 \log Z_0\le\frac12\sum_i\log(1+R_i^2)
 \le \frac1{2k}\sum_a m_a\log(1+r_a^2)
 \lt \log R
```

by (7) and $`k\ge3`$. This proves the strict comparison when blocks interact. For mutually orthogonal blocks equality follows from multiplication of the block permanents.
