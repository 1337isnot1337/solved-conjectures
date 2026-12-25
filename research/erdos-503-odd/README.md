# The equality case for two distances in dimensions three modulo eight

Write $`d=8s+3`$, $`s\ge1`$, $`B=d(d+1)/2`$ and $`N=B+2`$. Let $`a<b`$ be positive integers with $`ab\equiv2\pmod4`$. Suppose $`N`$ points in $`\mathbb R^d`$ have all their nonzero squared distances in $`\{2a,2b\}`$.

Translate one point to zero and take the integer span of the points. We prove the following necessary conditions.

* The lattice has rank $`d`$. Its Gram matrix $`G`$ has rank $`d-1`$ modulo two.
* If $`v`$ is any integral lift in the lattice of the unique nonzero vector in the radical of the reduced Gram form, then
  $`|v|^2\equiv2(a+b)\pmod8`$. In particular the Gram determinant is divisible by two but not four.
* Modulo the radical, the reduced point set has no repetitions. In symplectic coordinates its first three moments vanish in characteristic two, and its fourth moments are determined by the alternating form.

For squared distances $`4,6`$ the norm condition reads $`|v|^2\equiv2\pmod8`$. These conditions are restrictions on possible equality cases. We do not exclude every such lattice.

## Why the equality case matters

Lee and Yu, Theorems 1.2 and 2.4 at https://arxiv.org/abs/2612.35306, give the upper bound $`N`$ under the hypotheses above. The quadratic refinement by Javi Lopez at https://github.com/Javilop/erdos-503-isosceles/blob/285cd1213bbd1e37275da950b72650414719cc3d/paper.tex rules out certain equality cases for $`d\equiv1\pmod4`$. Here we keep relations whose first moment may be nonzero along the remaining radical direction. This produces one extra binary coordinate and a nonsingular quadratic form at the critical size.

For Erdős 503 at https://www.erdosproblems.com/503 the dimensions of interest here are $`27,35,43`$. By Yi's Corollary 1.5 at https://arxiv.org/abs/2611.05421 the isosceles maximum in these dimensions is the larger of $`B+1`$ and the two-distance maximum. The Johnson bound and the relative bound in https://arxiv.org/abs/2610.40367, together with the Larman–Rogers–Seidel ratio theorem, leave only the squared-distance ratio $`2:3`$ at size $`B+2`$. We give the ratio calculation below. Ruling out the remaining equality case would determine the isosceles maximum in these dimensions.

## One free coordinate

Use the integral lattice setup of Lee and Yu. The integral squared half-distances give integral inner products by polarization. The span over the integers is discrete because it lies in the dual of the lattice on a maximal independent subset within the real span. Let $`r`$ be its rank and $`t`$ the binary rank of its Gram matrix. The form modulo two is alternating, so $`t`$ is even and at most $`d-1`$. The rank bound in their Theorem 2.4 gives

```math
N-2(r+1)\le 2\left\lfloor\frac12\binom t2\right\rfloor.
```

Put $`m=(d-1)/2=4s+1`$ and $`p=\binom{2m}2`$, an odd number. Since $`N-2(d+1)=p-1`$, the inequality forces $`r=d`$ and $`t=2m`$.

In a lattice basis take $`G\bmod 2=J\oplus0`$ where $`J`$ consists of $`m`$ exchange blocks of size two. Binary elementary basis operations lift to integral unimodular operations. Write $`e`$ for the last basis coordinate vector and $`g=G_{dd}/2`$. Write $`v_i`$ for the integral coordinate columns of the points, with reductions $`(y_i,z_i)\in\mathbb F_2^{2m}\times\mathbb F_2`$. Denote the last row by $`z`$. Put

```math
U_0=\mathop{\mathrm{span}}_{\mathbb F_2}\{\mathbf1,\text{ rows of }Y=(y_i)_i\},
\qquad W_0=U_0^\perp .
```

The augmented columns $`(1,v_i)`$ generate $`\mathbb Z^{d+1}`$, since one point is zero and the others generate the lattice. In particular $`\dim U_0=d`$. For each $`w\in W_0`$ there is an integral lift $`c`$ with

```math
\sum_i c_i=0,\qquad \sum_i c_i v_i=l e,\qquad l\bmod 2=z\cdot w.
```

Indeed start with any lift, choose $`l`$ of the indicated parity and correct the even discrepancy by twice an integral combination of the augmented columns.

Put $`C=\sum_i c_i v_i v_i^{\mathsf T}`$, $`q_i=v_i^{\mathsf T}Gv_i/2`$ and $`h=\sum_i c_i q_i=\mathop{\mathrm{tr}}(CG)/2`$. The matrix $`C_0=C-l ee^{\mathsf T}`$ has even diagonal. Let $`T(w)=\sum_i w_i y_i y_i^{\mathsf T}`$ be the top block of $`C`$ modulo two, an alternating matrix.

## Quadratic identity with the last moment retained

On the space $`V`$ of alternating $`2m`$ by $`2m`$ matrices over $`\mathbb F_2`$ put $`\ell(A)=\sum_{i=1}^m A_{2i-1,2i}`$. Use the quadratic form $`Q`$ of Lopez. For the elementary alternating matrix $`S_{ij}`$ with ones in positions $`ij,ji`$ it has $`Q(S_{ij})=J_{ij}`$ and polar pairing

```math
P(S_{ij},S_{kl})=J_{ik}J_{jl}+J_{il}J_{jk}+J_{ij}J_{kl}.
```

Indeed, writing $`F(C)=\mathop{\mathrm{tr}}(CGCG)/4+\mathop{\mathrm{tr}}(CG)^2/8`$, for an even-diagonal integral symmetric matrix $`C_0`$ the parity lemma of Lopez gives $`F(C_0)\equiv Q(T(w))\pmod2`$ here. The terms involving the last row vanish since $`Ge`$ is even. Also $`\mathop{\mathrm{tr}}(C_0G)/2\equiv\ell(T(w))\pmod2`$.

Write $`u_{ij}=q_i+q_j-v_i^{\mathsf T}Gv_j`$. Sum $`(u_{ij}-a)(u_{ij}-b)=ab\,\delta_{ij}`$ with weights $`c_i c_j`$. This gives

```math
ab\sum_i c_i^2=\mathop{\mathrm{tr}}(CGCG)+2h^2
-4l e^{\mathsf T}G\sum_i c_i q_i v_i+(a+b)l^2 G_{dd}.
```

Divide by four. On the left $`ab/2`$ is odd and $`\sum_i c_i^2\equiv\mathop{\mathrm{wt}}(w)\pmod4`$. On the right the mixed vector term becomes even. Expansion of $`F(C_0+l ee^{\mathsf T})`$ gives

```math
F(C_0)+\frac l2 e^{\mathsf T}G C_0 G e
+lg\frac{\mathop{\mathrm{tr}}(C_0 G)}2+\frac32 l^2 g^2 .
```

The second term is even. Combining the last term with the remaining linear-distance contribution gives an integer since $`a+b`$ is odd. Thus, writing $`u=z\cdot w`$ and $`\gamma=g(3g+a+b)/2\bmod2`$, we have

```math
q(w):=\frac{\mathop{\mathrm{wt}}(w)}2\bmod2
=Q(T(w))+g u\ell(T(w))+\gamma u .
```

## Rank and the sign of the sum

The polar form of $`q`$ on even words is the dot product. Its rank on $`W_0`$ is at least $`N-2d=p+1`$. But $`q`$ factors through

```math
\Psi: W_0\longrightarrow V\oplus\mathbb F_2,\qquad
w\longmapsto(T(w),z\cdot w),
```

of target dimension $`p+1`$. Hence $`\Psi`$ is surjective, the polar form on the target is nonsingular and $`\ker\Psi=U_0\subseteq W_0`$. Indeed the kernel lies in $`W_0\cap W_0^\perp`$ and has dimension $`d`$. Also $`q`$ vanishes on $`U_0`$. Nonsingularity forces $`g`$ odd since otherwise the extra coordinate pairs with nothing.

For a binary quadratic form use the sign of the sum of $`(-1)^q`$ over its space. On the space of all even words the sum is $`\Re(1+\mathrm i)^N`$. Translating by $`u_0\in U_0`$ multiplies a summand at $`w`$ by $`(-1)^{u_0\cdot w}`$. Averaging translations over $`U_0`$ therefore retains just the sum over $`W_0`$, which is $`2^d`$ times the target sum. Its sign is $`(-1)^s`$ since $`N=32s^2+28s+8`$.

On $`V`$ write $`P_0(A,B)=P(A,B)+\ell(A)\ell(B)`$. By the displayed formula for $`P`$, $`P_0`$ pairs each elementary matrix with the one obtained by exchanging both indices with their symplectic partners. Thus $`P_0`$ is nonsingular, $`P_0(J,A)=\ell(A)`$ and $`\ell(J)=1`$. In particular $`J`$ is in the radical of $`P`$. In the target the plane spanned by $`(J,0)`$ and $`(0,1)`$ is orthogonal to $`(\ker\ell,0)`$. Its generators pair to one and have quadratic values $`m(m+1)/2=1\bmod2`$ and $`\gamma`$, respectively. Its sum is $`2(-1)^\gamma`$.

It remains to compute the sign on $`\ker\ell`$. The elementary pairs between two distinct exchange blocks break into orthogonal planes with zero quadratic values on their paired basis vectors, contributing positive factors. On the $`m`$ coordinates within the exchange blocks we restrict to even weight $`j`$. The quadratic value is $`j+\binom j2\equiv j/2\pmod2`$. The sum over this part is $`\Re(1+\mathrm i)^m`$ with sign $`(-1)^s`$ since $`m=4s+1`$.

Multiplying signs forces $`\gamma=0`$. As $`g`$ is odd this means $`g\equiv a+b\pmod4`$, proving the norm condition for the last basis vector. Replacing it by any other lift adds twice a lattice vector. Its norm squared changes by a multiple of eight since its inner products are even and the lattice is even. Expanding the determinant along the last row and column gives $`\det G\equiv2\pmod4`$.

## Projected point coordinates

If $`y_i=y_j`$ for distinct indices, the word supported on $`i,j`$ is in $`W_0`$ and has $`T=0`$. The quadratic identity with $`\gamma=0`$ would give it quadratic value zero, whereas its weight is two. So the projected points are all distinct.

Since $`U_0=\ker\Psi`$, the coordinate rows of $`Y`$ have even weight, their pairwise products sum to zero, and $`T`$ applied to any coordinate row is zero. Thus all their products of degrees one through three sum to zero over the points. Also $`z\in W_0`$ because $`z`$ is orthogonal to $`\ker\Psi=U_0`$. The target polar form pairs $`(J,0)`$ with $`(A,u)`$ to give $`u`$. Therefore $`\Psi(z)=(J,0)`$ by nonsingularity, and $`\mathop{\mathrm{wt}}(z)\equiv2\pmod4`$.

Let $`Y_i`$ now denote coordinate row $`i`$ and use coordinatewise multiplication. The word $`Y_iY_j`$ is in $`W_0`$. Its pairing with a word of image $`(A,u)`$ is $`A_{ij}`$. Let $`i^*,j^*`$ denote the partners of $`i,j`$ under $`J`$. The target vector representing this functional for $`i\ne j`$ is

```math
\Psi(Y_iY_j)=(S_{i^*j^*}+J_{ij}J,\ J_{ij}).
```

Indeed the first entry has contraction zero, and substitution in the polar form gives $`A_{ij}`$. Thus for any four coordinate indices,

```math
\sum_{\nu=1}^N y_{\nu,i}y_{\nu,j}y_{\nu,k}y_{\nu,l}
= J_{ik}J_{jl}+J_{il}J_{jk}+J_{ij}J_{kl}
\quad\text{in }\mathbb F_2.
```

Here $`y_{\nu,i}`$ is coordinate $`i`$ of column $`y_\nu`$. Repeated indices give zero by the lower moments. The formula for the image also shows that $`Y_iY_j`$ has weight divisible by four, since $`Q(S_{i^*j^*})=J_{ij}`$ and $`Q(J)=1`$.

## Ratio calculation in dimensions 27, 35 and 43

A one-distance set has at most $`d+1`$ points. At size $`B+2>2d+3`$ the Larman–Rogers–Seidel theorem, https://doi.org/10.1112/blms/9.3.261, puts the squared-distance ratio in the form $`(\kappa-1):\kappa`$ for an integer $`\kappa\ge2`$. For $`\kappa=2`$ the Johnson bound of Bu et al., Theorem 1.1 of https://arxiv.org/abs/2610.40367, gives at most $`B`$ points. For $`\kappa\ge4`$ put $`x=(2\kappa-1)^2\ge49>d+1`$. Their Proposition 4.1 gives

```math
|X|\le (d+1)\frac{x-1}{x-d-1}\le \frac{48(d+1)}{48-d}\lt B
```

in all three dimensions. This leaves $`\kappa=3`$. We can normalize its squared distances to $`4,6`$, so the restrictions proved above apply with $`a=2,b=3`$.
