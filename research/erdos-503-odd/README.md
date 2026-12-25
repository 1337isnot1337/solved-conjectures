# Isosceles sets in dimensions 27, 35 and 43

Let $`I(d)`$ be the maximum number of points in $`\mathbb R^d`$ such that among the three distances of any triple at least two are equal. This is the convention of Erdős problem 503 at https://www.erdosproblems.com/503. We obtain

```math
I(27)=379,\qquad I(35)=631,\qquad I(43)=947.
```

The all-dimensions question remains open. The new step here concerns sets with only two distances in total.

**Theorem.** Let $`d=8s+3`$ with $`s\ge1`$ an integer, and put $`B=d(d+1)/2`$. Suppose $`a<b`$ are positive integers with $`ab\equiv2\pmod4`$. Every set in $`\mathbb R^d`$ whose nonzero squared distances belong to $`\{2a,2b\}`$ has at most $`B+1`$ points.

Lee and Yu, Theorems 1.2 and 2.4 at https://arxiv.org/abs/2612.35306, give the upper bound $`B+2`$ under these hypotheses. The quadratic refinement by Javi Lopez at https://github.com/Javilop/erdos-503-isosceles/blob/285cd1213bbd1e37275da950b72650414719cc3d/paper.tex treats $`d\equiv1\pmod4`$. Here we keep relations whose first moment may be nonzero along the remaining radical direction. This produces an extra binary coordinate. At the critical size it forces the evaluations of the constant and all homogeneous quadratic monomials to have full row rank modulo two. An integral relation on these same evaluations then gives the contradiction.

Suppose for a contradiction that there are $`N=B+2`$ points, taking a subset of that size if necessary.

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

## A nonsingular form with one extra coordinate

The polar form of $`q`$ on even words is the dot product. Its rank on $`W_0`$ is at least $`N-2d=p+1`$. But $`q`$ factors through

```math
\Psi: W_0\longrightarrow V\oplus\mathbb F_2,\qquad
w\longmapsto(T(w),z\cdot w),
```

of target dimension $`p+1`$. Hence $`\Psi`$ is surjective, the target polar form is nonsingular and $`\ker\Psi=U_0\subseteq W_0`$. Indeed the kernel lies in $`W_0\cap W_0^\perp`$ and has dimension $`d`$. Nonsingularity forces $`g`$ odd since otherwise the extra coordinate pairs with nothing. We will not need the value of $`\gamma`$.

Set $`P_0(A,B)=P(A,B)+\ell(A)\ell(B)`$. It pairs each elementary matrix with the one obtained by exchanging both indices with their symplectic partners. Thus $`P_0(J,A)=\ell(A)`$ and $`\ell(J)=1`$ since $`m`$ is odd. In particular $`P(J,A)=0`$. The target polar form therefore pairs $`(J,0)`$ with $`(A,u)`$ to give $`u`$.

The row $`z`$ lies in $`W_0`$ since it is orthogonal to $`\ker\Psi=U_0`$. Its pairing with any $`w\in W_0`$ is the last entry of $`\Psi(w)`$. Therefore $`\Psi(z)=(J,0)`$ by nonsingularity. In particular

```math
T(z)=J,\qquad \mathop{\mathrm{wt}}(z)\equiv 2\pmod4.
```

Indeed $`Q(J)=m+\binom m2=1\bmod2`$ by the elementary matrix formulas and $`m=4s+1`$. Also all products of one, two or three coordinate rows of $`Y`$ have even weight. This follows from $`U_0\subseteq W_0`$ and $`T(U_0)=0`$.

## An evaluation matrix of corank one

Take the integral matrix $`E`$ with columns indexed by the points and rows evaluating the constant one and all homogeneous quadratic monomials in the $`d`$ lattice coordinates, including the squares. It has $`1+B=N-1`$ rows. Modulo two they are

```math
\mathbf1,\qquad Y_i,\qquad z,\qquad Y_iY_j\ (i\lt j),\qquad zY_i,
```

where $`Y_i`$ now denotes coordinate row $`i`$ and products are coordinatewise. All rows have even weight by the preceding paragraph and $`z\in W_0`$.

We claim that these rows are independent over $`\mathbb F_2`$. Pair a relation with each $`Y_j`$. All groups except the last pair to zero by the vanishing moments. The last group gives the matrix $`T(z)=J`$, so the coefficients of $`zY_i`$ vanish. Now pair the remaining relation with arbitrary $`w\in W_0`$. The constant and the $`Y_i`$ pair to zero, while the pairings with $`z`$ and $`Y_iY_j`$ give exactly the independent coordinates of $`\Psi(w)`$. Surjectivity forces all their coefficients to vanish. The constant and $`Y_i`$ are independent by the lattice generation property.

Consequently $`E`$ also has rank $`N-1`$ over the rationals, and its binary kernel is spanned by the all-ones column. A primitive integral vector $`c`$ spanning its rational kernel therefore has **every entry odd**. It satisfies

```math
\sum_i c_i=0,\qquad \sum_i c_i v_i v_i^{\mathsf T}=0,\qquad
\sum_i c_i q_i=0 ,
```

the last equality following by taking a trace. This is a new choice of $`c`$. Its first moment need not vanish.

## The integral relation contradicts the weight of the last row

Put $`M=\sum_i c_i v_i`$ and $`R=\sum_i c_i q_i v_i`$. We first have $`GR\equiv0\pmod2`$. Indeed $`q_i`$ modulo two is a sum of a linear function of $`(y_i,z_i)`$ and a quadratic function of $`y_i`$ alone. This follows by expanding the integral half-norm, since the off-diagonal entries of the last row of $`G`$ are even. The first $`2m`$ coordinates of $`R`$ thus vanish modulo two, using oddness of the $`c_i`$, the vanishing moments through degree three and $`Yz^{\mathsf T}=0`$. The last coordinate is killed by $`G`$ modulo two.

Label the translated origin by $`0`$. For fixed $`i`$ sum the identity $`(u_{ij}-a)(u_{ij}-b)=ab\,\delta_{ij}`$ with weights $`c_j`$, then subtract the equation at $`i=0`$. The terms involving $`\sum c_j`$, $`\sum c_j q_j`$ and $`\sum c_j v_jv_j^{\mathsf T}`$ vanish. The constant $`\sum c_j q_j^2`$ cancels. This leaves

```math
ab(c_i-c_0)=(a+b-2q_i)v_i^{\mathsf T}GM-2v_i^{\mathsf T}GR .
```

The left side is divisible by four, and so is the last term. Since $`a+b-2q_i`$ is odd, $`v_i^{\mathsf T}GM`$ is divisible by four for every $`i`$. The $`v_i`$ generate $`\mathbb Z^d`$, hence $`GM`$ is entrywise divisible by four. Divide the display by four and reduce modulo two. As $`ab/2`$ is odd,

```math
\frac{c_i-c_0}{2}\equiv
v_i^{\mathsf T}\left(\frac{GM}{4}-\frac{GR}{2}\right)\pmod2 .
```

Thus the reduction of $`b'=(c-\mathbf1)/2`$ lies in the span of $`\mathbf1`$, the rows of $`Y`$ and $`z`$. All of them are orthogonal to $`z`$, including $`z`$ itself. On the other hand the last diagonal entry of the vanishing second moment gives

```math
0=\sum_i c_i(v_i)_d^2
\equiv \mathop{\mathrm{wt}}(z)+2 b'\cdot z
\equiv 2\pmod4 ,
```

since a square modulo four equals the parity of its base. This contradiction proves the theorem.

## Ratio calculation in dimensions 27, 35 and 43

A one-distance set has at most $`d+1`$ points. At size $`B+2>2d+3`$ the Larman–Rogers–Seidel theorem, https://doi.org/10.1112/blms/9.3.261, puts the squared-distance ratio in the form $`(\kappa-1):\kappa`$ for an integer $`\kappa\ge2`$. For $`\kappa=2`$ the Johnson bound of Bu et al., Theorem 1.1 of https://arxiv.org/abs/2610.40367, gives at most $`B`$ points. For $`\kappa\ge4`$ put $`x=(2\kappa-1)^2\ge49>d+1`$. Their Proposition 4.1 gives

```math
|X|\le (d+1)\frac{x-1}{x-d-1}\le \frac{48(d+1)}{48-d}\lt B
```

in all three dimensions. This leaves $`\kappa=3`$. We can normalize its squared distances to $`4,6`$, contradicting the theorem with $`a=2,b=3`$.

Thus the largest set with at most two distances has at most $`B+1`$ points in each of the three dimensions. Neither $`d`$ nor $`d-1`$ in these cases is an odd square minus three. By Yi's Corollary 1.5 at https://arxiv.org/abs/2611.05421 the isosceles maximum is the larger of the two-distance maximum and $`B+1`$. This gives the claimed values.

For the lower bound explicitly, take the $`B`$ vectors $`e_i+e_j`$ for $`1\le i<j\le d+1`$ in the affine hyperplane of coordinate sum two and adjoin their centroid. Distances among the vectors take only two values, and the centroid is equidistant from all of them. We do not determine whether the two-distance maximum alone is $`B`$ or $`B+1`$.

## The full odd range from 25 to 45

Combining the theorem with two earlier results gives the following uniform statement. For every odd $`d\ge 11`$ and $`ab\equiv 2\pmod4`$ as above, squared distances in $`\{2a,2b\}`$ allow at most $`B+1`$ points. The three inputs are as follows.

* For $`d\equiv 1\pmod4`$ this is the quadratic obstruction of Lopez at https://github.com/Javilop/erdos-503-isosceles/blob/285cd1213bbd1e37275da950b72650414719cc3d/paper.tex.
* For $`d\equiv 7\pmod8`$ it is Lee and Yu, Theorem 1.2 at https://arxiv.org/abs/2612.35306.
* For $`d\equiv 3\pmod8`$ it is the theorem proved here.

For every odd $`25\le d\le45`$ the preceding ratio calculation applies since $`96<d(48-d)`$ on this interval. The only odd squares minus three near this range are $`22`$ and $`46`$, so Yi's Corollary 1.5 again applies. Consequently

```math
I(d)=\binom{d+1}{2}+1\qquad (25\le d\le45,\ d\text{ odd}).
```

Lopez already states the six values in dimensions $`25,29,33,37,41,45`$. Dimensions $`31,39`$ follow directly from the cited results of Lee and Yu, Bu et al. and Yi. The remaining three dimensions use the argument here. The restriction on $`ab`$ is essential to this proof, so extending the range to higher odd dimensions would require handling further squared-distance ratios.

## Verification and scope

OpenAI Codex developed this argument for Cinna Davis on 25 December 2026. One Codex agent found the integral relation argument from the binary moment conditions. A separate Codex agent checked the quadratic identity, the rank comparison with one extra coordinate, the integral contradiction, the three numerical bounds and the hypotheses of the cited results. The authoring agent checked the combined argument. These are internal written checks. No Lean verification or external review is claimed.

The prior-work check included https://www.erdosproblems.com/forum/thread/503, https://erdosledger.com/problems/503, the papers above and related public repository records. The search did not establish priority. The full question at https://www.erdosproblems.com/503 is still open.
