# One congruence level isolates all parallel-tangent returns up to a prescribed length

Fix a Salem number $`\lambda\le B`$ with totally real trace field $`F`$ of degree $`d\ge2`$, its quadratic norm extension $`E/F`$, and the maximal integral finite-split quaternion model in hyperbolic dimension five. Fix $`H>1`$. There is an explicit squarefree level $`\mathfrak n`$ depending only on the datum and $`H`$. For every ordered pair of marked base records and every positive-length base perpendicular with $`\cosh\Delta\le H`$, the total reciprocal-stabilizer weight of its lifts whose endpoints retain their primitive periods is

```math
 \begin{cases}
 C_{\mathfrak n}/|J|,&\text{parallel transported tangent lines},
 \\ 0,&\text{otherwise}.
 \end{cases}                                                         \tag{SL1}
```

Here $`J`$ stabilizes the ordered oriented base arc and $`C_{\mathfrak n}=\prod_{\mathfrak p\mid\mathfrak n}q(q+1)`$ with $`q=N\mathfrak p`$. The equality holds in the connected cover of the component carrying the arc. It applies simultaneously to any subwindow or singleton length in this height range, including equal base labels. For the reflection self-returns constructed in URC1–URC3 all these lifted arcs lie on their own same elevated records. [Primitive sheet classification, weights and reflection lifts PLR1–PLR5](primitive-lifts-of-a-fixed-rank-one-perpendicular.md).

## The signed squareclass of a rank-two arc

Let $`P_A,P_B`$ be the binary axis planes in the six-dimensional space $`V`$, with integral orthogonal projectors $`p_A,p_B`$. They are rationally isometric to the binary norm form $`P`$. A positive-length arc has rank one or two according to the rank of $`L=(1-p_A)|_{P_B}`$. In rank two define

```math
 t=\det T,\qquad T=L^\dagger L
 =1-(p_A|_{P_B})^\dagger(p_A|_{P_B}).
```

The projectors preserve the common lattice, so $`T`$ is an integral endomorphism of the projective binary lattice and $`t\in O_F`$. At the distinguished place $`t_0=-\sinh^2\Delta\sin^2\theta<0`$, where $`\theta`$ is the transported tangent angle. At every compact place its factors are the two eigenvalues of a positive contraction, and both are nonzero. Hence $`0<t_\sigma\le1`$ there and $`0<|N_{F/\mathbb Q}t|\le H^2-1`$. For distinct such integers the absolute difference at every compact embedding is less than one. The nonzero integer norm of the difference gives $`|t_0-t'_0|>1`$, so fewer than $`H^2+1`$ distinct determinant values can occur. [Primary and compact projection eigenvalues AX3–AX5](integral-norm-plane-projections-and-explicit-collars.md#2-the-primary-eigenvalues-and-a-first-separation).

Write $`W=(P_A+P_B)^\perp`$. The determinant of the quaternion norm form is square, as seen in its diagonal form $`\langle1,-a,-b,ab\rangle`$. Thus $`\det V\equiv\det P`$ modulo squares. The span is the orthogonal sum of $`P_A`$ and $`LP_B`$, the latter with Gram determinant $`\det P\cdot t`$ modulo squares. It follows that

```math
          \frac{\det W}{\det P}\equiv t \pmod{(F^\times)^2}.          \tag{SL2}
```

At a good prime PLR2 therefore retains precisely two marked sheets for this arc when $`t`$ is a residue square and none when it is a nonsquare.

## Choosing the level by quadratic reciprocity

Set $`\delta=(\lambda-\lambda^{-1})^2`$ and let $`\ell`$ run over rational primes. Define

```math
 \begin{gathered}
 X=\max\{H^2,256^{d-1}(1+B)^8\},\qquad
 n=2^{d+2}\prod_{\ell\le X}\ell,\qquad a=1-n^2\delta,
 \\ \mathfrak n=\prod_{\mathop{\mathrm{ord}}_{\mathfrak p}(a)\ {\rm odd}}
                      \mathfrak p,\qquad Q=N\mathfrak n .
 \end{gathered}                                                       \tag{SL3}
```

The algebraic integer $`\delta\ne0`$ has $`\delta_0>0`$ and compact conjugates of absolute value at most four. Its absolute norm is at least one, so $`\delta_0\ge4^{1-d}`$. Consequently $`a_0<0`$ and all compact conjugates of $`a`$ are positive. Since $`a\equiv1\pmod{4O_F}`$, its signed field norm is one modulo four, while its absolute norm is three modulo four. In particular $`\mathfrak n`$ is nontrivial. Every prime dividing $`a`$ has residue characteristic greater than $`X`$, since $`a`$ is one modulo every rational prime up to $`X`$. Its norm also exceeds $`X`$. Since $`\delta\equiv n^{-2}\pmod{\mathfrak p}`$ at such primes, $`E=F(\sqrt\delta)`$ splits there and the binary residue type is split.

For any rank-two determinant $`t`$ apply the Hilbert product formula $`\prod_v(a,t)_v=1`$ over $`F`$. Its distinguished real factor is $`-1`$ and all other real factors are one. At a dyadic place $`a`$ is square by Hensel's lemma at one, since $`\mathop{\mathrm{ord}}_v(a-1)>2\mathop{\mathrm{ord}}_v(2)`$. At any odd prime dividing $`t`$ the residue characteristic is at most $`|N_{F/\mathbb Q}t|\le H^2`$, so $`a`$ is one modulo the prime and is a square unit. At all other odd places $`t`$ is a unit. If it is a nonsquare unit then its square root generates the unramified quadratic extension and its local norm group is the set of elements of even valuation. If it is square the symbol is one. Writing $`\chi_{\mathfrak p}(t)`$ for the quadratic character of the unit residue at a prime dividing $`a`$, this gives

```math
                \prod_{\mathfrak p\mid\mathfrak n}
                            \chi_{\mathfrak p}(t)=-1 .                 \tag{SL4}
```

This uses the global reciprocity law for the quadratic Hilbert symbol and its local norm criterion. In particular at least one prime of the selected level eliminates this rank-two arc. This holds for every determinant in the window without enumerating the arcs.

At each prime in SL3 the uniform bound PLR3 applies. Each ordered rank-one arc has exactly $`q(q+1)`$ admissible sheets there, and each axis separately has $`2+q^2(q+1)^2`$. The connected component realizes the full product of the local sheet sets. Correct the spinor norm of each local transporter independently in the stabilizer of the marked binary plane, prescribe all these open conditions at once, and use strong approximation for $`\mathrm{Spin}(V)`$ with the old integral level elsewhere, as in PLR1. Conversely a sheet over the product level is determined by its local coordinates by the Chinese remainder theorem. The primitive period at an axis may in general be lifted by a translation followed by a finite rotation. At these good primes every local sheet fixed by such a twist is already fixed by the pure primitive translation, by the PLR1 criterion. Hence every product of locally eligible sheets retains the original primitive period. SL4 leaves no product sheet for a rank-two arc. For rank one there are exactly $`C_{\mathfrak n}`$, so the ordered arc weights sum to $`C_{\mathfrak n}/|J|`$ by orbit–stabilizer. This proves SL1.

## The operator on sheets and its normalization

In the counting-measure Hilbert space of sheets, give each axis $`A`$ the indicator $`e_A`$ of the sheets preserving its primitive marked period. These indicators yield a positive semidefinite Gram matrix for any finite family of axes in the same component. Its diagonal entries are

```math
 D_{\mathfrak n}=\prod_{\mathfrak p\mid\mathfrak n}
                     (2+q^2(q+1)^2).
```

For pairs in the positive-length window the off-diagonal entries equal $`C_{\mathfrak n}`$ for parallel transported tangents and zero for nonparallel ones. Consequently the total weighted parallel-tangent count on the base equals the full positive primitive-ended count upstairs divided by $`C_{\mathfrak n}`$ in any such window. For general equal base labels, two primitive elevations contributing at the ends may be different. In the URC reflection case the transporting element fixes the common orthogonal three-space pointwise at every prime of the level and the arc returns to the same elevated record.

The primitive geodesic mass upstairs equals $`D_{\mathfrak n}`$ times the base mass by PLR4 and the product argument. On normalizing each indicator to unit norm, its positive off-diagonal value is

```math
    \frac{C_{\mathfrak n}}{D_{\mathfrak n}}
      =Q^{-2}\exp\!\left(-O_B\!\left(\frac d{\log X}\right)\right),
       \qquad \log Q\le C_B d X .                                    \tag{SL5}
```

Indeed the product of rational primes up to $`X`$ is at most $`4^{2X}`$. In each dyadic interval $`(m,2m]`$ their product divides $`\binom{2m}m\le4^m`$, and the largest dyadic endpoint needed is at most $`2X`$. At each embedding $`|a|\le(2+B)^2 n^2`$, proving the norm bound since $`Q\le|N_{F/\mathbb Q}a|`$. There are at most $`\log Q/\log X`$ prime factors, all with $`q>X`$. Hence $`\sum_{\mathfrak p\mid\mathfrak n}q^{-1}\le C_Bd/\log X`$. The factor left after extracting each $`q^{-2}`$ from the ratio in SL5 equals $`(1+1/q)^{-1}(1+2/[q^2(q+1)^2])^{-1}`$. Taking logarithms proves the estimate. When $`(\log H)/d\to\infty`$, the normalized entry is $`(1+o(1))Q^{-2}`$.

The original theta kernel pulled back to the selected cover gives identical synthesis after division by $`D_{\mathfrak n}`$, by the same degree-one period and weight calculation as PLR4. The sheet indicators provide additional level-dependent data. SL1 determines the genuine geometric count from them. Estimating their coupling to period energy strongly enough to imply an absolute Salem gap remains open.

## What survives projection to the base level

At every prime of this level the six-space is the orthogonal sum of three hyperbolic planes. The number of marked sheets at that prime is

```math
 N_{\mathfrak p}=q^4(q^2+q+1)(q^2+1),\qquad
 N_{\mathfrak n}=\prod_{\mathfrak p\mid\mathfrak n}N_{\mathfrak p}.
```

To see this, use coordinates $`(x,y)`$ in two three-spaces with quadratic form $`x\cdot y`$. There are $`(q^3-1)(q^2+1)`$ nonzero isotropic vectors: when $`x\ne0`$ there are $`q^2`$ choices for $`y`$, and when $`x=0`$ there are $`q^3-1`$ allowed choices. Each first vector has $`q^4`$ isotropic partners with pairing one, obtained from a fixed partner by choosing its component in the orthogonal four-space and then correcting its norm along the first vector. Dividing the number of pairs by the $`q-1`$ determinant-one rotations of the split binary plane gives the number of marked binary planes. The connected orbit contains them all.

Write $`P_{\rm const}`$ for projection to the constant functions on the sheet space, $`f_A=e_A/\sqrt{D_{\mathfrak n}}`$ and $`f_A^0=(1-P_{\rm const})f_A`$. The projection is independent of the axis and has squared norm

```math
 \|P_{\rm const} f_A\|^2
   =D_{\mathfrak n}/N_{\mathfrak n}
   =Q^{-4}\exp\!\left(O_B\!\left(\frac d{\log X}\right)\right).       \tag{SL6}
```

The ratio at one prime is $`q^{-4}`$ times $`[(1+1/q)^2+2/q^4]/[(1+1/q+1/q^2)(1+1/q^2)]`$, so the error follows from the prime sum in SL5. In particular the centered Gram entry for a positive-length pair in the window is

```math
 \langle f_A^0,f_B^0\rangle
 =\begin{cases}
 C_{\mathfrak n}/D_{\mathfrak n}-D_{\mathfrak n}/N_{\mathfrak n}>0,
      &\text{rank one},
 \\ -D_{\mathfrak n}/N_{\mathfrak n}<0,&\text{rank two}.
 \end{cases}                                                         \tag{SL7}
```

For strict positivity, at each prime $`q\ge3`$ the local diagonal count $`2+q^2(q+1)^2`$ is at most $`2q^4`$, whereas $`q(q+1)N_{\mathfrak p}\ge q^{10}>4q^8`$. The centered entries distinguish the two geometric types by sign, while every test function pulled up from a constant on the sheets pairs to zero with each $`f_A^0`$. This last statement is a finite covering-space orthogonality assertion. It does not estimate the pairing against a new theta vector varying on the sheets.
