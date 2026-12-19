# Compact-phase escape from bounded-height rational subgroups

Supporting calculation, 2026-11-30. The real Lie-algebra and arithmetic
height estimates (CP1)–(CP7) hold in every indefinite orthogonal
signature, hence for all reciprocal inputs considered here. For Salem
inputs, an explicit bound on a subgroup's physical Lie-lattice height gives simultaneous
compact-phase avoidance of every proper connected rational subgroup
whose algebraic radical is unipotent. The reductive case uses a
trace-pairing and bracket argument followed by a Haar-phase estimate;
the nonreductive case produces a bounded-height rational isotropic
line and applies the saved parabolic angle estimate. No containment
or normalization by the arithmetic return is assumed.

The [combined statement](#5-the-combined-class-h-statement) bounds
unweighted exceptional phases. A [Gaussian loss estimate](#6-gaussian-averaging-retains-unit-mass-after-phase-removal)
then shows that half the known relative-unit lower bound survives
removal of a fixed small initial phase fraction at an exponential
root scale. A [lower Lie-height bound](#7-a-lower-physical-lie-height-for-class-h-subgroups)
also controls the conversion of absolute exterior-product estimates
to normalized angles in the Salem case. The full-shell upper bound and dynamics hypotheses
remain unproved; no Salem or Lehmer gap follows.

## 1. A quantitative real Lie-algebra statement

Let $`p,q\ge1`$, $`n=p+q\ge4`$, and $`m=n-2`$. Use physical
coordinates $`(\xi,\zeta,Y)`$, with $`Y\in\mathbb R^m`$, in which
$`Q=\xi^2-\zeta^2+Y^{\mathsf T}S Y`$ and
$`S=\mathop{\mathrm{diag}}(s_1,\ldots,s_m)`$ has $`p-1`$ signs
$`+1`$ and $`q-1`$ signs $`-1`$. Let
$`\mathfrak g=\mathfrak{so}(p,q)`$, with Frobenius inner product,
and let $`J(X)=X^{\mathsf T}`$. Transpose is an orthogonal involution
of $`\mathfrak g`$, and
$`\tau(X,Y)=\mathop{\mathrm{Tr}}(XY)=\langle JX,Y\rangle_{\mathrm F}`$.
All projectors and norms in this section act on $`\mathfrak g`$.

For $`v\in\mathbb R^m`$, define
```math
 N_v(\xi,\zeta,Y)=(-v^{\mathsf T}SY,\ v^{\mathsf T}SY,\ (\xi+\zeta)v),
 \qquad \|N_v\|_{\mathrm F}=2|v|,
 \qquad \iota_+(v)=N_v/2.
 \tag{CP1}
```
The map $`\iota_+`$ is an isometry onto the expanding abelian nilradical
$`\mathfrak n_+`$ of the isotropic-line parabolic. Write $`e_i=\iota_+(\mathbf e_i)`$,
$`f_i=e_i^{\mathsf T}`$, and
$`\iota_-(v)=\sum_i v_i f_i`$. The two families are Frobenius
orthonormal and mutually orthogonal, with
$`\tau(e_i,f_j)=\delta_{ij}`$ and
$`\tau(e_i,e_j)=\tau(f_i,f_j)=0`$.

Let $`0\ne\mathfrak h\subsetneq\mathfrak g`$ be a real Lie
subalgebra on which $`\tau`$ is nondegenerate. Let $`P_\tau`$
be its trace-orthogonal projector, and put
```math
 A=\|P_\tau\|_{\mathrm F\to\mathrm F}\ge1,\qquad
 \sigma=\|\Pi_{\mathfrak h^\perp}\iota_+\|_{\mathrm{op}}.
 \quad\text{Then}\quad
 \sigma\ge\frac1{160m^2A^3}.
 \tag{CP2}
```
Here the $`\Pi`$'s denote ordinary Frobenius-orthogonal projectors.
The zero Lie algebra has $`\sigma=1`$ and needs no argument.

We prove (CP2) by constructing a full basis inside $`\mathfrak h`$
if the claimed lower bound fails. In the orthogonal decomposition
$`\mathfrak g=\mathfrak n_+\oplus\mathfrak g_0\oplus\mathfrak n_-`$,
the middle space has dimension
$`\ell=1+m(m-1)/2\le m^2/2`$. An orthonormal basis is the boost
$`a_0=(E_{\xi\zeta}+E_{\zeta\xi})/\sqrt2`$, together with
$`w_{ij}=(E_{Y_iY_j}-s_i s_j E_{Y_jY_i})/\sqrt2`$, $`i<j`$.
Direct multiplication of the matrices in (CP1) gives
```math
 [e_i,f_i]=-a_0/\sqrt2,\qquad
 [e_i,f_j]=w_{ij}/\sqrt2\quad(i\lt j),
 \qquad
 [\mathfrak n_+,\mathfrak g_0]\subset\mathfrak n_+,\quad
 [\mathfrak n_+,\mathfrak n_+]=0.
 \tag{CP3}
```
We also use $`\|[X,Y]\|_{\mathrm F}\le
2\|X\|_{\mathrm F}\|Y\|_{\mathrm F}`$.

Suppose $`\sigma<1/(160m^2A^3)`$, so $`\sigma<1/2`$.
Set $`a=\Pi_{\mathfrak h}\iota_+`$, with columns $`a_i`$, and
$`K=\Pi_{\mathfrak h}J|_{\mathfrak h}`$. The trace restriction
identifies $`K`$ as an invertible self-adjoint operator, with
$`\|K^{-1}\|=A`$. Indeed
$`P_\tau=\iota_{\mathfrak h}K^{-1}\Pi_{\mathfrak h}J`$, where
$`\iota_{\mathfrak h}`$ is the isometric inclusion.
Since $`a^*a\ge(1-\sigma^2)I`$, the map
```math
 B=K^{-1}a(a^*a)^{-1}:\mathbb R^m\longrightarrow\mathfrak h
 \quad\text{satisfies}\quad
 \|B\|\le2A,\qquad \tau(a_i,B_j)=\delta_{ij}.
 \tag{CP4}
```
Consequently $`\iota_-^*B=I+E`$, where
$`\|E\|\le2A\sigma`$: replace $`a`$ by $`\iota_+`$ in the
last trace pairing and use $`\|\iota_+-a\|=\sigma`$.
Put $`B^0=B-\iota_-E`$. Its negative-root block is exactly $`I`$;
its positive and middle blocks, denoted $`W,V`$, have norms at
most $`2A`$.

Take the following $`\ell`$ columns in $`\mathfrak h`$:
$`c_0=-\sqrt2[a_1,B_1]`$ and
$`c_{ij}=\sqrt2[a_i,B_j]`$, $`i<j`$.
Replacing $`a_i`$ by $`e_i`$ and $`B_j`$ by $`B^0_j`$ defines
reference columns $`c^0`$. By (CP3), their middle block is the
identity and their negative block is zero. Each positive block
column has norm at most $`4\sqrt2 A`$; hence their combined
positive block $`U`$ has norm at most $`4mA`$. The reference
column map, in the preceding orthonormal decomposition, is
```math
 T=(\iota_+,c^0,B^0)
   =\begin{pmatrix}I&U&W\\0&I&V\\0&0&I\end{pmatrix},
 \qquad
 \|T^{-1}\|
 \le1+4mA+4A+8mA^2\le16mA^2.
 \tag{CP5}
```
The actual map $`\widetilde T=(a,c,B)`$ takes values in
$`\mathfrak h`$. The first and third block errors are at most
$`\sigma`$ and $`2A\sigma`$. Each middle-column error is at
most $`8\sqrt2 A\sigma`$, because
```math
 [a_i,B_j]-[e_i,B^0_j]
   =[a_i-e_i,B_j]+[e_i,B_j-B^0_j].
```
Thus the middle block error is at most $`8mA\sigma`$, and
```math
 \|\widetilde T-T\|\le10mA\sigma,\qquad
 \|T^{-1}(\widetilde T-T)\|\le160m^2A^3\sigma<1.
 \tag{CP6}
```
This makes $`\widetilde T`$ invertible, contrary to
$`\mathfrak h\subsetneq\mathfrak g`$, proving (CP2).

## 2. Arithmetic height and Salem compact holonomy

Now take the covolume-one field lattice $`\Lambda`$ of any reciprocal
input of degree $`n=2d\ge4`$ at a fixed Cartan frame, in its physical
indefinite orthogonal signature. Put
$`\mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda)`$.
For a proper nontrivial connected rational reductive subgroup $`H`$,
let $`\mathfrak h=\mathop{\mathrm{Lie}}H`$, let $`\mathcal H`$
be the physical covolume of $`\mathfrak h\cap\mathcal A`$, and
let $`D_H`$ be the absolute trace Gram determinant of an integral
basis of this saturated lattice. The [saved physical trace-projector
argument (PG1)--(PG3)](physical-subgroup-normalization.md#1-an-integral-trace-projector) gives
$`1\le D_H\le\mathcal H^2`$ and
$`\|P_\tau\|\le\mathcal H^2/D_H`$.
Restricting that ambient projector to $`\mathfrak g`$ gives
the projector used above. Hence
```math
 \sigma_H\ge\frac{D_H^3}{160m^2\mathcal H^6}.
 \tag{CP7}
```
Trace nondegeneracy here is precisely the faithful reductive
representation statement proved in the saved PG argument.

From this point through the combined statement, specialize to a Salem
input and the Lorentz signature $`(p,q)=(2d-1,1)`$, so $`S=I`$.
Write $`k=d-1=m/2`$. The actual compact Salem holonomy is
$`\mathcal M=(S^1)^k`$, as in the [saved independent-angle
argument](salem-balanced-root-dynamics.md#1-the-classical-salem-torus). Starting from the balanced direction, its phase orbit is
```math
 v(\theta)=\frac1{\sqrt k}
   \bigl(\cos\theta_1,\sin\theta_1,\ldots,
         \cos\theta_k,\sin\theta_k\bigr).
 \tag{CP8}
```
All probabilities below are for normalized Haar measure on
this torus. With $`L_H=\Pi_{\mathfrak h^\perp}\iota_+`$, choose
a unit vector $`w`$ such that
$`|L_H^*w|=\|L_H\|=\sigma_H`$.
One of the $`k`$ two-dimensional blocks of $`L_H^*w`$ has norm
at least $`\sigma_H/\sqrt k`$. Conditional on all other phases,
$`\langle w,L_Hv(\theta)\rangle`$ is a constant plus a cosine
of amplitude at least $`\sigma_H/k`$.

For $`b\in\mathbb R`$, $`a>0`$, uniform $`\theta`$, and
$`\epsilon\ge0`$, the arcsine density gives
$`\Pr(|b+a\cos\theta|\le\epsilon)
\le\min\{1,2\sqrt{\epsilon/a}\}`$.
For completeness, split the corresponding interval in $`[-1,1]`$
at zero and dominate its density by
$`(\pi\sqrt{1-|u|})^{-1}`$. If its two lengths are $`l_+,l_-`$,
the resulting bound is
$`2(\sqrt{l_+}+\sqrt{l_-})/\pi
\le4\sqrt{\epsilon/a}/\pi\le2\sqrt{\epsilon/a}`$.
Therefore
```math
 \Pr_{\mathcal M}\left(
   \frac{\mathop{\mathrm{dist}}_{\mathrm F}
        (N_{v(\theta)},\mathfrak h)}
        {\|N_{v(\theta)}\|_{\mathrm F}}\le\epsilon\right)
 \le \min\left\{1,2\sqrt{\frac{k\epsilon}{\sigma_H}}\right\}
 \le \min\left\{1,
       8\sqrt5\,m^{3/2}\frac{\mathcal H^3}{D_H^{3/2}}
                       \sqrt\epsilon\right\}.
 \tag{CP9}
```
For the trivial group the normalized distance is one.
No classification of reductive subgroups is used in (CP2) or (CP9).

The rational groups are held fixed in the original field model,
then expressed at the chosen physical frame. Moving that frame
by $`u\in\mathcal M`$ is equivalent to rotating the root direction
in (CP8). Since $`\mathop{\mathrm{Ad}}u`$ is Frobenius orthogonal,
the physical Lie wedge heights are unchanged. This is a statement
about transported groups and lattices; it does not assert that an
arbitrary real compact conjugate is rational in the original basis.
The actual torus suffices, with no replacement by the full compact
centralizer.

## 3. A simultaneous bounded-height version

Let $`M=M(P)>1`$, $`N=n^2`$, and $`B\ge1`$.
The [saved endomorphism estimate (FT3)](cartan-dynamics-interface.md#2-integral-endomorphisms-and-isometries) gives minimum
$`a_*=1/(nM^2)`$ in the full $`N`$-dimensional lattice
$`\mathcal A`$. If a rational $`r`$-plane has saturated
intersection with $`\mathcal A`$ of covolume at most $`B`$,
Minkowski's second theorem supplies $`r`$ independent vectors
of length at most
```math
 L_r(B)=\frac{2^rB}{v_r a_*^{\,r-1}},
 \qquad v_r=\frac{\pi^{r/2}}{\Gamma(r/2+1)}.
 \tag{CP10}
```
They need not be an integral basis. The precise classical dependency
is [Ben Green's original lecture notes, Theorem 3.3, printed page 27](https://people.maths.ox.ac.uk/greenbj/papers/addcomb2009-3.pdf):
the product of successive minima times $`v_r`$ is at most
$`2^r`$ times the lattice covolume. The preceding paragraph
explicitly distinguishes independent minima vectors from an integral
basis. Every minimum here is at least $`a_*`$, which gives (CP10).

Disjoint open balls of radius $`a_*/2`$ bound the number of elements
of $`\mathcal A`$ in a ball of radius $`L_r(B)`$ by
$`(1+2L_r(B)/a_*)^N`$. Counting ordered independent tuples therefore
bounds the number of such rational $`r`$-planes by
```math
 J_r(B)=
 \left(1+\frac{2^{r+1}B}{v_r a_*^{\,r}}\right)^{Nr},
 \qquad
 J(B)=\sum_{r=1}^{n(n-1)/2-1}J_r(B).
 \tag{CP11}
```
A connected algebraic subgroup in characteristic zero is determined
by its Lie algebra. Thus $`J(B)`$ bounds the number of proper
nontrivial connected rational reductive subgroups of height at most
$`B`$. This overcounts all rational subspaces and is used only as
an explicit upper bound.

Taking the union in (CP9), and dropping $`D_H\ge1`$, gives
```math
 \Pr_{\mathcal M}\left(
   \text{some such }H\text{ has }
   \frac{\mathop{\mathrm{dist}}_{\mathrm F}
        (N_{v(\theta)},\mathfrak h)}
        {\|N_{v(\theta)}\|_{\mathrm F}}\le\epsilon
                  \right)
 \le\min\{1,8\sqrt5\,m^{3/2}B^3J(B)\sqrt\epsilon\}.
 \tag{CP12}
```
In particular this exceptional probability is at most
$`\eta\in(0,1)`$ whenever
$`\epsilon\le\eta^2/(320m^3B^6J(B)^2)`$.
The trivial group can be included if $`\epsilon<1`$.

This is an unweighted Haar-phase avoidance statement. By itself,
(CP12) does not control the shell mass on exceptional phases.
Section 6 gives the additional quantitative loss bound for the known
relative-unit subseries under Gaussian root averaging. No return,
bounded-height, or near-invariance hypothesis of a closing lemma
is supplied here. The counting constants depend strongly on dimension;
this is not a degree-uniform dynamics error estimate.

## 4. Nonreductive subgroups have a separated cusp

Let $`n=2d\ge4`$, $`M=M(P)>1`$, and let $`\Lambda`$ be the covolume-one
field lattice at a Cartan frame. Put
$`\mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda)`$,
with physical Frobenius norm. The [saved transference bound](cartan-dynamics-interface.md#2-integral-endomorphisms-and-isometries) gives
$`|A|\ge a:=1/(nM^2)`$ for every nonzero $`A\in\mathcal A`$.

Let $`H<SO(E,Q)`$ be a connected rational algebraic group with
nontrivial unipotent radical and with no torus in its radical.
Write $`\mathfrak h=\mathop{\mathrm{Lie}}H`$, $`r=\dim\mathfrak h`$,
and assume the physical covolume of
$`\mathfrak h\cap\mathcal A`$ is at most $`B`$, where $`B\ge1`$.
Let $`v_r`$ be the volume of the Euclidean unit ball in dimension $`r`$.
Define

```math
 \widehat L_r=\max\left\{1,\frac{2^rB}{v_r a^{r-1}}\right\},
 \qquad C_r=r\widehat L_r(\sqrt r\,\widehat L_r^2)^r.
 \tag{NR1}
```

We claim that every unit short-root direction $`v`$ satisfies

```math
 \frac{\mathop{\mathrm{dist}}_{\rm F}(N_v,\mathfrak h)}
      {\|N_v\|_{\rm F}}
 \ge \frac{1}{4\sqrt2\,M^4 C_r^4}.
 \tag{NR2}
```

### 4.1. A small integral nilpotent in the trace radical

Minkowski's second theorem gives
$`\lambda_1\cdots\lambda_r v_r\le2^r B`$ for the Lie lattice.
All its nonzero vectors have length at least $`a`$, so it has $`r`$
linearly independent integral elements $`A_i`$ with $`|A_i|\le \widehat L_r`$.
They need not form a lattice basis. The dependency is the exact upper
bound in Ben Green's original lecture notes, Theorem 3.3, printed
page 27: <https://people.maths.ox.ac.uk/greenbj/papers/addcomb2009-3.pdf>.

For an algebraic Lie algebra whose radical $`\mathfrak u`$ is
unipotent, the kernel of the trace form
$`\tau(X,Y)=\mathop{\mathrm{Tr}}(XY)`$ on $`\mathfrak h`$ is exactly
$`\mathfrak u`$. Here is the representation argument. The unipotent
radical has a common invariant filtration of $`E`$ on whose associated
graded it acts trivially; normality makes that filtration
$`\mathfrak h`$-stable. Hence $`\tau(\mathfrak u,\mathfrak h)=0`$.
A characteristic-zero Levi factor is semisimple. Its action on the
associated graded is faithful: the kernel would otherwise act by
strictly upper-triangular matrices and be solvable, whereas a
semisimple Lie algebra has no nonzero solvable ideal. The trace form
of a faithful semisimple representation is nondegenerate, by the
weight/opposite-root calculation in the [saved trace
projector proof](physical-subgroup-normalization.md#1-an-integral-trace-projector). Trace is unchanged on passing to associated graded.
This proves the assertion about the kernel.

Consequently the integer matrix
$`G_{ij}=\mathop{\mathrm{Tr}}(A_iA_j)`$ is singular, with
$`|G_{ij}|\le \widehat L_r^2`$. Put $`s=\mathop{\mathrm{rank}}G<r`$.
Choose a nonsingular $`s\times s`$ minor and one further column.
The cofactor relation supplies a nonzero integer vector $`c\in\ker G`$
with at most $`s+1`$ nonzero coordinates. Hadamard's determinant
inequality bounds each coordinate by
$`(\sqrt s \widehat L_r^2)^s\le(\sqrt r \widehat L_r^2)^r`$.
For $`s=0`$ take a coordinate unit vector. Thus

```math
 0\ne N=\sum_i c_i A_i\in\mathfrak u\cap\mathcal A,
 \qquad \|N\|_{\rm F}\le C_r.
 \tag{NR3}
```

The cofactor relation formed on the selected independent rows is a
relation on every row, since those rows span the row space.

### 4.2. Lorentz nilpotents determine a unique isotropic line

We give the needed real linear algebra explicitly. Write $`B_Q`$ for the symmetric bilinear form associated with $`Q`$.
Let $`N\ne0`$ be a nilpotent skew-adjoint operator for a real form of
Witt index one.
If a longest Jordan chain has length $`\ell`$, its last
$`\lfloor\ell/2\rfloor`$ vectors span a totally isotropic space:
$`B_Q(N^ix,N^jx)=(-1)^iB_Q(x,N^{i+j}x)=0`$ when
$`i,j\ge\lceil\ell/2\rceil`$. Hence $`\ell\le3`$.
If $`N^2=0`$, its image is totally isotropic, so its rank is at most
one. But the rank of a skew-adjoint operator equals the rank of the
associated alternating bilinear form and is even. This would force
$`N=0`$. Therefore $`N^3=0`$, $`N^2\ne0`$, and $`\mathop{\mathrm{im}}N^2`$
is a one-dimensional isotropic space $`\ell_N`$.

Choose a Witt basis beginning with $`x`$ spanning $`\ell_N`$, followed
by a positive definite space $`Y`$, and ending with an isotropic
$`w`$ with $`B_Q(x,w)=1`$. We have $`Nx=0`$. The induced skew-adjoint
nilpotent on $`x^\perp/\mathbb Rx`$ vanishes because that quotient is
positive definite. Thus for a nonzero $`b\in Y`$, the operator has
the form

```math
 Nx=0,\qquad Ny=-\langle b,y\rangle x\quad(y\in Y),
 \qquad Nw=b.
```

There is no $`x`$ term in $`Nw`$, by skew-adjointness and $`B_Q(w,w)=0`$.
It follows that the only isotropic line in $`\ker N`$ is
$`\ell_N=\mathbb Rx`$.

The nonzero nilpotent Lie algebra $`\mathfrak u`$ has a nonzero
central element $`N_0`$. Every element of $`\mathfrak u`$ commutes
with $`N_0`$, hence preserves $`\mathop{\mathrm{im}}N_0^2`$; its
restriction there is zero because it is nilpotent. The preceding
uniqueness then shows that all nonzero elements of $`\mathfrak u`$
have the same isotropic fixed line $`\ell`$. Normality of
$`\mathfrak u`$ under $`H`$ implies that $`H`$ preserves $`\ell`$.
Using the rational integral $`N`$ from (NR3), we have
$`\ell=\mathop{\mathrm{im}}N^2`$, so this line is rational.

### 4.3. Height of the cusp and the saved angle estimate

The nonzero rank-one integral endomorphism $`N^2`$ can be written
$`N^2=x\otimes y`$, where $`x\in\Lambda`$ is a primitive generator
of its rational image and $`y\in\Lambda^\#`$ is nonzero. To see
integrality, choose any integral basis of $`\Lambda`$: each integer
column is an integer multiple of the primitive image vector, as
follows from Bezout's identity for its coordinates. Therefore

```math
 |x|\le M\|N^2\|_{\rm F}\le M C_r^2.
 \tag{NR4}
```

The first inequality uses the [saved dual minimum](cartan-dynamics-interface.md#the-normalized-dual-lattice-has-the-same-thickness)
$`\lambda_1(\Lambda^\#)\ge1/M`$. Undoing covolume normalization
gives a primitive $`x_{\rm phys}\in O_E`$ on the same isotropic line.
The [saved discriminant bound](cartan-dynamics-interface.md#exact-determinant-and-shortest-vector-thickness) implies
$`c^{2/n}=|\mathop{\mathrm{disc}}E|^{1/n}/2\le dM^2`$.
Thus

```math
 Q_Z(x_{\rm phys})=c^{2/n}|x|^2
        \le dM^4 C_r^4.
 \tag{NR5}
```

The [saved direct parabolic angle theorem (PA1)–(PA5)](rational-line-return-escape.md#5-direct-parabolic-escape-in-the-salem-case) gives
$`\mathop{\mathrm{dist}}_{\rm F}(N_v,\mathop{\mathrm{Lie}}P_\ell)/
\|N_v\|_{\rm F}\ge1/(4\sqrt2 K)`$ when
$`Q_Z(x_{\rm phys})\le Kd`$, for every unit $`v`$.
Since $`H\subset P_\ell`$, (NR5) proves (NR2).

This applies simultaneously to all such nonreductive groups of
bounded height, without counting them or assuming normalization by
the arithmetic return. The constants grow substantially with $`n`$.
No uniform dynamics discrepancy or full conjecture is proved.

## 5. The combined class-H statement

Fix $`n=2d\ge4`$, $`M=M(P)>1`$, $`B\ge1`$, and
$`\eta\in(0,1)`$. Put $`r_{\max}=n(n-1)/2-1`$, and use
$`J(B)`$ from (CP11). For $`1\le r\le r_{\max}`$, define
$`\widehat L_r`$ and $`C_r`$ by (NR1), with
$`a=1/(nM^2)`$. Set
```math
 \epsilon_{\mathrm{NR}}(B)=
 \min_{1\le r\le r_{\max}}
      \frac1{4\sqrt2\,M^4 C_r^4}.
 \tag{CE1}
```
If
```math
 0<\epsilon<\min\{1,\epsilon_{\mathrm{NR}}(B)\},\qquad
 \epsilon\le\frac{\eta^2}{320m^3B^6J(B)^2},
 \tag{CE2}
```
then a set of Haar phases of measure at least $`1-\eta`$
satisfies, simultaneously for every proper connected rational
subgroup $`H`$ whose algebraic radical is unipotent and whose
physical Lie-lattice covolume is at most $`B`$,
```math
 \frac{\mathop{\mathrm{dist}}_{\mathrm F}
      (N_{v(\theta)},\mathop{\mathrm{Lie}}H)}
      {\|N_{v(\theta)}\|_{\mathrm F}}>\epsilon.
 \tag{CE3}
```
This is the class-H condition being used here: no torus occurs in the
algebraic radical. If the unipotent radical is trivial, the group is
reductive and (CP12) applies. Otherwise (NR2) applies to every phase,
with no union count needed. The trivial subgroup has normalized
distance one. The strict first inequality in (CE2) handles the
nonreductive cutoff.

The statement is at a fixed Cartan frame, with the arithmetic groups
and lattice transported as in Section 2. It does not assume that a
closing lemma produces groups with this height bound, that its
invariance defect is below (CE2), or that its required return set has
positive measure. The large dimension-dependent subgroup count
remains visible. To remove these phases while retaining a weighted
lower bound, use the separate Gaussian estimate in Section 6 with
its explicit conditional-measure requirement.

## 6. Gaussian averaging retains unit mass after phase removal

Continue in the Salem case with $`d\ge2`$, $`k=d-1`$, and the
actual compact holonomy $`\mathcal M=(S^1)^k`$. Parameterize its
invariant mapping-torus probability $`\mu`$ by the original
logarithmic period $`t\in[0,L]`$, $`L=\log\alpha`$, and Haar
phase $`\theta`$. Let $`\mathcal E\subset[0,L]\times\mathcal M`$
be measurable and assume, for almost every $`t`$,
```math
 \mathop{\mathrm{Haar}}\{\theta:(t,\theta)\in\mathcal E\}
       \le\delta,\qquad 0\le\delta\le1.
 \tag{GS0}
```
The exceptional set is chosen at the initial point, before the root
parameter is sampled, and is independent of that parameter. It need
not be invariant under the Cartan flow or under compact rotations.

Use the [saved Gaussian shell and broad-root normalization](salem-balanced-root-dynamics.md#4-exact-unit-retention-under-a-broad-gaussian):
```math
 \mathcal C_d(g)=\frac12\sum_{\substack{x\in O_E\\ Q(x)=d}}
                   e^{-2d|\pi_-g^{-1}x|^2},\qquad
 F_d=\frac{\sqrt d}{\omega}\mathcal C_d,\qquad
 P_R F(g)=\mathbb E_{s\sim N(0,R^2)}F(gu_v(s)).
```
Here $`v`$ is the balanced unit short-root direction, $`R\ge1`$,
and $`\omega`$ is the relative-unit torsion order. The primitive
relative-unit logarithmic spacing is $`L_*`$, with
$`L/L_*\in\mathbb Z_{>0}`$. Write $`U_R(\mathcal E)`$ for only
the relative norm-one unit subseries of
$`\int_{\mathcal E}P_R F_d\,d\mu`$, including its existing
oriented factor $`1/2`$. The [saved unit unfolding](relative-unit-logarithms.md#exact-kernel-and-unfolding)
keeps these period and torsion multiplicities explicit.

Put
```math
 G_R(t,\eta)=\mathbb E_{s\sim N(0,R^2)}
    \exp\!\left[-2d\left(\frac{e^t}2s^2-\eta s+\sinh t\right)^2\right],
 \qquad |\eta|\le\sqrt{d-1}.
 \tag{GS1}
```
The variable $`t`$ here is the original unit displacement, without
the $`s`$-dependent shift used in the saved broad-root unfolding. We prove
```math
 \int_{\mathbb R}\sup_{|\eta|\le\sqrt{d-1}}G_R(t,\eta)\,dt
 \le\frac{T_d(R)}{R\sqrt d},
 \qquad
 T_d(R)=4\log R+2\log(128d)+4+5d^{1/4}.
 \tag{GS2}
```
This is a continuous bound for a unit's possible compact phases.
The discrete unit multiplicity is retained explicitly below.

### 6.1. The half-line $`t\ge-1`$

For any real quadratic $`q(s)=A s^2+B s+C`$ with $`A>0`$,
completing the square gives
```math
 \bigl|\{s:|q(s)|\le h\}\bigr|\le2\sqrt{2h/A}\qquad(h\ge0).
```
Indeed its length is $`2/\sqrt A`$ times
$`\sqrt{(D+h)_+}-\sqrt{(D-h)_+}`$ for some real $`D`$;
the difference is at most $`\sqrt{2h}`$.
Nonnegative layer-cake integration now gives
```math
 \begin{aligned}
 \int_{\mathbb R}e^{-2d q(s)^2}\,ds
 &\le 8d\sqrt{2/A}
          \int_0^\infty h^{3/2}e^{-2dh^2}\,dh
 \\ &=\frac{2^{5/4}\Gamma(5/4)}{\sqrt A\,d^{1/4}}.
 \end{aligned}
 \tag{GS3}
```
Bound the Gaussian $`s`$-density by $`1/(\sqrt{2\pi}R)`$,
and use $`A=e^t/2`$. The estimate is independent of $`\eta`$,
and hence
```math
 \int_{-1}^{\infty}\sup_\eta G_R(t,\eta)\,dt
 \le
 \frac{2^{9/4}e^{1/2}\Gamma(5/4)}
      {\sqrt\pi\,R d^{1/4}}
 <\frac5{R d^{1/4}}.
 \tag{GS4}
```
For the last constant, Jensen's inequality for an exponential random
variable gives $`\Gamma(5/4)\le1`$, while
$`(2^{9/4}e^{1/2}/\sqrt\pi)^2=16\sqrt2\,e/\pi<24<25`$.

### 6.2. The half-line $`t\le-1`$

Write $`q(s)=A s^2-\eta s+C`$, $`A=e^t/2`$,
$`C=\sinh t<0`$. Its discriminant satisfies
```math
 \Delta=\eta^2-4AC=\eta^2+1-e^{2t}\ge3/4.
 \tag{GS5}
```
For any $`b>0`$, a positive-discriminant quadratic satisfies
```math
 \int_{\mathbb R}e^{-bq(s)^2}\,ds
 \le4\sqrt{\frac{\pi}{b\Delta}}.
 \tag{GS6}
```
To see this, put $`z=\sqrt A(s-\eta/(2A))`$ and
$`D=\Delta/(4A)>0`$. The integral is
$`A^{-1/2}\int_{\mathbb R}e^{-b(z^2-D)^2}\,dz`$.
On $`z\ge0`$, $`|z^2-D|\ge\sqrt D\,|z-\sqrt D|`$.
Use this bound, reflect the negative half-line, and extend the
resulting Gaussian integral to the full line.

If $`|s|\le e^{-t}/(8\sqrt d)`$, then
```math
 |A s^2-\eta s|
 \le e^{-t}\left(\frac1{128d}+\frac18\right)
 \le\frac{33}{256}e^{-t}
 <\frac{|C|}2,
 \qquad |C|\ge\frac38e^{-t}.
 \tag{GS7}
```
Thus the region $`|q(s)|\le|C|/2`$ has
$`|s|>e^{-t}/(8\sqrt d)`$. On that region the Gaussian
$`s`$-density is at most
$`(\sqrt{2\pi}R)^{-1}
 \exp[-e^{-2t}/(128dR^2)]`$.
Apply (GS6) with $`b=2d`$. On the remaining region use
$`e^{-2dq^2}\le e^{-dC^2/4}e^{-dq^2}`$, bound the density
by its maximum, and apply (GS6) with $`b=d`$. Both resulting
constants are at most four. Uniformly in $`\eta`$,
```math
 G_R(t,\eta)\le\frac4{R\sqrt d}
 \left(
   e^{-e^{-2t}/(128dR^2)}
    +e^{-9d e^{-2t}/256}
 \right)\qquad(t\le-1).
 \tag{GS8}
```

Let $`E_1(x)=\int_x^\infty e^{-u}\,du/u`$. Substitution
$`u=a e^{-2t}`$ shows that
$`\int_{-\infty}^{-1}e^{-a e^{-2t}}dt=E_1(ae^2)/2`$.
Splitting the defining integral at one gives
$`E_1(x)\le\log_+(1/x)+e^{-1}`$.
For the two terms in (GS8), respectively,
```math
 \frac12E_1\!\left(\frac{e^2}{128dR^2}\right)
       \le\log R+\frac12\log(128d),
 \qquad
 \frac12E_1\!\left(\frac{9de^2}{256}\right)<1.
 \tag{GS9}
```
The first argument is less than one when $`R\ge1,d\ge2`$.
The second is greater than $`1/4`$, and
$`\log4+e^{-1}<2`$. Integrating (GS8) and adding (GS4)
proves (GS2).

### 6.3. Retaining unit mass after phase removal

For almost every initial Cartan time let the exceptional phase set
have Haar measure at most $`\delta`$, as in (GS0). Since its
indicator is independent of $`s`$, average the root parameter first.
For each individual relative unit, its phase integral over that
exceptional set is bounded by
$`\delta\sup_{|\eta|\le\sqrt{d-1}}G_R(t,\eta)`$.
The unit only translates $`t`$ and its compact phase. The phase
translation preserves the conditional measure bound; the pointwise
envelope no longer depends on that translation.

Nonnegative unit unfolding over the original period, with the
oriented factor $`1/2`$, torsion normalization and primitive
spacing $`L_*`$, therefore gives
```math
 U_R(\mathcal E)\le\frac{\delta\sqrt d}{2L_*}
       \int_{\mathbb R}\sup_\eta G_R(t,\eta)\,dt
 \le\frac{\delta T_d(R)}{2R L_*}.
 \tag{GS10}
```
No invariance of the exceptional set is assumed. Comparing this
with the saved relative-unit lower bound
$`U_R\ge\kappa\,\mathop{\mathrm{arsinh}}R/(R L_*)`$, where
$`\kappa=e^{-1/2}/\sqrt6`$, yields
```math
 \delta\le\frac{\kappa\,\mathop{\mathrm{arsinh}}R}{T_d(R)}
 \quad\Longrightarrow\quad
 \int_{\mathcal E^c}P_R F_d\,d\mu
 \ge\frac{\kappa\,\mathop{\mathrm{arsinh}}R}{2R L_*}.
 \tag{GS11}
```

At $`R=e^{c d}`$, with fixed $`c>0`$, the allowed exceptional
fraction in (GS11) is bounded below by a positive constant
depending only on $`c`$. Indeed $`\mathop{\mathrm{arsinh}}R
\ge\log R=cd`$, and $`T_d(e^{cd})/d`$ is uniformly bounded
for $`d\ge2`$. Thus an explicit small conditional phase fraction suffices at this
scale; no weighted-phase comparison is assumed.

The bound concerns only the known relative-unit subseries on the
lower-bound side. It does not bound the whole shell, supply the
return hypotheses of a closing theorem, or make that theorem's
dimension/quotient constants uniform.

## 7. A lower physical Lie height for class-H subgroups

This Salem-only estimate converts an absolute exterior-product bound
into a normalized Lie-algebra angle. It supplies no height upper bound
or dynamics return hypothesis.

Let $`n=2d\ge4`$, $`M=M(P)>1`$, and let $`\Lambda`$ be the
covolume-one field lattice at a Cartan frame. The [saved primal and
dual thickness bounds](cartan-dynamics-interface.md#the-normalized-dual-lattice-has-the-same-thickness) give
```math
 \lambda_1(\Lambda)\ge1/M,\qquad
 \lambda_1(\Lambda^\#)\ge1/M,\qquad
 \mathcal A=\mathop{\mathrm{End}}_{\mathbb Z}(\Lambda).
 \tag{LH1}
```
The Euclidean dual is $`\Lambda^\#`$; matrix norms are physical
Frobenius norms. Let $`H\subset SO(E,Q)`$ be a connected rational
algebraic subgroup whose algebraic radical is unipotent.
Write $`\mathfrak h=\mathop{\mathrm{Lie}}H`$,
$`\mathfrak u=\mathop{\mathrm{Lie}}R_u(H)`$, $`r=\dim\mathfrak h`$,
$`k=\dim\mathfrak u`$, and
$`\mathcal H=\mathop{\mathrm{covol}}_{\mathrm F}
(\mathfrak h\cap\mathcal A)`$.
With $`v_k=\pi^{k/2}/\Gamma(k/2+1)`$ and $`v_0=1`$, we prove
```math
 0\le k\le n-2,\qquad
 \mathcal H\ge\frac{v_k}{(2M)^k}
 \ge\bigl(M\sqrt{n-2}\bigr)^{-(n-2)}.
 \tag{LH2}
```
For the trivial group use the empty-volume convention
$`\mathcal H=1`$.

### 7.1. Integral Lorentz nilpotents have a stronger minimum

Every nonzero nilpotent
$`N\in\mathfrak{so}(2d-1,1)\cap\mathcal A`$ has
$`N^3=0`$ and $`\mathop{\mathrm{rank}}N^2=1`$, by the explicit
Witt-index-one proof in Section 4.2.
The rank-one integral operator can be written
$`N^2=x\otimes y`$, where $`x\in\Lambda`$ is primitive and
$`0\ne y\in\Lambda^\#`$. Both minima in (LH1) apply, so
```math
 \|N\|_{\mathrm F}^2
 \ge\|N^2\|_{\mathrm F}
 =|x|\,|y|\ge1/M^2.
 \quad\text{Thus}\quad \|N\|_{\mathrm F}\ge1/M.
 \tag{LH3}
```
The first inequality follows from
$`\|N^2\|_{\mathrm F}\le\|N\|_{\mathrm{op}}\|N\|_{\mathrm F}`$.
No integral basis of short vectors is used.

If $`k>0`$, the common-null-line argument in Section 4.2 places every
element of $`\mathfrak u`$ in the same isotropic-line nilradical.
In a fixed Witt basis $`(x,Y,w)`$, each such operator is
$`N_bx=0`$, $`N_by=-\langle b,y\rangle x`$, $`N_bw=b`$,
for a unique $`b\in Y`$, and $`\dim Y=n-2`$.
The map $`N_b\mapsto b`$ is injective and linear; hence
$`k\le n-2`$. Every nonzero element of
$`\mathfrak u\cap\mathcal A`$ is nilpotent, so (LH3) and
disjoint-ball packing in this $`k`$-dimensional Lie space give
```math
 \mathop{\mathrm{covol}}_{\mathrm F}
    (\mathfrak u\cap\mathcal A)\ge\frac{v_k}{(2M)^k}.
 \tag{LH4}
```
Equivalently, the radius-$`1/(2M)`$ ball injects into the flat
torus of that lattice up to its boundary.

### 7.2. The trace form controls the quotient volume

The lattice $`\mathfrak u\cap\mathcal A`$ is saturated in
$`\mathfrak h\cap\mathcal A`$, because $`\mathfrak u`$ is a
rational subspace. Choose an integral basis
$`U_1,\ldots,U_k`$ of the former and extend it to an integral
basis $`U_1,\ldots,U_k,A_1,\ldots,A_{r-k}`$ of the latter.
Let
$`B_j=A_j-\Pi_{\mathfrak u}A_j`$, with ordinary Frobenius
projection.

The trace radical of $`\mathfrak h`$ is exactly $`\mathfrak u`$,
as proved in Section 4.1 using its faithful graded
semisimple representation. Therefore
```math
 G_{ij}=\mathop{\mathrm{Tr}}(B_iB_j)
       =\mathop{\mathrm{Tr}}(A_iA_j)\in\mathbb Z,
 \qquad \det G\ne0.
 \tag{LH5}
```
The $`B_j`$ themselves need not be integral. They span a complement
to $`\mathfrak u`$ in $`\mathfrak h`$, on which the induced
trace form is nondegenerate. If $`r=k`$, take the empty
determinant to be one.

Transpose is an orthogonal operator on the ambient matrix space.
Its exterior-power inner product gives
```math
 1\le|\det G|
 =\left|\left\langle
       \bigwedge_j B_j^{\mathsf T},\,\bigwedge_j B_j
     \right\rangle\right|
 \le\left|\bigwedge_j B_j\right|_{\mathrm F}^2.
 \tag{LH6}
```
Orthogonal volume decomposition now proves
```math
 \mathcal H
 =\left|\bigwedge_iU_i\right|_{\mathrm F}
       \left|\bigwedge_jB_j\right|_{\mathrm F}
 \ge\mathop{\mathrm{covol}}_{\mathrm F}
           (\mathfrak u\cap\mathcal A).
 \tag{LH7}
```
For $`k=0`$, this recovers $`\mathcal H\ge1`$.
Combining with (LH4) proves the first lower bound in (LH2).
For $`k\ge1`$, the cube
$`[-1/\sqrt k,1/\sqrt k]^k`$ lies in the Euclidean unit ball,
so $`v_k\ge(2/\sqrt k)^k`$. Hence
$`v_k/(2M)^k\ge(M\sqrt k)^{-k}
\ge(M\sqrt{n-2})^{-(n-2)}`$, proving the second bound.

### 7.3. Absolute wedge versus normalized angle

Let $`w_H`$ be the primitive integral Lie wedge at the physical
frame, so $`\|w_H\|_{\mathrm F}=\mathcal H`$. For any nonzero
$`z\in\mathfrak{so}(2d-1,1)`$, the exact exterior identity is
```math
 \frac{\mathop{\mathrm{dist}}_{\mathrm F}(z,\mathfrak h)}
      {\|z\|_{\mathrm F}}
 =\frac{\|z\wedge w_H\|_{\mathrm F}}
        {\|z\|_{\mathrm F}\mathcal H}
 \le
 \frac{\|z\wedge w_H\|_{\mathrm F}}{\|z\|_{\mathrm F}}
       \frac{(2M)^k}{v_k}.
 \tag{LH8}
```
In particular a bound $`\|z\wedge w_H\|_{\mathrm F}\le b`$
for a unit $`z`$ gives normalized distance at most
$`b(M\sqrt{n-2})^{n-2}`$.
This controls the exterior product $`z\wedge w_H`$, not the adjoint
derivative $`\mathop{\mathrm{ad}}(z)w_H`$ or near-normalization.
It is a statement in the same physical Frobenius model, with the
saturated integral Lie wedge. A different coordinate norm or a
different normalization in an external theorem still requires its
own comparison. The factor depends on dimension and $`M`$; it
does not establish a degree-uniform dynamics estimate.

### 7.4. The whole integral Lorentz Lie lattice is thick

In fact every nonzero integral Lorentz Lie operator satisfies
```math
 X\in\mathfrak{so}(2d-1,1)\cap\mathcal A,\quad X\ne0
 \quad\Longrightarrow\quad \|X\|_{\mathrm F}\ge1/M.
 \tag{LH9}
```
For nilpotent $`X`$, this is (LH3). Otherwise its characteristic
polynomial in an integral basis of $`\Lambda`$ is $`t^a q(t)`$,
with $`q\in\mathbb Z[t]`$ monic of positive degree and
$`q(0)\ne0`$. The product of its nonzero eigenvalue moduli is
$`|q(0)|\ge1`$, so some eigenvalue has modulus at least one.
Consequently $`\|X\|_{\mathrm F}\ge\|X\|_{\mathrm{op}}\ge1>1/M`$.
The Euclidean operator norm is unchanged on complexification.
Cayley–Hamilton shows that the two cases exhaust all operators.

When a closing theorem's Lie lattice and Euclidean norm have been
identified with this physical model, each initial Cartan and compact
holonomy frame therefore lies in its Lie-lattice thick part for
$`\tau=1/(2M)\in(0,1)`$. This identification is a hypothesis of
that source comparison, not a bound on the theorem's group, quotient
or norm constants. No return displacements or full-shell upper bound
are supplied. The nilpotent argument uses Witt index one, so (LH9)
is asserted only in the Salem setting.

## 8. Written-proof review

On 2026-11-30 the coordinating and independent mathematical reviewers
passed the actual (CP1)–(CP12) Lorentz-signature draft, including the
primary Minkowski source and every block, phase and counting constant.
The coordinating and two independent reviewers passed the actual
(NR1)–(NR5) draft, including the trace-radical, nilpotent and primitive
isotropic-line arguments. An independent reviewer then passed the
combined repository proof, dependency links, (CE1)–(CE3) and README.

The coordinating reviewer and a second independent reviewer passed
the final saved all-signature extension of (CP1)–(CP7); the latter's
review was limited to that extension and its explicit Salem scope
boundary. The coordinating reviewer passed the complete CP/NR/CE repository
package and README before the Gaussian extension below. These receipts distinguish the
all-signature algebra from the Salem-only phase and nonreductive
arguments. Scoped Markdown and whitespace checks passed. No numerical
or Lean verification is claimed.

The coordinating and independent reviewers also passed the actual
(GS1)–(GS11) scratch, including the moving-time exceptional-set
argument, quadratic and Gaussian constants and primitive-unit
multiplicities. Both reviewers then passed the final saved Section 6,
updated opening and scope statements, dependency links and README.
Scoped Markdown and whitespace checks passed for the final files.

The coordinating and independent reviewers passed the actual
(LH1)–(LH8) draft, including both lattice minima, the trace-Gram
quotient volume and the distinction between exterior product and
adjoint derivative. Both reviewers also passed the final saved Section 7,
its internal and external dependency links, the updated opening and
README. Scoped Markdown and whitespace checks passed for the final files.

The coordinating and independent reviewers passed the actual
uniform-Lie-thickness (LH9) scratch, including the integral
characteristic-polynomial argument and source-norm caveat. Both reviewers
also passed the final saved Section 7.4 and README summary. Scoped
Markdown and whitespace checks passed for the final files.
