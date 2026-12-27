# Constant-width bodies near a ball with an approximate axis of revolution

Research for <https://github.com/1337isnot1337/solved-conjectures/issues/3036>.
OpenAI Codex developed this argument for the project directed by Cinna Davis.
Two separate OpenAI Codex sessions checked this partial result on 27 December 2026.

Let $`K`$ be a convex body of constant width two in three dimensions.
Translate it so its support function $`1+f`$ has no component of degree
one. Write $`B`$ for the Euclidean unit ball, $`\sigma`$ for uniform
probability on the unit sphere, and put

```math
d=1-(|K|/|B|)^{1/3},\qquad
J_w(f)=\int_{S^2}|(w\times u)\cdot\nabla f(u)|^2\,d\sigma(u)
\quad (|w|=1).
```

Here $`\nabla`$ is the spherical gradient. Let $`\delta_{\rm DL}(K)`$
be the supremal packing density using translations on one lattice
coset and point inversions on another, with a common lattice.

**Theorem.** There are absolute constants $`\epsilon,c>0`$ such that
if $`0<d\le\epsilon`$ and $`J_w(f)\le\epsilon d`$ for some unit vector
$`w`$, then

```math
\delta_{\rm DL}(K)\ge\frac{\pi}{\sqrt{18}}(1+cd).
\tag{1}
```

In particular (1) holds for **every body of revolution of constant
width two with sufficiently small positive volume deficit**. Its
centered support is invariant under the rotations around its axis.
Thus $`J_w(f)=0`$ there. For these bodies even the point-inverted copy
is obtainable by a rotation and translation, since a reflection
through a plane containing the axis preserves the body.

This does not settle the local comparison for arbitrary constant-width
bodies or the global packing conjecture. The constants in (1) are
existential.

## 1. From the body to scalar fields

Suppose there were no such constants. Taking both constants tending
to zero and rotating the bodies, we obtain $`K_l`$ with $`d_l\to0`$,
$`d_l>0`$, $`J_w(f_l)/d_l\to0`$ for one fixed unit vector $`w`$, and

```math
\limsup_l\frac{\delta_{\rm DL}(K_l)/(\pi/\sqrt{18})-1}{d_l}\le0.
```

The centered bodies approach $`B`$ in Hausdorff distance. Indeed
$`f_l`$ is odd without degree one, so $`\int|\nabla f_l|^2\ge12\int f_l^2`$
by the eigenvalues of the spherical Laplacian. The volume identity
in Section 1 of the limit argument at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/LIMIT.md>
then gives $`\int f_l^2\to0`$. The support functions are equi-Lipschitz.
For instance translate any one point to zero to put each body inside
$`2B`$, then removing the degree-one harmonic only translates it by
a bounded vector. This proves uniform convergence.

Use the limiting fields and ergodic components of that argument.
Index the six oblique directions starting with zero. In the reference
frame these are the three upper contacts $`x_0,x_1,x_2`$ followed by
the corresponding lower contacts $`x_3,x_4,x_5`$. Let $`R`$ be the
uniform rotation of the frame, $`u_j=Rx_j`$, and $`P_j`$ the orthogonal
projection in three-space onto $`u_j^\perp`$. The rescaled fields have

```math
\mathbb E\big| (w\times u_j)\cdot\nabla\phi_{l,j}(0)\big|^2
=J_w(f_l)/d_l\longrightarrow0.
```

Local $`C^1`$ convergence in law and the uniform gradient bounds give
zero in the limit. By stationarity under the shifts $`h\times u_j`$
this derivative vanishes almost surely at all such shifts for $`h`$
in a countable dense set. Continuity and surjectivity of the shift
at this one contact give vanishing on its whole tangent plane. Thus
the field depends only on the coordinate along $`e_j=P_jw/|P_jw|`$.
The event $`P_jw=0`$ is null and may be discarded throughout.

Use the fixed countable subspace $`W`$ and phase lists of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/PHASES.md>.
Every plane frequency at contact $`j`$ is parallel to $`P_jw`$, since
translations perpendicular to this line fix the field. For any
fixed $`z\in W`$ off the line $`\mathbb R w`$, parallelism of $`P_j z`$
and $`P_jw`$ would give $`u_j\cdot(z\times w)=0`$. This is a null
great circle. Taking the countable union proves
$`W_j\subset\mathbb R w`$ almost surely.

## 2. Two kinds of gradient energy

We can now apply (4) of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRANSFER.md>.
In a joint ergodic component write $`a_j`$ for the mean squared gradient
of field $`j`$ and $`t_j`$ for the residual energy there. The latter is
the average over the two signs of the mean squared deviation of the
envelope gradient from its conditional mean given the individual
phase list. Put

```math
A_{j,0}=a_j-t_j,\qquad A_{j,1}=t_j,\qquad
E=\sum_j a_j .
```

Both energies are nonnegative. The expectation of $`a_j`$ over all
components and rotations is two by (8) of the limit argument.

Set $`n=R^{-1}w`$, $`s_j=x_j\cdot n`$ and $`\lambda_j=1-s_j^2`$.
Define $`h_j,g_j`$ to be the diagonal entries of the projections onto
the column spaces with rows, respectively,

```math
x_j^{\mathsf T}/\sqrt{\lambda_j},\qquad
(x_j\times n)^{\mathsf T}/\sqrt{\lambda_j}.
```

The two inequalities, used with first index zero and any $`k\ne0`$,
are

```math
\begin{aligned}
12&\ge E/2+a_0+h_k a_k+
 \sum_{j\ne0,k}(h_j A_{j,0}+g_j A_{j,1}),
\\ 12&\ge E/2+a_0+a_k+\sum_{j\ne0,k} g_j A_{j,1}.
\end{aligned}
\tag{2}
```

One has $`h_j\ge g_j\ge1/5`$. Indeed the column spaces are nested.
The rows in the second matrix are unit vectors in $`n^\perp`$.
Their frame operator on that plane has trace six and is at least
the identity. To see this, omitting the denominators only decreases
the operator, and $`\sum_j x_jx_j^{\mathsf T}=I+3e_3 e_3^{\mathsf T}`$.
The frame operator therefore has largest eigenvalue at most five
on the plane. Its inverse is at least one fifth of the identity,
giving the claimed lower bound on each diagonal of the
projection.

## 3. Why an average over the axes suffices

For each $`b=0,1`$ there is a common nonnegative function $`q_b`$ with

```math
\mathbb E[A_{j,b}\mid n]=q_b(s_j),\qquad
\frac12\int_{-1}^1(q_0(s)+q_1(s))\,ds=2.
\tag{3}
```

In detail, given $`R`$ the marginal component law at $`j`$ has a
distribution depending only on $`u_j`$, by Section 1 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/TRIPLE.md>.
It is the same kernel for all six labels. At finite scale the pair
consisting of direction and field has exactly the same law at each
label, and the marginal decomposition is under all translations
of that tangent plane in every case. Both energies are measurable
functions of this marginal law and direction alone, by Section 3 of
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/ENERGY.md>.
In particular the frequency set used to compute the conditional mean
is determined by that marginal and the fixed $`W`$. Given $`n`$, $`R`$ is
uniform on the rotations taking $`n`$ to $`w`$, so $`Rx_j`$ is uniform on
the circle with scalar product $`s_j`$ against $`w`$. This proves the first
identity. The second follows since $`s_j`$ is uniform on $`[-1,1]`$.

Take a nonnegative combination of (2), with weights depending on
$`n`$, to obtain

```math
12m(n)\ \ge\ \sum_{j=0}^5\sum_{b=0}^1 C_{j,b}(n) A_{j,b}.
\tag{4}
```

Here $`m`$ is the sum of the weights. We will use even polynomial
coefficients, with $`M=\int m(n)\,d\sigma(n)>0`$. It suffices to show

```math
P_b(v)=\frac1{6M}\sum_{j=0}^5
\mathbb E[C_{j,b}(n)\mid x_j\cdot n=\sqrt v]>1
\quad(0\le v\le1,\ b=0,1).
\tag{5}
```

At endpoints use the continuous extension of uniform circle averaging.
Indeed evenness makes the conditional average the same at either sign
of the latitude. By (3) the expectation of the right side of (4) is

```math
6M\sum_{b=0}^1\frac12\int_{-1}^1 P_b(s^2)q_b(s)\,ds
>12M,
```

a contradiction. There is no assumption about how energy is divided
between the two parts, even at one latitude.

## 4. Polynomials for the projections

Use the real matrix $`Y`$ whose rows are $`y_1^{\mathsf T},y_2^{\mathsf T}`$
and $`\sqrt{2/3}\,e_3^{\mathsf T}`$ from the limit argument. Put
$`T=Yn=(p,q,z)^{\mathsf T}`$ and

```math
K_0=YY^{\mathsf T}=\tfrac16
\begin{pmatrix}2&-1&0\\-1&2&0\\0&0&4\end{pmatrix},\qquad
Q_2=2 T^{\mathsf T}K_0^{-1}T=8(p^2+pq+q^2)+3z^2.
```

In the certificate use the following rows $`r_j`$ in order. Rows
$`0,1,2`$ use the plus sign in the three displayed expressions,
then $`3,4,5`$ use the minus sign in the same three expressions.

```math
(1,0,\pm1),\quad (0,1,\pm1),\quad (-1,-1,\pm1).
```

Thus $`x_j=Y^{\mathsf T}r_j^{\mathsf T}`$ and $`s_j=r_j T`$.
Homogenize the functions $`\lambda_j`$ as $`Q_2/2-(r_j T)^2`$, equal
to $`1-s_j^2`$ on the unit sphere. For unordered triples and pairs put

```math
\begin{aligned}
H_{ijk}&=\det(r_i,r_j,r_k)^2
 \prod_{\ell\notin\{i,j,k\}}\lambda_\ell,
\\ G_{ij}&=\det(x_i,x_j,n)^2
 \prod_{\ell\notin\{i,j\}}\lambda_\ell.
\end{aligned}
```

Let $`D_H,D_G`$ be the respective sums, and $`H_j,G_j`$ the sums
restricted to subsets containing $`j`$. Then $`h_j=H_j/D_H`$ and
$`g_j=G_j/D_G`$ almost everywhere. Indeed for any matrix of full
column rank the corresponding projection diagonal is the fraction
of the sum of squares of maximal minors using that row. This follows
by Cauchy–Binet, scaling that row by $`\sqrt{1+t}`$ and differentiating
the Gram determinant at zero. For the first matrix we may change
basis on the columns using $`Y^{-1}`$. For the second use a plane basis
in $`n^\perp`$ and observe that the area of two unnormalized rows is
$`|\det(x_i,x_j,n)|`$. In both formulas clear $`\prod_\ell\lambda_\ell`$.

The integer calculation uses $`2\lambda_j`$ in place of $`\lambda_j`$.
For $`G_{ij}`$ it also replaces the squared determinant by

```math
\det(r_i,r_j,(8p+4q,4p+8q,3z))^2.
```

This is $`72`$ times the original, because $`n=Y^{\mathsf T}K_0^{-1}T`$,
the displayed third row is $`(2K_0^{-1}T)^{\mathsf T}`$ and
$`\det K_0=1/18`$. Thus the integer denominators and numerators are
scaled by eight for the triples and by $`1152`$ for the pairs.

## 5. Tests and weights

A row of the certificate specifies a mode, a second index $`k`$,
three integers $`(a,b,c)`$, a signed power $`l`$ and a positive integer
weight. First select one inequality in (2). The following list gives
the modifications and the multiplier for clearing its denominators.

* F uses the first inequality with multiplier $`D_H D_G`$.
* G uses the second inequality with multiplier $`D_G`$.
* H uses the first inequality with each $`g_j`$ reduced to $`1/5`$,
  and multiplier $`D_H`$.
* B uses the second inequality with each $`g_j`$ reduced to $`1/5`$,
  and multiplier one.
* L uses the first inequality with $`h_j`$ reduced to $`g_j`$,
  and multiplier $`D_G`$.
* M uses the first inequality with both diagonals reduced to $`1/5`$,
  and multiplier one.

These reductions are valid by nonnegativity of both parts of the
energy. If $`l=0`$, use directional factor one. Otherwise put

```math
U=\frac{3(ap+bq+cz)^2}{a^2+b^2-ab+2c^2}.
```

This is the squared scalar product of $`n`$ with the unit vector along
$`Y^{\mathsf T}(a,b,c)^{\mathsf T}`$. Use factor $`U^l`$ for $`l>0`$ and
$`(1-U)^{-l}`$ for $`l<0`$. Multiply the selected inequality by the
specified multiplier, directional factor and integer weight. Adding
gives (4) with even polynomial coefficients. Make all polynomials
homogeneous of the same even degree $`2D`$ by inserting appropriate
powers of $`Q_2/2`$, which equals one on the sphere.

## 6. Exact integration

For a symmetric matrix $`L`$ write $`\Delta_L=\sum_{a,b} L_{ab}\partial_a\partial_b`$ in the $`T`$ coordinates. For each $`j`$ put
$`\tau=K_0r_j^{\mathsf T}`$ and $`L=K_0-\tau\tau^{\mathsf T}`$. If
$`C(T)`$ is homogeneous of degree $`2D`$, then

```math
\mathbb E[C(T)\mid s_j=s]
=\sum_{k=0}^D (s^2)^{D-k}(1-s^2)^k
   \frac{(\Delta_L^k C)(\tau)}{4^k(k!)^2},\qquad
\mathbb E C(T)=\frac{\Delta_{K_0}^D C}{(2D+1)!}.
\tag{6}
```

To verify the first formula take $`T=s\tau+\sqrt{1-s^2}\,Yv`$
with $`v`$ uniform on the unit circle in $`x_j^\perp`$.
The linear image $`Yv`$ uses the matrix $`Y(I-x_jx_j^{\mathsf T})Y^{\mathsf T}=L`$.
For a power of a linear form the expansion follows from vanishing
odd moments and the circle mean $`\mathbb E\cos^{2k}\theta=\binom{2k}{k}/4^k`$. The second formula for such powers follows from
the moment $`1/(2D+1)`$ of one spherical coordinate of degree $`2D`$.
These powers span the homogeneous polynomials by polarization.

For the first formula divide each coefficient of
$`v^{D-k}(1-v)^k`$ by $`\binom Dk`$ to express it in the Bernstein
basis of degree $`D`$ on $`[0,1]`$. The coefficients of (5) result by
summing over $`j`$ and dividing by $`6M`$. The checker stores the right
side polynomials with an additional factor of ten and uses one
common integer scale on both sides. In (6) it scales $`\tau,L,K_0`$
by $`6,36,6`$ respectively and compensates by the corresponding
powers at division. To bisect an interval, repeatedly replace the
coefficient list by the averages of adjacent entries. The successive
first entries and the reversed list of successive last entries
give the two half-interval lists by the binomial theorem. Because
the Bernstein basis is nonnegative and sums to one, a strict lower
bound on every resulting coefficient gives the same strict bound
on the whole interval.

## 7. Certificate

Here are the twelve rows in the order of Section 5. Only modes
F, G, H, B and positive powers are needed.

```text
F 3 1 0 -1 3 192388236
F 3 1 0 -1 6 528639875
F 3 1 0 -1 10 2409755419
F 3 1 0 0 6 41426298
G 1 0 0 1 6 113183724629
G 1 0 0 1 10 79445364974
G 1 1 -1 0 10 707120200
G 3 1 0 0 6 841398509
H 1 0 1 1 10 379695705
H 3 1 0 -1 10 262618276
H 4 0 1 -1 10 20259228
B 3 1 0 -1 10 511376050
```

The exact checker at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/axis-check.py>
uses the rows at
<https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ulam-packing/axis-weights.txt>
in the same directory. It needs only the Python standard library,
with assertions enabled. It obtains $`D=18`$, $`M>0`$ and, after three
rounds of bisection, the following minima over the eight intervals
and their nineteen coefficients each.

```math
\begin{aligned}
b=0:\quad&
\frac{66467640422213906703102213668406547987810038662008083761143775}
{65673758313178043652209274263331290988780857455757273767870464},

\\ b=1:\quad&
\frac{417831527965813135591252466411538155435885095147830535}
{412853312319099711861845665869755869893609348522835968}.
\end{aligned}
```

Both exceed $`253/250`$, proving (5) and hence the theorem.
A numerical linear program suggested the weights. Only the displayed
integers and the rational coefficient check are used in the proof.
