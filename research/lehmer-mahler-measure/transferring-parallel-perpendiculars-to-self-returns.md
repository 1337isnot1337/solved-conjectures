# Counting self-returns forced by parallel transported tangents

Use the geometric records of the principal binary Salem packet, counted up to reversal, and the weight $`1/|\Gamma_A\cap\Gamma_B|`$ for an ordered pair of distinct lifts. Assume that distinct lifts in each component are ultraparallel. This holds in the quaternion model under $`4^{[F:\mathbb Q]}>N_{F/\mathbb Q}\mathfrak d_{E/F}`$, eventually for bounded Salem measure and growing trace degree. Every marked axis has both pure translations of the same primitive pure length $`L`$. The argument below also applies to any family of axes with these properties invariant under a discrete isometry group in real hyperbolic space of any dimension at least two. [Geometric records and stabilizer conventions](rank-one-short-perpendicular-incidence.md). [Arithmetic separation](integral-norm-plane-projections-and-explicit-collars.md).

Let $`N_1(H)`$ count the ordered pairs with parallel transported tangent lines and $`\cosh d(A,B)\le H`$; let $`N_{1,\mathrm{self}}(H)`$ restrict this to lifts of the same geometric record. Both counts are zero for $`H\le1`$. For every integer $`j\ge1`$, put
```math
 s_j=\sinh(jL/2),\qquad f_j(H)=2s_j^2(H^2-1)-1.
```
Then
```math
           N_{1,\mathrm{self}}\bigl(f_j(H)\bigr)\ \ge\ N_1(H)
           \qquad (H\ge1).                                             \tag{TS1}
```
The bound also holds separately after fixing the geometric record of the **second** source lift and restricting the self-return count to that record. In particular the actual lower bound on rank-one arcs gives
```math
 \frac{N_{1,\mathrm{self}}(f_1(H))}{m_H}
       \ \ge\ C_B^{-d}\frac{H^3}{D^2}
       \qquad(H\ge A_B^d D)                                           \tag{TS2}
```
in the even-degree, finite-split model and range of the source theorem, where $`d=[F:\mathbb Q]`$, $`D=|\mathrm{disc}(F)|`$ and $`\lambda\le B`$. Here $`m_H`$ denotes quaternion genus mass, independent of the cutoff. [Arithmetic source count](realized-rank-one-perpendiculars.md).

## The translation and its fibers

Two distinct ultraparallel axes with parallel transported tangent lines lie in a unique totally geodesic hyperbolic plane. Indeed the Lorentz subspace spanned by the two perpendicular feet and the common transported tangent direction has signature $`(2,1)`$ and contains both axes. Orient $`A`$ and use the corresponding pure translation $`g`$ on $`A`$ of length $`jL`$. It preserves this plane and fixes its orthogonal complement pointwise. Set $`B'=gB`$. The unique invariant geodesic of $`g`$ is $`A`$, hence $`B'\ne B`$. By hypothesis $`B,B'`$ are ultraparallel. They are in the same plane, are lifts of the same record, and determine the plane uniquely.

Write $`\Delta=d(A,B)`$. Choose Lorentz coordinates $`(-,+,+)`$ in this plane with the boost along $`A`$ acting on the first two coordinates and with unit normal to $`B`$ equal to $`(\sinh\Delta,0,\cosh\Delta)`$. Its inner product with its image under the boost is
```math
 1-(\cosh(jL)-1)\sinh^2\Delta
     =1-2s_j^2\sinh^2\Delta=-\cosh d(B,B').                            \tag{TS3}
```
For ultraparallel $`B,B'`$ the absolute inner product exceeds one, and the displayed expression is less than one, fixing its sign. This gives $`\cosh d(B,B')=f_j(\cosh\Delta)`$. For fixed $`(A,B)`$ the outputs from different positive $`j`$ have distinct lengths.

Fix an ordered target pair $`(B,B')`$ at distance $`u>0`$. In its plane choose $`B`$ to be the vertical axis in the upper half-plane and put the common perpendicular foot at $`i`$. The translation $`P`$ along the perpendicular carrying $`B`$ onto $`B'`$ has matrix with diagonal $`\cosh(u/2)`$ and off-diagonal $`\sinh(u/2)`$, after choosing the side of the vertical axis. Every orientation-preserving isometry of this plane taking $`B`$ onto $`B'`$ has one of the forms $`P T(t)`$ and $`P T(t)J`$, with
```math
 T(t)=\begin{pmatrix}e^{t/2}&0\\0&e^{-t/2}\end{pmatrix},\qquad
 J=\begin{pmatrix}0&1\\-1&0\end{pmatrix}.
```
The first form preserves the choice of transported unit normal: its normal inner product is $`+\cosh u`$. Equation (TS3) requires the second form. Its absolute trace is $`2\sinh(u/2)|\sinh(t/2)|`$. To have translation length $`jL`$ it must satisfy
```math
              \sinh(u/2)|\sinh(t/2)|=\cosh(jL/2).                       \tag{TS4}
```
There are at most two solutions for $`t`$. Each isometry in the plane determines its axis $`A`$ and orientation. Its extension as a pure translation into the ambient space is unique. This gives at most two oriented source pairs over each ordered target pair, in every ambient dimension.

Orienting the first axis contributes a factor two to the weighted source count even if a stabilizer reverses it. More generally, on a fiber over a representative $`y`$ with finite stabilizer, the sum of reciprocal stabilizer orders over source orbits is the fiber cardinality divided by $`|\Gamma_y|`$. Apply this to the equivariant map $`(A,\mathrm{orientation},B)\mapsto(B,gB)`$ to obtain (TS1). The geometric record is determined by its component and axis up to reversal. Thus there is no additional factor of the number of arithmetic classes.

There is a further gain for long outputs. If both signs of $`t`$ occur over one target, the quotient of their two pure translations restricts on the plane to a translation on $`B`$ of length $`2|t|`$ and fixes its orthogonal complement pointwise. Since $`L`$ is the primitive pure length on $`B`$, $`2|t|`$ must be a positive integer multiple of $`L`$. Thus the fiber has at most one element if
```math
             \sinh(u/2)>\cosh(jL/2)/\sinh(L/4).
```
On any band of source distances whose entire image satisfies this strict cutoff, the target self-return mass in the image band is at least twice the source mass.

## The endpoint inequality on the whole rank-one locus

Start at any ordered such pair and repeatedly form the new pair with $`j=1`$. All its iterates are distinct-lift pairs with parallel transported tangent lines, so their distance cosines exceed one. Write $`s=\sinh(L/2)`$. Since
```math
    f_1(H)-H=(H+1)(2s^2(H-1)-1),
```
if $`1<H<1+1/(2s^2)`$ the iterates would be strictly decreasing and bounded below by one. Their limit would be a fixed point in that interval or at one; neither exists. Consequently **every** parallel-tangent pair in this invariant family satisfies
```math
              \sinh(\Delta/2)\sinh(L/2)\ge\tfrac12.                      \tag{TS5}
```
This is the endpoint inequality of the right-angled hexagon with the roles of separation and translation made explicit. Its use on this locus requires only that the arithmetic family and all its translates have disjoint ultraparallel lifts. Skew axes retain their normal-angle parameter. The mass estimates above count perpendiculars with multiplicity across records; a uniform lower bound on the proportion of records that contribute remains open. [Kojima–Miyamoto, Lemma 3.2](https://doi.org/10.4310/jdg/1214446997). [Normal angles and general collars](common-perpendiculars-and-normal-directions.md).

## Simultaneous powers and a period-dependent multiplicity

Let $`8\le J`$ be an integer with $`JL\le2`$. The source-to-target map is injective on the union of **all oriented source pairs and all powers** $`8\le j\le J`$, before quotienting by the arithmetic group. In particular
```math
            N_{1,\mathrm{self}}(f_J(H))\ \ge\ 2(J-7)N_1(H).              \tag{TS6}
```
For $`L\le1/4`$ one may take $`J=\lfloor2/L\rfloor`$. The output cutoff is then at most $`2\sinh^2(1)(H^2-1)-1`$, independent of $`L`$, and the multiplicity grows on the order of $`1/L`$ as $`L`$ tends to zero. It holds for each fixed second source record. Applying the same estimate to self-returns permits iteration on that record as well.

In fact (TS5) gives $`\sinh^2\Delta\ge s^{-2}+1/(4s^4)`$, where $`s=\sinh(L/2)`$. Convexity gives $`s_j\ge js`$. Hence each output of length $`u`$ satisfies
```math
 \sinh^2(u/2)=s_j^2\sinh^2\Delta-1
      \ge j^2\left(1+\frac{1}{4s^2}\right)-1>\frac{j^2}{4s^2}.
```
In particular $`\sinh(u/2)>4/s`$. Since $`L\le1/4`$ and $`JL\le2`$, one has $`2\cosh(JL/2)\cosh(L/4)<4`$. Thus, for this fixed output, every candidate in the whole power range has $`|t|<L/2`$ by (TS4). For any two candidates the quotient is a pure translation on $`B`$ of displacement $`|t-t'|<L`$. By primitivity it is the identity. The resulting plane isometry determines its oriented axis and its translation length determines $`j`$. The equivariant injectivity and the two choices of orientation prove (TS6).

For example, (TS2) on the same genus now has the additional factor $`2(\lfloor2/L\rfloor-7)`$ on its right when the cutoff on the left is replaced by $`2\sinh^2(1)(H^2-1)-1`$ and $`L\le1/4`$. This improvement controls the total number of self-returns even when the return mass is concentrated on a few records.

The [all-angle transfer](self-return-counts-at-every-transported-angle.md) recovers arbitrary source axes from ordered triples of self-translates. At right angles the two self-perpendiculars share exactly one foot, and finite arithmetic stabilizers also give an ordinary pair count with polynomial loss in the trace degree.
