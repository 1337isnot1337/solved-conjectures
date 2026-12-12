# A lower bound for actual parallel-tangent perpendiculars

In the even-trace-degree, finite-split quaternion model, let $`N_1(H)`$ count ordered common perpendiculars between principal binary records with parallel transported tangents and $`\cosh\Delta\le H`$. Include self-translates and weight by the reciprocal order of the common stabilizer. Write $`m_H`$ for the proper quaternion genus mass. For a Salem number $`\lambda\le B`$ put $`F=\mathbb Q(\lambda+\lambda^{-1})`$, $`E=F(\lambda)`$, $`d=[F:\mathbb Q]`$, and $`D=|\mathop{\rm disc} F|`$. There are constants $`A_B,C_B>1`$ such that for sufficiently large $`d`$,
```math
      H\ge A_B^d D \quad\Longrightarrow\quad
      \frac{N_1(H)}{m_H}\ge C_B^{-d}\frac{H^3}{D^2}.                 \tag{LR1}
```
Along bounded-measure families with $`D^{1/d}\to\infty`$ the degree-root of the normalized count diverges already at $`H=A_B^dD`$. Many arcs can lie on one record, so this leaves open the mass that can retain disjoint tubes. [Definitions and rank-one count](rank-one-short-perpendicular-incidence.md). [Upper bounds at smaller cutoffs](gaussian-interpolation-for-short-perpendiculars.md).

## Completing a binary embedding to a marked record

Write $`y=\lambda-\lambda^{-1}`$ and $`\delta=y^2\in O_F`$. Its primary value is positive and its compact values are negative. Fix $`k\in O_F`$ such that $`w=1+2\delta k`$ has $`1<w_0\le H`$ and $`|w_\sigma|<1`$ at all compact places. Then $`\nu=k(1+\delta k)=(w^2-1)/(4\delta)`$ is integral and totally positive. In a target $`O_E\perp M_i`$ every $`b\in M_i`$ of reduced norm $`\nu`$ gives an embedding
```math
 e_b(x)=\bigl(x+\delta k(x-\bar x),\ y(x-\bar x)b\bigr).             \tag{LR2}
```
It is integral since $`y(x-\bar x)\in O_F`$ for $`x\in O_E`$. In coordinates $`x=u+yv`$ the image is $`(u+wyv,2\delta v b)`$, with norm $`u^2-w^2\delta v^2+4\delta^2v^2\nu=u^2-\delta v^2`$. Its adjoint for the full polar forms is also integral. The binary block is self-adjoint, and the adjoint of the second block sends $`z`$ to $`-y B_M(b,z)`$, where $`B_M`$ is the quaternion full polar form. Thus $`e_b e_b^\dagger`$ is an integral orthogonal projector and the entire lattice splits as $`e_b(O_E)\perp M'`$.

Rational Witt cancellation identifies the complement space with the original quaternion space. At each finite place its polar determinant is a unit by the two orthogonal decompositions of the same lattice, since $`M_i`$ is locally the determinant lattice of integral two-by-two matrices. The rational complement is split there. To see its integral type even above two, scale a nonzero isotropic vector to be primitive, say $`a`$. Unimodularity gives $`v`$ with polar pairing $`B(a,v)=1`$. Replacing $`v`$ by $`v-Q(v)a`$ splits off an integral hyperbolic plane. The remaining plane is still split rationally and unimodular, hence is also an integral hyperbolic plane. A basis swap in either plane corrects the determinant sign of a local isometry. Thus $`M'`$ belongs to the proper quaternion genus after rational transport. A rational extension of $`e_b`$ can have its determinant sign corrected by reflection in its complement. It preserves the primary sheet since $`w_0>1`$. This extension identifies the split lattice of the resulting principal binary and quaternion record with the target lattice. The full finite lattice stabilizer marking then gives a lift in the target component. [Marking and axis labels JP2–JP4](joint-binary-quaternion-packet.md).

All these planes contain the same spacelike vector $`1_E`$. On the target axis the unit timelike vector along $`y`$ is the common foot. The normalized image of $`y`$ is the other foot: its inner product with the target timelike vector is $`-w_0`$, and both are orthogonal to $`1_E`$. The distance has hyperbolic cosine $`w_0`$. The binary block is invertible. The rational plane determines $`b/w`$ from its graph over $`E`$. Since $`N_B(b/w)=(1-w^{-2})/(4\delta)`$ and $`w_0>1`$, it determines $`w`$, then $`b`$ and $`k`$. A nontrivial pure target translation moves the common target foot. Distinct choices give distinct lift orbits modulo pure translations. Divide by the finite stabilizer index and sum over target records as in RI6. The exact single-vector genus mean IS9 gives
```math
 \frac{N_1(H)}{m_H}\ge
 \frac{(4\pi^2)^d}{2D^{3/2}\zeta_F(2)}
       \sum_{\substack{k\in O_F:\ 1\lt w_0\le H\\ |w_\sigma|\lt 1\ (\sigma\ne0)}}
                   \sigma_1\bigl((k(1+\delta k))\bigr).               \tag{LR3}
```
Here $`\sigma_1`$ sums absolute norms of ideal divisors. The factor one half accounts for reversal as in RI6. [One-vector genus mean IS9](first-perpendicular-return-in-the-icosian-model.md). [Pure translation and stabilizer weights](common-perpendiculars-and-normal-directions.md).

## A uniform lower estimate in a translated box

Let $`I`$ be a fractional ideal of a totally real field and scale its embedding lattice by the reciprocals of positive box half-widths $`h_\sigma`$. Call the resulting lattice $`\Lambda`$ and write $`V=\prod_\sigma h_\sigma/N I`$, $`J=V/D`$. Its covolume is $`\sqrt D/V`$. Each nonzero vector in its Euclidean dual has product of absolute coordinates at least $`J`$, by the codifferent as in GI2. We show that every translated unit box contains at least $`c^{-d} V/\sqrt D`$ points of $`\Lambda`$ provided $`J\ge A^d`$ for absolute constants.

Fix a nonnegative smooth function $`f\le1`$ supported on $`[-1,1]`$ with integral $`b_0>0`$. Its Fourier transform satisfies $`|\widehat f(u)|/b_0\le C(1+|u|)^{-4}`$ by integration by parts. In each coordinate of a dual vector take $`a_i=0`$ for magnitude at most one, and $`a_i\ge1`$ for magnitude in $`(2^{a_i-1},2^{a_i}]`$. Put $`s=\sum_i a_i`$. A nonzero vector requires $`2^s\ge J`$. The larger box of half-widths $`2^{a_i}`$ contains at most $`1+2^{d+s}/J`$ dual vectors: two different first coordinates differ by at least $`J/\prod_{i>1}2^{a_i+1}`$ by the product bound on their difference. The relative total nonzero Fourier contribution for the product bump is at most
```math
 C_1^d J^{-1}\sum_{\substack{a_i\ge0\\ 2^s\ge J}}2^{-3s}
 \le C_2^d J^{-3},
```
using $`\sum_a2^{-s}=2^d`$. Choose $`A`$ to make this at most one half. Poisson summation for the translated bump, whose Fourier phases have modulus one, gives the lower count $`b_0^d V/(2\sqrt D)`$. This argument is uniform in the box center and its aspect ratios.

Apply the box estimate in the $`k`$ coordinates to $`H/2\le w_0\le H`$ and $`|w_\sigma|\le1/2`$ for all compact embeddings. For $`H\ge4`$ these inequalities imply the conditions in LR3. The product of the half-widths in $`k`$ is $`V=H/(2\cdot4^d |N\delta|)`$. Also $`|w_0^2-1|\ge3H^2/16`$ and $`|1-w_\sigma^2|\ge3/4`$ at compact places. Hence $`N\nu\ge c_1^{-d}H^2/|N\delta|`$. Each divisor sum includes $`N\nu`$. Factoring the box count and this minimum into LR3 gives a lower bound $`c_2^{-d} H^3/(D^2 |N\delta|^2)`$ when $`H\ge 2(4A)^d D |N\delta|`$. We used $`\zeta_F(2)\le\zeta(2)^d`$. Finally $`|N\delta|=|P(1)P(-1)|=\exp(o_B(d))`$ for the minimal polynomial $`P`$ of $`\lambda`$ by RC3. This proves LR1. [Order discriminant RC3](relative-lvalue-damping.md).

For comparison, GI1 bounds the number of all rank-one signed determinants by $`C^d H/\sqrt D`$ when $`H\ge D`$. Applying RI4–RI6 gives the companion upper bound $`N_1(H)/m_H\le C_{B,\epsilon}^dD^{-2}H^{3+\epsilon}`$ in that range, for each fixed $`\epsilon>0`$. Thus the constructed perpendiculars already attain the large-cutoff discriminant and height powers of the upper estimate, up to an arbitrarily small height loss. The interval between the proven sparsity range $`H\le D^{3/5-\eta}`$ and the lower-bound range of LR1 remains open.
