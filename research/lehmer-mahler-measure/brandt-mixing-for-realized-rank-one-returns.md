# Brandt correspondences and the probability of rank-one returns

Let $`d=[F:\mathbb Q]`$ be the even degree of a Salem trace field, $`D=|\mathop{\mathrm{disc}}F|`$, and $`B`$ the totally definite quaternion algebra split at every finite place. Fix a bound $`B_0`$ for the Salem number. On the principal binary slice let $`p_1(H)`$ be the auxiliary probability of a record incident to a rank-one perpendicular of height $`\cosh\Delta\le H`$. Along bounded-measure sequences with $`d\to\infty`$ and $`D^{1/d}\to\infty`$, there are constants $`C_0,C_1`$ depending only on $`B_0`$ such that eventually
```math
             1-p_1(H)\le C_1^d D^{-1/2}\qquad(H\ge C_0^dD).          \tag{BM1}
```
The ordinary probability of an incident record tends to one, and the degree-root of the complementary probability tends to zero. The count includes self- and cross-returns. For cross-returns, keeping a mutually disjoint subfamily requires deleting only one endpoint of each edge. BM1 controls incidence in the full slice and leaves that selection problem open. [Realized planes and the norm in LR2–LR3](realized-rank-one-perpendiculars.md). [Previous degree-root bound SC1](semicircle-second-moment-of-rank-one-returns.md).

## Fixing the right order

Put $`G=B^1`$, the reduced-norm-one group. Fix a maximal order $`R`$ and put $`K=\widehat R^1`$. Define
```math
 Y_R=G(F)\backslash G(\mathbb A_f)/K,\quad I_x=B\cap x\widehat R,\quad
 u_x=|G(F)\cap xKx^{-1}|,\quad M_R=\sum_{[x]\in Y_R}u_x^{-1}.
```
Give $`Y_R`$ the probability weights $`1/(M_Ru_x)`$. Every proper-genus lattice with right order $`R`$ is some $`I_x`$. Locally it is a principal right $`R_v`$-ideal of unit norm ideal. A right order unit adjusts the local generator to exact norm one by determinant surjectivity on $`\mathrm{GL}_2(O_v)`$, including at dyadic places. Conversely $`I_x`$ lies locally in the proper genus by conjugacy of maximal orders and left norm-one multiplication.

The finite group $`P_R=N_{B^\times(F)}(R)/F^\times`$ acts on $`Y_R`$ by conjugation. Its orbits are the proper-isometry classes with this right-order type. Indeed a rational proper isometry has the form $`z\mapsto azb^{-1}`$ with equal reduced norms. Between lattices of right order $`R`$, $`b`$ normalizes $`R`$ and $`ab^{-1}`$ has norm one. The map from the proper stabilizer of $`I_x`$ onto the stabilizer of $`[x]`$ in $`P_R`$ is surjective by this description and has kernel of order $`u_x`$. Thus the sum of reciprocal stabilizers in this type is $`1/|P_R|`$ times the corresponding unnormalized $`Y_R`$-mass, also after restriction to any isometry-invariant event. The full proper-genus probability is a mixture of these $`Y_R`$ probabilities. [Proper isometries and right orders US4–US5](unit-representing-packet-mass.md#2-quaternion-types-and-unit-scaled-order-lattices).

All the $`M_R`$ are equal: each is the Haar volume of the compact quotient $`G(F)\backslash G(\mathbb A_f)`$ divided by that of $`K`$. The groups $`K`$ are locally conjugate by elements of $`B_v^\times`$, and conjugation preserves Haar measure since its adjoint determinant on the trace-zero subspace is one. Write $`M`$ for the common mass and $`a_R=|R^1|`$. A norm-one vector in $`I_x`$ generates it locally as a right ideal and belongs to $`G(F)`$. Hence the function counting such vectors is $`a_R\mathbf{1}_{[1]}`$ and its mean on $`Y_R`$ is $`1/M`$, since $`u_1=a_R`$. The same is true on the full mixture. At $`\nu=1`$ the exact genus mean IS9 therefore gives
```math
                        M=\frac{D^{3/2}\zeta_F(2)}{(4\pi^2)^d}.       \tag{BM2}
```
[Exact individual-vector mean IS9](first-perpendicular-return-in-the-icosian-model.md#rank-one-pairs-and-the-contribution-with-no-saving).

## The exact-norm Brandt correspondence

For $`\nu\in O_F`$ totally positive choose $`b\in B^\times(F)`$ of norm $`\nu`$ by the reduced norm theorem. Set $`\mathcal D_\nu=\{y\in\widehat R\cap B^\times(\mathbb A_f):N_B(y)=\nu\}`$ and define
```math
                 (T_\nu f)([x])=\sum_{y\in\mathcal D_\nu/K}f([b^{-1}xy]).
```
Changing $`x`$ on the right by $`K`$ permutes the summands; rational conjugation by $`b`$ preserves $`G(F)`$. At a finite place of residue size $`q`$ and valuation $`e=v(\nu)`$ the cosets are the index-$`q^e`$ sublattices of $`O_v^2`$ via matrix image. A lattice of that index has a basis of determinant exactly $`\nu`$ and any two such bases differ by $`\mathrm{SL}_2(O_v)`$. Triangular normal form counts $`1+q+\cdots+q^e`$ sublattices. Thus $`T_\nu`$ has degree $`\sigma_1((\nu))`$.

Let $`X_\nu(x)`$ count vectors of exact norm $`\nu`$ in $`I_x`$. A coset counted by $`T_\nu\mathbf{1}_{[1]}`$ satisfies $`xy=b\gamma k`$ for $`\gamma\in G(F)`$ and $`k\in K`$. Its rational vectors $`b\gamma`$ form one right $`R^1`$-orbit, and all vectors counted by $`X_\nu`$ occur. Hence
```math
 X_\nu=a_RT_\nu\mathbf{1}_{[1]},\qquad
                 \mathbb E_R X_\nu=\frac{\sigma_1((\nu))}{M}.         \tag{BM3}
```
For the mean, $`T_\nu`$ is convolution by the indicator of $`b^{-1}\mathcal D_\nu`$ in $`G(\mathbb A_f)`$ (normalize $`\mathop{\mathrm{vol}}(K)=1`$) followed by pullback under $`x\mapsto b^{-1}xb`$. Both right translations and this rational conjugation preserve quotient measure. Consequently $`T_\nu`$ multiplies the mean by its degree.

## Tempered spectrum and the local norm

Every nonconstant irreducible constituent occurring on $`Y_R`$ is tempered at each finite place. View its functions as automorphic functions on $`G(\mathbb A)`$ invariant under $`G(F\otimes\mathbb R)`$ and $`K`$. The group is anisotropic over $`F`$, so the cusp condition is vacuous. The inclusion $`B^1\hookrightarrow B^\times`$ induces an isomorphism on derived groups. Labesse–Schwermer, Theorem 5.2.2, lifts the constituent to a cuspidal automorphic representation of $`B^\times`$. Their central character can be chosen trivial here. Indeed if $`z\gamma\in B^1(\mathbb A)`$ for $`z`$ central adelic and $`\gamma\in B^\times(F)`$, then $`N_B(\gamma)=z^{-2}`$ is everywhere locally a square and hence a square $`s^2`$ in $`F`$. Thus $`z\gamma=(zs)(\gamma/s)\in\mu_2(\mathbb A)G(F)`$. The adelic center $`\mu_2(\mathbb A)`$ acts trivially by the stated level and infinity invariance. Consequently the trivial global central character extends the required character in their construction. [Labesse–Schwermer, §§5.1–5.2](https://arxiv.org/pdf/1812.03033#page=10).

A character of $`B^\times`$ factors through reduced norm and restricts trivially. The trivial representation in the homogeneous adelic quotient consists of the constants. Every other lift transfers by Jacquet–Langlands to a cuspidal $`\mathrm{GL}_2`$ representation of parallel weight two: at each real place the lift is trivial on both the norm-one group and the center, which generate the real quaternion multiplicative group. Blasius proves temperedness at every finite place for these Hilbert modular representations, including in even degree when every finite factor is principal series. At the split finite places restriction to $`\mathrm{SL}_2(F_v)`$ preserves temperedness, since its product with the center has finite index in $`\mathrm{GL}_2(F_v)`$ and the central character is unitary. [Jacquet–Langlands and the definite weight-two transfer](https://arxiv.org/abs/1010.5727). [Blasius, Theorem 1](https://arxiv.org/pdf/math/0511007#page=1).

The norm of the local convolution on the tempered spectrum is at most $`(e+1)q^{e/2}`$. By weak containment it suffices to check the regular norm on $`G(F_v)`$. The indicator of $`b^{-1}\mathcal D_{\nu,v}`$ averages over $`K_v`$ on the right and $`b^{-1}K_vb`$ on the left. These two quotient spaces of vertices identify with the corresponding parity classes of the $`(q+1)`$-regular Bruhat–Tits tree: the base vertices are the homothety classes of $`O_v^2`$ and $`b^{-1}O_v^2`$, with stabilizers $`K_v`$ and $`b^{-1}K_vb`$ in $`\mathrm{SL}_2(F_v)`$. Their Haar volumes agree. By Smith normal form the index-$`q^e`$ sublattices give each vertex at distance $`e,e-2,\ldots`$ from the original vertex exactly once: each such homothety class has a unique rescaling as a sublattice of that index. Thus the convolution is the restriction between the indicated vertex types of the sum of those sphere operators.

Write $`A_{\rm tr}`$ for tree adjacency and $`S_j`$ for the distance-$`j`$ sphere sum. Set $`P_e=\sum_{j=0}^{\lfloor e/2\rfloor}S_{e-2j}`$. Counting paths gives $`P_0=I`$, $`P_1=A_{\rm tr}`$ and $`P_{e+1}=A_{\rm tr}P_e-qP_{e-1}`$ for $`e\ge1`$. Hence $`P_e=q^{e/2}U_e(A_{\rm tr}/(2\sqrt q))`$ for the Chebyshev polynomial of the second kind. Orienting the tree toward an end expresses adjacency as the sum of a shift of norm $`\sqrt q`$ and its adjoint. Thus $`\|A_{\rm tr}\|\le2\sqrt q`$, and $`|U_e(t)|\le e+1`$ for $`t\in[-1,1]`$ proves the bound. Taking products, then applying the unitary rational conjugation in BM3, yields
```math
        \|T_\nu f\|_2\le \sqrt A\,\tau_F((\nu))\|f\|_2
         \quad(f\perp1),\qquad A=N_{F/\mathbb Q}\nu.                   \tag{BM4}
```
Here $`\tau_F`$ counts ideal divisors. Both BM3 and BM4 use the exact determinant $`\nu`$, so they apply to each generator separately, including those differing by a positive nonsquare unit.

## The unrepresented probability

The point $`[1]`$ has probability $`p=1/(Ma_R)`$ on $`Y_R`$. Applying BM4 to $`\mathbf1_{[1]}-p`$ gives
```math
 \Pr_R(X_\nu=0)\le\frac{\mathop{\mathrm{Var}}_R(X_\nu)}{(\mathbb E_R X_\nu)^2}
 \le(Ma_R-1)\frac{A\,\tau_F((\nu))^2}{\sigma_1((\nu))^2}
 \le\frac{Ma_R\,\tau_F((\nu))^2}{A}.                                  \tag{BM5}
```
Uniformly $`a_R\le3^{4d}`$. In all real embeddings its units have Euclidean length $`\sqrt d`$ in $`\mathbb R^{4d}`$. The squared local lengths of the difference of two distinct units are conjugates of a totally positive nonzero algebraic integer, its reduced norm. Their sum is at least $`d`$ by arithmetic–geometric mean. Disjoint open balls of radius $`\sqrt d/2`$ about the units fit in a ball of radius $`3\sqrt d/2`$, giving the bound. BM5 now has a common majorant on all right-order types and therefore on their mixture with the actual proper-genus weights.

Use the interior box in LR3 at $`H_*=C_0^d D`$ to choose the totally positive $`\nu=k(1+(\lambda-\lambda^{-1})^2 k)`$. Then $`A=H_*^2\exp(O_{B_0}(d))`$, so eventually $`D\le A\le D^3`$. The divisor argument after SM3 gives $`\tau_F((\nu))\le C_{B_0}^d`$ uniformly in this range. Substitution in BM2 and BM5 with $`\zeta_F(2)\le\zeta(2)^d`$ gives the upper bound in BM1. Every representation of this $`\nu`$ produces an incident rank-one perpendicular of height at most $`H_*`$ by LR2, and quaternion conjugation under reversal preserves the representation event. This proves BM1 at $`H_*`$ and monotonicity proves it at every larger cutoff. [The return norm and polynomial-size divisor estimate](second-moment-of-realized-rank-one-returns.md).
