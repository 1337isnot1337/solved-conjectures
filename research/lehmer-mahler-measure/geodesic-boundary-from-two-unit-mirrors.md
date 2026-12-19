# Geodesic boundary from two integral unit mirrors

Fix an integer $`m\ge3`$. In the even-trace-degree quaternion construction, two integral unit vectors give a compact hyperbolic five-manifold cut along embedded totally geodesic four-manifolds. Write $`d=[F:\mathbb Q]`$ and put

```math
 b_m=\mathop{\mathrm{arcosh}}\bigl(2(m^2/4)^d-1\bigr).
```

For the shortest boundary orthogeodesic over the components after cutting, the bounds are

```math
 b_m\le\ell_{\partial}\le\Delta,\qquad
 \cosh\Delta=1-2s_0,\qquad s=N_{E/F}(x).
```

Here the binary vector $`x`$ is timelike at the primary place and divisible by $`m`$ in its lattice, and the quaternion record represents $`1-s`$. The normal line also projects to a closed geodesic with a period of $`2\Delta`$ in the level cover. Along the bounded-Salem families with growing trace-field root discriminant specified below, every record admits this construction at $`\cosh\Delta\le C_{B,m}^dD^3`$.

## Arithmetic separation of the mirrors

Take $`\Lambda=I\perp M_i`$ with integral quadratic form $`Q=N_{E/F}+N_B`$, where $`I\bar I=O_E`$ and $`M_i`$ is a proper quaternion genus representative. The primary signature is $`(5,1)`$ and the other $`d-1`$ real forms are positive definite. Let $`\Gamma(m)`$ consist of the proper, sheet-preserving integral isometries acting identically on $`\Lambda/m\Lambda`$. The quotient $`M=\Gamma(m)\backslash\mathbb H^5`$ is compact by the arithmetic compactness criterion, since a definite real place excludes nonzero $`F`$-rational isotropic vectors. It is a manifold by the matrix congruence torsion lemma for level $`m\ge3`$ on the underlying $`\mathbb Z`$-lattice. [Arithmetic packet and lattice marking](joint-binary-quaternion-packet.md).

Choose $`x\in mI`$ satisfying $`s_0<0`$ and $`0<s_\sigma<1/8`$ at the compact places. Take $`z\in M_i`$ of norm $`c=1-s`$. The vectors $`v_\pm=(x,\pm z)`$ have norm one and $`v_+\equiv-v_-\pmod{m\Lambda}`$. Let $`\mathcal P`$ consist of all translates by $`\Gamma(m)`$ of their two orthogonal hyperplanes. Orient the unit normals to have the common residue of $`v_+`$. For distinct normals $`u,u'`$ let $`B_Q`$ denote the full polar form. Then

```math
 t=Q(u-u')=2-B_Q(u,u')\in m^2O_F,\qquad
 |t_0|\ge\frac{m^{2d}}{4^{d-1}} .
```

Indeed $`t`$ is nonzero by definiteness at a compact place, and at every compact place its conjugate lies in $`(0,4]`$ by the triangle inequality for two unit vectors. Its absolute field norm is at least $`m^{2d}`$. Thus at the primary place $`|B_Q(u,u')|/2\ge 2(m^2/4)^d-1>1`$. The Lorentzian hyperplane distance formula makes the distinct mirrors ultraparallel and gives distance at least $`b_m`$. A unit normal cannot be congruent to its negative since $`Q(2u)=4\notin m^2O_F`$.

Uniform separation implies local finiteness upstairs. In the compact quotient the union of projected mirrors is consequently a closed embedded totally geodesic hypersurface $`Y`$. The choice of normal orientation descends. The two original planes are distinct lifts. Their images give one or two connected hypersurfaces according to whether the planes belong to the same orbit.

The intermediate group of proper sheet-preserving isometries fixing $`v_+\bmod m\Lambda`$ gives the same separation of distinct mirror lifts. It contains the primitive binary translation $`(\beta,1)`$ since $`(\beta-1)x\in mI`$. This keeps the marked period in the intermediate orbifold. We use the torsion-free level $`\Gamma(m)`$ for the manifold cut below.

## The explicit pair and the first boundary return

Write $`\langle\ ,\ \rangle=B_Q/2`$ at the primary place. The unit normals have $`\langle v_+,v_-\rangle=s_0-c_0=-(1-2s_0)`$. The Lorentzian plane spanned by $`(x,0)`$ and $`(0,z)`$ gives the normal geodesic of these two mirrors. Its common perpendicular segment has length $`\Delta`$ and midpoint on the timelike line of $`x`$, since changing the sign of the quaternion coordinate exchanges the mirrors. The marked axis in $`E`$ meets the normal line orthogonally at that midpoint. Each $`r_v(w)=w-B_Q(w,v)v`$ is an integral reflection. The product $`r_{v_+}r_{v_-}`$ belongs to $`\Gamma(m)`$ since the two reflections agree modulo $`m`$. It translates along the normal line through $`2\Delta`$ and fixes its orthogonal complement pointwise. This gives a smooth closed normal geodesic, possibly traversed more than once, and a self-return between distinct marked-axis lifts of length $`2\Delta`$. [Two-reflection identity IB2](returns-between-inverse-binary-classes.md#a-norm-in-the-binary-ideal-and-the-two-lengths).

Cut $`M`$ along $`Y`$ and keep all components. The minimum distance between distinct planes of $`\mathcal P`$ is attained. The explicit pair provides a cutoff $`\Delta`$. Move the midpoint of a candidate common perpendicular of length at most $`\Delta`$ to a compact fundamental set. Both planes then meet its compact $`\Delta/2`$-neighborhood, which meets only finitely many planes. A minimizing segment cannot meet another mirror in its interior, since this would give a smaller distance between distinct planes. Thus it projects to a boundary orthogeodesic after cutting. Conversely a positive boundary orthogeodesic lifts to a common perpendicular of two distinct planes. This proves the two-sided bound on $`\ell_\partial`$. The explicit pair itself gives a boundary orthogeodesic whenever its open segment misses the other mirrors.

## A boundary orthogeodesic through the marked axis

Suppose $`M_i`$ represents no norm-one vector. The involution $`J=(\mathrm{Id}_E,-\mathrm{Id}_B)`$ preserves $`\Lambda`$, normalizes $`\Gamma(m)`$ and exchanges the original mirrors. It fixes the marked axis pointwise. If a family mirror $`P`$ were $`J`$-invariant, its normal would be purely binary or purely quaternionic. The binary case would require $`z\in mM_i`$ by congruence, impossible since $`Q(z)=c\equiv1\bmod m^2O_F`$. The quaternionic case would represent one. Thus $`P`$ and $`JP`$ are distinct for every $`P`$. For any axis point $`e`$, the triangle inequality gives $`b_m\le d(P,JP)\le2d(e,P)`$.

The axis projects to a closed geodesic in the finite level cover, since some power of its original translation lies in $`\Gamma(m)`$. Let $`R`$ be its minimum distance from $`Y`$. The midpoint of the explicit pair and the preceding inequality give $`b_m/2\le R\le\Delta/2`$. A minimizing segment is perpendicular to the axis and $`Y`$. At the axis, $`J`$ negates the entire normal space. Joining the segment to its $`J`$-image therefore gives a smooth geodesic of length $`2R`$ through its axis midpoint. Its open halves miss every mirror by the choice of $`R`$. It is a boundary orthogeodesic in the cut component containing the axis, with the marked axis perpendicular to it at its midpoint.

For every binary class in the all-record height range below, this conclusion holds on quaternion probability at least $`1-1/(2M_H)\ge1-C^dD^{-3/2}`$. Here $`M_H=D^{3/2}\zeta_F(2)/(4\pi^2)^d`$ is the norm-one right-order mass. The genus mean of the number of vectors of norm one is $`1/M_H`$, and any representation occurs in a pair $`z,-z`$. [One-vector mean IS9](first-perpendicular-return-in-the-icosian-model.md). [Right-order mass BM2](brandt-mixing-for-realized-rank-one-returns.md).

The intermediate orbifold for $`\Gamma_v=\{\gamma\in\mathrm{SO}^+(\Lambda):\gamma v_+\equiv v_+\bmod m\Lambda\}`$ retains the primitive oriented axis period. Form $`Y_v`$ from the entire $`\Gamma_v`$-orbit of both mirrors. The involution $`J`$ normalizes $`\Gamma_v`$ since $`Jv_+\equiv-v_+\bmod m\Lambda`$. On the same unit-omitting records, minimizing the distance to this enlarged mirror family gives a boundary orthogeodesic of length $`2R'`$ in the axis-containing component, with $`b_m\le2R'\le2R\le\Delta`$. The minimum may decrease. The projected segment has no midpoint folding. If the nearer plane has chosen normal $`u`$, its partner has chosen normal $`-Ju`$. An element fixing the midpoint $`e`$ and exchanging the two endpoints would give $`\langle e,u\rangle=\langle e,-Ju\rangle=-\langle e,u\rangle`$, impossible at positive distance. The same volume inequality holds for each cut orbifold component, and in total with $`2\rho_5(b_m/2)\mathop{\mathrm{Vol}}_4(Y_v)`$ on the right using orbifold volumes. This follows by cutting along the full preimage in the principal-level manifold and dividing by the cover degree, or directly by Rafalski's Proposition 8.1.

## Volume and arithmetic height

Let $`\rho_5(r)`$ be the volume of the regular truncated hyperbolic five-simplex of inner edge length $`2r`$ divided by the total four-volume of its truncation faces. Miyamoto's hypersphere-packing inequality applies to each cut component $`N`$ using the lower bound $`b_m`$ on its return lengths. Summing gives

```math
 \mathop{\mathrm{Vol}}_5(N)\ge\rho_5(b_m/2)\mathop{\mathrm{Vol}}_4(\partial N),
 \qquad
 \mathop{\mathrm{Vol}}_5(M)\ge2\rho_5(b_m/2)\mathop{\mathrm{Vol}}_4(Y).
```

Each geometric component of $`Y`$ is counted once in $`\mathop{\mathrm{Vol}}_4(Y)`$ and has two boundary copies after cutting. The volume inequality uses the universal lower bound on boundary return lengths. The explicit pair supplies an upper bound on their minimum. An application to the marked-axis collar in the original quotient requires a comparison between that collar and these hypersurfaces in the cover. [Miyamoto, *Volumes of hyperbolic manifolds with geodesic boundary*](https://doi.org/10.1016/0040-9383(94)90001-9). [Rafalski, Proposition 8.1, length-dependent formulation in all dimensions](https://ems.press/content/serial-article-files/29548#page=27).

Fix a Salem bound $`\lambda\le B`$ and put $`D=|\mathrm{disc}(F)|`$. Along $`d\to\infty`$ with $`D^{1/d}\to\infty`$, the construction works for every binary and quaternion class at height $`C_{B,m}^dD^3`$. In the binary box of IB3 take $`mI`$ in place of $`I`$. Its real covolume increases by $`m^{2d}`$, changing only the exponential constant in the threshold $`H\ge A_{B,m}^dD`$. Sign adjustment and multiplication by integral units and traces preserve membership in $`mI`$. This produces $`x\in mI`$ and a single totally positive $`c`$ in each binary class, with $`C_B^{-d}H\le N_{F/\mathbb Q}(c)\le H`$ and $`\cosh\Delta\le H`$. At $`H=C_{B,m}^dD^3`$, eventually $`H\le D^4`$. The exact-norm estimate IB3 bounds the missing probability below the least right-order atom, after increasing $`C_{B,m}`$. Hence every quaternion record represents this $`c`$. The exact mirror distance $`\Delta`$ is common within that binary class. The first boundary-return length may depend on the cut manifold. [Class-uniform box, exact norms, and the atom cutoff](returns-between-inverse-binary-classes.md#quaternion-probabilities-and-the-effect-on-tube-selection).
