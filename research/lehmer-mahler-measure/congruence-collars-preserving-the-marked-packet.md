# Congruence collars preserving all marked geodesic periods

Let $`F`$ be the totally real trace field of degree $`d\ge2`$, $`E/F`$ the Salem norm extension, and $`R=N_{F/\mathbb Q}\mathfrak d_{E/F}`$. Use the integral lattice $`\Lambda=O_E\perp O_B`$ and the five-dimensional hyperbolic quotient of the even-degree, finite-split quaternion model. For a nonzero proper integral ideal $`\mathfrak n`$ put $`Q=N\mathfrak n`$. There is a finite cover retaining the entire marked packet, with its primitive oriented periods and oriented stabilizer orders. Distinct lifted axes in any one component have distance $`\Delta`$ satisfying
```math
 \sinh\Delta\ge Q,\qquad
 \cosh\Delta\,|\cos\theta|\ge\frac{Q^2}{2^{d-1}R}-1
 \quad\text{if }(\mathfrak n,2)=1.                                    \tag{PC1}
```
Here $`\theta`$ is the angle between the tangents after parallel transport along their common perpendicular. For nonparallel transported tangents one also has $`\sinh\Delta\,|\sin\theta|\ge Q^2`$. Half of any uniform lower bound on $`\Delta`$ is an admissible common open tube radius. For a fixed field the supremal common radius on this cover is $`\log Q+O_F(1)`$ as $`Q\to\infty`$, with the fixed Salem and quaternion data understood in the constant.

## The level and the integral projections

Let $`p`$ be the projection onto the binary block and $`\iota:\bigwedge^2 O_E\to\bigwedge^2\Lambda`$ the exterior square of its inclusion. Refine the full integral level $`K`$ to the subgroup fixing both $`p`$ under conjugation and $`\iota`$ under postcomposition modulo $`\mathfrak n`$. The domain of $`\iota`$ is an invertible module and needs no global generator. The norm-one binary torus acts on its determinant line by one, and the proper quaternion rotations fix the binary block pointwise. Thus the compact levels on both source factors are still allowed. The primitive translation $`\beta`$ and every oriented axis stabilizer survive. An oriented identification downstairs is block preserving with binary determinant one by JP3, so it also identifies the oriented axes upstairs. Reversal may separate the two orientations. [Packet, period and stabilizers JP2–JP4](joint-binary-quaternion-packet.md).

Fix two distinct axis lifts in one component. In its lattice the transported rational projectors $`p,p'`$ are integral and congruent modulo $`\mathfrak n`$, and their oriented volume inclusions $`\iota,\iota'`$ are congruent too. Indeed the finite representatives preserve both standard tensors, and their rational transports into the same component agree on both reductions by definition of the level. At a compact embedding consider
```math
 T=p(1-p')p|_{\mathrm{im}(p)}.
```
It is positive semidefinite with eigenvalues in $`[0,1]`$. Its rank is positive since equality of the two planes at a faithful embedding would give equality over $`F`$. Its entries in each local integral binary basis belong to $`\mathfrak n^2`$ because the factors $`p(1-p')=p(p-p')`$ and $`(1-p')p=(p-p')p`$ have entries in $`\mathfrak n`$.

A shared ideal endpoint would give an isotropic rational intersection line in a plane definite at a compact place. At an interior intersection the primary eigenvalues of $`T`$ would be $`0,\sin^2\theta`$. In rank one its trace belongs to $`\mathfrak n^2`$, is nonzero, and has all compact conjugates at most one. Its primary absolute value is at least $`Q^2>1`$, excluding an intersection. For ultraparallel axes the primary eigenvalues are $`-\sinh^2\Delta,\sin^2\theta`$, by using their feet and tangents as orthonormal bases. Rank one therefore gives $`\sinh^2\Delta\ge Q^2`$. In rank two the determinant is a nonzero element of $`\mathfrak n^4`$ with compact conjugates at most one. This proves $`\sinh\Delta\,|\sin\theta|\ge Q^2`$. [Projection and primary angle formulas AX3–AX5](integral-norm-plane-projections-and-explicit-collars.md).

## The oriented determinant and the power of the level

On the second exterior power use the determinant pairing induced by the full integral polar form $`B`$. For any nonzero $`e\in\bigwedge_F^2 E`$ put
```math
 w=\frac{\langle\iota(e),\iota'(e)\rangle}{\langle e,e\rangle}\in F.
```
This ratio is independent of $`e`$. At a compact place $`|w_\sigma|\le1`$ by Cauchy–Schwarz. Equality $`w=1`$ would identify the two exterior vectors there and hence their planes over $`F`$. For a local generator $`e_v`$ of the integral determinant line, $`\langle e_v,e_v\rangle`$ generates the relative discriminant ideal locally. This follows by taking the determinant of $`B(x,y)=\mathrm{Tr}_{E/F}(x\bar y)`$ in a local integral basis. The mixed pairing is integral, while the squared norm of the difference of the two congruent exterior vectors belongs to $`\mathfrak n^2`$. Consequently
```math
 1-w\in\mathfrak d_{E/F}^{-1},\qquad
 2(1-w)\in\mathfrak n^2\mathfrak d_{E/F}^{-1}.
```
For odd $`\mathfrak n`$ these two containments give $`1-w\in\mathfrak n^2\mathfrak d_{E/F}^{-1}`$ prime by prime. Since $`|1-w_\sigma|\le2`$ at compact places, taking absolute norms gives $`|1-w_0|\ge Q^2/(2^{d-1}R)`$. The determinant of the primary cross pairing gives $`|w_0|=\cosh\Delta\,|\cos\theta|`$, proving PC1. For general $`\mathfrak n`$, taking the norm of $`2(1-w)`$ gives the same bound with denominator $`2^{2d-1}R`$. Thus the quadratic dependence on $`Q`$ also holds at dyadic levels for fixed field.

## A matching upper bound from an actual packet return

Fix the field and Salem datum. For each binary class $`a`$ with lattice $`I`$, apply the translated binary box from IB3 to the lattice $`\mathfrak n I`$. Its covolume is $`Q^2`$ times that of $`I`$, since $`I`$ has rank two over $`O_F`$. With direct height $`H=C_FQ^2`$ the half-sized initial box contains a nonzero vector by the volume argument once $`C_F`$ is sufficiently large. Sign adjustment, balancing by a relative unit and multiplying by integral traces stay in $`\mathfrak n I`$. Thus one can choose $`x\in\mathfrak n I`$ with $`s=N_{E/F}(x)`$ negative at the primary place, small positive at every compact place, and
```math
 c=1-s,\qquad N_{F/\mathbb Q}c\asymp_F H,\qquad 1<1-2s_0\le H .
```
The box argument here uses only its covolume and bounded ratios of successive primary traces. For the fixed field it has no polynomial-in-discriminant height restriction. There are finitely many binary and quaternion classes. BM5 bounds the missing probability on every right-order space by $`C_F\tau_F((c))^2/Nc`$, which tends to zero uniformly by the fixed-field ideal divisor bound. The atoms have a fixed positive minimum probability. Thus for all large $`Q`$ *every* quaternion lattice $`M_i`$ represents this $`c`$. [Binary box and exact height IB3](returns-between-inverse-binary-classes.md). [Brandt variance and atoms BM2–BM5](brandt-mixing-for-realized-rank-one-returns.md).

Choose $`z\in M_i`$ with $`N_Bz=c`$ and put $`v=(x,z)`$. The integral reflection $`r_v`$ is improper and sheet preserving since $`v`$ has norm one. Let $`S`$ act by the identity on the binary plane and quaternion conjugation on its complement. This improper isometry maps $`I\perp\bar M_i`$ onto $`I\perp M_i`$. The proper isometry $`r_v S`$ carries the axis from the actual record $`(a,\bar i)`$ into the component of $`(a,i)`$, where $`\bar i`$ denotes the conjugate quaternion lattice class. To check the refined level, $`r_v`$ reduces to the identity on the binary block since $`x\in\mathfrak nI`$. Its quaternion block maps into itself modulo $`\mathfrak n`$ for the same reason. The map $`S`$ is block diagonal and has identity binary part. The two finite representatives have the same binary factor $`a`$. Transporting to the standard lattice therefore respects both reductions, including the orientation of the exterior line. The resulting lifts have a parallel-tangent perpendicular of height $`1-2s_0`$ by IB1. They are distinct even for coincident record labels. Combining this upper obstruction with PC1 gives, for the largest common open tube radius $`s_*(\mathfrak n)`$,
```math
 s_*(\mathfrak n)=\log Q+O_F(1),\qquad A_5(s_*(\mathfrak n))\asymp_F Q^2. \tag{PC2}
```
Here the radius can be taken as a supremum. The last comparison uses the physical tube integral AX6. The constants in PC2 are for a fixed field. [Reflection distance IB1](returns-between-inverse-binary-classes.md). [Quaternion conjugation JP4](joint-binary-quaternion-packet.md).

For a fixed Salem ceiling $`B_0`$, as $`d\to\infty`$ and $`D^{1/d}\to\infty`$ with $`D=|\mathrm{disc}(F)|`$, the construction works on every record at direct height
```math
             H=C_{B_0}^d\max\{D Q^2,D^3\}.                            \tag{PC3}
```
The binary box covolume is $`2^{1-d}Q^2D\sqrt R`$, and $`R=\exp(o_{B_0}(d))`$. IB3 therefore gives $`A=Nc\ge C_{B_0}^{-d}H`$. On each right-order type the ratio of the missing probability bound in BM5 to the smallest possible atom is at most $`C^dD^3\tau_F((c))^2/A`$. For $`H\le D^4`$ the divisor estimate after SM3 gives $`\tau_F((c))\le C_{B_0}^d`$. Increasing the base in PC3 makes the ratio smaller than one. For $`H>D^4`$, use $`\tau_F(\mathfrak a)\le C^d(N\mathfrak a)^{1/16}`$. For residue norm $`q\ge2^{16}`$ one has $`e+1\le q^{e/16}`$. There are at most a constant times $`d`$ prime ideals of smaller norm, and each local ratio is bounded. Thus the ratio is at most $`C_{B_0}^dD^3/H^{7/8}`$, which tends to zero. This proves PC3 for arbitrary ideal levels. [Divisor estimate SM3](second-moment-of-realized-rank-one-returns.md). [Relative discriminant RC3](relative-lvalue-damping.md).

## The volume cost and the cut component

For a good odd prime $`\mathfrak p\nmid2\mathfrak d_{E/F}`$ and $`\mathfrak n=\mathfrak p^k`$, let $`q=N\mathfrak p`$. The compact level index for the entire adelic quotient is
```math
   [K:K_{\mathfrak p^k}]=[K:K_{\mathfrak p}]q^{8(k-1)}.               \tag{PC4}
```
The full polar lattice and both blocks are unimodular here. For the quaternion block use the matrix determinant on $`M_2(O_{F,\mathfrak p})`$. Fixing the projector makes an isometry block diagonal over the residue ring. Fixing the volume inclusion forces determinant one on the binary block and then on its complement. The two block groups have dimensions $`1,6`$, and the ambient special orthogonal group has dimension $`15`$. An approximate isometry lifts across successive powers of an odd prime because the first-order polar error is symmetric and can be cancelled by subtracting half its matrix after raising an index with the unimodular form. The remaining choices are skew-adjoint matrices, of dimension $`n(n-1)/2`$ in rank $`n`$. A lift between the orthogonal groups has determinant one when its reduction does, since two is invertible. This gives a factor $`q^{15-1-6}`$ per step.

Target volume scales by this index. For the same marked packet and a pulled-back form, the best common tube factor divided by the covering index is $`\asymp_{F,\mathfrak p}Q^{-6}`$ along this tower, by PC2. This computes both the radius gain and the cost of integrating the form over the full cover. Estimating periods specific to the new level is a separate analytic question.

For the two-mirror construction at integer level $`m\ge3`$, take $`\mathfrak n=mO_F`$ and intersect the present subgroup on a marked component with the stabilizer of the chosen mirror normal modulo $`m`$. Both groups contain the primitive translation. Pull back the whole mirror arrangement of the intermediate orbifold. On a quaternion record without a norm-one vector the preimage walls remain at distance at least $`b_m/2`$ from the marked axis, where $`b_m=\mathop{\rm arcosh}(2(m^2/4)^d-1)`$. The lifted marked axis has a disjoint open tube **inside its cut component** of radius at least
```math
        \tfrac12\min\{b_m,\mathop{\rm arsinh}(m^d)\}.
```
The first bound keeps the tube away from the walls and the second separates it from distinct axis lifts. The axis-centered boundary orthogeodesic lifts through this axis, since the wall arrangement is the full preimage. This retains the primitive period and holds outside quaternion probability at most $`C^dD^{-3/2}`$ in the range of the mirror theorem. [Two mirrors, boundary orthogeodesic and Miyamoto inequality](geodesic-boundary-from-two-unit-mirrors.md).
