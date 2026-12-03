# An upper bound on simultaneous principal collars

Use the even-degree finite-split Salem construction with Salem number at most $`B`$, trace-field discriminant $`D`$ and degree $`d`$. Any assignment of open, pairwise disjoint tubes to the principal binary records gives a radius $`s_i\ge0`$ on each geometric record; distinct lifts of the same selected record must also have disjoint tubes. Give omitted records radius zero. With the original proper quaternion probability $`\pi`$ pushed forward under reversal, the following holds for sufficiently large $`d`$:
```math
 \pi(s_i\ge s)\le\min\{1,C_B^d D^2/\sinh^3 s\}\quad(s\ge2),
 \qquad \mathbb E_\pi A_5(s_i)\le C_B^d D^{4/3}.                 \tag{PK1}
```
In particular any common radius greater than $`(2/3+\epsilon)\log D`$ can be retained only on mass with vanishing $`d`$th root as $`D^{1/d}\to\infty`$. The bound applies to arbitrary choices of retained records and includes self-translates. [Realized rank-one planes](realized-rank-one-perpendiculars.md). [Brandt mixing with the proper genus](brandt-mixing-for-realized-rank-one-returns.md).

## A reversible family of ordered perpendiculars

Set $`y=\lambda-\lambda^{-1}`$, $`\delta=y^2`$ and use the primary embedding where $`y>0`$. In LR2 take $`w=1+2\delta k`$ and $`\nu=(w^2-1)/(4\delta)`$. For each target of type $`i`$ and each $`b\in M_i`$ of norm $`\nu`$, the incoming plane has basis $`1,e(y)=wy+2\delta b`$. It belongs to the principal packet with its marking. Its integral orthogonal complement contains
```math
 b'=\frac{y-w e(y)}{2\delta}=-2\nu y-wb,
 \qquad Q(b')=\nu .
```
Indeed $`b'`$ is orthogonal to $`1,e(y)`$ and has the stated norm since $`Q(y)=-\delta`$ and $`Q(b)=\nu`$. Applying the same construction to the incoming plane with $`k,b'`$ recovers the original plane. The reversed incidence has the same stabilizer.

For fixed $`k`$ the local count based at a target is $`r_i(\nu)`$ modulo pure translations. Distinct vectors give distinct planes by their graphs and all use the same target foot. Changing the principal identification by a positive norm-one unit moves this foot by a pure translation. Quaternion rotations permute the vectors. The rational reversal sends $`1`$ to $`-1`$ and fixes $`y`$ on the binary block, hence preserves the family. Passing to the setwise stabilizer gives the weight $`1/(\rho_i w_i)`$ per translation orbit by CP3. Equivalently sum over oriented proper quaternion labels with weight $`1/(2w_i)`$. The total normalization on both ends is identical. [Stabilizer weights](common-perpendiculars-and-normal-directions.md). [Marked class labels](joint-binary-quaternion-packet.md).

For any reversal-invariant set $`S`$ of records, the average number of constructed incoming planes belonging to $`S`$ over all targets therefore equals $`\sum_i\pi_i1_S(i)r_i(\nu)`$. This follows separately at each $`k`$ by swapping the endpoints of the weighted family.

## Packing selected endpoints in one hyperbolic four-space

Fix the field for the moment. Take the integral $`k`$ in the interior box of LR3 with $`H/2\le w_0\le H`$ and $`|w_\sigma|\le1/2`$ at the compact places. Put $`S=\{i:s_i\ge s\}`$ for fixed $`s\ge2`$. The plane constructed from $`k,b`$ contains the single fixed spacelike vector $`1_E`$. Its timelike foot $`p=(wy+2\delta b)/\sqrt{\delta_0}`$ belongs to the hyperbolic four-space perpendicular to $`1_E`$ at the physical place. With basepoint $`o=y/\sqrt{\delta_0}`$ its radius is $`d(o,p)=\mathop{\rm arcosh}w_0`$. Distinct $`(k,b)`$ give distinct planes and feet as in LR3. For two of these planes with feet $`p,p'`$, the hyperbolic cosine of the distance between points at signed parameters $`t,u`$ along them equals
```math
 \cosh(t-u)+(\cosh d(p,p')-1)\cosh t\cosh u.
```
It is minimized at the feet. Thus points belonging to selected incoming lifts have pairwise distances at least $`2s`$, whether or not the base record is itself selected.

The radial width of this shell is less than one for $`H\ge4`$. For points of radii $`a,a'`$ enclosing angle $`\theta`$ at $`o`$, the hyperbolic law of cosines gives
```math
 \sinh^2(d(p,p')/2)=\sinh^2((a-a')/2)+\sinh a\,\sinh a'\sin^2(\theta/2).
```
For $`s\ge2`$ this forces $`\sin(\theta/2)\ge c\,\sinh(s)/H`$ with absolute $`c>0`$. Packing disjoint caps of half the minimum angular separation on the unit $`S^3`$ bounds the number of selected points by $`C(1+H^3/\sinh^3 s)`$ at every base target. A cap of angular radius $`u\le1`$ has volume at least $`c'u^3`$ by spherical polar coordinates.

For this fixed field, all target classes satisfy $`r_i(\nu)\ge m_\nu/2`$ for all sufficiently large $`H`$, uniformly over the interior shell. Here $`m_\nu=(4\pi^2)^d\sigma_1((\nu))/(D^{3/2}\zeta_F(2))`$ is their common genus mean. Indeed the variance bound in BM5, before its last probability estimate, divided by $`m_\nu^2`$ is at most $`C_F\,\tau_F((\nu))^2/N\nu`$. The finitely many atoms have a positive minimum probability, $`\tau_F((\nu))\ll_{F,\epsilon}(N\nu)^\epsilon`$, and $`N\nu\gg_F H^2`$ throughout this box. Hence the largest relative error over all the classes tends to zero. From the interior-box calculation in LR1–LR3,
```math
       \sum_{k\text{ in shell}}m_\nu \ \ge\ c_B^{-d}H^3/D^2
```
for all sufficiently large $`H`$. This lower bound concerns precisely the constructed family. Combining the reversal identity, this estimate and cap packing gives
```math
 \tfrac12\pi(S)c_B^{-d}H^3/D^2\le C(1+H^3/\sinh^3s).
```
Let $`H\to\infty`$ at the fixed field and fixed radius. Only the threshold at which the argument applies depended on the field and radius. This proves the first bound in PK1.

## Consequence for the protected Fourier window

Take $`K=C_B^dD^2`$ large enough for $`\pi(\sinh s_i\ge t)\le\min(1,K/t^3)`$ also for $`t<\sinh2`$. Integrating this upper bound against $`2t\,dt`$ yields $`\mathbb E_\pi\sinh^2s_i\le3K^{2/3}`$. The physical tube integral satisfies $`A_5(s)\le\pi^2\sinh^2s`$ by AX6. This proves the expectation bound.

On the full principal binary slice the protected Gram in PF8 is $`B_{\mathscr W}P_{\mathbf{1}}`$ in the probability metric. Weighting the input by $`A_5(s_i)^{1/2}`$ on both sides gives a rank-one Gram with sole possible nonzero eigenvalue $`B_{\mathscr W}\mathbb E_\pi A_5(s_i)`$, also when the weights vanish on omitted records. PF10 and PK1 bound this eigenvalue by
```math
           C_B^d\,\frac{\kappa'}L\,D^{-2/3}.                          \tag{PK2}
```
This bounds the contribution available from the protected frequencies of that adapted cusp even after optimizing all admissible principal radii. Other frequencies, binary classes and cusps can contribute to the full period covariance. [Physical tube integral AX6](integral-norm-plane-projections-and-explicit-collars.md). [Protected Gram PF8–PF10](protected-fourier-modes-on-the-principal-packet.md). [Variable-radius inequality ER3](explicit-returns-of-the-principal-salem-axis.md).
