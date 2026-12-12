# A global pointwise upper bound for rational cusp multiplicity

Let $`F`$ be totally real of degree $`d`$, discriminant $`D`$ and root discriminant $`r=D^{1/d}\ge e`$. Let $`C_u(z)`$ count rational lines of normalized height at least $`u`$ on the maximal adapted Hilbert modular quotient. For each fixed $`c>0`$, uniformly in $`z`$ and $`c^d/D\le u\le1`$,

```math
 C_u(z)\le [C_c(1+\log r)]^d D^{1/6}u^{-2/3}.                         \tag{GPC1}
```

At the full covering cutoff $`u=(\pi/4)^d/D`$ we have $`1\le C_u(z)\le D^{5/6+o(1)}`$ as $`r\to\infty`$, including all points with maximal height at most one. On the bounded-Salem sequences of SM4 the upper bound is $`C_{B,c}^d D^{1/6}u^{-2/3}`$. It applies by pullback to every finite cover. [Normalized height and covering AH2–AH4](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

## Counting a fixed content class through the unit lattice

Write $`U=\max_v U_v(z)`$ and assume $`U\ge u>0`$. For each ordinary ideal class fix an integral representative $`I`$. For a column $`v=(a,b)`$ put $`\mathfrak j(v)=(a)+b\mathfrak D^{-1}`$, with $`\mathfrak D`$ the different. A line whose content class is $`[I]`$ has representatives of exact content $`I`$, forming one orbit under $`O_F^\times`$. They lie in $`I\oplus\mathfrak D I`$.

At the real place $`j`$ let $`g_j`$ send $`(a_j,b_j)`$ to $`((a_j-x_jb_j)/\sqrt{y_j},b_j\sqrt{y_j})`$, for $`z_j=x_j+iy_j`$. Let $`\ell_j(v)`$ be the Euclidean length of this pair. By AH4,

```math
 \prod_j\ell_j(v)=\frac{\sqrt D\,N\mathfrak j(v)}{\sqrt{U_v(z)}}.
```

Every nonzero vector of $`I\oplus\mathfrak D I`$ has $`\mathfrak j(v)\subseteq I`$, so this product is at least $`A=\sqrt D\,NI/\sqrt U`$. For representatives of exact content $`I`$ on the counted lines it is at most $`B_I=\sqrt D\,NI/\sqrt u`$.

For $`t=(t_j)`$ with $`\sum t_j=0`$, multiply both real coordinates in plane $`j`$ by $`e^{t_j}`$. Define $`L_t=A^{-1/d}\mathop{\rm diag}_j(e^{t_j}g_j)(I\oplus\mathfrak D I)`$ in $`\mathbb R^{2d}`$ using all real embeddings. Then

```math
 \det L_t=\Delta=DU,\qquad \lambda_1(L_t)\ge\sqrt d,\qquad
 \lambda_1(L_t^*)\ge\sqrt d\,\Delta^{-1/d}.                           \tag{GPC2}
```

The unscaled ideal lattice has covolume $`D^2(NI)^2`$, the maps $`g_j`$ have determinant one, and the factors $`e^{t_j}`$ have product one. The primal minimum follows by arithmetic–geometric mean on the squared lengths. For the dual use the quarter-turn $`J(a,b)=(-b,a)`$. The trace dual of $`I\oplus\mathfrak D I`$ equals $`J(I'\oplus\mathfrak D I')`$ with $`I'=\mathfrak D^{-2}I^{-1}`$. Since $`g_j^{-T}J=Jg_j`$, the dual is a rotation of the physical lattice for this fractional ideal with shape $`-t`$ and scale $`A^{1/d}`$. The corresponding lower product bound is $`A'=\sqrt D\,NI'/\sqrt U`$. Now $`AA'=1/(DU)`$, giving the dual minimum in GPC2.

Let $`s=(B_I/A)^{1/d}=(U/u)^{1/(2d)}\ge1`$ and $`\rho_s(L)=\sum_{w\in L}e^{-\pi\|w\|^2/s^2}`$. At each shape,

```math
 \#\{w\in L_t:\|w\|\le e\sqrt d\,s\}
 \le C^d\left(\sqrt{U/u}+\frac1{Du}\right).                            \tag{GPC3}
```

The count is at most $`e^{\pi e^2d}\rho_s(L_t)`$. A lattice minimum of at least $`b\sqrt d`$ in dimension $`2d`$ implies $`\rho_b\le C^d`$, by packing balls of radius $`b\sqrt d/2`$ in each shell of radii $`kb\sqrt d,(k+1)b\sqrt d`$ and summing their Gaussian weights. Thus $`\rho_1(L_t)\le C^d`$. For $`s\ge\Delta^{1/d}`$, Poisson summation and the dual minimum give $`\rho_s(L_t)\le C^d s^{2d}/\Delta=C^d/(Du)`$. If $`1<s<\Delta^{1/d}`$, the upper endpoint has mass at most $`C^d\Delta`$. Approximate log-convexity at the endpoints gives $`\rho_s(L_t)\le C^d\Delta^{\log(s)/\log(\Delta^{1/d})}=C^ds^d`$. Its loss $`2e^{8d}`$ in dimension $`2d`$ is included in the constant. These cases also cover $`\Delta\le1`$. [Regev and Stephens-Davidowitz, Theorem 5.5, p. 29](https://arxiv.org/pdf/1611.05979#page=29).

Integrate the count over $`\{\sum t_j=0\}/\log|O_F^\times|`$, with volume $`R_F`$ in $`dt_1\cdots dt_{d-1}`$. The count is periodic since a unit multiplies both coordinates in each plane and its sign preserves their length. For a counted line choose a representative of content $`I`$ and retain one unit multiple for each logarithmic unit vector. Integrating their indicators over this torus unfolds to integrating the single representative's indicator over the entire hyperplane. Center the shape at $`t_j^0=d^{-1}\sum_k\log\ell_k-\log\ell_j`$. Whenever $`|t_j-t_j^0|\le1`$ for all $`j`$, its normalized norm is at most $`e\sqrt d\,s`$. This set has measure at least one. Indeed the first $`d-1`$ successive partial sums of the centered coordinates can vary independently in $`[-1/2,1/2]`$, with Jacobian one. Each counted line therefore contributes at least one to the integral, including when its favorable shapes overlap under the unit quotient. Distinct lines contribute disjoint sets of nonzero vectors at every shape. Summing GPC3 over the $`h_F`$ ordinary ideal classes proves

```math
 C_u(z)\le C^d h_F R_F\left(\sqrt{U/u}+\frac1{Du}\right).              \tag{GPC4}
```

## A second count in the chart of the maximal line

The following form holds for every totally real field, $`0<u\le1`$, and $`0<\eta\le1`$, including thresholds below $`1/D`$:

```math
 C_u(z)\le 1+C^d(h_F R_F)^{1/3}\zeta_F(1+\eta)^{2/3}
       u^{-2/3-2\eta/3}\max(1,(Du)^{-2/3}).                            \tag{GPC5}
```

If $`U<u`$ there are no lines, and if $`U>1/u`$ the determinant inequality allows only the maximal line. Otherwise take its chart, with normalized height $`U`$, maximal translation ideal $`\mathfrak a`$, and physical imaginary coordinates $`v_j`$ with $`\prod v_j=U N\mathfrak a`$. Put $`X=(uU)^{-1/2}`$ and $`H=(U/u)^{1/2}`$, so $`1\le X,H\le1/u`$. By CM3 a counted slope $`s`$ of denominator ideal $`\mathfrak b`$ has $`A_0=N\mathfrak b\le X`$, lies in $`\mathfrak a\mathfrak b^{-1}`$, and satisfies $`\prod_j\sqrt{1+w_j^2}\le X/A_0`$ for $`w_j=(s_j-x_j)/v_j`$. Take integers $`k_j\ge0`$ with $`2^{k_j}\le\max(1,|w_j|)<2^{k_j+1}`$. Since $`2^{\sum k_j}\le X/A_0`$, summing the geometric weights $`2^{-\sum k_j/2}`$ bounds the number of such tuples by $`(1-2^{-1/2})^{-d}(X/A_0)^{1/2}`$.

Each tuple gives a translated box with half-widths $`v_j2^{k_j+1}`$. Their product divided by $`N(\mathfrak a\mathfrak b^{-1})`$ is at most $`2^d U X=2^d H`$. The translated ideal-box estimate GI1 bounds its count by $`C^d(1+\sqrt H+H/\sqrt D)\le C'^d\sqrt H\max(1,(Du)^{-1/2})`$. The sum of $`(X/A_0)^{1/2}`$ over the ideals of norm $`A_0\le X`$ is at most $`X^{1+\eta}\zeta_F(1+\eta)`$. Using $`\sqrt H X=u^{-3/4}U^{-1/4}`$ gives

```math
 C_u(z)-1\le C^d u^{-3/4}U^{-1/4}\,X^\eta\zeta_F(1+\eta)
                       \max(1,(Du)^{-1/2}).
```

This uses only the presence of the displayed line, including for $`U\le1`$. Combine the two upper bounds on $`C_u-1`$ with weights $`1/3`$ for GPC4 and $`2/3`$ for the last display. We have $`\sqrt{U/u}\ge1`$ and $`X^\eta\le u^{-\eta}`$. The powers of $`U`$ cancel, proving GPC5. [Slope geometry CM3 and the dyadic counting argument CM7](cusp-multiplicity-on-the-period-energy.md). [Translated ideal boxes GI1](gaussian-interpolation-for-short-perpendiculars.md#primal-and-dual-estimates).

For GPC1 use $`\eta=1/\log r`$. Then $`u^{-\eta}\le C_c^d`$, $`\zeta_F(1+\eta)\le\zeta(1+\eta)^d\le(1+\log r)^d`$, and $`(Du)^{-1}\le c^{-d}`$. Louboutin's residue bound and the analytic class number formula give $`h_F R_F\le[C(1+\log r)]^d\sqrt D`$. When $`r\to\infty`$, $`d\log(C_c(1+\log r))=o(\log D)`$. For the bounded-Salem refinement, take $`\eta=1/\log d`$ for all sufficiently large degrees. SM4 gives $`\zeta_F(1+\eta)\le C_B^d`$ and LF2 gives $`\eta\log D\le C_Bd`$. The real logarithmic derivative bound used in GS5, integrated from $`1+\delta`$ to $`1+\eta`$ and then multiplied by $`\delta`$ as $`\delta\downarrow0`$, gives $`\mathop{\rm Res}_{s=1}\zeta_F(s)\le\eta\zeta_F(1+\eta)e^{C\eta(\log D+d)}\le C_B^d`$. Thus $`h_FR_F\le C_B^d\sqrt D`$ in GPC5. [Louboutin, Theorem 1(1)](https://doi.org/10.4153/CJM-2001-045-5). [Prime-ideal estimate SM4](second-moment-of-realized-rank-one-returns.md). [Discriminant bound LF2](relative-lvalue-damping.md). [Real logarithmic derivative used in GS5](global-critical-mean-square-of-the-period-energy.md#uniform-critical-division).

The result applies to every nonnegative integrable intensity by multiplication and integration. In particular, at the full covering cutoff, the Gram with weight $`C_u`$ lies between the unweighted Gram and $`C_B^d D^{5/6}`$ times that Gram in positive semidefinite order for the bounded-Salem family. The comparison still loses a power of $`D`$ and does not give a Salem gap.
