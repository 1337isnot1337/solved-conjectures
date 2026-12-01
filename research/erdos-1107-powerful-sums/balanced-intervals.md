# Balanced summands in shorter intervals

Fix the form and notation of the [uniform congruence count](uniform-count.md), and set $s=r+1$. There exist constants $C_r,c_r>0$ with the following property. Suppose $X$ is large, $q\ge1$, and

```math
C_r q^{2s/(s+1)}X^{1-2s/(r(s+1))}\le H\le X .
```

For every residue $a$ modulo $q$ there are at least $c_r H X^{1/r}/q$ ordered positive tuples satisfying $X<F(\mathbf x)<X+H$ and $F(\mathbf x)\equiv a\pmod q$. All individual summands can simultaneously lie between $X/(2s)$ and $3X/s$. These constants allow $H$ as large as $X$.

For example, in the cubic case the threshold at $q=1$ is $C_3 X^{7/15}$. The argument below is the classical smoothing method for lattice-point discrepancy on a curved patch, applied separately to the vector residue classes. Comparability of the summands keeps the patch away from the flat parts of a high-degree norm sphere.

### A lower bound in one vector residue class

Write $R=X^{1/r}$, $T=R/q$, and $w=H/X$. Work in scaled variables $\mathbf y=\mathbf x/R$. On $F(\mathbf y)=1$ choose a point with $c_i y_i^r=1/s$ for every $i$. Take a small smooth nonnegative angular cutoff, bounded by one and positive at that point, and a smooth radial cutoff equal to one on the needed radii. Denote their product by $b$. Its support is compact in the positive orthant. The angular support can be chosen so that $c_i y_i^r/F(\mathbf y)$ lies strictly between $1/(2s)$ and $3/(2s)$, with slack on the support. The weights $c_i$ are fixed throughout.

Set $`g=b\,1_{\{1+w/3<F<1+2w/3\}}`$. Let $\phi_\eta$ be a nonnegative smooth mollifier of integral one supported in a Euclidean ball of radius $\eta=cw$, where $c>0$ is a sufficiently small fixed constant depending only on the form and the chosen patch. Then $`0\le g*\phi_\eta\le1`$, its support lies strictly in the desired shell and coordinate ranges, and its integral is at least a constant times $w$. The last claim follows by radial integration through the patch.

Uniformly in the endpoints of this shell,

```math
|\widehat g(\xi)|\ll_r(1+|\xi|)^{-(s+1)/2}.
```

To see the uniformity, write the shell as a difference of two sublevel sets with amplitude $b$. On the patch the Hessian of $F$ is positive definite, so every relevant level surface has nonvanishing Gaussian curvature. Integration by parts along $\xi$ produces a boundary integral times $|\xi|^{-1}$ and an interior integral with differentiated amplitude times the same factor. The boundary amplitude involves the normal dotted with the unit vector in the frequency direction. Its derivatives are uniformly bounded. Stationary phase on the surface gives $O_r(|\xi|^{-(s-1)/2})$; repeat the integration by parts in the interior more than $(s+1)/2$ times. Compactness of the radii and directions makes the constants uniform. [Stationary phase for smooth surface measures, §3.1.3](https://perso.imj-prg.fr/wp-content/uploads/sites/36/2021/08/Fourier_transform_of__fractal__measures_and_applications-1.pdf)

For a fixed vector residue, the scaled lattice is a translate of $T^{-1}\mathbb Z^s$. In Poisson summation the zero frequency contributes $\gg_r T^s w$. The sum of absolute values of all other terms is bounded by

```math
C_{r,L} T^{s-(s+1)/2}
 \sum_{\mathbf m\ne0}|\mathbf m|^{-(s+1)/2}
   (1+\eta T|\mathbf m|)^{-L}
 \ll_r \eta^{-(s-1)/2}.
```

Here $T\ge1$ under the theorem's hypothesis with $C_r\ge1$. In the last bound, sum over dyadic annuli. For $\eta T\le1$ the dyadic contributions peak at size $1/(\eta T)$; for $\eta T\ge1$ use $L>s$ immediately. The main term is at least twice the error when $w\ge C_r T^{-2s/(s+1)}$. Thus each vector residue contributes $\gg_r T^s w$ actual positive tuples.

The [local multiplicity theorem](uniform-count.md) provides at least $c'_r q^{s-1}$ vector residues for the desired scalar class. Multiplication yields the stated lower bound. The shell still contains many possible integer totals. Controlling individual totals would require cancellation beyond this absolute sum over lattice frequencies.
