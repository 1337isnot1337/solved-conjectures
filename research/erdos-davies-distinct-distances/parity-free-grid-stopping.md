# Eliminate alternating collapse without iterated parity extraction

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). In the [bounded-population stopping rule](bounded-grid-stopping-rule.md), the remaining limitation was bounded 2-adic valuation of the site count. It is not needed. The argument treats the one-point terminal case separately.

**Proposition.** There is no near-floor sequence in the tight punctured regular-site model with $`N\to\infty`$, $`N-o(N)`$ occupied sites, and uniform populations $`1\le m\le M`$, for any fixed $`M`$. There is no restriction on the parity of $`N`$ or on $`v_2(N)`$.

## 1. Alternating collapse and its separated odd-offset bins

Take the nearly minimal comparison radius $`\rho`$ of the [stopping rule](bounded-grid-stopping-rule.md). Its sup estimates show that the only collapsed alternative is even $`N`$, $`\lambda=o(1)`$, and $`|S|`$ bounded below along a subsequence. Every point is then within $`o(\rho)`$ of its assigned reference point in
```math
 z_i=\rho v+(1+\rho R)\mathcal R_{\rho(T+(-1)^i S)}w_i.
```
These are regular even and odd grids on a common circle with relative phase $`\asymp\rho`$. Taking exact rotations introduces only $`O(\rho^2)`$ error. For all odd unsigned offsets $`k`$ except $`o(N)`$ near zero and the antipode, the two signed chords from an even site fall in disjoint bands, uniformly over the site index. Indeed the two ideal angular gaps are $`\theta\pm 2\rho S`$, in either order, and the separation of their chord lengths is $`\gtrsim \rho\cos(\theta/2)`$. Exclude shrinking endpoint intervals slowly enough to dominate the $`o(\rho)`$ distance errors. The old unsigned bins are still disjoint. In each retained odd bin the two actual subbands are disjoint, and for any site with both partners present each subband sees $`m`$ distinct labels from every pin in that site. Thus if the old bin has total size $`2m+E_k`$, each subband has size at most $`m+E_k`$. Holes do not affect this argument: for each offset a valid triple exists among even indices for large $`N`$, by the union bound.

For $`m\ge2`$, take a site $`i`$ of maximal positive diameter $`r`$ (either parity). Select a retained odd offset in a fixed bulk angular interval with both partners occupied and $`E_k=o(m)`$, possible by the global ledger and $`o(N)`$ holes. In each of the two branches the cross palette has size at most $`m+E_k`$. Its actual range of squared distances is $`O(r)`$, since both groups have diameter at most $`r`$ and all distances are bounded. Comparing mean squared distances between pins $`p,p'`$ at the diameter gives
```math
 |(p-p')\cdot(p+p'-2b_\pm)|=o(r)
```
for both receiver centroids $`b_\pm`$, by cancellation of their common exact labels. The two coefficient vectors are uniformly transverse at a fixed bulk angle. This says $`|p-p'|=o(r)`$, a contradiction. This part also works for unbounded $`m`$, whenever the alternating collapsed case has been reached.

## 2. A sparse low-rank difference for singleton sites

Suppose $`m=1`$. Because the total excess is $`o(N)`$, $`E_k=0`$ for all but $`o(N)`$ offsets. At a retained odd offset with $`E_k=0`$ there is thus exactly one label in each separated band. In particular all edges from even $`i`$ to odd $`i+k`$ have the same length for a fixed good *signed* shift $`k`$. The same holds for $`-k`$ with the other band.

Take rows indexed by even $`i`$ for which both $`i,i+2`$ are occupied and columns indexed by odd $`j`$ for which both $`j,j+2`$ are occupied. These index sets omit $`o(N)`$ places of their respective parities. Write
```math
 H_{ij}=|p_i-p_j|^2-|p_{i+2}-p_{j+2}|^2.
```
Both squared Euclidean cross-distance matrices have rank at most four, by the two norm terms and the two Cartesian product terms. Hence $`\mathop{\mathrm{rank}} H\le8`$. Every row and column is supported on at most $`o(N)`$ entries, uniformly, since $`j-i`$ must be one of the exceptional signed shifts. The union of supports of a basis of at most eight rows then contains every nonzero column; the transposed argument also gives at most $`o(N)`$ nonzero rows. We obtain sets of even and odd indices of density one in their parities on which the exact cross-distance arrays before and after shift by two coincide. No equality has been inferred merely from approximate geometry.

## 3. The shift is a Euclidean isometry

For completeness, the complete bipartite equality in Section 2 is used here without a generic-position assumption. Use primes to denote the configurations after shift by two, with $`p_i`$ on the even side and $`q_j`$ on the odd. Taking mixed differences of the exact equalities gives
```math
 (p_i'-p_{i_0}')\cdot(q_j'-q_{j_0}')=(p_i-p_{i_0})\cdot(q_j-q_{j_0}).
```
On each side choose three indices near three widely spaced angles, available by density one. Their original and shifted points are uniformly noncollinear. Two independent receiver differences in this identity determine a single affine map $`p_i'=Lp_i+t`$ for every retained even index. Using two independent even differences also gives $`q_j'=L^{-T}q_j+u`$ on the odd side. The matrix $`L`$ is invertible and equals $`\mathcal R_{4\pi/N}+O(\rho)`$: evaluate on the fixed well-conditioned triangle on the even side and compare both triangles with their regular site positions (the original fit suffices). Since $`\rho=O(N^{-2})`$, $`L`$ has nonreal eigenvalues $`a e^{\pm i\phi}`$, with $`\phi=4\pi/N+O(\rho)`$. For example its off-diagonal entries have opposite signs of magnitude $`\asymp N^{-1}`$, while the diagonal difference is $`O(\rho)`$; the quadratic discriminant is negative. In particular $`I-L`$ is invertible and $`0<\phi<\pi/4`$ for large $`N`$.

Move the common origin to the fixed point of the even affine map. The two maps now take the forms $`p'=Lp`$ and $`q'=L^{-T}q+d`$. Comparing squared cross distances against any fixed retained odd receiver and canceling the mixed products yields
```math
 Q(p)=p^T(L^TL-I)p-2(Lp)\cdot d=\text{constant}
```
at every retained even pin. There are six consecutive even indices spaced by two in the retained even index set, since it has density one. Their points are $`L^j p_0`$, $`0\le j\le5`$, with $`p_0\ne0`$, as their positions are distinct. Write $`L=B(a\mathcal R_\phi)B^{-1}`$ in a real eigenbasis, and $`p_0=Bz`$, $`z\ne0`$. Thus the equation along these six points is a linear combination of exponential sequences with bases
```math
 a^2,\quad a^2 e^{2i\phi},\quad a^2 e^{-2i\phi},\quad
 a e^{i\phi},\quad a e^{-i\phi},\quad 1 .
```
If $`a\ne1`$ these are distinct and the Vandermonde matrix gives zero for every coefficient. But the coefficient of $`a^{2j}`$ is
```math
 \tfrac12 |z|^2 \mathop{\mathrm{tr}}\big(B^T(L^TL-I)B\big)
 =\tfrac12 |z|^2 (a^2-1)\mathop{\mathrm{tr}}(B^TB)\ne0,
```
a contradiction. If $`a=1`$, only the first and last bases merge. The coefficients of $`e^{\pm2i\phi j}`$ still vanish; for a nonzero $`z`$ this forces the traceless part of the symmetric matrix $`B^T(L^TL-I)B`$ to vanish, by expanding its quadratic form on the rotating vector $`\mathcal R_{j\phi}z`$. Its trace is already zero by the same trace identity. Hence $`L^TL=I`$. Three of the consecutive even points now give an isosceles triple, since an isometry carries the first edge to the next. This excludes singleton alternating collapse.

## 4. Termination and scope

The minimal fit had already ruled out simultaneous collapse of the two amplitudes. The arguments here rule out a nontrivial alternating phase in the collapsed alternative at any population, including one. The remaining nontrivial dimer case, for a bounded fixed population after taking a subsequence, gives two equally sized integer layers and a child with population $`m/2`$ by [exact-ledger refinement](binary-exact-ledger-refinement.md). This yields induction on $`m`$ alone even for polygon counts divisible by arbitrarily high powers of two. No general site decomposition is proved; the argument does not resolve #657.
