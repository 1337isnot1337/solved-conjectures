# A central interval distinguishes the two colors in every near-minimizer

Let $`\Omega(f)=\sup_s\int f(t)g(t+s)\,dt`$, where $`f,g`$ are complementary on $`[0,2]`$, lie between zero and one, each have integral one, and vanish off the interval. Let $`b_{-4},\ldots,b_3`$ be the averages of this signed overlap on the eight consecutive half-unit lag bands, in increasing order. Two computer-assisted bounds hold for **all** such measurable profiles.

1. At least one of the eight bands has average at least $`44/125`$. Together with the [explicit trial profile](eight-bands.md), the minimum possible largest average satisfies
```math
0.352=\frac{44}{125}\le L_4\le\frac{148-3\sqrt{11}}{392}=0.3521686878\ldots .
```
2. If $`\Omega(f)\lt381/1000`$, the mass of the first color in the central unit interval satisfies
```math
\left\lvert\int_{1/2}^{3/2}f(t)\,dt-\frac12\right\rvert>\frac1{40}.
```
In fact if this mass lies in the closed interval $`[19/40,21/40]`$, one of the eight lag bands already has average at least $`381/1000`$. The two colors therefore differ in central mass by more than $`1/20`$ below this peak. Haugland's explicit profile has peak below $`0.380927`$, so every sequence approaching the unrestricted infimum eventually obeys this restriction. No attainment assumption is needed. [Haugland, 2016](https://arxiv.org/abs/1609.08000)

For the original discrete problem let $`A,B`$ partition $`\{1,\dots,2n\}`$ into equal parts of size $`n`$. Replace integer $`i`$ by its indicator height on $`[(i-1)/n,i/n]`$. At a shift $`k/n`$ the overlap is the corresponding signed multiplicity divided by $`n`$, and between these knots it is affine. Thus if all multiplicities are strictly below $`381n/1000`$ and $`n`$ is even, the middle $`n`$ integers satisfy
```math
\left\lvert \#\bigl(A\cap\{n/2+1,\ldots,3n/2\}\bigr)-n/2\right\rvert>n/40 .
```
For odd $`n`$ the integral counts the two boundary cells with weight one half. Choosing either middle block of $`n`$ consecutive integers changes the weighted count by at most one half.

## Reducing the possible means to tetrahedra

Let $`a_i`$ be the means on the four half-unit cells, in order from $`i=0`$. They sum to two. Use coordinates
```math
x=(a_0+a_1-1)/2,\qquad y=(a_0+a_3-1)/2,\qquad z=(a_0+a_2-1)/2 .
```
The vector of means is $`(1/2+x+y+z,1/2+x-y-z,1/2-x-y+z,1/2-x+y-z)`$. Its box constraints give $`\lvert x\rvert+\lvert y\rvert+\lvert z\rvert\le1/2`$. Reversing the whole physical interval exchanges the signs of $`x,z`$, and exchanging colors changes all three signs. Both operations preserve the largest band average. We may take $`x\ge0,\ y\le0`$. The central mass is $`1/2-y`$.

Each choice of the sign of $`z`$ and the ordering of the three coordinate magnitudes defines a tetrahedron. In magnitude order its vertices are $`(0,0,0),(1/2,0,0),(1/4,1/4,0),(1/6,1/6,1/6)`$. For the central theorem intersect these tetrahedra with $`-y\le1/40`$. The vertices below the cutting plane have $`y=0`$, and all the other vertices have $`-y\ge1/6`$. With one vertex inside, the intersection is a tetrahedron. With two or three inside, it is a triangular prism in the combinatorial sense. For corresponding triangles $`ABC,DEF`$, use tetrahedra $`ABCF,ABEF,ADEF`$. This is the subdivision obtained by coning from $`A`$ over the opposite triangle and the opposite quadrilateral split along $`BF`$. There are 12 roots for the full domain and 28 for the clipped one. As a check the verifier sums their unsigned determinant volumes. The volume with $`0\le-y\le c\le1/2`$ is $`\int_0^c(1/2-t)^2\,dt`$.

## A lower function on each tetrahedron

Use $`m_i=\int_0^1u f_i(u)\,du`$ in the unit phase coordinate of each cell. Put $`P_{ij}=a_i(1-a_j)`$ and $`X_{ij}=\int_{u\lt v}f_i(u)(1-f_j(v))\,du\,dv`$. With nonnegative integer lag weights $`W_{-4},\ldots,W_3`$ summing to $`D`$, put $`B=\sum_k W_k b_k/D`$ and $`\Delta_d=W_d-W_{d-1}`$ for $`-3\le d\le3`$. The triangular decomposition gives
```math
2DB=\sum_{i,j}\left(W_{j-i-1}P_{ij}+\Delta_{j-i}X_{ij}\right).
```
The diagonal identity is $`X_{ii}=a_i-a_i^2/2-m_i`$. For $`i>j`$ the reverse-order identity is $`X_{ij}=P_{ij}+a_j-m_i-m_j-X_{ji}`$. Substitution yields
```math
2DB=K(a)+\sum_i G_i m_i+\sum_{i\lt j} E_{ij}X_{ij},
```
where
```math
\begin{aligned}
K(a)&=\sum_{i,j}W_{j-i-1}P_{ij}
 +\Delta_0\sum_i(a_i-a_i^2/2)+\sum_{i>j}\Delta_{j-i}(P_{ij}+a_j),
\\G_i&=-\Delta_0-\sum_{j\ne i}\Delta_{-\lvert j-i\rvert},\qquad
E_{ij}=\Delta_{j-i}-\Delta_{i-j}.
\end{aligned}
```
The certificate distributes each $`G_i`$ across the pairs containing $`i`$. For each pair the resulting cost is a linear function of $`(m_i,m_j,X_{ij})`$. Its minimum at fixed means is realized by some ordering of four binary phase masks. The masks $`00,01,10,11`$ have lengths $`(1-a_i-a_j+d,a_j-d,a_i-d,d)`$ with $`\max(0,a_i+a_j-1)\le d\le\min(a_i,a_j)`$. This follows by independently sampling a phase conditional on each mask and taking the expected permutation data. The exact convex-hull statement includes fractional profiles and zero mask masses. Taking the six minima independently gives a lower bound on every globally realizable profile. [Joint-moment proof](joint-cell-moments.md)

On one root tetrahedron both endpoints for $`d`$ are affine in the means. Indeed the signs of $`a_i+a_j-1`$ and $`a_i-a_j`$ are fixed on each chamber, as can also be checked at its four vertices. For each pair choose a permutation and a parameter $`u\in[0,1]`$ interpolating between its two endpoints. For these choices $`K`$ plus the six pair costs is a quadratic $`Q(a)`$, since each block length is affine and each moment or ordered integral is quadratic in the lengths.

For a tetrahedron with vertices $`v_s`$, define
```math
H_{st}=2Q((v_s+v_t)/2)-(Q(v_s)+Q(v_t))/2 .
```
Direct expansion at barycentric coordinates $`\lambda_s`$ gives $`Q(\sum_s\lambda_s v_s)=\sum_{s,t}\lambda_s\lambda_t H_{st}`$. This is an average with nonnegative weights summing to one. It suffices to bound the ten controls $`H_{st}`$ uniformly in all six permutations and parameters. The checker polarizes the constant term and each pair term separately. For each control and each pair it minimizes over all 24 permutations and all $`u\in[0,1]`$. The polarized cost has degree at most two in $`u`$. This covers every interior value of both the means and the ordered-mask masses.

The integer coordinate scale $`S`$ in each file makes all subdivision vertices integral. The checker forms the controls for $`2DB`$ multiplied by $`2S^2`$, so the final normalizer is $`4DS^2`$. For an integer polynomial $`c+bu+au^2`$ it uses the smaller endpoint value unless $`a>0`$ and $`0\lt-b\lt2a`$. In that case it rounds the true minimum down to $`c-\lceil b^2/(4a)\rceil`$. Rounding each pair downward preserves the inequality. The floating-point search for weights plays no role in verification.

Some leaves use only the coarser [four-band inequality](four-bands.md). Its proof gives a lower bound $`11/32+(1/2+r)x^2+(r-1/4)^2/2`$, where $`r`$ is the mass of the phase mask with both half-interval colors equal to one in that proof. Minimizing in $`r`$ gives $`11/32+3x^2/4-x^4/2`$, increasing on $`[0,1/2]`$. Every coarse band is the mean of its two fine bands.

## Replay and scope

Run `python3 check_uniform_bands.py` from this directory. The [integer verifier](check_uniform_bands.py) reconstructs the roots, clips the central region, and checks the full [eight-band certificate](eight-band-cover.json) and [central-mass certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-36-minimum-overlap/central-half-cover.json). Each internal node bisects the first longest edge. A leaf is either a four-band bound or an index into a list of 20 integer multipliers. The first eight are the lag weights, and the remaining twelve are the two first-moment coefficients for each pair in lexicographic order. Their four sums are checked against the band weights.

The central interval statistic distinguishes mass in the middle from mass in the two outer quarters. Earlier work of flash631 shows that the two color variances differ by more than $`0.0526`$ at peak at most $`0.380927`$. The variance constraint alone does not imply the central one. On $`[-1,1]`$ the even indicator of $`1/4\le\lvert t\rvert\le1/2`$ or $`3/4\le\lvert t\rvert\le1`$ has exactly half of its mass in the middle, yet its second moment is $`11/24`$ and the variance difference is $`1/4`$. White's lower-bound program uses moments of the signed overlap and remains a separate lower bound for the unrestricted peak. The exact $`\mu`$ and sharp $`L_4`$ are still open here. These research claims await independent mathematical review. [Flash631's variance theorem](https://github.com/flash631/unsolved-science/blob/bb2ab03cc7ad2395ba729e65f6f15900a63d0f3e/submissions/solutions/MATH-10332/artifacts/flash631-unimodal-continuum/structure/README.md) · [White](https://arxiv.org/pdf/2201.05704)
