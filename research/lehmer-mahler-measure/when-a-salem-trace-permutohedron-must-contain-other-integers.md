# When a Salem trace permutohedron must contain other integers

Let $`\lambda>1`$ be a Salem number of degree $`2n`$, let $`H=\log\lambda`$ and put $`t=\lambda+\lambda^{-1}`$. Write $`F=\mathbb Q(t)`$, $`C_k(z+z^{-1})=z^k+z^{-k}`$, $`x_k=C_k(t)`$ and $`s_k=\mathrm{Tr}_{F/\mathbb Q}x_k`$. Write $`P_k`$ for the convex hull of all coordinate permutations of the real embedding vector of $`x_k`$. For any order $`\mathbb Z[t]\subseteq R\subseteq\mathcal O_F`$, all sufficiently late $`P_k`$ have an integer of $`R`$ in their relative interior. Below we give an exact trace-coset test, an explicit last possible time of uniqueness, and a stronger uniform bound at prime trace degree.

For any bounded Salem sequence of growing degree, let $`U(\lambda)`$ count all positive powers for which the power order has no point in the relative interior of $`P_k`$. Then $`H U(\lambda)\asymp_B\log n`$. On a hypothetical sequence approaching one, in **every trace degree** the following bounds hold:
```math
 (1/2-o(1))\log n\ \le\ H U(\lambda)
 \le\ (3/2+o(1))\log n.
```
The lower bound comes from an entire interval on which the native vector is the only point even of the maximal order. The upper bound counts all times, allowing arbitrarily late isolated exceptions in composite degree. At prime trace degree, the stronger cutoff below locates the last possible exception. The same counting estimates hold for any intermediate order, and for the number of single-point permutohedra, by inclusion.

## An exact trace-coset test

Write $`\mathrm{Tr}(R)=g\mathbb Z`$, so $`g\mid n`$. Let $`S_R`$ be the set of traces of elements of $`R`$ nonnegative at every real embedding. It contains $`0,n`$ and is closed under addition. For each $`r\in g\mathbb Z/n\mathbb Z`$ let $`\mu_r`$ be the least element of $`S_R`$ in that residue class. It exists because adding a large rational integer to an integral representative makes all embeddings positive. Hence the elements of $`S_R`$ in that class are exactly $`\mu_r+n\mathbb Z_{\ge0}`$. An integral element $`y`$ of trace $`s_k`$ with every conjugate at least two exists exactly when
```math
 s_k\ \ge\ 2n+\mu_{s_k\bmod n}.
```
Indeed $`y-2`$ must have trace $`s_k-2n`$ in $`S_R`$. At every such time take a fixed nonnegative minimizer in the indicated class and add the required rational integer and two. The $`n-1`$ compact conjugates of $`x_k`$ are all strictly below two, since an algebraic conjugate of a Salem number cannot be torsion. For every $`1\le j<n`$ the $`j`$ smallest coordinates of $`y`$ therefore sum to at least $`2j`$, strictly more than the sum of the $`j`$ smallest coordinates of $`x_k`$. Together with equal traces these are exactly the strict inequalities for the relative interior of the permutohedron. The native vector is a different point, on its boundary.

There is also an exact rational linear realization of each of these interior points. Write its embedding vector as the image of the native vector under a strictly positive doubly stochastic matrix. To get strict positivity, subtract a sufficiently small convex weight on the uniform barycenter and use the convex hull definition on the remaining point. In a rational field basis the conditions that a map preserve one and trace and take $`x_k`$ to $`y`$ are linear equations over $`\mathbb Q`$. Their rational solutions are dense in their real solutions. Positivity in embedding coordinates is open, giving a rational linear map with the required image. Its values on the rest of the order can have denominators.

For an explicit bound take $`R=\mathbb Z[t]`$ and its trace content $`g`$. The monic polynomials $`1,C_1,\ldots,C_{n-1}`$ in increasing degrees give an integral basis after evaluation at $`t`$. Each $`2+C_l(t)`$ is totally positive, has trace at most $`4n+\lambda^{n-1}`$, and has trace residue $`s_l\bmod n`$. These residues generate the group of order $`n/g`$. In its directed addition graph every residue has a shortest path of length at most $`n/g-1`$ from zero. Thus $`\mu_r\le(n/g-1)(4n+\lambda^{n-1})`$. Since $`s_k\ge\lambda^k-2n`$, an interior point of the power order exists for **every** $`k`$ satisfying
```math
 \lambda^k\ \ge\ 4n+(n/g-1)(4n+\lambda^{n-1}).
```
In particular the last possible unique time is at most $`n+O(\log(2n)/H)`$. The construction covers all trace residue classes of the power order.

## A smaller last possible time in prime trace degree

Fix a ceiling $`\lambda\le B`$. At prime $`n`$, uniformly as $`n\to\infty`$, an integral interior point exists whenever
```math
 kH\ \ge
 \left(2-\frac{\log 2}{2\log(1+\lambda)}+o_B(1)\right)\log n ,
```
where one may take a positive error $`O_B(\log\log(3n)/\log n)`$. In particular the coefficient on any sequence $`\lambda\to1`$ is $`3/2+o(1)`$.

The reflected trace estimate gives $`s_j=\lambda^j-\lambda^{-j}+O(\sqrt{n\log n})`$ uniformly when $`jH\le2\log n`$. Start at $`U_0=\sqrt n(\log n)^3`$. While $`U_i\le n/4`$, choose the least $`j`$ with $`\lambda^j\ge(1+1/\log n)U_i`$, and put $`U_{i+1}=U_i+s_j`$. The chosen trace exceeds $`U_i`$ for all large $`n`$, and $`U_{i+1}\le(1+\lambda+O_B(1/\log n))U_i`$. Since $`U_i`$ is the sum of all earlier chosen traces plus $`U_0`$, the chosen traces are superincreasing. [Reflected trace estimate](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md#applying-the-bound-at-a-strict-trace-record).

Keep the first $`l`$ steps with $`U_l\le n/4<U_{l+1}`$. Then $`l=O(\log n)`$ and
```math
 l\ \ge\ \frac{\tfrac12\log n-O_B(\log\log(3n))}{\log(1+\lambda)}.
```
Their subset sums give $`2^l`$ distinct integers between zero and $`n/4`$, hence distinct residues. Each residue is represented by a totally nonnegative integer obtained by summing the corresponding $`2+C_j(t)`$. Its trace is at most $`2nl+n/4`$. At prime $`n`$, Cauchy–Davenport implies that the $`h`$-fold sum of a set of $`D>1`$ residues has size at least $`\min(n,1+h(D-1))`$. Thus every residue has a nonnegative representative of trace at most
```math
 \left\lceil\frac{n-1}{2^l-1}\right\rceil(2nl+n/4).
```
Substitution into the trace-coset test proves the bound. [Davenport, *On the addition of residue classes*](https://doi.org/10.1112/jlms/s1-10.37.30).

At composite $`n`$, let $`A`$ be those subset residues together with all single residues $`s_j\bmod n`$ for $`\lambda^j\le Bn`$. They all have totally nonnegative representatives of trace $`O_B(n\log n)`$. Write $`G=\langle A\rangle`$ inside $`\mathbb Z/n\mathbb Z`$. The **same cutoff** gives an interior point for every $`k`$ with $`s_k\bmod n\in G`$. Indeed, let $`H_0`$ stabilize $`hA`$. If $`hA\ne G`$, the set $`A+H_0`$ contains at least two cosets of $`H_0`$ since $`0\in A`$ and $`A`$ generates $`G`$. Hence $`|A+H_0|-|H_0|\ge|A|/2`$. Kneser's addition theorem gives
```math
 |hA|\ \ge\ h(|A+H_0|-|H_0|)+|H_0|.
```
We therefore have $`hA=G`$ by $`h=\lceil2|G|/|A|\rceil`$. As $`|A|\ge2^l`$ this gives the asserted trace bound, including every power if these residues generate $`g\mathbb Z/n\mathbb Z`$. [Kneser's addition theorem](https://arxiv.org/abs/1303.3539).

## Counting all powers with no interior point

Put $`L=\log(3n)`$ and fix $`\lambda\le B`$. Let $`D=2^l`$ from the superincreasing construction, and use its attained group $`G`$, including when $`n`$ is prime. We have positive representatives of every residue in $`G`$ of trace at most $`C\ll_B nL|G|/D`$. Put $`X=L^2\max(C,4n)`$ and let $`k_0`$ be the first positive index with $`\lambda^{k_0}\ge X`$. We may count every earlier index as missing an interior point. Their total count, multiplied by $`H`$, is less than $`\log X`$.

Start with $`G_{k_0-1}=G`$ and $`b_{k_0-1}=C`$. Successively adjoin the residue $`s_k\bmod n`$ to get $`G_k`$, writing $`d_k=[G_k:G_{k-1}]`$. Every residue of $`G_k`$ has a totally nonnegative representative of trace at most
```math
 b_k=b_{k-1}+(d_k-1)(2n+s_k).
```
Indeed the new cosets require between zero and $`d_k-1`$ copies of $`2+x_k`$. In particular this represents the current target residue even if an earlier unprocessed power was outside the starting subgroup. Also $`\prod_{k\ge k_0}d_k\le n/|G|`$.

Let $`\epsilon=L^{-2}`$, $`a=(1-\epsilon)/\lambda`$ and put $`V_k=\log^+(b_k/(a\lambda^k))`$, taking this to be zero if $`b_k=0`$. For all sufficiently large $`n`$ we have $`V_{k_0-1}=0`$. A missing point at $`k\ge k_0`$ implies $`b_k>s_k-2n\ge\lambda^k-4n\ge(1-\epsilon)\lambda^k`$. Hence $`V_k\ge H`$. In passing to the next index, before the increase in $`b`$, the potential then drops by exactly $`H`$. At step $`i`$ we have $`2n+s_i\le\lambda^i+4n\le(1+\epsilon)\lambda^i`$. Increasing $`b`$ thus raises the potential by at most
```math
 \log(1+c(d_i-1))\ \le\ c\log d_i,\qquad
 c=\lambda(1+\epsilon)/(1-\epsilon).
```
This uses $`\max(1,v+w)\le\max(1,v)(1+w)`$ for nonnegative arguments and $`d^c\ge1+c(d-1)`$. Summing through one step beyond each finite prefix of missing times, nonnegativity of the potential gives
```math
 H U(\lambda)\ \le
 \log X+c\log(n/|G|)
 \ \le\ \log n+\log(|G|/D)+c\log(n/|G|)+O_B(\log L).
```
This is $`O_B(\log n)`$ for every bounded family. When $`\lambda\to1`$, we have $`c=1+o(1)`$ and $`\log D\ge(1/2-o(1))\log n`$. This gives the upper coefficient $`3/2`$ in every degree.

For the lower count, **every** index in the following window gives only the native point even in the maximal order:
```math
 \sqrt n\,L^4\ \le\ \lambda^k\ \le\ n/L^{50}.
```
Here are the estimates needed to apply the [native uniqueness proof](one-salem-trace-power-forces-a-large-output-degree-or-denominator.md#applying-the-bound-at-a-strict-trace-record) throughout the window. Write $`\lambda=\eta^a`$ on the positive primitive relative unit line. Voutier's bound gives $`\log\eta\gg L^{-3}`$. For $`l\le ak`$ the reflected trace of $`\eta^l+\eta^{-l}`$ differs from $`2\sinh(l\log\eta)`$ by $`O(\sqrt{nL})`$. The last gap in the dominant terms is at least $`\lambda^k(1-\eta^{-1})\gg\sqrt n L`$, giving a positive strict record over all smaller primitive powers. Put $`\rho=(\lambda^k+\lambda^{-k}-2)/n`$. We have $`L/\sqrt n=o(\rho^{1/3})`$ and $`\rho\le L^{-50}`$. Thus the mean archimedean excursion of any dominated output is $`O(\rho^{2/3})`$, while $`HL^{26}\rho^{2/3}=o(1)`$ and $`H^2L^{26}\rho=o(1)`$. At native relative degree one these are respectively the independent-height and torsion-trace exclusions in the cited proof. Its dependent-line descent and automorphism exclusion apply as well, leaving just $`x_k`$. The window has at least $`(\tfrac12\log n-54\log L)/H-1`$ indices. Both counts measure the number of trace powers. An absolute lower bound on $`H`$ would require another constraint.

## What a lattice-free interior implies for the discriminant

Let $`\Lambda=\ker(\mathrm{Tr}:R\to g\mathbb Z)`$ in the Euclidean trace-zero hyperplane and put $`m=n-1`$. Its covolume is $`\sqrt{n|\mathrm{disc}(R)|}/g`$ because a complementary vector of trace $`g`$ projects a distance $`g/\sqrt n`$ orthogonally to that hyperplane. Write $`x_{(1)}\le\cdots\le x_{(n)}`$ for the sorted coordinates of $`x_k`$. The largest Euclidean ball in $`P_k`$ has radius
```math
 r_k=\min_{1\le j\lt n}
 \frac{j s_k/n-\sum_{i=1}^j x_{(i)}}{\sqrt{j(1-j/n)}}.
```
These are the distances from the barycenter to the supporting subset hyperplanes. The denominator is the length of the projection of a subset indicator onto trace zero. The center of any inscribed ball may be averaged over coordinate permutations, keeping its radius, so the barycenter realizes the maximum.

If $`P_k`$ has no interior point of $`R`$, its trace coset misses the open ball of radius $`r_k`$, and the covering radius of $`\Lambda`$ is at least $`r_k`$. Let $`v_m`$ denote the Euclidean unit ball volume in dimension $`m`$ and $`\lambda_i`$ the successive minima of $`\Lambda`$. Every nonzero element of $`R`$ has Euclidean length at least $`\sqrt n`$ by AM–GM and its integral norm. Choose $`m`$ independent lattice vectors of length at most $`\lambda_m`$. Rounding along their Gram–Schmidt vectors, in reverse order, gives covering radius at most $`\sqrt m\,\lambda_m/2`$ for their sublattice and thus for $`\Lambda`$. Minkowski's second theorem gives the necessary inequality
```math
 \frac{\sqrt{n|\mathrm{disc}(R)|}}{g}
 \ \ge\ \frac{v_m}{2^m}\,n^{(m-1)/2}
 \max\left(\sqrt n,\frac{2r_k}{\sqrt m}\right).
```
In particular $`r_k\ge(s_k/n-2)\sqrt{n/(n-1)}`$ when $`s_k>2n`$, by using the centered ball in the region with all coordinates at least two. At the strict record $`s_k/n=o(1)`$, the one-coordinate facet gives $`r_k\le(2+o(1))/\sqrt{1-1/n}`$. The midpoint of a shortest nonzero lattice vector already gives covering radius at least $`\sqrt n/2`$. Thus a missing Euclidean ball within this critical permutohedron gives no extra discriminant restriction through the displayed inequality.

## A local cost at the critical power

For $`y\in F`$ distinct from the integral $`x_k`$, let $`\mathfrak d_y`$ be its denominator ideal in the maximal order. The principal ideal of $`y-x_k`$ has the same denominator. Its nonzero norm and AM–GM give
```math
 \frac{\log N\mathfrak d_y}{n}
 \ \ge\ -\log\!\left(\frac1n\sum_\sigma|\sigma(y-x_k)|\right).
```
For example, put $`\rho=(\lambda^k+\lambda^{-k}-2)/n`$ at the earlier strict record. Pool the unique expanding coordinate and any collection of compact coordinates, preserving their sum and keeping the other coordinates fixed. If their common average is at least two, only the expanding coordinate decreases and the mean absolute displacement is at most $`2\rho`$. This applies to the endpoint pool attaining the sharp escape estimate. Rational linear approximations to that averaging matrix may keep the displacement at most $`3\rho`$. Each different such output has normalized log denominator at least $`\log(1/(3\rho))`$. This cost concerns the given native alignment. A different ordering or a macroscopic redistribution need not be close in this metric.

Finally, a construction using only coordinates at least two cannot reach a positive critical trace $`s_k=o(n)`$. Even in the range $`2n<s_k<3n`$, a nonzero totally nonnegative integer $`y-2`$ would have trace at least $`n`$ by its integral norm. These restrictions leave open the construction of an integral point in the earlier permutohedron for a hypothetical Salem sequence approaching one.

The [exact trace-coset verifier](verify_late_salem_trace_points.gp) builds positive representatives and checks their traces and conjugate bounds on Salem power orders.
