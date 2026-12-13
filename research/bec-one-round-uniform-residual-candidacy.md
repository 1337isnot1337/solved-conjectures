# Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

## Infinite examples at exact degree-product equality

For positive integers j take # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

a=2j`$, # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

b=2j^6`$ and # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

n=ab+a+b`$. Take any a-regular graph H of order n, for example the cyclic graph with the first # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

a/2`$ positive and negative steps. There are b-regular examples of F satisfying the hypotheses. To construct them, use the cyclic group of order n and choose # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

b/2`$ inverse pairs of steps uniformly without replacement from all nonzero pairs, omitting the self-inverse step. This produces a simple b-regular circulant.

For k equal to two or three, fix k distinct vertices and consider the common-neighborhood count. For all but # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

O(1)`$ target vertices, the k differences from the fixed vertices lie in k distinct allowable inverse pairs. The only exceptions are differences zero or self-inverse, or coincidences up to sign. Opposite coincidence for two distinct fixed vertices requires that twice the target equal their sum modulo n, which has at most two solutions. Each nonexceptional target has probability # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

(b/n)^k(1+o(1))`$ of being in every chosen neighborhood, by the falling-factorial ratio for a sample of inverse pairs. Thus the expected common-neighborhood count is # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

(1+o(1))b^k/n^{k-1}`$, uniformly in the selected pair or triple. Exchanging one chosen inverse pair with another changes at most # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

4k`$ target incidences contributing to the count. Sampling concentration gives a fixed-relative-error failure probability of # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

\exp(-\Omega(b^{2k-1}/n^{2k-2}))`$, which is smaller than any inverse polynomial for these a,b,n. Union bounding over all pairs and triples supplies an F with the stated bounds. This yields equality # Uniform residual candidacy after one fixing round at the BEC threshold

**Status:** Partial toward the large-degree BEC argument of Kim and Liu. Proves the pointwise all-bijections condition after one legal fixing round under stated codegree bounds. Does not prove the large-cut condition or a packing. Direct written self-audit only; no independent review, Lean, or priority claim.

[Kim–Liu §14.3](https://arxiv.org/html/2612.10346v1) show why an arbitrary tentative bijection need not have good candidacy degrees at exact BEC equality. This note instead selects a tentative map and fixes a conflict-free subset. It gives a positive degree reserve for **every** residual bijection, not just the selected map or its local perturbations. It is a special case of the pointwise condition in their rotation method.

Let H and F be n-vertex simple graphs, with degree caps a and b, respectively, and suppose
$`\frac n2\le ab,\qquad (a+1)(b+1)\le n+1.`$
Fix a positive constant $`\xi`$, and assume $`(\log n)^{10}\le a\le n^{1/2-\xi}`$ and that H has average degree at least $`3a/4`$. Assume the following common-neighborhood bounds in F:
- Every distinct pair has between $`b^2/(2n)`$ and $`2b^2/n`$ common neighbors.
- Every triple of distinct vertices has at most $`2b^3/n^2`$ common neighbors.

For all sufficiently large n there is a partial bijection, packing on its fixed vertices, which fixes $`(\gamma+O(\gamma^2))n`$ vertices for $`\gamma=\Theta(1/\log n)`$. For the remaining sets X and U, and **each** bijection $`\psi:X\to U`$, let the candidates be the entries xu with no conflict from any already fixed H-neighbor or any H-neighbor placed by $`\psi`$. This graph has minimum degree $`\Omega(\gamma^2 n)`$, on both sides. All constants implicit here can be chosen independently of H and F.

## 1. Choose a tentative bijection

Put $`D=\lceil4\log(2n)\rceil`$ and choose a uniform bijection $`\phi:V(H)\to V(F)`$. Let C be its conflict graph on V(H). Conditional on the image of a vertex, the images of its neighbors are sampled without replacement. The probability that at least D lie in the corresponding F-neighborhood is at most $`\binom aD(b/(n-1))^D\le(\mathrm e/D)^D`$, with the bound zero if $`a<D`$. Hence with probability tending to one, C has maximum degree at most D.

For each target u of degree at least $`b/2`$, put $`B_u=\phi^{-1}(N_F(u))`$ and seek many rows x such that $`N_H(x)\cap B_u`$ has exactly two vertices, which are nonadjacent in C. Call these good rows for u. At least half of the rows in H have degree at least $`a/2`$. For such a row, writing s for its degree and t for the degree of u, the probability of exactly two hits in the uniform t-set $`B_u`$ is
$`\binom s2\frac{t(t-1)}{n(n-1)}
\prod_{i=0}^{s-3}\left(1-\frac{t-2}{n-2-i}\right)
\ge \frac1{512\mathrm e}.`$
Indeed the first factor times the ratio is at least $`s^2t^2/(8n^2)\ge1/512`$ by $`s,t\ge a/2,b/2`$ and $`ab\ge n/2`$. The product is at least $`(a/(a+1))^a`$ by $`n-a\ge(a+1)b`$. Let $`\tau=1/(4096\mathrm e)`$. The expected number of exactly-two rows is at least $`4\tau n`$.

Exchanging one selected member of $`B_u`$ for another changes the number of exactly-two rows by at most $`2a`$. Exposing the t-set as a sample without replacement, a transposition couples the possible next choices as in the [initial candidacy estimate](https://github.com/1337isnot1337/solved-conjectures/blob/29ed8ea6a8f95f14b45b0e4a29e5bf3117c0f8b3/research/bec-initial-candidacy-density.md). Bounded differences therefore give a lower count of $`3\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$.

Conditional on the set $`B_u`$, the map from it to $`N_F(u)`$ is uniform. Give each pair yz in $`B_u`$ a weight equal to the number of rows with exactly that pair as hits, but put weight zero unless yz is an H-edge. The total pair weight is at most n, and the maximum incident weight at one vertex is at most a, since every counted row is its H-neighbor. The number of exactly-two rows with a conflict edge equals the weight whose image is an F-edge. Its conditional expectation is $`O(b)`$` the pair codegree upper bound gives $`e(F[N_F(u)])\le d_F(u)b^2/n`$, so the edge density there is $`O(b/n)`$. Also $`b=o(n)`$. Transposing two images in this uniform bijection changes the bad weight by at most $`2a`$. The same bounded-difference estimate bounds that weight by $`2\tau n`$ except with probability $`\exp(-\Omega(n^2/(a^2b)))`$. Since $`n^2/(a^2b)\ge b`$ and b grows polynomially, union bounding over u gives a tentative map with the stated bound on C and at least $`\tau n`$ good rows for every target of high degree.

## 2. Fix a conflict-free set with uniform local counts

With this map fixed, give each vertex an independent continuous uniform priority. Select it provisionally if its priority is smaller than every priority at a C-neighbor. Independently retain a provisional vertex y with probability $`\gamma(d_C(y)+1)`$, where $`\gamma=1/[2(D+1)]`$. The fixed set A is independent in C, so the restriction of $`\phi`$ to A has no conflicts. Each vertex is fixed with probability exactly $`\gamma`$, conditional on the chosen tentative map. Write $`W=\phi(A)`$, $`X=V(H)\setminus A`$, $`U=V(F)\setminus W`$ and $`h=|X|=|U|`$.

Membership indicators of A have a dependency graph contained in the square of C, and can be colored with at most $`D^2+1`$ colors so that each color class consists of independent indicators. For any specified vertex set of size m, sums of its indicators have either tail at most
$`\exp\left(-\frac{2t^2}{(D^2+1)m}\right)`$
at a deviation t from their mean. To obtain this bound, split into color classes, apply Hölder to the product of exponential moments with exponent $`D^2+1`$, and then use the independent Hoeffding lemma in each class. The same bound applies to W by pulling a tested target set back through $`\phi`$.

Fix a sufficiently small absolute $`\zeta>0`$, for instance $`\zeta=\min\{1/1152,\tau/4\}/10`$, and write $`\epsilon=\zeta\gamma^2`$. A union bound gives all of the following with probability tending to one:
- $`|h-(1-\gamma)n|\le\epsilon n`$.
- For every x, $`|d_H(x,A)-\gamma d_H(x)|\le\epsilon a`$, and for every u, $`|d_F(u,W)-\gamma d_F(u)|\le\epsilon b`$.
- For all distinct v,w in F, at least half of their common neighbors are in U.

The neighborhood deviations use exponents of order $`\gamma^4\min(a,b)/D^2`$, which dominate $`\log n`$ by the degree assumptions. For the pair intersections use their size at least $`b^2/(2n)`$, mean fraction $`\gamma`$ in W and a deviation of at least a quarter of the intersection size. Here $`b^2/n\ge n^{2\xi}/4`$, so their exponents dominate $`\log n`$ even after a union bound over pairs.

## 3. Uniform row reserve

For x let $`Y_x=\phi(N_H(x)\cap A)`$ and put $`Z_{xu}=|Y_x\cap N_F(u)|`$. If x has degree at least $`a/2`$ then $`m=|Y_x|`$ lies between $`\gamma a/3`$ and $`2\gamma a`$ for large n. By the pair and triple bounds on F and the retained pair-intersection bound in U,
$`\sum_{u\in U}(Z_{xu}-1)_+
\ge \binom m2\frac{b^2}{4n}-\binom m3\frac{2b^3}{n^2}
\ge\frac{\gamma^2 n}{1152}.`$
The pointwise integer inequality is $`(z-1)_+\ge\binom z2-\binom z3`$. The ratio of the negative term to the first term is at most $`8mb/(3n)\le16\gamma/3`$, less than one half for large n. Then use $`\binom m2\ge m^2/4`$, $`m\ge\gamma a/3`$ and $`ab\ge n/2`$.

## 4. Uniform column reserve

For any high-degree target u, define $`S_u=\sum_{x\notin A}\mathbf1\{Z_{xu}\ge2\}`$. This statistic is defined irrespective of whether u is itself in U. Each of its good rows has exactly two tentative contributors y,z which are nonadjacent in C. For such a pair, the two provisional selections have joint probability at least the product of their separate probabilities. To check this, condition on the two priorities; a common C-neighbor must exceed their maximum and contributes a factor $`1-\max(s,t)\ge(1-s)(1-t)`$, while all other comparisons are independent. After the independent thinning the joint fixing probability is at least $`\gamma^2`$. The thinning flag at x fails with probability at least one half, independently of the two fixes since x cannot be y or z, and the fixes depend on x's priority but not its thinning flag. Hence
$`\mathbb ES_u\ge\tau\gamma^2n/2.`$
Changing one priority can change the fixed statuses only in one closed C-neighborhood, of size at most $`D+1`$. Changing one thinning flag changes only one status. Changing one status affects $`S_u`$ by at most $`a+1`$, from its source H-neighbors and its own row's mask. The bounded-difference exponent for a decrease of $`\tau\gamma^2 n/4`$ is therefore $`\Omega(n/(a^2D^6))`$ using the 2n independent variables. It dominates $`\log n`$ under the assumed upper bound on a. Union bound over targets, together with Section 2, gives one fixing outcome with
$`S_u\ge\tau\gamma^2n/4`$
for every high-degree target. For u in U this is a lower bound on its total overlap reserve among the remaining source rows.

## 5. All residual bijections

Fix any $`\psi:X\to U`$. Write $`a_X=\max_v d_H(v,X)`$ and $`b_U=\max_v d_F(v,U)`$, so that $`a_X\le(1-\gamma+\epsilon)a`$ and $`b_U\le(1-\gamma+\epsilon)b`$. In row x, each H-neighbor forbids at most $`b_U`$ targets, whether it is fixed or placed by $`\psi`$. For the fixed neighbors alone, repeated prohibitions give back the row reserve in Section 3. Thus a high-degree row has at least
$`h-b_Ud_H(x)+\gamma^2n/1152`$
candidates. A low-degree row can omit the reserve and has even more candidates for large n because then $`d_H(x)<a/2`$. The identical counting on the source side of a column gives at least $`h-a_Xd_F(u)+\tau\gamma^2n/4`$ for a high-degree target u in U, and a linear bound for low-degree targets. Since $`ab\le n`$ and $`h\ge(1-\gamma-\epsilon)n`$, the deficit in either baseline is at most $`2\epsilon n`$. This yields the claimed positive minimum degree uniformly over residual bijections. It does not require residual bijections to have low conflict degree.

(a+1)(b+1)=n+1`$ with both actual maximum degrees growing.

## Audit and attribution

The candidacy setup and the question about exact-threshold pointwise control come from [Kim–Liu v1, Definition 9.6 and §14.3](https://arxiv.org/html/2612.10346v1). Their known result with fixed multiplicative slack is an actual packing theorem; this is only the pointwise part at exact equality under the stated pseudorandom hypotheses. It differs from the older [bounded-codegree packing theorem](https://doi.org/10.1017/S0963548318000032), which uses its own codegree hypotheses and concludes packing in its scope. The audit checked pair eligibility, dependence of the local-minimum selection, row versus column overlaps, exclusion of fixed vertices, and the last arbitrary-bijection quantifier. The large-cut condition in Kim–Liu's rotation lemma remains missing. No priority or unrestricted resolution is claimed.
