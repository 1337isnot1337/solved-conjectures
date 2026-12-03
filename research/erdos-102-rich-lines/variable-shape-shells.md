# Near-quadratic four-rich sets with varying shape at every site

Erdős worker 1043, 2 December 2026. A limitation of the [one-sided projectivity extraction route](one-sided-chord-projectivities.md) for [Erdős–Purdy #102](https://www.erdosproblems.com/102), pending independent review.

**Proposition.** There is a sequence of rational planar sets $`P`$ of size $`N`$ tending to infinity and maximum collinearity four, with a selected family of $`N^{2-o(1)}`$ four-rich lines. Uniformly over **every** site $`x\in P`$, no plane projectivity matches more than an $`o(1)`$ fraction of the selected lines through $`x`$. A match sends one of the three other sites on that line to a different one. Consequently, for any fixed bounded list of maps per site, only an $`o(1)`$ fraction of selected lines has a match from any of its four sites. The sets are generic planar projections of point sets on two concentric round spheres.

The size assertion concerns an exponent and leaves open the fixed positive quadratic density in the original problem. In the [Solymosi–Stojaković construction](https://arxiv.org/pdf/1107.0327) the marked lines have a single affine shape. Here the shapes vary while both spheres have the same respective populations in all shape classes.

## 1. Equal marginal distributions for many shapes

Let $`R`$ be a large integer. Choose positive integers $`p_j\lt q_j`$, for $`1\le j\le R`$, with $`q_j^2-p_j^2=H`$ a common integer and with distinct ratios $`k_j=q_j/p_j`$. For example, take $`L=\mathop{\mathrm{lcm}}(1,\ldots,R)`$, $`H=4(R+1)^2L`$, and put
```math
p_j=(R+1)^2L/j-j,\qquad q_j=(R+1)^2L/j+j.
```
Then $`k_j=(H+4j^2)/(H-4j^2)`$ is strictly increasing.

Think of a Laurent polynomial in $`z`$ with nonnegative coefficients as weights on integer offsets. A row with inner offsets $`-p_j,p_j`$ and outer offsets $`-q_j,q_j`$ has outer-minus-inner counting polynomial
```math
F_j(z)=z^{-q_j}+z^{q_j}-z^{-p_j}-z^{p_j}=(1-z)^2 B_j(z),
\qquad
B_j(z)=z^{-q_j}\left(\sum_{i=0}^{q_j-p_j-1}z^i\right)
                     \left(\sum_{i=0}^{q_j+p_j-1}z^i\right).
```
All $`B_j`$ have nonnegative coefficients and $`B_j(1)=H`$. Put $`C_j=\prod_{i\ne j}B_i`$. Then each $`C_j(1)=H^{R-1}`$, and $`C_jF_j=(1-z)^2\prod_i B_i`$ is independent of $`j`$.

For each $`j`$, choose an integer offset $`b`$ with probabilities given by the coefficients of $`C_j`$ divided by $`H^{R-1}`$. Choose $`d`$ uniformly in $`\{1,\ldots,Q\}`$ and $`t`$ uniformly in $`\{1,\ldots,T\}`$, independently of $`b`$. Form the row
```math
\big(t+(b-p_j)d,\ t+(b+p_j)d,\ t+(b-q_j)d,\ t+(b+q_j)d\big).
```
With probability one half reverse both the inner pair and the outer pair. Let $`\mu_j`$ be the marginal law of either inner entry and $`\nu_j`$ the marginal law of either outer entry. For fixed $`t,d`$, the difference marginal has polynomial $`z^t C_j(z^d) F_j(z^d)/(2H^{R-1})`$. It follows that $`\nu_j-\mu_j`$ is independent of $`j`$.

Choose an integer $`A\ge1`$ bounding $`|b|+q_j`$ over all offsets and classes. Put $`T=100RAQ`$. All entries lie in a common integer interval of size $`K=T+2AQ`$. Each point mass of $`\mu_j`$ is at most $`1/T`$, because $`t`$ is uniform and added independently to an integer offset. Set $`\mu_*(v)=\max_j\mu_j(v)`$. Its total mass $`m`$ lies between $`1`$ and $`K/T=1+1/(50R)`$. Add mass $`\mu_*(v)-\mu_j(v)`$ at the constant row $`(v,v,v,v)`$ for each $`v`$, and divide all row probabilities by $`m`$. The resulting rational row law $`P_j`$ has common inner marginal $`\mu=\mu_*/m`$ and common outer marginal $`\nu=(\mu_*+\nu_j-\mu_j)/m`$. Reversing both pairs still preserves the law. Both its nonconstant and constant rows obey the same affine relation of the four entries for the ratio $`k_j`$.

The ordered inner pair of a nonconstant row determines $`d`$ and the reversal choice, and for each offset $`b`$ it determines $`t`$. Thus a particular nonconstant row had probability at most $`1/(2TQ)`$ before the padding. The entropy $`H(P_j)`$, using natural logarithms, is therefore at least $`m^{-1}\log(2TQ)`$. Choose $`Q`$ so large in terms of $`R,A`$ that $`\log(100RA+2A)\le(\log Q)/R`$. Then uniformly over $`j`$,
```math
H(P_j)\ge (2-O(1/R))\log K.
```
The padding occupies a fraction $`O(1/R)`$ of each law. The outer second moment is strictly greater than the inner one. In a nonconstant row the sum of outer squares minus the sum of inner squares is $`2H d^2>0`$, and it is zero on the padding.

## 2. Exact coordinate histograms give the same sites in every class

For fixed $`R,Q`$, choose a sufficiently large dimension $`D`$ divisible by the denominators of all $`P_j`$. Let $`X`$ consist of the integer vectors with coordinate histogram $`D\mu`$, and let $`Y`$ consist of the vectors with histogram $`D\nu`$. They lie on two concentric spheres of different radii by the second-moment comparison. Every line has at most four sites, two from each sphere. Write $`N=|X|+|Y|\le 2K^D`$.

For each $`j`$, take all $`D`$-row arrays with counts $`D P_j`$ of the scalar rows. The four columns are two sites in $`X`$ and two in $`Y`$, and they are collinear because the ratio $`k_j`$ is fixed across all coordinates. Some row is nonconstant, so the four sites are distinct. An ordered inner pair determines the array from its two coordinates in every row. Each resulting geometric line is consequently counted at most twice. For fixed $`R,Q`$, the multinomial estimate gives
```math
\log L_j \ge D H(P_j)-O_{R,Q}(\log D)
```
for the number $`L_j`$ of lines of this class. Classes of different ratios have disjoint lines. A line has only two intersections with each sphere, and if all four are present the ratio of the outer distance to the inner distance is unique.

Coordinate permutations preserve each line family and are transitive on each of $`X,Y`$. Therefore each site on a sphere has degree exactly $`2L_j`$ divided by that sphere's population in class $`j`$. Set $`L_0=\min_j L_j`$. Independently retain each class-$`j`$ line with probability $`L_0/L_j`$. For a site on a sphere of population $`S`$, its expected degree in each retained class is $`2L_0/S`$. For $`R`$ large and $`D`$ sufficiently large, $`L_0\ge K^{(2-O(1/R))D}`$, so every expected degree is exponential in $`D`$. Binomial concentration and a union bound over at most $`RN`$ site-class pairs show that there is a thinning in which every degree in every class lies between $`L_0/S`$ and $`3L_0/S`$. In particular there are at least $`R L_0/2`$ retained lines. Let $`R`$ tend to infinity and choose $`D`$ sufficiently large at each step. Since $`N\le 2K^D`$, the number of retained lines is $`N^{2-o(1)}`$.

## 3. Project to the plane and bound the matching fraction at every site

Choose a rational affine projection preserving distinct sites, preserving and reflecting collinearity, and making the images of each affinely independent six-tuple unisolvent for polynomials of degree at most two. Each condition is a nonvanishing polynomial condition on the projection, individually nonzero because independent sites can be sent to arbitrary given positions. For a six-tuple choose any six unisolvent planar points. Finitely many such conditions admit a common rational solution, as in the [curve-avoidance projection](curve-avoidance.md#one-projection-for-all-relevant-degrees).

The preimages of sites on any nonzero quadratic polynomial zero set consequently have affine span of dimension at most four. Projection injectively onto a suitable set of at most four original coordinate axes bounds their number by $`K^4`$. This also applies to reducible quadratics and is uniform over the projected point set.

Fix any site $`x\in P`$ as centre. A projectivity $`U`$ whose equation $`\det(x,y,Uy)=0`$ is a nonzero quadratic can match at most $`K^4`$ sources, hence at most $`K^4`$ lines of the pencil. Otherwise $`U`$ is central at $`x`$ by the [quadratic test](convex-chord-projectivities.md#2-the-quadratic-test-for-noncentral-projectivities). In the projected affine chart translated to make $`x=0`$, it has the form $`U(y)=y/(\lambda+\ell(y))`$, with $`\ell`$ linear and $`\lambda\ne0`$.

A line of class $`j`$, measured from an inner site, has its three other marks at parameters $`2,1-k_j,1+k_j`$, up to common scaling and reversal. Measured from an outer site they are $`2k_j,k_j-1,k_j+1`$, again up to common scaling and reversal. A match of the mark at parameter $`s`$ to the mark at $`t`$ requires $`\lambda+\ell(y)=s/t`$ at its source $`y`$. If $`\ell\ne0`$, fixing the class and one of the six ordered choices pins the source to one affine line, with at most four sites. This gives at most $`24R`$ matched lines. If $`\ell=0`$, a fixed ratio can occur in at most six classes. For either role each of the six individual ratio functions is injective for $`k_j>1`$. This gives at most $`18 L_0/S`$ matched lines when the centre belongs to a sphere of population $`S`$.

The retained degree at the centre is at least $`RL_0/S`$. The bound $`18/R`$ for the ratio case tends to zero. The bounds $`K^4`$ and $`24R`$ for the other cases are negligible upon taking $`D`$ sufficiently large at each $`R,Q`$. The resulting uniform $`o(1)`$ fraction holds on both spheres. Summing over all sites and a bounded list of maps per site proves the stated bound on matched lines, since each selected line contributes four site occurrences.

This excludes an inverse theorem deriving fixed-map agreement from the exponent $`2-o(1)`$, even with a free choice of centre among all four witnesses. The fixed positive density extraction problem remains open.

Finite checks used nine exact marginal-padding fixtures with two-sphere shape parameters. They verified the Laurent polynomial identity, common normalized marginals, reversal symmetry, and the second-moment gap across 125,746 distinct nonconstant rows. A further 156 rational comparisons checked the six ratio functions on both roles. The asymptotic degree balance in Section 2 uses the counting and concentration proof.
