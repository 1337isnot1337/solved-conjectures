# Periodic sets of powers with distinct subset sums

Let $`P`$ be the minimal polynomial of an algebraic unit $`\alpha`$ of degree $`d`$ and put $`m=\log M(P)`$. A set of exponent positions is dissociated if all its finite binary subset sums of powers of $`\alpha`$ are distinct. Equivalently, it supports no nonzero polynomial with coefficients in $`\{-1,0,1\}`$ vanishing at $`\alpha`$. Write $`b_N`$ for the maximum size of a dissociated subset of $`[0,N)`$. Restriction to two intervals and translation give $`b_{N+L}\le b_N+b_L`$. Thus $`b=\lim b_N/N=\inf b_N/N`$ exists.

Uniformly in the degree and signature,
```math
 \frac1{10}\min\!\left(1,\frac{m}{2\log64}\right)
 \le b\le \min\!\left(1,\frac{m}{\log2}\right).
```
Moreover $`b`$ equals the supremum of the densities of periodic dissociated sets of exponents. Every finite dissociated pattern of width $`n`$ for a nontorsion unit can be repeated with a gap of $`O_P(1+\log n)`$. The gap is bounded independently of $`n`$ when no conjugate lies on the unit circle. A uniform positive density across all nontorsion reciprocal irreducibles of even degree would prove Lehmer's conjecture.

## Erasing positions from prescribed supports

Given any binary mask $`T\subset[0,N)`$, remove disjoint supports of nonzero signed multiples of $`P`$ contained in $`T`$ until the leftover positions are dissociated. The union of the removed supports is itself the support of a signed multiple, since the summands have disjoint supports. Thus at most $`b_N`$ ones need be erased to obtain an exact signed support, preserving every zero outside $`T`$. Starting with a dissociated set of size $`b_N`$ requires erasing every one. The worst number of erasures is exactly $`b_N`$.

Distinct subset sums on a largest such set are among the evaluations of length-$`N`$ binary words. The algebraic lattice bound gives $`2^{b_N}\le C_P(N+1)^d\exp(Nm)`$. This proves the upper bound and covers $`m=0`$. [Binary support bound of Breuillard and Varjú, Lemma 16](https://arxiv.org/pdf/1510.04043#page=18).

For the lower bound take $`m>0`$ and choose the first dyadic $`k`$ for which $`(k/e)m\ge\log64`$, where $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$. Then $`M(\alpha^k)\ge64`$, and $`e/k\ge\min(1,m/(2\log64))`$. This follows by counting extensions of embeddings and observing that $`k/e`$ stays the same or doubles at each step. In length $`N=nk`$ retain only the $`ne`$ sites $`ki+s`$ for $`0\le i<n`$ and $`0\le s<e`$. The independence of $`1,\ldots,\alpha^{e-1}`$ over $`\mathbb Q(\alpha^k)`$ forces each residue class of a signed relation on these sites to vanish separately at $`\alpha^k`$. At most $`2^{n/2}`$ signed words vanish on each class, including the zero word. [Eight-digit fiber estimate](recovering-mahler-measure-from-binary-support-patterns.md#bounding-every-fiber-after-taking-a-power).

There are therefore at most $`2^{ne/2}`$ signable supports on the retained sites. Every one of their $`2^{ne}`$ masks can be reduced to a signable one by erasing at most $`b_N`$ sites on this same grid. If $`b_N\le ne/10`$, the number covered is at most
```math
 2^{ne/2}\exp\bigl(ne\,H_2(1/10)\bigr)<2^{ne},
```
where $`H_2`$ is binary entropy in nats and $`H_2(1/10)<(\log2)/2`$, equivalently $`10^{10}<2^5 9^9`$. The binomial bound follows by substituting $`x=1/9`$ in $`(1+x)^{ne}`$. This contradiction gives $`b_N>ne/10`$. Letting $`n\to\infty`$ proves the lower bound. In particular, the maximum fraction of errors needed in ordinary Hamming distance is at most $`m/\log2+o_P(1)`$, strengthening the square-root estimate for small $`m`$.

## Repeating finite certificates

Let $`A\subset[0,n)`$ be dissociated and $`u`$ the number of conjugates on the unit circle, counted with multiplicity. Set
```math
 C=\prod_{|\alpha_i|>1}\frac1{|\alpha_i|-1}
            \prod_{|\alpha_i|<1}\frac1{1-|\alpha_i|}.
```
Choose a nonnegative integer $`g`$ with $`C n^u\exp(-gm)<1`$. The periodic set $`A+(n+g)\mathbb Z`$ is dissociated. Otherwise translate a finite nonzero signed relation by a multiple of the period, and let $`W`$ be its highest nonempty block, measuring exponents from the block's start. Dissociation gives $`W(\alpha)\ne0`$. At an expanding conjugate, shifting the entire preceding part back to this block bounds $`|W(\alpha_i)|`$ by $`\sum_{j\ge g+1}|\alpha_i|^{-j}=|\alpha_i|^{-g}/(|\alpha_i|-1)`$. At a contracting conjugate the block itself has absolute value at most $`1/(1-|\alpha_i|)`$. At a unit conjugate it is at most $`n`$. Multiplication contradicts the nonzero integral norm of $`W(\alpha)`$.

Taking $`A`$ of size $`b_n`$ gives effective bounds
```math
 \frac{b_n}{n+g}\le b\le\frac{b_n}{n}.
```
Conversely any periodic dissociated set has density at most $`b`$ by its finite restrictions. Taking $`g=O_P(1+u\log n)`$ proves periodic approximation of $`b`$. For a root of unity the density is zero, since congruent powers coincide.

## A period bounded in terms of the input degree

For irreducible reciprocal $`P`$ with $`0<m\le1`$, a periodic set of density at least $`b/2`$ exists with period $`O(d\log(2d)/m)`$. In particular, a Lehmer gap would give positive density with period $`O(d\log(2d))`$ for the entire class. Unconditionally, Dobrowolski gives a period $`O(d\log^4(2d))`$ and a density bounded below by an absolute constant times $`m`$. [Dobrowolski's degree bound](https://doi.org/10.4064/aa-34-4-391-401).

Pair each root $`z`$ outside the disk with $`w=1/\bar z`$ inside, and let $`r`$ be the number of pairs. Write $`R=|z|`$. This pair contributes to $`C`$ the factor
```math
 \frac{1}{(R-1)(1-R^{-1})}
 =\frac{(R+1)^2}{R\,|z-w|^2}
 \le\frac{4R}{|z-w|^2}.
```
In the root Vandermonde matrix subtract the column for $`w`$ from that for $`z`$ for each disjoint pair. A retained column has norm at most $`\sqrt d`$. A difference column has norm at most $`d^{3/2} R^{d-2}|z-w|`$ by the difference-of-powers formula. The determinant has absolute value at least one by integrality of the nonzero discriminant. Hadamard's bound gives
```math
 1\le d^{d/2+r}e^{(d-2)m}\prod_{\rm pairs}|z-w|,
 \qquad
 C\le 4^r d^{d+2r} e^{(2d-3)m}.
```
Thus $`\log^+ C=O(d\log(2d))`$. Choose $`n=\lceil A d\log(2d)/m\rceil`$. Dobrowolski gives $`1/m\ll\log^3(2d)`$, hence $`\log n\le O(\log(2d))+\log(2A)`$. Since $`u\le d`$, an absolute $`A`$ large enough gives $`\log C+u\log n<nm`$. Taking $`g=n`$ works for every polynomial in the stated class. The length-$`n`$ optimum has size at least $`bn`$, proving the claim for period $`2n`$.

A periodic dissociated set with $`a`$ positions per period $`h`$ also provides a free family of $`2^a`$ affine maps. These are $`x\mapsto\alpha^h x+\sum_{i\in S}\alpha^i`$ for subsets $`S`$ of the chosen positions in one period. Distinct compositions of the same length have different translations by dissociation. Distinct lengths have different linear parts when $`m>0`$.

## Binary sums inside a finite group of periodic points

For $`m>0`$ put $`\mathcal O=\mathbb Z[\alpha]`$, $`G_h=\mathcal O/(\alpha^h-1)\mathcal O`$ and $`R_h=|G_h|=|N(\alpha^h-1)|`$. Write $`b_h^{\rm per}`$ for the largest number of positions in one period whose binary subset sums remain distinct in $`G_h`$. Then
```math
 \lim_{h\to\infty}\frac{b_h^{\rm per}}h=b .
```
In the power basis the group is the cokernel of $`T^h-I`$, where $`T`$ represents multiplication by $`\alpha`$. Mapping a class $`x`$ to $`(T^h-I)^{-1}x\bmod\mathbb Z^d`$ identifies it with the fixed points of $`T^h`$ on the torus. The elements used for subset sums are consecutive iterates under $`T`$ of the point corresponding to the class of one.

If $`R_h>n^d\exp((n-1)m)`$, reduction to $`G_h`$ preserves every equality and inequality between binary word values of length $`n`$. A nonzero signed difference $`W(\alpha)`$ has norm of absolute value at most the right side by bounding its terms at each embedding. Divisibility by $`\alpha^h-1`$ would make its norm a nonzero multiple of $`R_h`$. For fixed $`P`$ the factors with moduli different from one give $`hm+O_P(1)`$ to $`\log R_h`$. For each unit-circle conjugate $`\zeta`$, a lower bound for a nonzero linear form in logarithms gives $`|1-\zeta^h|\gg_P h^{-C_P}`$. Thus $`\log R_h\ge hm-O_P(\log(2h))`$. Taking $`n=h-\lceil K_P\log(2h)\rceil`$ with $`K_P`$ sufficiently large gives $`b_n\le b_h^{\rm per}\le b_h`$ for all large $`h`$, proving the limit. [Unit-circle estimate from linear forms in logarithms, Lemma 2](https://pure.mpg.de/rest/items/item_3342009/component/file_3345369/content#page=12).

In the reciprocal class $`0<m\le1`$ take $`n=\lceil A d\log(2d)/m\rceil`$ as above. The average short-period bound gives some $`h\in[2n,4n)`$ with $`\log R_h\ge hm-O(d)`$. Since $`nm>d\log n+O(d)`$ for sufficiently large absolute $`A`$, injectivity holds. Thus one finite orbit of period dividing $`h=O(d\log(2d)/m)`$ has at least $`b_n\ge nb`$ positions with distinct binary subset sums. Their proportion in the tested period is at least $`b/4`$. [Degree-uniform average of cyclic resultants](degree-uniform-average-of-cyclic-resultants.md).

Consequently the full conjecture is equivalent to existence of positive constants $`c,C`$ such that each nontorsion reciprocal irreducible of degree $`d`$ with $`0<m\le1`$ has some $`d\log(2d)\le h\le C d\log(2d)`$ with $`b_h^{\rm per}\ge ch`$. The forward implication follows from the construction. Conversely $`2^{ch}\le R_h\le 2^d e^{hm}`$ gives $`m\ge c\log2-(d/h)\log2`$, bounded below in all sufficiently large degrees. Finitely many smaller degrees are covered by Northcott's theorem.

## A finite inequality using the discriminant

For $`N\ge d`$ let $`\Delta`$ be the discriminant of the power basis, equivalently of $`P`$. Then
```math
 b_N\log2\le (N-1)m+
 \frac d2\log\!\left(\frac{2\pi\mathrm e\,N}{3|\Delta|^{1/d}}\right).
```
To prove this, take independent fair binary digits on a dissociated subset of size $`b_N`$ and zero digits elsewhere. Their sum $`Y`$ in the Minkowski embedding has discrete entropy $`b_N\log2`$. Independently add a uniform random point $`U`$ of the centered fundamental parallelepiped of $`\mathbb Z[\alpha]`$ in its power basis. This means taking independent uniform coefficients in $`[-1/2,1/2]`$ on the first $`d`$ powers. The translates of this parallelepiped by distinct values of $`Y`$ are disjoint up to boundary measure zero. Thus the differential entropy of $`Y+U`$ is $`b_N\log2+\tfrac12\log|\Delta|-r_2\log2`$ in the real and ordinary real-imaginary coordinates, with $`r_2`$ complex pairs.

For an embedding at $`z`$, the sum of coordinate variances in its real line or complex plane is at most $`V_z=(N/3)\max(1,|z|^{2(N-1)})`$, using independent coefficients of variances $`1/4`$ and $`1/12`$. A real coordinate contributes at most $`\tfrac12\log(2\pi\mathrm e V_z)`$ to the differential entropy. A complex pair contributes at most $`\log(2\pi\mathrm e V_z)-\log2`$, since its covariance determinant is at most $`(V_z/2)^2`$. Subadditivity and cancellation of the two complex-coordinate factors give the result.

There are two finite consequences. First, take the single length $`N=\lceil d\log^2(2d)\rceil`$. Along growing degrees in $`0<m\le1`$, the fraction $`b_N/N`$ tends to zero exactly when $`m`$ does. The lower estimate follows from $`b_N/N\ge b`$ and the upper estimate uses $`|\Delta|\ge1`$ in the display. This tests one finite list of powers per polynomial by integer arithmetic. A uniform positive fraction in all sufficiently large degrees is still required for Lehmer's conjecture.

Second, assume $`|\Delta|^{1/d}\ge d/4`$. If the first $`10d`$ powers have distinct binary subset sums, take $`N=b_N=10d`$. The bound gives
```math
 m\ \ge\ \log2-\frac{1}{20}\log(80\pi\mathrm e/3)>0.42 .
```
In particular every candidate with this discriminant and $`0<m\le0.42`$ has an actual height-one multiple of degree less than $`10d`$. More generally the displayed finite inequality bounds the number of dissociated positions in any window from its length, degree, discriminant and measure.

## Reserving the correction positions before seeing the word

There is a different quantifier available for exact signed multiples. Write $`t_N`$ for the least number of positions that can be set aside so that **every** binary prescription on the other positions extends to the support of a signed multiple of length $`N`$. The reserved positions are the same for all prescriptions, and on them the resulting support is unrestricted. Concatenation gives $`t=\lim t_N/N=\inf t_N/N`$. For every unit,
```math
 \frac{\log2}{2\log3}\min\!\left(1,\frac{m}{2\log64}\right)
 \le t\le\sqrt{2m}.
```
For any $`\varepsilon>0`$ the positions may be reserved periodically with density at most $`t+\varepsilon`$. Every prescription on any finite union of whole periods has a lift by concatenating the exact signed multiples on each period.

For the upper bound, take a largest fiber $`F`$ of binary evaluation, with density $`p\ge\exp(-Nm-O_P(\log(N+1)))`$. The binary symmetric differences $`F\mathbin{\triangle} F`$, taken pairwise between its members, are signable supports. Compress a set family along one coordinate by moving a lone upper member of each two-point fiber down to the vacant lower position. Write $`C_i`$ for this operation. For families $`A,B`$ one has
```math
 C_i(A)\mathbin{\triangle} C_i(B)\ \subseteq\ C_i(A\mathbin{\triangle} B).
```
Indeed each nonempty pair of fibers produces the lower position after compression. Producing the upper position on the left requires a two-point input fiber, in which case both output positions already occur before compression. The operations preserve inclusion. Applying all coordinate compressions gives a downwards closed $`A`$ of density $`p`$ from $`F`$. It also gives a family containing $`A\mathbin{\triangle} A`$ from $`F\mathbin{\triangle} F`$. Compression along a new coordinate preserves downward closure along each previously treated coordinate by monotonicity of the rearrangement of the two-point fibers.

The cube coupling applied to $`A`$ and the all-ones mask gives two members whose symmetric difference $`S`$ has size at least $`N-\sqrt{2N\log(1/p)}`$. Since $`A`$ is downwards closed, each subset of $`S`$ also belongs to $`A\mathbin{\triangle} A`$. A coordinate set on which every pattern occurs after a compression already has this property before compression. For a coordinate outside the set the projection is unchanged. For a coordinate inside, achieving its upper value after compression gives an original two-point fiber for each assignment on the other coordinates. Reversing all compressions proves that the original signable supports realize every prescription on $`S`$. Letting $`N`$ grow proves the upper estimate. [Cube coupling](recovering-mahler-measure-from-binary-support-patterns.md#approximating-every-prescribed-support).

For the converse, use the $`ne`$ independent residue-class positions $`J`$ from the lower bound for $`b`$. Let $`E`$ be the reserved set. Prescribe arbitrary bits on $`J\setminus E`$ and zeros everywhere else outside $`E`$. There are at most $`3^{|E\setminus J|}`$ choices of signed digits off $`J`$. Each choice fixes the evaluation on $`J`$ and permits at most $`2^{ne/2}`$ signed completions, by independence of the classes and the bound for every prescribed value at $`\alpha^k`$. Therefore
```math
 2^{ne-|E\cap J|}\le3^{|E\setminus J|}\,2^{ne/2},
 \qquad |E|\log3\ge (ne/2)\log2 .
```
Division by $`N=nk`$ proves the result.

## Powers and even substitutions

The behavior under a power substitution is exact whenever the substitution preserves irreducibility. More generally, for each $`k\ge1`$ and $`e=[\mathbb Q(\alpha):\mathbb Q(\alpha^k)]`$,
```math
 \frac ek b(\alpha^k)\le b(\alpha)\le b(\alpha^k).
```
For the upper bound restrict any dissociated set to each of the $`k`$ residue classes and add their sizes. For the lower bound on $`[0,nk)`$ take a maximal-size dissociated pattern of length $`n`$ at $`\alpha^k`$ in each of the first $`e`$ classes. The $`e`$ evaluations cannot cancel across classes by linear independence over $`\mathbb Q(\alpha^k)`$. If $`P(X^k)`$ is irreducible and $`\beta^k=\alpha`$, the relative degree is exactly $`k`$, so $`b(\beta)=b(\alpha)`$.

For a Salem number $`\lambda`$ we have the more precise bounds
```math
 \frac{1}{\lceil\log2/\log\lambda\rceil}
 \le b(\lambda)\le\frac{\log\lambda}{\log2}.
```
At the indicated spacing successive powers at the real expanding place grow at least by a factor two, so the largest term of any finite signed sum dominates the earlier terms. Consequently along any Salem sequence tending to one, $`b(\lambda)\log2/\log\lambda\to1`$. The same estimates hold for the roots of every irreducible substitution of the Salem polynomial, even if this gives arbitrarily many expanding conjugates. [Arithmetic reduction using irreducible power substitutions](forcing-even-degree-in-lehmers-problem.md#one-polynomial-with-every-power-substitution-irreducible). [Exact checks of erasures, reservations, repetitions and periodic quotients](verify_periodic_dissociated_powers.py).

## Exterior pairs and a direct discriminant obstruction

Keeping the determinant in the paired-column estimate gives another explicit bound without a condition on binary sums. Let $`x=r/d>0`$ be the fraction of all roots outside the unit circle. Since $`\log\sinh v`$ is concave for $`v>0`$, the product of the $`r`$ radial separations is at most $`(2\sinh(m/r))^r`$. Using $`\sinh v\le v e^v`$ in Hadamard's inequality gives
```math
 \left(\frac{|\Delta|^{1/d}}d\right)^{1/2}
 \le \exp\bigl((1-1/d)m\bigr)\left(\frac{2m}{x}\right)^x .
```
Thus $`|\Delta|^{1/d}\ge\kappa d`$ and $`x\ge\eta>0`$ imply, for fixed $`0<\kappa\le1`$ and $`m\le1`$,
```math
 m\ge\frac\eta2\left(\frac{\sqrt\kappa}{\mathrm e}\right)^{1/\eta}.
```
Indeed if $`2m\ge\eta`$ this follows at once. Otherwise the first bound implies $`\sqrt\kappa\le\mathrm e(2m/\eta)^\eta`$. This applies with or without degree loss under powering. For comparison, stronger general discriminant bounds are available when the prime powers used preserve the field degree. [Matveev's discriminant theorem](https://doi.org/10.4213/mzm1729).
