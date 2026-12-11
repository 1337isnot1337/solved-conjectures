# Arithmetic progressions in the ordinary subset sums of a prime power list

At a prime $`p`$ put $`n=\lfloor\log_2p\rfloor`$. Write $`S_n(y)`$ for all ordinary subset sums of $`1,y,\ldots,y^{n-1}`$ in $`C_p=\mathbb F_p`$, including zero, and put $`h=n^{-1}\ln|S_n(y)|`$. All logarithms in rates and entropies are natural. The following statement is equivalent to Lehmer's conjecture.

> There exists $`0<a<(\ln2)/4`$ such that, for each integer $`L\ge3`$, the following property holds on a set of primes of relative natural density one. Every $`y\in\mathbb F_p^\times`$ with multiplicative order greater than $`p^{1/3}`$ and $`a\le h<2a`$ has an arithmetic progression of $`L`$ distinct terms in $`S_n(y)`$.

The density-one set may depend on $`L`$. Equivalently, for each fixed $`L`$ the proportion among primes up to $`X`$ admitting even one counterexample in this band tends to zero with $`X`$. The progression can have any nonzero common difference.

If Lehmer fails, then **in every such band** a positive-relative-density set of primes has a high-order multiplier whose longest progression has the same finite length at every sufficiently large prime in the set. In the range of the displayed test, the whole endpoint set has the same two-term additive relations as a product of two fixed types of finite sets, with a growing number of factors. This also forces a positive power gain under addition for every subset of the endpoint set.

Specifically, an unconditional bound in the unit direction is $`1+1/(e^h-1)`$ consecutive residues. It proves growth when the observed rate tends to zero. The test asks for progression lengths tending to infinity in one **fixed** positive rate interval. Under a positive Mahler gap the finite-field theorem makes a sufficiently low interval empty. The converse below constructs positive-density obstructions in every proposed interval if the gap fails.

## Two fixed lengths on the exponent classes

For a nontorsion algebraic unit $`\beta`$, let $`S_j(\beta)`$ denote its native binary subset sums on $`j`$ consecutive sites starting at zero. Set $`k_j=|S_j(\beta)|`$ and $`r_j=j^{-1}\ln k_j`$. The limit $`b(\beta)=\lim_j r_j`$ exists by subadditivity. It is at most $`\ln M(\beta)`$, where $`M`$ denotes Mahler measure. Indeed the binary sums lie in the order lattice $`\mathbb Z[\beta]`$ with each archimedean coordinate bounded by $`j\max(1,|\sigma\beta|)^{j-1}`$. Enlarging those bounds by the diameter of a fixed fundamental cell gives $`k_j\le C_\beta j^{[\mathbb Q(\beta):\mathbb Q]}M(\beta)^j`$.

Assume Lehmer fails and fix the proposed $`a`$. There is a nontorsion algebraic unit $`\beta`$ with $`\ln M(\beta)<a`$. In fact a nonzero algebraic integer of Mahler measure below two has constant term of absolute value one in its monic minimal polynomial. Choose

```math
 a\lt h_*\lt\min(2a,(\ln2)/4),\qquad h_*\notin\{r_j:j\ge1\}.
```

Since $`r_1=\ln2`$ and $`b(\beta)<a`$, there is some $`m\ge1`$ with $`r_m>h_*>r_{m+1}`$. We only need this single crossing. For $`s`$ exponent classes and $`n=ms+t`$ with $`0<t<s`$, there are $`s-t`$ classes of length $`m`$ and $`t`$ of length $`m+1`$. The normalized logarithm of the corresponding product size is

```math
 F(s/n)=\frac{s-t}{n}\ln k_m+\frac{t}{n}\ln k_{m+1},
 \qquad F(x)=x\ln k_m+(1-mx)\ln(k_{m+1}/k_m).
```

At $`1/(m+1)`$ and $`1/m`$ the values are $`r_{m+1}`$ and $`r_m`$, respectively. Fix the interior point $`\rho`$ where $`F(\rho)=h_*`$.

For each sufficiently large $`n`$ choose two distinct primes $`s_1,s_2`$ with $`s_i/n\to\rho`$. For example take the first two primes above $`\rho n`$. The prime number theorem supplies two in every fixed relative interval above $`\rho n`$ for all sufficiently large $`n`$. Both choices then have exactly the two class lengths used above.

## Preserving the additive relations at the original modulus

Write $`K_0=\mathbb Q(\beta)`$ and $`d=[K_0:\mathbb Q]`$. For all sufficiently large primes $`s`$, any root $`\alpha^s=\beta`$ has relative degree $`s`$ over $`K_0`$. If it had degree $`e<s`$, its relative norm $`z`$ would satisfy $`z^s=\beta^e`$. Since $`\gcd(s,e)=1`$, Bézout's identity would make $`\beta`$ an $`s`$-th power in $`K_0`$. This can happen for only finitely many prime exponents. Each putative root is an algebraic integer of degree at most $`d`$. Its conjugates have moduli bounded by the larger of one and the largest conjugate modulus of $`\beta`$. Hence its monic integral minimal polynomial has bounded coefficients and only finitely many roots are possible. A fixed root cannot give the same nontorsion value at two different exponents.

The minimal polynomial of $`\alpha`$ is therefore $`P_\beta(T^s)`$, where $`P_\beta`$ is the minimal polynomial of $`\beta`$. Its conjugates consist of the $`s`$ roots over each conjugate of $`\beta`$, so $`M(\alpha)=M(\beta)`$. The elements $`1,\alpha,\ldots,\alpha^{s-1}`$ are a basis over $`K_0`$. Writing the positions modulo $`s`$ now identifies the native endpoint set $`E=S_n(\alpha)`$ additively with

```math
             S_m(\beta)^{s-t}\times S_{m+1}(\beta)^t,
             \qquad |E|=\exp(nF(s/n)).
```

Here additive identification means that the map from the ambient product of $`K_0`$ coordinates to $`K_0(\alpha)`$ is injective and linear. In particular it preserves all sums and differences of the displayed points.

On the prime interval $`2^n\le p<2^{n+1}`$, exclude primes dividing the norm of any nonzero element of the form $`x_1+x_2-x_3-x_4`$ with $`x_i\in E`$. There are at most $`|E|^4`$ such elements for each of the two choices of $`s`$. Each is an algebraic integer represented by a polynomial in $`\alpha`$ of degree at most $`n-1`$ with coefficients of magnitude at most two. Thus its absolute norm is at most

```math
                     (2n)^{ds}M(\beta)^{n-1}.
```

Each nonzero norm has $`O_\beta(\ln n)`$ prime divisors in this interval, by dividing its logarithm by $`n\ln2`$ and using $`s\le n`$. The total exclusions for both exponents are $`O_\beta(\ln n)\exp((4h_*+o(1))n)`$, which is $`o(2^n/n)`$ because $`4h_*<\ln2`$. This count includes failures of injectivity on $`E`$, by taking two of the four points equal to zero.

Use the primes completely split in the normal closure of the **fixed** field $`K_0`$. These have positive relative natural density by Chebotarev. The primes where any reduction $`z`$ of $`\beta`$ has order at most $`p^{1/3}`$ have relative density zero. On a dyad $`[X,2X)`$ each such prime divides the product of the nonzero absolute norms of $`\beta^j-1`$ for $`1\le j\le(2X)^{1/3}`$. Its logarithm is $`O_\beta(X^{2/3})`$ by the bounds on each conjugate. Also exclude $`p\equiv1\pmod{s_1s_2}`$ in the interval indexed by $`n`$. Even counting all integers, this costs $`O(1+2^n/(s_1s_2))=o(2^n/n)`$. Summing these dyadic estimates gives relative natural density zero globally, including at cutoffs inside a dyad.

For each remaining split prime choose a reducing root $`z`$ and one of $`s_1,s_2`$ coprime to $`p-1`$. There is a unique $`y\in\mathbb F_p^\times`$ with $`y^s=z`$, and it has the same multiplicative order as $`z`$. Since $`P_\beta(y^s)=0`$, evaluation $`\alpha\mapsto y`$ defines a map from $`\mathbb Z[\alpha]`$ to $`\mathbb F_p`$. Any nonzero algebraic integer in the kernel has norm divisible by $`p`$. By the exclusions, evaluation maps $`E`$ bijectively onto $`S_n(y)`$ and an equality $`x_1+x_2=x_3+x_4`$ between its points holds after reduction exactly when it holds before reduction. This is a Freiman isomorphism of order two. It also identifies the difference sets bijectively, since equality of two differences is a two-term sum equality. The observed binary rate tends to $`h_*`$ and is eventually in the specified band. The resulting prime set has the density of the fixed splitting set.

## The exact longest progression

A progression of length at least three in $`S_n(y)`$ lifts to a progression in $`E`$. Every equality of adjacent differences is preserved by the isomorphism, and distinct terms stay distinct. In a product of torsion-free groups, at least one coordinate of a nonconstant progression has nonzero common difference. Its projection has the same length. Conversely a progression in one factor gives a progression in the product by fixing all other coordinates. Since both lengths occur and $`S_m(\beta)\subseteq S_{m+1}(\beta)`$, the longest progression in $`S_n(y)`$ has exactly the longest length in the single finite set $`S_{m+1}(\beta)`$. This includes length two, which exists in both sets.

Take $`L`$ one larger than that finite length. On the positive-density prime set just constructed, some high-order multiplier in the band fails the test at this fixed $`L`$. This excludes the proposed density-one assertion whenever Lehmer fails.

Conversely, under Lehmer the finite-field counting theorem gives a density-one set of primes and a fixed positive lower bound on $`h`$ for every multiplier of order above $`p^{1/3}`$. Indeed its order threshold is smaller than $`p^{1/3}`$ for large $`p`$. Its binary polynomials of degree at most $`\lfloor\log_2p\rfloor`$ use at most one more site than the width here, costing at most a factor of two in support size. Taking $`2a`$ strictly below the resulting rate bound makes the band empty at all sufficiently large primes in that set. This establishes the stated equivalence. Proving the progression property in some fixed low band remains open. [Breuillard and Varjú, Theorem 4(c) and the definition of a bad prime](https://arxiv.org/pdf/1810.13363#page=3)

## Addition expands every subset on these primes

For a finite set $`A`$ with at least two elements in an additive group define

```math
 c(A)=\inf_{U,V}\frac{2H(U+V)}{H(U)+H(V)},
```

where $`U,V`$ are independent, supported on $`A`$ and have positive total Shannon entropy. For any fixed finite set in a torsion-free abelian group, $`c(A)>1`$.

To see this, $`H(U+V)\ge\max(H(U),H(V))`$ by conditioning. If both entropies are equal and positive, equality would make all translates of the law of $`U`$ by points in the support of $`V`$ identical. A distribution of finite support in a torsion-free group cannot be invariant under translation by a nonzero element. If the entropies differ, the maximum already exceeds their average. By compactness of the two finite probability simplices and continuity of entropy, the only possible loss of a uniform strict factor would be a sequence with both entropies tending to zero.

Let $`\epsilon,\epsilon'`$ be the probabilities outside modal atoms of $`U,V`$, and put $`z=\epsilon+\epsilon'\to0`$. The probability that the sum is different from the sum of the two modes lies between $`z-2\epsilon\epsilon'`$ and $`z`$. The binary entropy of this event is at least $`z\ln(1/z)-O(z)`$. On the other hand, conditioning on the individual modal events gives $`H(U)+H(V)\le z\ln(1/z)+O_A(z)`$. The latter uses $`\epsilon\ln(1/\epsilon)+\epsilon'\ln(1/\epsilon')\le z\ln(2/z)`$. Thus the ratio in the definition has lower limit at least two near this boundary. This proves the strict uniform gain on $`A`$.

The coefficient for a finite Cartesian product of sets of size at least two equals the minimum of the factor coefficients. Indeed, for independent vectors $`U,V`$, possibly with dependence among the coordinates of each vector, the chain rule gives

```math
 H(U+V)\ge \sum_j H(U_j+V_j\mid U_{\lt j},V_{\lt j}).
```

After conditioning on both prefixes the next coordinates are independent. Apply the corresponding factor inequality to each pair of conditional laws and then sum their entropies by the chain rule. The reverse bound follows by varying only a single coordinate. In the display, $`U_{\lt j}`$ and $`V_{\lt j}`$ denote the coordinate prefixes before $`j`$.

The finite-field isomorphism preserves entropy of sums of independent endpoints. Consequently $`c(S_n(y))`$ on all the constructed primes is the fixed number $`1+\delta=\min(c(S_m(\beta)),c(S_{m+1}(\beta)))>1`$. For any nonempty subsets $`A,B\subseteq S_n(y)`$, independent uniform samples from them give

```math
                       |A+B|\ge (|A|\,|B|)^{(1+\delta)/2}.
```

In particular every $`A`$ satisfies $`|A+A|\ge |A|^{1+\delta}`$. The constant depends on the two fixed sets at the chosen band. The same construction therefore rules out even a growing subset with $`\ln |A+A|/\ln |A|\to1`$ on those primes.

## The three-point test and the length already forced at every prime

For the progression conclusion the admissible range extends to $`0<a<(\ln2)/3`$. In the construction choose $`h_*`$ between $`a`$ and $`\min(2a,(\ln2)/3)`$, avoiding the countable set of one-class rates. Sieve only the nonzero values $`u-2v+w`$, of which there are at most $`|E|^3`$. Taking $`v=w`$ also preserves distinct endpoints. The same norm and dyadic estimates apply with $`3h_*<\ln2`$. Each adjacent triple in a modular progression lifts to a native triple with zero second difference, so the entire progression lifts with a single common difference. The two-sum and entropy conclusions above use the four-point sieve and its stated range.

More quantitatively, a witness at a specified $`a`$ in the three-point range would give $`\ln M(\beta)\ge\min(2a,(\ln2)/3)`$ for every nontorsion algebraic unit. If $`b(\beta)<\min(2a,(\ln2)/3)`$, choose $`h_*`$ in this interval above both $`a`$ and $`b(\beta)`$. The same finite construction contradicts the witness. In particular, taking the degree-ten Lehmer number as the fixed source excludes every $`a`$ strictly between half its log measure (approximately $`0.081178806`$) and $`(\ln2)/3`$. Thus a sufficiently low band is necessary even when the common difference can be chosen freely.

There is an explicit unconditional lower bound already in the prescribed direction one. Let $`L_1`$ be the greatest number of consecutive distinct residues in $`S_n(y)`$. At the width in this note, $`|S_n|\le2^n<p`$ for odd primes, so the sets are proper. For every $`j<n`$,

```math
               S_{j+1}=yS_j\ \cup\ (1+yS_j)\subseteq S_n .
```

Every maximal consecutive run in $`yS_j`$ has at most $`L_1-1`$ points, since the next residue belongs to $`1+yS_j`$. Each run adds one distinct endpoint to the union. Multiplying the resulting growth inequalities, starting at $`S_0=\{0\}`$, gives

```math
     |S_n|\ge\left(1+\frac1{L_1-1}\right)^n,\qquad
     L_1\ge 1+\frac1{e^h-1}.
```

The recurrence for geometric powers lets the common difference stay fixed at every stage. The analogous chain estimate for integer subset sums, with a different generator allowed at each stage, appears in Korsky's Lemma 5.1 and Corollary 5.2. The bound diverges when $`h\to0`$. At a fixed positive $`a`$, using only $`h<2a`$ gives a fixed length. [Korsky, *Arithmetic Progression-Free Subset-Sum Sets*, §5](https://arxiv.org/html/2606.24139v1#S5)

This also specifies the corresponding graph exactly. For $`t\ne0`$ restrict the step-$`t`$ cycle on $`C_p`$ to $`S_n(y)`$, imposing zero boundary values off the set. If $`L_t`$ is the longest run of step $`t`$, its components are paths, the longest with $`L_t`$ vertices. On a path of $`k`$ vertices the normalized Dirichlet Laplacian $`D_t=I-(T_t+T_{-t})/2`$ has first eigenvector $`\sin(\pi j/(k+1))`$ and first eigenvalue $`1-\cos(\pi/(k+1))`$. Taking the minimum over directions gives exactly

```math
 \min_{t\ne0}\lambda_{\min}(D_t)
 = 1-\cos\!\left(\frac{\pi}{1+\max_{t\ne0} L_t}\right).
```

Thus the conjectural fixed-band requirement would force this minimum to approach zero in the stated density sense. On the constructed positive-density examples it is a fixed strictly positive number.

## A sufficient doubling bound and its application to fixed Salem numbers

Write $`K=|S_n(y)|`$ and $`D=|S_n(y)+S_n(y)|/K`$. For each fixed $`k\ge3`$, let $`r_k(N)`$ be the largest size of a subset of $`\{1,\ldots,N\}`$ without a nonconstant $`k`$-term progression. If the prime endpoint set has no such progression, then

```math
                    D^3\gg_k K/r_k(K).
```

To see this, translate the endpoint set so that an interval of $`\lfloor p/3\rfloor`$ residues retains at least $`K/4`$ points, by averaging for large $`p`$. Lift those points to an integer set $`A`$ inside that interval. Its integer sums and differences each reduce injectively. Complementing the binary digits gives $`S_n(y)=c-S_n(y)`$ with $`c=\sum_{j<n}y^j`$, so the full finite-field sumset and difference set have the same size. Hence $`|A+A|,|A-A|\le DK`$. Schoen's Theorem 3 gives $`|A+A||A-A|^2\gg_k |A|^4/r_k(|A|)`$. Using $`r_k(|A|)\le r_k(K)`$ proves the inequality. [Schoen, *A note on sumsets of progression-free sets*, Theorem 3](https://doi.org/10.1007/s11139-025-01157-9)

Bounded $`D`$ therefore forces the longest progression to grow whenever $`K\to\infty`$, by Szemerédi's theorem. More quantitatively, the bound $`r_k(K)\le C_k K\exp(-c_k(\ln K)^{\epsilon_k})`$ in the September 2026 preprint gives the same conclusion when $`h\ge a>0`$ and $`D\le n^C`$ for any fixed $`C`$. Indeed the displayed lower bound on $`D^3`$ then exceeds every fixed power of $`n`$ if a fixed $`k`$-term progression is absent. The construction above has exponential doubling in the four-point range, since its full set satisfies $`|S_n+S_n|\ge K^{1+\delta}`$. [*Quasipolynomial Bounds for Arithmetic Progressions*, abstract and Theorem 1.1](https://github.com/openai/math/blob/main/preprints/Quasipolynomial-Bounds-for-Arithmetic-Progressions-September-23-2026/paper.pdf)

### A degree threshold that is uniform over the algebraic source

Take any algebraic integer $`\beta`$ of degree $`d`$ with a reduction $`\beta\mapsto y`$ in $`\mathbb F_p`$. For an absolute constant $`C`$ one has

```math
                    |S_n(y)+S_n(y)|\le (Cn)^d M(\beta)^{n-1}.
```

For each embedding $`\sigma`$, divide its coordinate by $`R_\sigma=2n\max(1,|\sigma\beta|)^{n-1}`$. The scaled native sums of two endpoints lie in a product of unit intervals and discs in $`d`$ real dimensions, with $`V=\prod_\sigma R_\sigma=(2n)^dM(\beta)^{n-1}`$, counting conjugate complex embeddings twice. Two different points differ in some scaled real coordinate by at least $`V^{-1/d}/\sqrt2`$. Otherwise their scaled complex moduli and real absolute values would all be less than $`V^{-1/d}`$, contradicting the nonzero integral norm of their unscaled difference. A grid of cubes of side $`V^{-1/d}/2`$ in $`[-1,1]^d`$ bounds the native count by $`(C_0V^{1/d})^d`$ for an absolute $`C_0`$. Reduction can only decrease the count. In particular the constant is independent of the field, its discriminant and its degree.

Suppose a fixed $`k\ge3`$ is absent. The unit-step bound gives $`h\ge\ln((k-1)/(k-2))`$. Combining the grid estimate with Schoen's inequality gives the first inequality below for every sufficiently large $`n`$. The second uses the cited September 2026 preprint, with $`0<\epsilon_k\le1/2`$ after decreasing its exponent if necessary.

```math
 d\ln(Cn)+(n-1)\ln M(\beta)-\ln K
 \ \ge\ \tfrac13\ln(K/r_k(K))-O_k(1)
 \ \ge\ c_k n^{\epsilon_k}.
```

For an algebraic-integer lift with $`M(\beta)\le2`$, one can remove the observed prime count from this inequality. In one reduction fiber any two distinct native endpoints have difference of absolute norm at least $`p`$. In the same grid proof with a norm lower bound $`q`$ in place of one, the separation is at least $`(q/V)^{1/d}/\sqrt2`$, giving a count at most $`C_0^d\max(1,V/q)`$. For the ordinary endpoints take $`q=p`$ and $`V=n^d M(\beta)^{n-1}`$. Since $`M(\beta)^n\le 2^n\le p`$, each reduction fiber has size at most $`(Cn)^d`$, even when $`M(\beta)`$ approaches two. Let $`b(\beta)`$ denote the native binary rate, defined by the same subadditive limit as above. There are at least $`\exp(nb(\beta))`$ native endpoints at each width. Therefore $`\ln K\ge nb(\beta)-d\ln(Cn)`$. A missing $`k`$-term progression forces the uniform inequality

```math
                2d\ln(Cn)+n\big(\ln M(\beta)-b(\beta)\big)
                        \ \ge\ c_k n^{\epsilon_k}.
```

In particular, if $`b(\beta)=\ln M(\beta)`$, the absence of a $`k`$-term progression forces $`d\gg_k n^{\epsilon_k}/\ln n`$. Subject to the cited preprint estimate, **every sequence of reductions with this equality and $`d=n^{o(1)}`$ has progressions of unbounded length**. The equality already implies $`M(\beta)\le2`$ because there are at most $`2^n`$ binary words. This conclusion applies at every prime admitting the reduction, with no multiplicative-order restriction.

In particular the degree threshold covers varying Salem numbers throughout $`(1,2)`$. For a real radix $`1<\beta<2`$, the successive gaps of the sorted native binary sums are at most one. At each induction step one adjoins the old set translated by $`\beta^j`$, whose first point is at most one above the old maximum. The resulting span $`(\beta^n-1)/(\beta-1)`$ gives at least $`\beta^n`$ distinct values. A Salem number has $`M(\beta)=\beta`$, so the general upper bound on its native rate gives $`b(\beta)=\ln M(\beta)`$ as required. The fixed-band problem still includes multipliers in degrees above the threshold and multipliers for which no lift with these properties is known.

## Why geometric generators matter

General lists of distinct residues at the same logarithmic width can have bounded maximum progression length and an arbitrarily small fixed positive rate. Fix a large integer $`m`$, put $`D=m(m+1)/2`$, $`B=2D+1`$, and use the generators $`jB^t`$ for $`1\le j\le m`$ in successive blocks $`t=0,1,\ldots`$, stopping at $`n`$ sites. In each full block the binary sums give all digits from zero through $`D`$. The last partial block of size $`r`$ gives the digits through $`r(r+1)/2`$. Consequently

```math
  \lim_{p\to\infty}\frac{\ln |S|}{n}=\frac{\ln(D+1)}m,
  \qquad \max_{t\ne0} L_t=D+1
```

where the progression equality holds at all sufficiently large primes. Indeed $`B^{1/m}<2`$ for all sufficiently large $`m`$, so all integer sums are $`O_m(B^{n/m})=o(p)`$. Their three-term midpoint equations are therefore preserved by reduction. A native second difference has digits of magnitude at most $`2D<B`$, so it vanishes only if every digit vanishes, by successively reducing modulo $`B`$. At least one digit of any nonzero step then traverses distinct values in a single alphabet of size at most $`D+1`$. A full block attains this length. The rates tend to zero with $`m`$. For a finite instance take $`p=8191`$, $`n=12`$, $`m=6`$, and $`B=43`$. The 484 subset sums have longest progression exactly 22, checking all 1,848 nonzero endpoint differences. This example uses a general list of distinct residues. The geometric progression $`1,y,\ldots,y^{n-1}`$ is an essential hypothesis of the proposed test.
