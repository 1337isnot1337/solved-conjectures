# How much of one binary endpoint law a progression can capture

Fix $`C,\kappa>0`$, put $`Q=\ln p`$ and $`n=\lceil C Q\rceil`$, and let $`x\in\mathbb F_p^\times`$ have multiplicative order at least $`\kappa n`$. Let $`W=\sum_{j<n}\xi_jx^j`$ for independent fair bits, let $`S`$ be its support, and put $`Y=|S|`$, $`E=-\ln\max_z\Pr(W=z)`$. A translated progression of rank $`b`$ has the form
```math
 \mathcal{B}=z+\left\{\sum_{j=1}^b t_jg_j:0\le t_j\lt L_j,\ t_j\in\mathbb Z\right\},
 \qquad V=\prod_j L_j .
```
The lengths are positive integers. The bound below uses the parameter volume $`V`$ and allows repeated parameter values in the image. The step sizes, lengths and center may depend on the entire law.

**At a slow multiplier, no progression of bounded rank and power-saving volume captures appreciably more probability than one endpoint on the logarithmic scale.** On a single density-one set of primes, for every fixed $`b\ge1`$ and $`0<\epsilon<1`$, every sequence with $`E=o(Q)`$ satisfies
```math
 -\ln\!\sup_{\,\mathcal{B}:\ V\le p^{1-\epsilon}}\Pr(W\in\mathcal{B})
                  =(1+o(1))E .                                         \tag{1}
```
The original width is $`C=1/\ln2`$ and every order greater than $`\sqrt p`$ is eligible for large $`p`$. Equivalently, for every $`0<\eta<1`$ there is a fixed $`\delta(C,\kappa,b,\epsilon,\eta)>0`$ such that, at every sufficiently large prime in this set, any eligible mark with
```math
      \Pr(W\in\mathcal{B})\ge e^{-(1-\eta)E},
       \qquad V\le p^{1-\epsilon},
```
has $`E\ge\delta Q`$, and therefore $`Y\ge p^\delta`$. The test applies to progressions selected after observing the original word law.

## Choosing a common algebraic lift

Write $`K=\ln Y`$. A largest dissociated list of $`m`$ sites contributes $`m\ln2\le E`$ by conditioning on the other bits. The lexicographically first binary representative of every endpoint gives a family of $`Y`$ words of VC dimension at most $`m`$. Indeed, if a shattered coordinate set admitted a signed relation, one of the realized patterns could be replaced by a lexicographically earlier pattern of the same sum. Sauer's inequality gives $`Y\le\sum_{i\le m}\binom ni`$. Consequently $`E=o(Q)`$ is equivalent to $`K=o(Q)`$. [Binary rank and endpoint size](one-positive-abel-trace-at-three-quarters-detects-slow-binary-subset-sums.md#an-upper-bound-from-dissociated-positions)

For all sufficiently small fixed $`\delta_0>0`$ depending on $`C,\kappa`$, the following holds outside $`O_{C,\kappa}(X/(\ln X)^2)`$ primes per dyad $`X<p\le2X`$. If $`Y\le X^{\delta_0}`$, there is an algebraic unit $`\alpha`$ of degree $`d\le n`$ and log Mahler measure $`H>0`$, marked by $`\alpha\mapsto x`$, with
```math
       nH\ll_C E,\qquad
       S_n(\alpha)\longrightarrow S \ \text{bijectively}.               \tag{2}
```
The bijection preserves the full binary word partition and hence all its probabilities. Here are the exceptional-prime details. The original-width atom inverse gives such a marked irreducible nontorsion unit polynomial with $`nH\ll_C E`$ and $`d\le n`$ at every large prime in this range. The quantitative small-source catalogue lists at most $`\exp[O_C(1+\delta_0^2\ln X)]\ln(2X)\le X^{\delta_0}`$ choices over the dyad after decreasing $`\delta_0`$. There are $`O_C(1)`$ possible widths. [Atom inverse and dyadic polynomial count, (2)](the-least-coefficient-height-of-a-relation-at-a-slow-binary-multiplier.md#all-shorter-coefficient-lists-at-once)

Put $`M=X^{\delta_0}`$. For each candidate take one binary representative of every distinct native value, and sample two representatives independently and uniformly. A distinct pair has nonzero difference with integral norm of log magnitude at most $`d\ln n+(n-1)H`$, so it can agree at some reduction above only $`O_C(\ln(2n))`$ dyadic primes. If the native size exceeds $`2M`$ and some reduction has size at most $`M`$, the probability of an additional equality there is at least $`1/M-1/(2M)`$. Summing the distinct-pair estimate excludes $`O_C(M\ln(2n))`$ such primes per candidate. For candidates of size at most $`2M`$, simply exclude the prime divisors of all nonzero pair-difference norms. This costs $`O_C(M^2\ln(2n))`$ primes per candidate. With $`3\delta_0<1`$ these exclusions prove (2). For $`E=o(Q)`$ the resulting degrees tend to infinity by the fixed-degree coefficient bound and Kronecker's theorem. Also $`E\gg_C n/\ln^3(2n)`$ by (2) and Dobrowolski's lower bound at $`d\le n`$. In particular $`\ln n=o(E)`$. [Dobrowolski’s lower bound](https://doi.org/10.4064/aa-34-4-391-401)


## Short relations among adaptively chosen endpoints

Set $`Q_X=\ln X`$. There is a further common exclusion of $`O_C(X/Q_X^2)`$ primes with the following property. Write $`L=\lceil\ln Y\rceil`$. For every integer $`1\le j\le n`$, choose any $`j+1`$ native endpoints $`s_0,\ldots,s_j`$ of the host in (2). Every modular relation
```math
 \sum_{i=1}^j c_i(s_i-s_0)=0\pmod{\alpha\mapsto x},\qquad
 \max_i|c_i|\le B_{j,L}
 =\tfrac13\exp\left(\frac{Q_X-(j+2)L-12\ln(2Q_X)}{j}\right)             \tag{3}
```
holds in the number field, simultaneously over the choices of endpoints, coefficients and host.

For each width and integer $`1\le L\le\lceil\delta_0 Q_X\rceil`$, the number of possible irreducible monic unit polynomials of native size at most $`e^L`$ is at most $`2n e^L`$ for large $`X`$. Two independent fair words agree there with probability at least $`e^{-L}`$ by Cauchy–Schwarz. Identical words cost $`2^{-n}\le e^{-L}/2`$ on decreasing $`\delta_0`$. Every nonzero difference polynomial has at most $`n`$ distinct monic irreducible factors. Summing over the factors proves the count. The native endpoints do not depend on the choice of a conjugate once their binary representatives are fixed.

For each such host, test its at most $`e^{(j+1)L}`$ ordered endpoint tuples and at most $`(3B_{j,L})^j`$ nonzero coefficient vectors, omitting tests when $`B_{j,L}<1`$. If their native combination is nonzero, its integral norm has log absolute value at most $`d\ln(jn B_{j,L})+(n-1)H`$. For participating hosts we may keep the measure cap from (2). Hence each test excludes $`O_C(1+Q_X)`$ dyadic primes. The bounds for the three lists cancel the terms $`(j+2)L`$ in (3). Summing over the $`O_C(Q_X^2)`$ choices of $`L,j`$ gives the asserted cost. In particular (3) handles relations selected after the progression and its intersection with $`S`$ have been seen.

## Lifting a slice and counting its endpoints

For retained endpoints choose any one parameter tuple per point of $`S\cap\mathcal{B}`$, and one retained origin. Suppose their native differences span at least $`j`$ dimensions over $`\mathbb Q`$. Pick $`j`$ independent differences. Their corresponding differences of integer parameter vectors have coordinate magnitudes at most $`L_h`$ for $`1\le h\le b`$. If $`j>b`$, take
```math
       U=\left\lceil[2(2j+1)^b V]^{1/(j-b)}\right\rceil .
```
The $`(U+1)^j`$ combinations with coefficients in $`[0,U]`$ give at most $`(2j+1)^b U^b V`$ integer parameter sums. Two agree. Subtraction gives a nonzero coefficient vector of height at most $`U`$ annihilating the same differences after reduction. When $`U\le B_{j,L}`$, (3) contradicts their native independence. Thus every retained set has native affine dimension at most $`j-1`$, also when it contains fewer than $`j+1`$ points. The generators disappear from the test.

For the size of a native affine slice of dimension $`t`$, work in the real and complex embeddings of $`\mathbb Q(\alpha)`$. Multiply coordinate $`\sigma`$ by $`R_\sigma^{-(n-1)}`$, where $`R_\sigma=\max(1,|\sigma\alpha|)`$. Every difference of binary endpoints has sup norm at most $`n`$ after this scaling. Every nonzero difference has sup norm at least $`e^{-(n-1)H/d}`$ because its unscaled absolute field norm is a positive integer. Count conjugate complex coordinates twice in this product. The scaled real span of the slice differences has dimension at most $`t`$. In its induced norm, disjoint open balls of radius $`e^{-(n-1)H/d}/2`$ about the retained points all fit in a ball of radius $`n+e^{-(n-1)H/d}/2`$ about any one point. Volume comparison in that span gives
```math
 |S\cap\mathcal{B}|\le [1+2n e^{(n-1)H/d}]^{j-1},\qquad
 \Pr(W\in\mathcal{B})\le e^{-E}[1+2n e^{(n-1)H/d}]^{j-1}.               \tag{4}
```

For fixed $`b,\epsilon`$ choose any fixed integer $`j>b/\epsilon`$. Then $`j\ln(3U)\le[(1-\epsilon)j/(j-b)]Q+O_{b,j}(1)`$ with coefficient strictly below one. As $`L=o(Q)`$, condition (3) holds. The logarithmic cost in (4) is $`O_{b,\epsilon}(\ln(2n)+nH/d)=o(E)`$ by (2). A singleton can attain mass $`e^{-E}`$. This proves (1). If the fixed-power converse failed, one could choose a sequence of violating marks with $`E/Q\to0`$, contradicting (1). All parameters use the same dyadic prime exclusions.

The calculation permits growing ranks as well. For $`j=\lceil3(b+1)/\epsilon\rceil`$, one has $`j\ln(3U)\le(1-\epsilon/2)Q+O_\epsilon(j\ln(2j))`$. Thus (4) holds whenever $`b+1\le c_\epsilon Q/(L+\ln(2Q))`$, on choosing $`c_\epsilon`$ sufficiently small (and ensuring $`j\le n`$ by the same bound). Along a slow sequence any such progression capturing at least $`e^{-E/2}`$ must therefore have
```math
 b+1\gg_\epsilon
 \min\left\{\frac{Q}{1+\ln Y+\ln(2Q)},
       \frac{E}{\ln(2n)+nH/d}\right\}.                                 \tag{5}
```
Both entries tend to infinity. The conclusion concerns the actual additive geometry of the endpoint law at a single prime.

## Rational approximations to actual endpoint differences

There is a sharper statement for intervals in the usual additive coordinate, and more generally for quotients of unequal-sized integers. Make one more exclusion of $`O_C(X/Q_X^2)`$ dyadic primes. Set
```math
                 Z=X\exp[-3L-12\ln(2Q_X)] .
```
If $`s,t`$ are binary endpoints of the host in (2) and $`u(s-t)\equiv v`$ at the marked root for nonzero integers $`u,v`$ with $`|uv|\le Z`$, then $`s-t=v/u`$ holds natively. In particular the rational number $`v/u`$ is an integer of magnitude at most $`n`$. To see the transfer, take the same list of at most $`2n e^L`$ hosts and at most $`e^{2L}`$ endpoint pairs per host. There are at most $`4Z(1+\ln Z)`$ signed pairs with prescribed product bound when $`Z\ge1`$. Every nonzero native test value $`u(s-t)-v`$ has norm with log absolute value at most $`d\ln((n+1)Z)+(n-1)H`$. Counting its dyadic prime divisors and summing over $`L`$ gives the stated exclusion. The native endpoints are integral, and a nontorsion algebraic unit has a contracting conjugate by Kronecker's theorem and its norm. Evaluation there bounds every rational endpoint difference by $`n`$.

Consequently at every slow mark each translated interval of consecutive residues of length at most $`p^{1-\epsilon}`$ has its retained endpoints in an interval of length at most $`n+1`$. Within the longer interval take the ordinary signed coordinate difference of the two extreme endpoints as $`v`$ and put $`u=1`$. In this distinguished direction there is no loss from counting possible step sizes. More generally, for every $`1\le j<n`$, the lift $`\alpha^j`$ of the endpoint $`x^j`$ cannot be rational. A rational algebraic unit is $`\pm1`$, and $`\alpha`$ is nontorsion. Thus the same sieve gives
```math
       \min_{\substack{u,v\in\mathbb Z\setminus\{0\}\\ ux^j\equiv v\bmod p}}
                   |uv|=p^{1-o(1)} \quad(1\le j\lt n)                     \tag{6}
```
uniformly on every slow sequence. The upper bound uses $`u=1`$ and a least residue for $`v`$. In particular, if any of these powers has a rational representative with $`|uv|\le p^{1-\epsilon}`$, the original word has $`E\ge\delta(C,\kappa,\epsilon)\ln p`$ for some fixed $`\delta>0`$ on the same prime set. For $`0<\epsilon<1/2`$ this certifies at least $`(1-o(1))p^{1-\epsilon}`$ multipliers of order greater than $`\sqrt p`$ among the integer marks $`1\le x\le p^{1-\epsilon}`$. At most $`\sqrt p\,\tau(p-1)=p^{1/2+o(1)}`$ residues have smaller or equal order. Equation (6) permits one coefficient to be much larger than $`\sqrt p`$ when the other is small. [Sup-norm coefficient criterion](the-least-coefficient-height-of-a-relation-at-a-slow-binary-multiplier.md)
