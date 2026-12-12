# How slow binary growth can pass every local independence test

Fix $`C>0`$, $`0<a<1/2`$, an integer $`k\ge1`$ and $`0<\tau<1/k`$. At an odd prime $`p`$ put $`n=\lceil C\ln p\rceil`$ and let $`S_n(x)`$ consist of all binary sums of $`1,x,\ldots,x^{n-1}`$ modulo $`p`$. Prescribe any positive integer width $`m(n)=o(n)`$. Say that $`x`$ passes the test if, on **every** union $`I`$ of at most $`k`$ disjoint integer intervals of length at most $`m(n)`$ in $`[0,\lfloor p^\tau\rfloor)`$, all $`2^{|I|}`$ binary sums are distinct. The starting positions are arbitrary. In particular the test inspects every such choice within the original $`n`$ positions.

For **each fixed choice** of these parameters and of the prescribed width function, the following statement is equivalent to Lehmer's conjecture.

> There is an $`\eta>0`$ such that, on a set of rational primes of relative density one, every $`x\in\mathbb F_p^\times`$ of order greater than $`p^a`$ passing the test satisfies $`|S_n(x)|\ge e^{\eta n}`$.

If Lehmer fails, for every $`\eta>0`$ there is $`\rho>0`$ such that every sufficiently large dyad $`X<p\le2X`$ contains at least $`\rho X/\ln X`$ primes admitting a multiplier of order greater than $`p^a`$ that passes every one of these tests and satisfies $`|S_n(x)|<e^{\eta n}`$. In the forward direction the observed-atom lifting theorem at width $`\lceil C\ln p\rceil`$ gives a constant lower bound for $`-n^{-1}\ln\max_z\Pr(\sum_{i\lt n}B_ix^i=z)`$ at every sufficiently large prime of this order under Lehmer. Indeed, if these quantities tend to zero then the theorem supplies nontorsion units of logarithmic Mahler measure tending to zero. Independent fair bits $`B_i`$ have at least the reciprocal of their largest endpoint probability in distinct endpoints. [Observed-atom lift and its order alternative](binary-growth-from-the-order-or-a-moving-rational-return.md#lifting-with-the-observed-atom)

## Making sparse exact relations disappear

Write $`H(\lambda)=\ln M(\lambda)`$, with $`M`$ the Mahler measure of the primitive minimal polynomial. Failure of Lehmer gives nontorsion algebraic units with $`H\downarrow0`$. Leading or constant coefficient of magnitude at least two would give measure at least two. We may arrange that every power of each unit generates the same field. Partition its conjugates by the equivalence relation that their quotient is a root of unity. Galois transitivity gives each class the same size $`e`$. The product of a class is its representative to the $`e`$th power times a root of unity. The class products form one Galois orbit, and products of distinct classes have nontorsion ratio. Their positive powers therefore have the same degree as the products themselves. Since all conjugates in a class have the same modulus, replacing the unit by its class product preserves its logarithmic Mahler measure. In particular for the resulting unit $`\lambda`$,
```math
                 H(\lambda^g)=gH(\lambda)\qquad(g\ge1).                 \tag{1}
```

A signed relation is a sum $`\sum_{i=1}^s\epsilon_i\lambda^{e_i}=0`$ on distinct integer exponents with coefficients $`\epsilon_i=\pm1`$. Normalize it by shifting its least exponent to zero and making its first coefficient positive. Call a relation minimal if none of its proper nonempty subsums vanishes. Every relation contains a minimal one. For $`s\le k`$, there are at most
```math
                        B(k)=\exp(O(k^5\ln(2k)))                         \tag{2}
```
normalized minimal relations altogether, with an absolute constant. Indeed for each choice of ordered signs, move the constant to the other side. The powers occupy a subgroup of $`(\mathbb C^\times)^{s-1}`$ of rank at most $`s-1`$. Amoroso–Viada bound the nondegenerate solutions of this unit equation in $`N`$ variables and rank $`r`$ by $`(8N)^{4N^4(N+r+1)}`$. Each solution specifies its exponents uniquely since $`\lambda`$ is nontorsion. Summing over the signs and arities proves (2). [Amoroso and Viada, Theorem 6.2](https://iris.unito.it/retrieve/handle/2318/1944876/1212223/Duke5.pdf#page=27)

Put $`H=H(\lambda)`$. For each normalized pattern let $`g`$ be the greatest common divisor of the occupied positive exponents. Then $`\lambda^g`$ annihilates a polynomial with at most $`k`$ signed coefficients. Its Mahler measure is at most $`\sqrt k`$ by Jensen's inequality and Parseval, and it bounds the measure of each monic irreducible factor from above. Thus $`gH\le(\ln k)/2`$ by (1). The product of all the pattern gcds, taken as one when there are none, has logarithm at most $`B(k)\ln(2+\ln(k)/H)`$. The lower bound $`\sum_{\ell\le z,\,\ell\ \mathrm{prime}}\ln\ell\gg z`$ supplies a prime $`r\ll1+B(k)\ln(2+\ln(k)/H)`$ dividing none of them. Any signed relation at $`\alpha=\lambda^r`$ on at most $`k`$ sites would contain a minimal one, giving a normalized pattern at $`\lambda`$ with gcd divisible by $`r`$. It follows that $`\alpha`$ has no such relation at any exponents, while $`H'=H(\alpha)=rH`$ can be made arbitrarily small for fixed $`k`$. Even $`k=\lfloor c(\ln(1/H)/\ln\ln(1/H))^{1/5}\rfloor`$ is admissible for sufficiently small absolute $`c>0`$, giving $`H'\le H^{1/2}`$ for sufficiently small $`H`$.

## Independent binary choices on separated intervals

Fix such an $`\alpha`$ and write $`K=\mathbb Q(\alpha)`$, $`d=[K:\mathbb Q]`$. For every sufficiently large prime $`L`$, a root $`\beta`$ of $`T^L-\alpha`$ has degree $`L`$ over $`K`$. In fact if its degree were $`b<L`$, its relative norm $`y`$ would satisfy $`y^L=\alpha^b`$. Bézout would make $`\alpha`$ an $`L`$th power in $`K`$. By Northcott there are only finitely many possible unit roots of these fixed-degree and bounded-height powers, whose positive absolute heights are $`h(\alpha)/L`$. Consequently $`1,\beta,\ldots,\beta^{L-1}`$ are independent over $`K`$, and $`H(\beta)=H'`$ by the degree and height formulas.

Split the exponents of a signed word by their residues modulo $`L`$. An interval of length at most $`L`$ contributes at most one site to each residue class. Across at most $`k`$ intervals the coefficient of each $`\beta^j`$ is a signed sum of at most $`k`$ distinct powers of $`\alpha`$. Any nonzero word has at least one nonzero such coefficient, by the choice of $`\alpha`$, so it cannot vanish at $`\beta`$. This is simultaneous over every placement.

The ordinary support at $`\beta`$ satisfies
```math
       \ln|S_n(\beta)|\le (n+L)H'
                   +C_\alpha L\ln(2+n/L).                               \tag{3}
```
Indeed the embedding box for powers of the fixed unit $`\alpha`$ gives $`\ln|S_j(\alpha)|\le jH'+O_\alpha(\ln(2+j))`$. At an embedding $`\sigma`$ every binary value has magnitude at most $`j\max(1,|\sigma\alpha|)^{j-1}`$. Counting the lattice points of the fixed order $`\mathbb Z[\alpha]`$ in this box, using disjoint translates of a bounded fundamental cell, proves the estimate with the usual real and complex dimensions. Take the product over $`L`$ residue classes of widths at most $`\lceil n/L\rceil`$ to obtain (3). Its constant depends on the fixed base $`\alpha`$ and is uniform in the moving radical degree $`L`$.

## Reduction at a positive proportion of primes

Given $`\eta`$, first choose $`\alpha`$ with $`H'<\eta/4`$. For each dyad choose two distinct primes $`L_1,L_2\in[\delta\ln X,2\delta\ln X]`$, using the prime number theorem, with a fixed $`\delta>0`$. Take $`\delta`$ sufficiently small in terms of the preceding choices that (3) is strictly below $`\eta n`$ for either degree throughout the dyad and that
```math
                         k\tau+2k\delta\ln 3\lt1.                         \tag{4}
```
This is possible since $`L/n=O_C(\delta)`$ and $`\delta\ln(2+1/\delta)\to0`$. For large $`X`$ both degrees exceed $`m(n)`$ throughout the dyad.

For either $`L`$ discard every dyadic prime dividing the absolute norm of a nonzero signed word at $`\beta`$ supported on a union of at most $`k`$ intervals of length at most $`L`$ and exponents below $`(2X)^\tau`$. Before taking the norm, translate the first interval's start to zero, which preserves modular vanishing at nonzero multipliers. The remaining starts have $`O_k(X^{(k-1)\tau})`$ choices. There are at most $`3^{kL}`$ signed words per placement, since short intervals can be padded by zero coefficients. Only words supported on the specified intervals enter the norm sieve, and all are nonzero natively by the preceding argument. For each such word $`G`$,
```math
       \ln |N_{\mathbb Q(\beta)/\mathbb Q}G(\beta)|
              \le dL\ln(2kL)+\bigl((2X)^\tau+L\bigr) H'.                \tag{5}
```
This follows by bounding its value at each conjugate by its coefficient one-norm times the maximum of one and the conjugate modulus to its degree. Each dyadic prime divisor contributes at least $`\ln X`$. For both choices of $`L`$ together the deletion costs at most $`X^{k\tau+2k\delta\ln3+o(1)}`$ primes, hence $`o(X/\ln X)`$ by (4).

Use primes splitting completely in the fixed normal closure of $`K`$. Chebotarev gives a positive limiting dyadic proportion. For each such prime choose a reduction $`y`$ of $`\alpha`$. If any reduction has order at most $`(2X)^a`$, the prime divides the norm of $`\alpha^i-1`$ for some $`i\le(2X)^a`$. The logarithm of the product of these nonzero norms is $`O_\alpha(X^{2a})`$, again deleting $`o(X/\ln X)`$ primes. Also discard primes congruent to one modulo both $`L_1,L_2`$. There are at most $`X/(L_1L_2)+1=o(X/\ln X)`$ such integers in the dyad. At each remaining prime, choose an $`L`$ coprime to $`p-1`$. There is a unique $`x`$ with $`x^L=y`$ and it has the same order as $`y`$. The reduction extends to $`\mathbb Z[\beta]`$ by sending $`\beta`$ to $`x`$, since the minimal polynomial of $`\beta`$ is the minimal polynomial of $`\alpha`$ evaluated at $`T^L`$. Equation (5) protects every tested group of intervals at this one multiplier. Ordinary binary values reduce from $`\beta`$, so their number is bounded by (3). This proves the dyadic assertion and the converse of the equivalence.

For a growing number of intervals, keep the width function $`m(n)=o(n)`$ prescribed first. At stage $`j`$ use $`k=j`$, $`\tau=1/(2j)`$ and $`\eta=1/j`$ with the same $`a,C`$. Choose a surviving prime $`p_j`$ sufficiently large that $`p_j^{1/(2j)}>jn_j`$ for $`n_j=\lceil C\ln p_j\rceil`$ and $`j m(n_j)=o(n_j)`$ along the sequence, for example by imposing $`j^2 m(n_j)\le n_j`$. All choices of up to $`j`$ such intervals in that horizon are independent at the same mark, while $`\ln|S_{n_j}(x_j)|/n_j\to0`$. The prime proportions in the fixed-$`k`$ statement can depend on $`k`$ and $`\eta`$.

An illustration holds unconditionally for every fixed $`k`$. Put $`v=\max(2,k)`$ and let $`\theta_v\in(1,2)`$ be the root of $`P(T)=T^v-T^{v-1}-\cdots-1`$, characterized by $`\sum_{j=1}^v\theta_v^{-j}=1`$. A highest power strictly dominates any $`k-1`$ lower powers, so no nonzero signed word on at most $`k`$ sites vanishes there. Also $`(T-1)P(T)=T^{v+1}-2T^v+1`$. For $`R>1`$ sufficiently close to one, $`R^{v+1}+1<2R^v`$, so Rouché gives exactly $`v`$ roots of this product inside $`|T|<R`$. Its only root on the unit circle is one, since equality in the triangle inequality there forces $`T^{v+1}=T^v=1`$. Thus $`\theta_v`$ is a unit of logarithmic Mahler measure $`\ln\theta_v`$. Apply the independent residue classes and the dyadic sieve above with $`\alpha=\theta_v`$ and with $`\delta`$ sufficiently small in (3). At $`n=\lceil\log_2p\rceil`$, for every fixed $`0<\varepsilon<1-\log_2\theta_v`$, a positive proportion of primes in every sufficiently large dyad admit a mark of order greater than $`p^a`$ passing all the specified interval tests and satisfying $`|S_n(x)|\le p^{\log_2\theta_v+\varepsilon}`$.

## What the same tests certify at finite width

For any $`1\le m\le n`$, take $`b=\lfloor n/m\rfloor`$ aligned blocks of $`m`$ bits in the ordinary window. If every union of at most $`k`$ of these blocks has all its binary sums distinct, then, with $`t=\min(b,\lfloor k/2\rfloor)`$,
```math
 \max_z\Pr\left(\sum_{i\lt n}B_i x^i=z\right)
 \le\left[\max\left\{2^{m\min(k,b)},
       \sum_{j=0}^t\binom bj(2^m-1)^j\right\}\right]^{-1}.             \tag{6}
```
Fixing all bits outside any $`\min(k,b)`$ blocks gives the first bound. For the second, regard each block as a letter in an alphabet of size $`2^m`$. Two different words in the same endpoint fiber must differ on more than $`k`$ blocks, so the Hamming balls of radius $`t`$ about them are disjoint. Dividing the full alphabet cube size by one ball volume bounds the size of each fiber. Convolving with the remaining bits preserves the upper bound, which also bounds the collision probability. Thus if $`km`$ is a fixed positive fraction of $`n`$ the tests already give exponential growth, since $`bm\ge n/2`$. For fixed $`k`$ the counterexamples above cover every prescribed sublinear block width.

## What a full endpoint reveals about designated bits

Let $`X_n=\sum_{i=0}^{n-1}B_ix^i`$, put $`h_j=H(X_j)`$ in nats and $`h_0=0`$, and prescribe any set $`I`$ of $`s`$ positions in the ordinary window. The following estimates hold at every nonzero multiplier. Write $`u=h_n/n`$. The endpoint information satisfies
```math
                         I(B_I;X_n)\le 2su .                              \tag{7}
```
For $`A\subseteq[0,n)`$ put $`f(A)=H(\sum_{i\in A}B_ix^i)`$. The gain from adding a site is the mutual information of its bit with the enlarged sum. Independent convolution can only decrease this information, so $`f`$ is submodular. In any ordering of all sites, let $`w_i`$ be the gain when adding site $`i`$. Adding the sites of $`I`$ in the same order after first revealing the complementary set in the entropy calculation gives $`\sum_{i\in I}w_i\ge f([0,n))-f([0,n)\setminus I)=I(B_I;X_n)`$. Start at a uniform $`j`$ and use the order $`j,j+1,\ldots,n-1,j-1,\ldots,0`$. Every prefix is a consecutive block, of entropy $`h_\ell`$ at length $`\ell`$ since $`x`$ is invertible. The increments $`g_\ell=h_{\ell+1}-h_\ell`$ are nonnegative and decreasing by independent convolution. At each site $`i`$ the sum of its gains over all $`n`$ possible starts is $`h_{i+1}+(n-i-1)g_{n-i-1}\le 2h_n`$. Averaging proves (7).

There is also an exact matching on most words. Partition each endpoint fiber by the $`2^s`$ patterns on $`I`$. Take disjoint groups of words in that fiber with one word of every pattern until the smallest class runs out. In the fiber at $`z`$ the leftover fraction is $`a_z=1-2^s\min_b\Pr(B_I=b\mid X_n=z)`$. For $`s\ge1`$, data processing of relative entropy to the indicator of a least likely pattern gives
```math
 D(\mathcal L(B_I\mid X_n=z)\Vert\mathrm{unif})
       \ge 2^{-s}a_z^2/2,\qquad
 \mathbb E a_{X_n}\le 2\sqrt{2^s s u}.                                    \tag{8}
```
Indeed the binary relative entropy as a function of the first success probability has second derivative $`1/[v(1-v)]\ge2^s`$ on $`0<v\le2^{-s}`$ and has value and derivative zero at $`v=2^{-s}`$. Average and apply (7). Each complete group admits all permutations of the designated patterns while preserving the endpoint. Along the counterexample sequence above, $`u\to0`$, so the matched fraction tends to one uniformly over choices of any fixed number of sites. Once the other bits are given, the endpoint determines those designated bits exactly by the local independence test. Thus changing their pattern while keeping the endpoint fixed requires changing bits outside the designated set as well.

## Disjoint ways to change prescribed bits while keeping the endpoint

There is an absolute constant in the following finite bound. Let $`u=h_n/n`$ as above. Prescribe $`s\ge1`$ positions, and request one or more alternative ways to flip the bit at each position. Let $`r`$ be the total number of requests, with $`s\le r\le n`$. If $`ru\le1/1536`$, each request can be assigned a set of at most $`\lfloor n/r\rfloor`$ other positions. These sets are mutually disjoint and contain none of the prescribed positions. For each request there is a matching of opposite values of its prescribed bit that preserves the sum on that bit and its assigned set. The matched fraction of the words on those sites is at least $`1-\sqrt{384ru}`$. In particular, some signed sum on its assigned set equals the power at the prescribed site.

Choose one assigned set for each of the $`s`$ prescribed positions. Their flips now act on disjoint coordinates, and therefore commute. They give groups of $`2^s`$ words of the same full endpoint, displaying every designated bit pattern, covering a fraction at least
```math
          (1-\sqrt{384ru})^s\ge \exp(-2s\sqrt{384ru}).                       \tag{9}
```
Taking $`r=s`$ makes this fraction tend to one whenever $`s^3u\to0`$, uniformly in the chosen positions. At the other extreme, assign all $`r=\lfloor1/(1536u)\rfloor`$ requests to a single bit when $`u\to0`$. Every bit then has $`\gg n/h_n`$ alternative signed representations on disjoint sets of $`O(h_n)`$ other sites. Deleting fewer sites than there are such disjoint representations leaves at least one of them intact. Multiple requests at the same bit give alternatives for performing its flip.

To prove this, let $`R_\theta`$ select each site independently with probability $`\theta`$. For the entropy set function $`f`$ in (7) put $`F_\theta(A)=\mathbb E f(A\cap R_\theta)`$. This is monotone, submodular, zero on the empty set and invariant under shifting all its indices. Indeed, one can use the same random set for the submodular inequality, and a shifted bit sum has the same entropy. The interval-order calculation proving (7) applies to $`F_\theta`$. In particular, its marginal for removing any one position from the full window is at most $`2F_\theta([0,n))/n\le2u`$. Dividing by $`\theta`$ gives an upper bound $`2u/\theta`$ on the expected mutual information between a prescribed bit and the sum on that bit and an independent $`\theta`$-sample of all other positions. Here the mutual information is computed for each sample before averaging.

Assign every undesignated position independently and uniformly to one of $`4r`$ bins. A given bin, tested with a given prescribed position $`i`$, has the preceding sample law at $`\theta=1/(4r)`$ conditioned on avoiding the other $`s-1`$ prescribed positions. This increases the mean upper bound by a factor of at most $`(1-\theta)^{1-s}\le e^{1/4}`$. The expected information is therefore at most $`12ru`$. Call a bin bad for $`i`$ if its information is greater than $`192ru`$. Its probability of being bad is at most $`1/16`$.

For each $`i`$, the probability that all the bins in any specified list of $`j`$ distinct bins are bad is at most $`16^{-j}`$. Adding positions to a bin adds independent noise, so being bad decreases under inclusion. For one site's vector of bin indicators, two decreasing functions of disjoint sets of indicators have nonpositive covariance. After subtracting their values on the all-zero vector, their changes have the same sign and cannot both be nonzero. The covariance inequality passes to independent sites by conditioning on the last site's vector and then applying the inequality to the remaining sites. The conditional expectations retain the same monotonicity. Induction on the number of bins, using products of their nonnegative bad-event indicators, gives the asserted probability.

The chance that any of the $`s`$ prescribed positions has at least $`2r`$ bad bins is at most $`s\binom{4r}{2r}16^{-2r}\le r16^{-r}<1`$. Fix a partition avoiding that event. Fewer than $`r`$ bins have size greater than $`n/r`$. Each prescribed position consequently has at least $`r`$ good bins of the allowed size. Assign an unused one greedily to each of the $`r`$ requests, including repeat requests at the same position.

In an assigned bin together with its prescribed bit, pair opposite-bit words at each value of their sum until one sign class is exhausted. The total unpaired fraction is the average absolute difference of the two posterior bit probabilities. Pinsker's inequality bounds this by the square root of twice the bit's mutual information, hence by $`\sqrt{384ru}`$. On disjoint sets of sites the matched events are independent, proving (9). Subtracting the two words in any matched pair gives the stated signed representation.
