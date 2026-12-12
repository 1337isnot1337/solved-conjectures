# How late a slow binary bridge can first return at the same multiplier

Fix an odd prime $`p`$, a multiplier $`x`$ of order greater than $`\sqrt p`$, and $`n=\lceil\log_2p\rceil`$. The difference of two independent fair binary walks starts from zero and moves by $`v\mapsto xv+D_i`$, where $`D_i=-1,0,1`$ have probabilities $`1/4,1/2,1/4`$. Let $`u_j`$ and $`f_j`$ denote its return and first positive return probabilities at that same multiplier. Write $`E=-\ln u_n`$, $`h=E/n`$. All constants below are absolute. The limiting statements hold uniformly along every sequence of these marks with $`h\to0`$.

At the original mark a first return within $`O(E)`$ digits of the original width has probability at least $`u_n^{1+o(1)}`$. More precisely, let $`d`$ be the degree of the full native polynomial selected below and put $`G=\min\{d,\lfloor e^{c/h}\rfloor\}`$, for a small absolute $`c>0`$. At every sufficiently large prime and sufficiently small $`h`$,
```math
 \max_{n-C E\le j\le n} f_j
 \ \ge\ \exp\!\left[-E-C\frac{E}{G}\ln\!\left(\frac{C G}{h}\right)\right].
                                                                         \tag{1}
```
The maximum is over positive integers. Here $`G/\ln(1/h)\to\infty`$, so the second term in the exponent is $`o(E)`$. The proof joins excursions of the original word. On a terminal bridge itself there is a length bound as well. Put $`g=\ln(1/h)`$. With conditional probability at least $`1-e^{-E/g}`$, the two paths undergo one uninterrupted separation of length $`j`$ satisfying
```math
  j>\frac{d}{2h}\bigl(g+\ln g-C\bigr)-1,\qquad
  f_j\ge j^{-2}\exp[-(1+1/g)hj].                                      \tag{2}
```
In particular $`-\ln f_j\le(1+o(1))hj`$ for the actual length seen on that bridge. If $`2E/[d\ln(n/d)]\to1`$, then the excursion in (2) occupies $`(1-o(1))n`$ sites and $`-\ln f_j=(1+o(1))E`$. This last assertion concerns the same two conditioned paths before joining any excursions.

At the exact original width there is an absolute comparison at the same mark, without an additional test.
```math
                         E\le-\ln f_n\le C E.                            \tag{3}
```
Thus every individual sequence of slow marks has $`f_n=e^{-o(n)}`$ at its prescribed width. For all sufficiently large primes, every high-order mark and every $`0<\eta\le1`$, the finite measurement $`f_n\le e^{-\eta n}`$ implies $`u_n\le e^{-c_1\eta n}`$. Indeed either $`h`$ is small enough for (3), or $`E`$ already exceeds an absolute multiple of $`n`$. The coefficient-one exponent in (1) uses the nearby time, while (3) fixes the time. Earlier renewal estimates locate an unconditioned first-return probability at an unspecified width above $`\ln(1/h)/(8h)`$. [First meetings on a slow original bridge](when-two-binary-affine-walks-first-meet-again.md#what-a-slow-bridge-contains-at-the-same-multiplier)

## The mass of all nonsingleton excursions

Use the monic unit polynomial $`P`$ from the degree-sensitive plateau. Its degree is $`d\ll E/\ln(2+1/h)`$ and its logarithmic Mahler measure is $`O(h)`$. For each $`j\le n`$ the finite return is at most $`e^{C\min(d,j)\epsilon}u_j(P)`$, with $`\epsilon=\exp[-c_3\exp(c_4/h)]`$. In the shifted padding used in that theorem a modular return projects to a lattice of shortest nonzero vector at least $`e^w`$, $`w=(\ln2)(\ln p)/(8E)`$, and zero projection is equivalent to native divisibility by $`P`$. A signed word supported on $`j`$ sites has projected Euclidean norm at most $`\sqrt j`$. Choose $`c`$ so $`\sqrt G<e^w`$. At width $`j\le G`$ a modular signed relation must be identically zero, since its degree is less than $`d`$. In particular $`E\ge G\ln2`$ by monotonicity. A marked irreducible factor is nontorsion at this order. Dobrowolski applied to it gives $`d\ge\exp(c_5 h^{-1/3})`$ for small $`h`$. This proves the stated growth of $`G`$ and $`\ln(1/h)=o(d)`$. [Degree-sensitive projected lattice and Dobrowolski bound](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

The first $`d`$ powers are rationally independent modulo $`P`$, so $`u_j(P)=2^{-j}`$ up to $`d`$ and $`u_j(P)\le2^{-d}`$ thereafter. For $`j\ge d`$ there is also the bound $`u_j(P)\le(C\sqrt{d/j})^d`$. Form $`\lfloor j/d\rfloor`$ consecutive power bases, drop the remaining factors from Fourier inversion, and use Hölder across the complete bases. Each Haar integral after Hölder is a product of $`d`$ one-dimensional central binomial probabilities $`4^{-v}\binom{2v}{v}\le C/\sqrt v`$, $`v=\lfloor j/d\rfloor`$.

For $`1<j\le G`$ one has $`f_j=0`$. For $`G<j\le d`$ sum the bound $`2^{-j}e^{Cj\epsilon}`$. Between $`d`$ and $`A d`$ use $`2^{-d}e^{Cd\epsilon}`$ with $`A`$ a large fixed constant. Above $`A d`$ the sum of $`(C\sqrt{d/j})^d e^{C d\epsilon}`$ is $`O(d e^{-c_6d})`$, by comparison with the integral to infinity. All finite statements use only $`j\le n`$. Altogether
```math
             \sum_{j=2}^n f_j\le e^{-c_7G},\qquad f_1=1/2.             \tag{4}
```

## Joining the excursions without losing the original exponent

The following argument works for return at any $`m\in[n/2,n]`$, using the same $`E,d,G`$. Conditional on this return let $`N`$ be its total number of excursions and $`M`$ the number of lengths greater than one. The unconditional probability of at least $`v`$ excursions through time $`m`$ is bounded by $`(1/2+e^{-c_7G})^v`$, by renewal. For at least $`v`$ nonsingletons it is at most $`(2e^{-c_7G})^v`$. Sum all strings of singletons before each of the first $`v`$ nonsingletons, each string length $`l`$ contributing $`2^{-l}`$. Division by $`u_m\ge u_n=e^{-E}`$ shows, except for conditional probability $`O(e^{-E})`$, that $`N\le C E`$ and $`M\le C E/G`$. On this event $`M\ge1`$, since $`m>CE`$ for small $`h`$.

For two nonsingleton excursions of lengths $`a,b`$, choose opposite last and first digits at the join. Sign symmetry preserves exactly half of their product mass. Overlap the two digits and replace them by zero. In the forward convention the state just before this digit is $`-D_a/x`$, and just after it is $`-D_a`$, the first nonzero state of the next excursion. The joined path remains nonzero at all strict cuts. At fixed lengths the first $`a-1`$ digits determine the omitted last digit, hence also the first digit of the second path. Replacement of two nonzero digits by zero multiplies the probability by eight. Consequently $`f_{a+b-1}\ge4f_af_b`$. [The first-return splice](when-one-uninterrupted-return-detects-a-double-root.md#the-first-return-rate-at-a-fixed-algebraic-unit)

For a good bridge delete its $`R=N-M`$ singleton excursions. With fixed $`M,R`$, the product of its $`M`$ nonsingleton length probabilities is at most $`4^{1-M}f_{m-R-M+1}`$. The possible ordered nonsingleton lengths number at most $`\binom{n}{M-1}`$. The $`R`$ singletons contribute $`2^{-R}\binom{R+M}{M}`$ including all their placements. The sum of these last weights over every $`R\ge0`$ is $`2^{M+1}`$. All indices $`m-R-M+1`$ still in the good event lie within $`C E`$ of $`m`$. Summing over $`M\le C E/G`$ costs at most $`\exp[(C E/G)\ln(C G/h)]`$ by the binomial bound and $`E/G\ge\ln2`$. The good mass is at least $`u_m/2`$. This proves (1) for $`m=n`$ and its prefix version with left endpoint $`m-C E`$ and leading probability $`u_m`$.

## The duration of one excursion on the conditioned paths

Take $`s=h(1+1/g)`$ and $`L=\lfloor d(g+\ln g-C)/(2h)\rfloor`$. We first show that the tilted mass $`\sum_{j\le\min(n,L)}f_j e^{s j}`$ is $`1/2+o(1)`$. The singleton contributes $`e^s/2`$. Nonsingletons up to $`G`$ are absent, and from there through $`d`$ their sum is at most the tail of a geometric series with ratio $`e^{s+C\epsilon}/2`$. Up to $`Ad`$ the remaining mass is $`O(d e^{-c_8d})`$. For $`A d\le j\le L`$ the power-basis estimate bounds the logarithm of each summand by
```math
                 s j-\tfrac d2\ln(j/d)+C_3d .
```
This is convex in $`j`$. At $`A d`$ it is at most $`-d`$ by choosing the fixed $`A`$ large. At $`L`$, use $`2sL/d=g+\ln g-C+1+o(1)`$ and $`\ln(L/d)=g+\ln g-\ln2+o(1)`$. A sufficiently large $`C`$ again gives at most $`-d`$. There are at most $`L`$ terms and $`\ln L=O(\ln d+g)=o(d)`$.

Retain all lengths up to $`L`$ and only lengths $`L<j\le n`$ satisfying $`f_j<j^{-2}e^{-sj}`$. Their total tilted mass is less than one, since $`\sum_{j>L}j^{-2}=o(1)`$. Induction in the renewal recurrence shows that the length-$`n`$ return mass built exclusively from these excursions is at most $`e^{-sn}`$. Divide by $`u_n`$ to prove (2). Also $`\ln j/(hj)\le\ln L/(hL)=o(1)`$ in the selected range. Under the additional assumption write $`v=n/d\to\infty`$. Then $`2hv\sim\ln v`$ and $`g+\ln g=\ln v+\ln2+o(1)`$, giving $`L/n\to1`$. The power-basis upper bound on $`u_j`$ now gives $`-\ln f_j\ge(d/2)\ln(j/d)-O(d)=(1-o(1))E`$, as claimed.

## Staggered copies fill every sufficiently large length

Let $`b`$ be the least length of a nonzero signed relation at $`x^2`$. Its existence through width $`\lceil n/2\rceil`$ follows directly from slow growth. Otherwise the ordinary binary words on the even sites of the original list would be distinct, forcing $`E\ge\lceil n/2\rceil\ln2`$ by conditioning on the other sites. The same argument on the first $`B=b-1`$ even sites gives $`B\ln2\le E`$.

Choose a shortest such word in forward order and denote its internal states by $`s_1,\ldots,s_B`$ under multiplier $`x^2`$. Its first and last digits are nonzero and all its internal states are nonzero. Their classes modulo sign are distinct. If $`s_i=\pm s_j`$ with $`1\le i<j<b`$, delete the segment between these times and choose the sign of the suffix so its initial state matches $`s_i`$. The shorter return still has a nonzero first digit. Since $`q=\mathop{\mathrm{ord}}_p(x)>\sqrt p`$, multiplication by $`x`$ on the nonzero sign classes has cycle length $`q/\gcd(q,2)>B`$. The set of these $`B`$ internal classes cannot be invariant. Hence there are at most $`B-1`$ ordered pairs $`(r,s)`$ with $`s_r=\pm x s_s`$.

Put this word on the odd steps $`1,3,\ldots,2b-1`$, inserting zeros between its digits. This alone is a strict excursion at $`x`$ of adjusted length $`2B`$, where adjusted length means length minus one. Place a second copy with sign $`\sigma\in\{-1,1\}`$ on the even steps starting at $`2k+2`$, for $`0\le k<B`$. The occupied sites are disjoint, so their sum is again a signed word. Its length is $`2b+2k`$. The second copy departs before the first completes. At a strict cut with just one active copy its state is nonzero. When both are active, cancellation at step $`2i-1`$ or $`2i`$ requires, respectively,
```math
             s_i=-\sigma x s_{i-k-1},
             \qquad s_{i-k}=-\sigma x s_i .
```
Each ordered pair above obstructs at most one choice of $`(k,\sigma)`$. For $`r>s`$ the odd cut forces $`k=r-s-1`$. For $`r<s`$ the even cut forces $`k=s-r`$. The case $`r=s`$ is impossible as $`x\ne\pm1`$, and each pair fixes the sign. At most $`\lfloor(B-1)/2\rfloor`$ offsets can lose both signs. Strict excursions therefore occur for more than half of the $`B`$ offsets.

Their adjusted lengths $`2b+2k-1`$ give more than half of the odd residues modulo $`2B`$, each with a representative less than $`4b`$. Two such representatives realize every even residue: in the cyclic group of $`B`$ offsets, two sets of size greater than $`B/2`$ intersect after any reflection and translation. Adding one fixed odd representative realizes every odd residue with three. Every integer $`l\ge12b`$ is therefore a sum of available adjusted lengths, by adding copies of the length $`2B`$ after choosing its residue. A seed of adjusted length $`l_0`$ has probability at least $`4^{-(l_0+1)}`$. The one-site splice recovers the factor four at each join. Consequently $`f_{j+l}\ge f_j4^{-l}`$ whenever $`j\ge2`$ and $`l\ge12b`$.

Finally take $`m=n-12b`$. Since $`b\le1+E/\ln2`$, this belongs to $`[n/2,n]`$ for small $`h`$. The prefix version of (1) supplies $`j\in[m-C E,m]`$, $`j\ge2`$, with $`-\ln f_j\le E+o(E)`$. Now $`12b\le n-j=O(E)`$, so the strict extension proves (3).

## When the prescribed time has the original exponent

Let $`P_0`$ be any irreducible factor of the selected polynomial with $`P_0(x)=0\bmod p`$. Write $`d_0=\deg P_0`$, $`H_0=\ln M(P_0)`$ and $`L_0=1+d_0+(d_0\ln d_0-\ln|\mathop{\mathrm{disc}}P_0|)_+`$, where $`a_+=\max(0,a)`$. Then
```math
 0\le -\ln f_n-E
 \ \le\ C\left[\frac EG\ln\!\left(\frac{CG}{h}\right)
                  +\sqrt{E L_0}+E H_0\right].                           \tag{5}
```
In particular if the positive discriminant deficit is $`o(E)`$ along a slow sequence, then $`-\ln f_n=(1+o(1))E`$ at the exact time. Indeed $`H_0=O(h)`$ and $`d_0\le d=o(E)`$. A fixed positive relative excess in the cost of first return therefore forces a discriminant deficit of order $`E`$.

For even $`k\ge2`$ let $`b_k`$ be the shortest signed relation width at $`x^k`$. Interleaving its shortest word with $`k-1`$ zeros between digits yields a strict seed of adjusted length $`A=k(b_k-1)`$ at $`x`$. It has at most $`b_k`$ nonzero digits. Thus adding each copy by the one-site splice costs a factor at least $`2^{-A-A/k}`$. Also $`b=b_2\le 1+A/2`$ by applying the same substitution to $`x^2`$ with stride $`k/2`$.

Return to a good bridge in the prefix $`m=n-12b`$. Its joined length is $`j=m-R-M+1`$. Fill $`n-j`$ using $`\lfloor(n-j-12b)/A\rfloor`$ copies of the sparse seed followed by the construction for a remaining adjusted length in $`[12b,12b+A)`$. Since $`R\le C E`$ and $`M\le C E/G`$, this gives
```math
 f_n\ \ge\ f_j\,2^{-R}\exp[-C(E/G+E/k+k b_k)] .
```
In fact the repeated seeds pay $`\ln2`$ per added site with excess at most $`C E/k`$, since $`n-j-12b=R+M-1`$. The ordinary filler costs $`O(b+A)`$, and $`n-j-R=12b+M-1`$. This restores the probability of the deleted singletons. Sum the good length decompositions as in the proof of (1), this time bounding $`2^{-R}f_j`$ by the displayed inequality. The factors $`\binom{R+M}{M}`$, $`\binom{n}{M-1}`$ and the number of pairs $`R,M`$ have combined logarithm at most $`(C E/G)\ln(CG/h)`$: here $`R+M\le C E`$, $`E/G\ge\ln2`$, and the binomial bound applies to both factors. As $`u_m\ge u_n`$, the excess over $`E`$ is at most
```math
             C\left[\frac EG\ln(CG/h)+E/k+k b_k\right]                 \tag{6}
```
for every even $`k\ge2`$. This is a finite sufficient test using only signed relations at powers of the given multiplier once $`G`$ is specified.

To estimate $`b_k`$, use a complex root $`\alpha`$ of $`P_0`$ marked at $`x`$. The fair binary word on the first $`l`$ powers of $`x^k`$ has collision cost at most the Shannon entropy of the word at $`\alpha^k`$, since reduction preserves native equalities. In the integral power basis of $`\mathbb Z[\alpha]`$, add independent uniform noise on its centered unit cube. Its differential entropy is exactly the discrete Shannon entropy. In conjugate coordinates, the covariance Gram matrix has each diagonal at an embedding $`z`$ bounded by $`C(l+d_0)\max(1,|z|)^{2(kl+d_0)}`$. This follows by summing the squared moduli of the $`l`$ stride columns and the first $`d_0`$ ordinary columns of the noise. Divide the product of these bounds by the squared absolute Vandermonde determinant $`|\mathop{\mathrm{disc}}P_0|`$ to bound the real power-basis covariance determinant. The Gaussian maximum entropy inequality gives the upper bound
```math
 \frac{d_0}{2}\ln(1+l/d_0)+\frac12(d_0\ln d_0-\ln|\mathop{\mathrm{disc}}P_0|)_+
                      +(kl+d_0)H_0+O(d_0).
```
Fix a large absolute $`C_8`$. At $`l=\lceil C_8L_0\rceil`$, for $`kH_0`$ sufficiently small this bound is strictly below $`l\ln2`$. Hence two binary words coincide and $`b_k\le l`$. This argument requires neither field stability under $`k`$th powering nor an exact reduction of the stride partition. If $`L_0`$ is at least a small fixed multiple of $`E`$, use (3) for (5). Otherwise take an even $`k`$ comparable to $`\min(c_9/H_0,\sqrt{E/L_0})`$, with small absolute $`c_9`$. Substitution in (6) proves (5). [Covariance smoothing in the original power basis](what-random-thinning-retains-at-one-slow-prime-multiplier.md#a-finite-upper-bound-from-all-complete-power-bases)
