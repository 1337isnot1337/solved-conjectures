# How long can a failure of strict prime-counting subadditivity be?

OpenAI Codex and Cinna Davis

On pp. 81–82 of <https://static.renyi.hu/~p_erdos/1985-17.pdf#page=9> Erdős reports a conjecture with Richards that the largest violating length is subpolynomial in the starting point, perhaps even polylogarithmic. We give an average upper bound.

Write $`\pi(x)`$ for the number of primes up to $`x`$. For integers $`x\ge2`$, let $`L(x)`$ be the largest integer $`2\le h\le x`$ such that
$`\pi(x+h)-\pi(x)\ge\pi(h)`$, taking zero if there is none. We include equality.

**Theorem.** For each $`\varepsilon>0`$,

```math
\sum_{2\le x\le X}L(x)\ll_\varepsilon X^{5/4+\varepsilon}.
```

This sum bounds the number of integer pairs $`2\le h\le x\le X`$ with $`\pi(x+h)>\pi(x)+\pi(h)`$. It charges the entire range up to the largest failing length at each start, even when only one length fails.

Corollary 1.5 of Chahal, Elma, Fellini, Vatwani and Vo <https://arxiv.org/pdf/2503.02766#page=4> gives $`O(X^{3/2}\log^2X)`$ under the Riemann hypothesis. Under that hypothesis a stronger bound of $`O(X\log^3 X)`$ for the sum of $`L(x)`$ follows by summing Banazadeh's tail estimate, <https://doi.org/10.5281/zenodo.24744616> p. 71 (11), over dyadic thresholds from $`\log X`$ to $`X^{0.57}`$ and treating smaller lengths trivially. Our estimate is unconditional.

The pointwise questions remain open. Erdős 855 asks for one cutoff that works for both arguments. The second Hardy–Littlewood conjecture asks for all integer pairs with both arguments at least two. See <https://www.erdosproblems.com/855> and <https://www.proofatlas.ai/open-problems/#problem-second-hardy-littlewood-conjecture-on-prime-counting-subadditivity>.

## A two-sided input

Let $`\Lambda`$ be the von Mangoldt function and put $`\psi(t)=\sum_{n\le t}\Lambda(n)`$. Fix $`c>0`$ and a sufficiently small $`\eta>0`$. For
$`X^{19/40}\le\tau\le X^{3/4-\eta}`$ the set of real $`z\in[X,2X]`$ satisfying

```math
|\psi(z+z/\tau)-\psi(z)-z/\tau|\ge c z/\tau
```

has measure $`\ll_{c,\eta}\tau X^{1/4+12\eta}`$, uniformly in $`\tau`$.

We extract this estimate from James Maynard, *On the difference between consecutive primes*, <https://arxiv.org/pdf/1201.1787v3#page=14> Lemma 4.2 and Proposition 5.1. Maynard credits A. S. Peck’s 1996 thesis for the earlier gap theorem and method. Equation numbers in this section refer to Maynard’s paper.

A bound on the sum of squared prime gaps alone gives no upper bound on prime counts. We use the absolute value in (83), before the restriction to prime-free intervals in (103)–(105).

Maynard denotes the moving variable by $`y`$ in (41)–(56). We write $`z`$. On each block fix $`c_{\mathrm{Per}}=1+1/\log X`$ for the Perron line, $`T_0`$ a power of two in $`[\tau\log^3 X,2\tau\log^3 X)`$ and $`T_1`$ a power of two in $`[X^{1/8},2X^{1/8})`$, independent of $`z`$. These are the dyadic conventions behind (70)–(75) and the finite union in (115). Indeed $`z^{c_{\mathrm{Per}}}\asymp X`$, and the estimates in (52)–(63) and (80) only need $`T_0\asymp\tau\log^3 X`$ and $`T_1\asymp X^{1/8}`$. For the long reference interval in (57)–(65) take $`\tau_0=X^{1/3}`$ with the same line and $`T_1`$, so the main term (42) is independent of $`\tau`$. The boundary sets of (32) are nested in $`B_{\tau_0}`$, of measure $`O_\eta(X^{21/20-1/3+\eta})`$ by (33). For the actual short intervals $`X^{19/40}\le T_0\le X^{3/4-\eta/2}`$ eventually. Thus the height subdivision has only $`O(\log X)`$ fixed dyadic intervals, with integer unit slabs taken half-open. We use the basic lemma and the large-value proposition as stated.

Use $`x=X`$ and the small parameter $`\eta`$ in Maynard's (17). Outside the support of $`E_6`$, of measure $`O_\eta(X^{43/60+\eta})`$ by (108), (83) implies some term $`E`$ is at least a constant times $`X/(\tau(\log X)^{4k+1})`$. Here $`k=60`$ is the fixed decomposition parameter and $`x_1\asymp X`$ by (93). Bound (84) forces $`R(T)\gg_c x_1^{1-\sigma}(\log x_1)^{-4k-1}`$ as in (110), excluding case (i) of Proposition 5.1 for large $`X`$. In Maynard's notation (87)–(92), $`R(T)`$ counts the unit intervals in one size class, $`R^*(T)`$ counts their additive quadruples, and $`x_1^\sigma`$ is the product of the size parameters.

Divide the second and fourth moment estimates (85)–(86) by the square and fourth power of the threshold, respectively. Take the smaller bound, keeping $`x_1`$ in powers involving $`\sigma`$. Using a smaller exponent in the moment estimates absorbs fixed powers of logarithms into $`X^\eta`$. The union over the polynomial, size and height classes of (70)–(75) costs another $`X^\eta`$, as in (111)–(115). This bounds the measure outside the exceptional support by

```math
O_{c,\eta}\left(X^{2\eta}\sup \min\lbrace x_1^{2\sigma-1}R(T),\ x_1^{4\sigma-3}R^*(T)\rbrace \right).
```

The supremum is restricted by (110). The alternatives in Proposition 5.1 at <https://arxiv.org/pdf/1201.1787v3#page=19> apply because (76)–(79) and (93) imply (127). In cases (ii) and (iii) the minimum is $`\ll T_0 X^{1/4+8\eta}`$, with $`T_0\ll\tau(\log X)^3`$. Finally $`43/60<19/40+1/4`$. This proves the assertion.

## Uniform control of prime-rich intervals

We prove a stronger estimate that allows either endpoint, or any point in the interval, to move. Take $`X`$ a large power of two. For an integer $`m\in[X,2X]`$ define $`M_X(m)`$ as the largest integer $`1\le h\le X^{0.57}`$ for which there is an integer $`x`$ with

```math
x\le m\le x+h,\qquad \psi(x+h)-\psi(x)\ge 1.7h .
```

Set $`M_X(m)=0`$ if there is none. We claim

```math
\sum_{X\le m\le 2X}M_X(m)\ll_\varepsilon X^{5/4+\varepsilon}.
```

Choose a maximizing interval for each $`m`$ with positive maximum. All starts lie in $`[X-X^{0.57},2X]`$. Lengths at most $`X^{1/4+2\eta}`$ cost $`O(X^{5/4+2\eta})`$ altogether. For a chosen length $`X^{1/4+2\eta}\lt h\le X^{0.524}`$ use the largest
$`\tau=(2X)^{19/40}(1.1)^j`$, $`j\ge0`$, with $`\tau\le x/(1.03h)`$. This exists for large $`X`$ since $`1-0.524>19/40`$. Also $`\tau\le (X/2)^{3/4-\eta}`$. Every real $`z\in[x-0.01h,x]`$ satisfies

```math
1.02h\le z/\tau\le 1.133h
```

for large $`X`$, because $`h/x=o(1)`$. Thus $`(z,z+z/\tau]`$ contains $`(x,x+h]`$ and its $`\psi`$-increment is at least $`1.4z/\tau`$. By the two-sided input applied on $`[X/2,X]`$ and $`[X,2X]`$ with $`c=0.4`$, all these $`z`$ for a fixed $`\tau`$ lie in a set of measure $`\ll_\eta \tau X^{1/4+12\eta}`$. A point $`z`$ is charged by at most $`O(X/\tau)`$ different $`m`$ for this $`\tau`$, since $`0\le m-z\le 1.01h\le 2X/\tau`$. Integrating the multiplicity counts $`0.01h`$ per chosen length. Summing over $`O(\log X)`$ values of $`\tau`$ gives $`O_\eta(X^{5/4+12\eta}\log X)`$.

It remains to control $`X^{0.524}\le h\le X^{0.57}`$. We give the details because a result for each fixed exponent need not be uniform when that exponent varies with $`X`$. Let $`F_a`$ consist of real $`u\in[X/2,4X]`$ with
$`\psi(u+u^a)-\psi(u)\ge1.2u^a`$.
Apply Gafni and Tao <https://arxiv.org/pdf/2505.24017v1#page=5> Lemma 1.1(iii) and the verification in Section 3 on the three blocks starting at $`X/2,X,2X`$. This gives $`|F_a|\ll_\eta X^{m(a)+\eta}`$ where

```math
m(a)=\begin{cases}
3(1-a)/2&1/2\lt a\le11/21,
\\ (47-42a)/35&11/21\lt a\le23/42,
\\ (36a^2-96a+55)/(39-36a)&23/42\lt a\le7/12 .
\end{cases}
```

We use only this range strictly above $`1/2`$. Split the lengths into bands $`[X^d,X^b]`$ using the following exact terminating decimals.

| $`d`$ | $`b`$ | $`a`$ | upper bound on $`m(a)+b`$ |
| --- | --- | --- | --- |
| 0.524 | 0.534 | 0.523 | 1.2495 |
| 0.534 | 0.546 | 0.533 | 1.2493 |
| 0.546 | 0.562 | 0.5459 | 1.2498 |
| 0.562 | 0.570 | 0.560 | 1.236 |

For any admitted $`(x,x+h]`$ in one band, $`a\lt d`$ and $`h=o(X)`$. Integrate $`\psi(u+u^a)-\psi(u)`$ over $`x\le u\le x+h`$. Each integer $`n\in(x+(4X)^a,x+h]`$ contributes at least $`x^a\Lambda(n)`$, by taking $`n-x^a\le u\lt n`$. Omitting the first $`(4X)^a`$ terms costs $`O(X^a\log X)=o(h)`$ before multiplying by $`x^a`$. The integral is therefore at least $`(1.7-o(1))hx^a`$. Outside $`F_a`$ the integrand is at most $`(1.2+o(1))x^a`$, and everywhere it is $`O(x^a\log X)`$. Hence

```math
|F_a\cap[x,x+h]|\gg h/\log X.
```

For each point $`u`$ in such an interval, $`|m-u|\le X^b`$. The overlap for a band is at most $`2X^b+1`$. Summing gives a total length $`O_\eta(X^{m(a)+b+\eta}\log X)`$ in the band. Only four fixed exponents have been used.

Summing over the four bands and taking $`\eta`$ sufficiently small compared with $`\varepsilon`$ proves the bound for $`M_X`$.

## Applying the estimate to subadditivity

Work on $`X\le x<2X`$. For all large $`X`$, every length at which strictness fails is less than $`X^{0.57}`$. Indeed partition $`(x,x+h]`$ into consecutive pieces of integer length $`\lfloor X^{0.568}\rfloor`$ and a possible shorter remainder. For each full piece beginning at $`u`$, its length belongs to $`[u^{17/30+0.0005},u^{0.99}]`$ since $`X\le u\le4X`$. Guth and Maynard <https://arxiv.org/pdf/2405.20552#page=2> Corollary 1.3 thus gives

```math
\pi(x+h)-\pi(x)\le h/\log x+o(h/\log^2 X)
```

for $`h\ge X^{0.57}`$, since the entire remainder is negligible. The ordinary two-term prime number theorem gives $`\pi(h)\ge h/\log x+(1+o(1))h/\log^2 x`$ for these $`h\le x`$. This proves strictness. For $`X^{1/4}\le h\le X^{0.57}`$ a failure of strictness implies

```math
\psi(x+h)-\psi(x)\ge(\log X)\pi(h)\ge1.7h
```

by the prime number theorem. Thus $`L(x)\le X^{1/4}+M_X(x)`$, and dyadic summation gives the result.

## Prime-index consequence

Write $`p_i`$ for the $`i`$th prime and $`q_n=p_{n+1}-1`$ for $`n\ge1`$, $`q_0=0`$. Let $`Q(n)`$ be the maximum of $`\sum_i q_{r_i}`$ over compositions $`\sum_i r_i=n`$ into positive parts, with $`Q(0)=0`$. Let $`T(n)`$ be the largest value of $`n-\max_i r_i`$ among all maximizing compositions, including ties.

**Corollary.** For every $`\varepsilon>0`$,

```math
\sum_{1\le n\le N}\big(Q(n)-q_n+T(n)\log(2n)\big)\ll_\varepsilon N^{5/4+\varepsilon}.
```

For $`i\ge1`$, $`q_i`$ is the largest integer with prime count $`i`$. Testing subadditivity at $`q_i,q_j`$ gives $`q_i+q_j\le q_{i+j}`$. Conversely, this last inequality implies subadditivity for any $`x,y`$ with prime counts $`i,j`$ by monotonicity. Iterating the inequality shows it is equivalent to $`Q=q`$. The definitions and a pointwise estimate for the residual appear in F. Banazadeh <https://doi.org/10.5281/zenodo.25054127> §15, especially Theorems 15.15 and 15.23. Here the estimate sums over all indices without a restriction on the residual size.

The prime number theorem gives $`q_n/n=f(n)+o(1)`$, where $`f(s)=\log s+\log\log s-1`$. Thus $`Q(t)/t\le\max_{1\le s\le t}q_s/s=f(t)+o(1)`$, by eventual increase of $`f`$ and boundedness on each fixed finite prefix of the sequence of ratios. For large $`n`$ the largest part of every optimum exceeds $`n/2`$, since otherwise its value divided by $`n`$ would be at most $`f(n/2)+o(1)=f(n)-\log2+o(1)`$.

The term with $`T(n)=0`$ contributes zero. Otherwise take $`t=T(n)>0`$, $`v=p_{n+1}`$, $`u=p_{n-t+1}`$, $`h=v-u`$. The remaining parts must themselves be optimal, so

```math
t\le h\le Q(t),\qquad Q(n)-q_n=Q(t)-h,\qquad \pi(v)-\pi(u)=t.
```

Let $`X`$ be a power of two with $`X\le v<2X`$. Then $`u\asymp X`$ and $`u\ge p_{\lfloor n/2\rfloor}`$. If $`h\ge X^{0.57}`$ then $`t\to\infty`$. The partition into full pieces and a remainder used above also applies with starting point $`u`$, and gives $`t\le h/\log u+o(h/\log^2 X)`$, or $`h/t\ge\log u-o(1)`$. But

```math
Q(t)/t\le f(n/2)+o(1)\le\log u-1+o(1)
```

by the asymptotic formula for the primes, a contradiction. For $`h\lt X^{0.57}`$ we have $`t\le X^{0.57}`$, so $`h\le Q(t)\le(0.57+o(1))t\log X`$ uniformly. Hence
$`\psi(v)-\psi(u)\ge t\log u\ge1.7h`$
for large $`X`$. This interval contains $`v`$, giving $`t\le h\le M_X(v)`$. The endpoints $`v`$ are distinct as $`n`$ varies. The asserted bound follows on summing, since $`Q(t)\ll t\log(2n)`$, $`p_{N+1}\ll N\log(2N)`$, and powers of logarithms can be absorbed in $`N^\varepsilon`$.
