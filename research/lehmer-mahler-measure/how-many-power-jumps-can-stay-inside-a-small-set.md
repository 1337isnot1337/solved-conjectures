# How many power jumps can stay inside a small set?

In $`\mathbb F_p`$ take the $`2n`$ equally likely labeled jumps $`\pm x^i`$, $`0\le i\lt n`$, for $`x\ne0`$. From a uniformly chosen point of a nonempty set $`A`$ of size $`k`$, let $`\Phi(A)`$ be the probability of leaving $`A`$. Write $`b_m`$ for the largest number of sites among $`1,x,\ldots,x^{m-1}`$ whose binary subset sums are all distinct. At every prime, for $`1\le m\le n`$,

```math
     1-\Phi(A)\le\frac{n+m-1}{n b_m}\log_2 k.                         \qquad (1)
```

In particular, assume $`n\le C\log p`$ and $`\mathop{\mathrm{ord}}_p(x)\ge n`$. Uniformly at every sufficiently large prime and for large $`n`$,

```math
 1-\Phi(A)\ll_C
 \frac{\log k}{n}\left(\frac{\log n}{\log\log n}\right)^3.            \qquad (2)
```

Thus almost every labeled jump leaves $`A`$ whenever its log size is little-oh of $`n(\log\log n/\log n)^3`$. The proof uses the established lower bound for $`b_n`$ in (1) with $`m=n`$. [Rank of the powers at logarithmic width](three-fixed-block-constructions-for-every-prime-cycle.md#an-unconditional-product-at-logarithmic-width)

## Counting the internal jumps

For a jump $`d`$ put $`e_d=|(A+d)\setminus A|/k`$. The fractions for $`d`$ and $`-d`$ agree, so $`\sum_{i<n}e_{x^i}=n\Phi(A)`$. If $`D`$ is any dissociated list of jumps, its independent fair binary sum has entropy $`|D|\log2`$ in nats. Adding an independent uniform point in $`A`$ can only increase entropy. Starting instead with this uniform point and adding the bits one at a time, each adds at most $`e_d\log2`$ to the entropy: before the other bits are added the two possible translates agree on mass $`1-e_d`$, and independent noise decreases the information about that bit. Consequently

```math
               \sum_{d\in D}(1-e_d)\le\log_2 k .
```

Choose a dissociated exponent set $`I\subseteq[0,m)`$ of size $`b_m`$. Each $`(I+j)\cap[0,n)`$ is still dissociated, since translating the exponents rescales the powers. Over the $`n+m-1`$ shifts $`1-m\le j\lt n`$ each site occurs exactly $`b_m`$ times. Summing the last inequality gives (1). This counting step is the same for $`x`$ of small order and for repeated labels. [Entropy of a fair bit on two translates](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

Let $`Y=|S_n|`$ count all binary sums. One always has $`Y\le\sum_{j=0}^{b_n}\binom nj`$. Thus a lower bound $`\log Y\ge c n`$ gives $`b_n\ge c' n`$ with $`c'>0`$ depending only on $`c`$. Formula (1) now gives $`1-\Phi(A)\le 2\log_2 k/(c'n)`$. Conversely, if $`1-\Phi(A)\ge\kappa>0`$ on even one set, then $`b_n\le2\log_2 k/\kappa`$. In particular $`\log k=o(n)`$ forces $`\log Y=o(n)`$. [Binomial bound via lexicographic representatives](growth-between-consecutive-layers-of-prime-cycle-subset-sums.md)

At widths $`n\asymp\log p`$ one may prescribe **any fixed conductance threshold** $`0<c_*<1`$. A uniform positive binary rate gives $`\Phi(A)\ge c_*`$ on every nonempty $`A`$ of size at most $`p^\eta`$ for sufficiently small fixed $`\eta>0`$. For the converse, choose an integer $`K`$ with $`2^{-K}<c_*`$. Independent uniform digits in $`[0,2^K)`$ give a law supported on at most $`Y^K`$ points with total variation defect at most $`2^{-K}`$ under each jump, by shifting its single digit. Averaging its level sets gives a set of size at most $`Y^K`$ and conductance at most $`2^{-K}`$. Consequently the expansion hypothesis forces $`Y>p^{\eta/K}`$. Both implications apply at each individual mark. They preserve an allowance of $`O_\epsilon(X^\epsilon)`$ primes carrying any exceptional eligible mark after adjusting the positive size and growth exponents for each $`\epsilon`$. [Level-set proof and graph definitions](which-graph-measures-growth-of-binary-sums-in-a-prime-cycle.md)

## The whole digit sumset from one cut

For an arbitrary list $`a_1,\ldots,a_n`$ in a finite abelian group let $`S_{n,Q}`$ be its sumset with digits $`0,\ldots,Q-1`$, where $`Q\ge2`$ is an integer. Use $`e_i=e_{a_i}`$ and $`\epsilon=n^{-1}\sum_i e_i`$. Then

```math
 |S_{n,Q}|\le k\prod_{i=1}^n(1+(Q-1)e_i)
                 \le k(1+(Q-1)\epsilon)^n.                            \qquad (3)
```

Indeed, $`B_i=\{0,a_i,\ldots,(Q-1)a_i\}`$ satisfies $`|A+B_i|\le k(1+(Q-1)e_i)`$: after the first translate each successive translate adds at most $`k e_i`$ points by comparison with its predecessor. Plünnecke's inequality for different summands gives some nonempty $`X\subseteq A`$ with $`|X+\sum_i B_i|\le |X|\prod_i(|A+B_i|/k)`$. Any one element of $`X`$ gives a translate of the entire digit sumset inside this set. The arithmetic-geometric mean inequality finishes (3). In the binary case this gives directly $`\Phi(A)\ge (Y/k)^{1/n}-1`$, including when $`\log k`$ is a fixed fraction of $`n`$. [Gyarmati, Matolcsi and Ruzsa, Theorem 1.2](https://arxiv.org/pdf/0810.1488#page=1)

There is also a covering by translates of $`A`$ itself. Apply the same theorem starting with $`-A`$, whose escape fractions agree with those of $`A`$. For the resulting $`X\subseteq -A`$, put $`W=X+S_{n,Q}`$ and $`K=\prod_i(1+(Q-1)e_i)`$. A uniform point of $`W`$ falls in $`s+X`$ with probability at least $`1/K`$ for every $`s\in S_{n,Q}`$. Taking $`\lceil K\log(2|S_{n,Q}|)\rceil`$ independent points leaves fewer than one missed element in expectation. For some selection every $`s`$ therefore belongs to a translate of $`-X\subseteq A`$ by one of the selected points.

## A short relation at the observed multiplier

For the geometric list suppose $`2\le Q<p`$ and $`m\le n`$. Some interval of $`m`$ consecutive sites has mean escape fraction at most $`\gamma=n\Phi(A)/(n-m+1)`$, by averaging the $`n-m+1`$ intervals. If all $`Q^m`$ digit words on it were distinct, (3) restricted to these sites would force $`Q^m\le k(1+(Q-1)\gamma)^m`$. Hence

```math
 m\log\frac{Q}{1+(Q-1)\gamma}>\log k
 \quad\Longrightarrow\quad
 F(x)=0\pmod p,\qquad \deg F\lt m,\qquad
 0\lt\|F\|_\infty\lt Q                                                     \qquad (4)
```

for some primitive integer polynomial $`F`$. Subtract two distinct equal-value words, remove their common power of $`x`$, and divide by the content, which is coprime to $`p`$. If $`\varphi(\mathop{\mathrm{ord}}_p x)\ge m`$ every marked irreducible factor of $`F`$ is noncyclotomic: a marked $`\Phi_r`$ would imply $`\mathop{\mathrm{ord}}_p x\mid r`$ and $`\varphi(\mathop{\mathrm{ord}}_p x)\le\varphi(r)<m`$.

For instance take $`n\asymp\log p`$ and consider all marks admitting $`|A|\le k`$ and $`\Phi(A)\le\epsilon`$, where $`\log k\to\infty`$, $`k\le p`$ and $`\epsilon\to0`$. Choose integers $`Q\to\infty`$ with $`Q\epsilon\to0`$ and $`\log Q=o(\log k)`$. Take $`m=\lfloor\log k/\log(Q/(1+2(Q-1)\epsilon))\rfloor+1`$. Then $`m=(1+o(1))\log k/\log Q=o(n)`$, so $`\gamma\le2\epsilon`$ eventually. The same list of at most $`(2Q-1)^m=k^{1+o(1)}`$ coefficient strings works for all these marks at the prime. Each nonzero string has at most $`m-1`$ roots there, giving at most $`k^{1+o(1)}`$ possible multipliers. The estimate records the degree and coefficient size of an actual relation even in ranges where the count alone gives little information.
