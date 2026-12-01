# A positive proportion of starts can be paired in one-step mergers

Write $h(n)=n+\tau(n)$ and let $R(X)$ be the number of distinct coalescence components meeting the integers up to $X$. For positive integers chosen by height, the density with $3\mid h(n)$ is $1/3+c$, where

```math
 c=\frac{1}{13}\prod_{p\ne3}\left(1-\frac{1}{p^2+p+1}\right).
```

In particular, the density excess is about $0.06090$. For all large $X$ one can find at least $(c/2-o(1))X$ disjoint pairs of starts in $[X,2X)$ merging in one step, all at multiples of three. At least $(c-o(1))X$ integers in the same interval have no predecessor. For any $0<\epsilon<\log2$, there is $b_\epsilon>0$ such that

```math
 R(X)\le \log X-b_\epsilon(\log X)^{\log2-\epsilon}
```

for all sufficiently large $X$. This improves the additive term in Li's unconditional bound $R(X)\le\log X+2\gamma+o(1)$. The full conjecture asserts $R(X)=1$ for every $X$. [Li, Theorem 3.4](https://arxiv.org/abs/2606.17926)

## The excess at multiples of three

For any prime $p$, the density of integers for which $v_p(n)\equiv2\pmod3$ equals $1/(p^2+p+1)$, by summing a geometric series. The product $C=13c$ is the density of integers for which no prime other than 3 has such an exponent. The local conditions are independent for any fixed finite set of primes by the Chinese remainder theorem and truncation of the exponents. Primes above a cutoff $P$ affect at most a proportion $\sum_{p>P}p^{-2}$ of the integers up to $X$, since all affected integers are divisible by the square of such a prime. This justifies the infinite product and its independence of the exponent of 3.

Let $\chi$ be the nonprincipal character modulo 3. The multiplicative function $f(n)=\chi(n)\chi(\tau(n))$ has mean zero. Indeed $f(p)=-\chi(p)$ for every prime. Thus $`f=(\mu\chi)*g`$ under Dirichlet convolution, where $g(p)=0$ and $|g(p^a)|\le a+1$. To see this, convolve $f$ with the completely multiplicative function $\chi$, which is the convolution inverse of $\mu\chi$. The function $g$ satisfies $\sum_n |g(n)|/n<\infty$ by its Euler product. The fixed-modulus Möbius estimate $\sum_{n\le x}\mu(n)\chi(n)=o(x)$ now gives the assertion by dominated convergence in the convolution sum. [Davenport's estimate](https://doi.org/10.1093/qmath/os-8.1.313) · [Fixed-modulus instance of the Möbius Siegel–Walfisz estimate](https://math.dartmouth.edu/~stevefan/papers/The%20Davenport-Halberstam%20Theorem%20for%20Mobius%20Function.pdf)

The density of $n$ with both $n$ and $\tau(n)$ coprime to 3 is $2C/3$. Among these, $3\mid h(n)$ precisely when $f(n)=-1$. Off this set $f(n)=0$. Its zero mean therefore gives density $C/3$ for this contribution. For $3\mid n$, the image is a multiple of 3 exactly when $3\mid\tau(n)$. The complementary event $3\mid n$, $3\nmid\tau(n)$ has density $(1/3-1/13)C$ by the exponent calculation. Adding gives $C/3+1/3-(1/3-1/13)C=1/3+c$. A density has the same limit on dyadic intervals by subtraction.

## Counting disjoint pairs and missing targets

Choose all inputs in $[X,2X)$ whose images are multiples of three. There are $(1/3+c+o(1))X$. All their targets lie in $[X,2X+D]$ with $D=\max_{n\le2X}\tau(n)=X^{o(1)}$. This provides at most $X/3+o(X)$ different slots. A slot with $a\ge1$ inputs supplies $\lfloor a/2\rfloor\ge(a-1)/2$ disjoint pairs, proving the merger count. The pairs can all be taken at distance at most $(\log X)^{\log2+\epsilon}$ after losing $o(X)$ of them: the ambient normal order of $\log\tau(n)$ bounds the two increments except at $o(X)$ starts, and the difference of those increments is the distance between the two starts.

Conversely, the $2X/3+O(1)$ nonmultiples of three in $[X,2X)$ can draw predecessors only from $[X-D,2X)$. The number of inputs there with image outside the multiples of three is $(2/3-c+o(1))X$. Thus at least $(c-o(1))X$ of the nonmultiples have no predecessor at all.

## A saving in the component bound

Take one representative at or below $X$ in each of the $R(X)$ components and follow its forward orbit through $[X,2X)$. These trajectories are disjoint. Each one contributes at least $X-D$ to the sum of the jumps that start in the interval, by telescoping. With the possible exception of the initial vertex $X$, no visited integer in this interval can be a vertex without a predecessor.

For fixed $0<\epsilon<\log2$, at all but $o(X)$ integers in $[X,2X)$ one has $\tau(n)\ge(\log X)^{\log2-\epsilon}$. For example $\tau(n)\ge 2^{\omega(n)}$ and the Hardy–Ramanujan normal order of $\omega(n)$ suffice. Hence the vertices without predecessors exclude at least $(c-o(1))X(\log X)^{\log2-\epsilon}$ of the total jump length available to these trajectories. The classical Dirichlet divisor estimate gives $\sum_{X\le n\lt2X}\tau(n)=X\log X+O(X)$. Combining the inequalities and using $D=X^{o(1)}$ proves the component bound, for instance with $b_\epsilon=c/2$ for sufficiently large $X$. [Normal-order and passage estimates for this map](orbit-normal-order.md)

**Remaining question.** The surplus counts mergers among starts chosen anywhere in the interval. The argument supplies no lower bound for mergers among the specific trajectories that entered from below $X$. It is this smaller family whose continuing mergers would establish the conjecture.
