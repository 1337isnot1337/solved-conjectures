# Squarefree sumsets with bounded doubling

**Partial theorem for Erdős #1109.** Suppose $A$ is a nonempty subset of $[1,N]$ and all its pairwise sums, including doubles, are squarefree. For each fixed real $K\ge1$ and each $\eta>0$, if $|A+A|\le K|A|$, then
```math
 |A|\ll_{K,\eta} (\log(3N))^{(2+\eta)\lfloor\log_2 K\rfloor}.
```
In particular the stronger, polylogarithmic estimate proposed by Erdős and Sárközy holds for every fixed doubling constant. The previously recorded progression-in-the-sumset argument gave an exponential in the square of $\log\log N$ for fixed $K$. The unrestricted conjecture includes sets with unbounded doubling. [Original problem](https://www.erdosproblems.com/1109) · [Earlier repository estimate](../erdos-open-problem-screening/1109-additive-energy.md)

## Dense subsets of arithmetic progressions

Fix $0<\delta\le1$. Suppose an arithmetic progression $u+di$, with $i$ ranging over an interval of $L$ consecutive integers and $d\ne0$, contains members of $A$ at $\ge\delta L$ indices. Then for every $\eta>0$,
```math
 L\ll_{\delta,\eta}(\log(3N))^{2+\eta}.
```

If the progression contains at least two marks, then $|d|\le N$ since both marks lie in $[1,N]$. Take $Q=\lceil C\log(3N)\rceil$ with a sufficiently large absolute $C$. There are $\gg Q/\log Q$ primes in $(Q,2Q]$ coprime to $d$. Indeed the prime number theorem gives $\gg Q/\log Q$ primes in total, while at most $\log N/\log Q$ of them divide $d$.

Choose $0<\sigma<\min(\eta,1/2)$ and put $H=\lceil Q^{2+\sigma}\rceil$. If $L\ge H$, partition the indices into intervals of lengths in $[H,2H)$ by merging any final remainder into the preceding block. Some block contains a set $B$ of marked indices of size at least $\delta H$. Write $F(t)=\sum_{j\in B}\exp(2\pi \mathrm{i}jt)$, where $\mathrm{i}$ is the imaginary unit.

For each of the retained primes $p$, the indices occupied by $B$ lie in at most $(p^2-1)/2$ residue classes modulo $p^2$. Indeed the affine map $i\mapsto u+di$ is invertible on residues. An occupied image residue excludes its negative, and zero is excluded by the diagonal sum. Writing $r_j$ for the residue counts of $B$, Parseval on the cyclic group and Cauchy–Schwarz give
```math
 \sum_{h=1}^{p^2-1}|F(h/p^2)|^2
 =p^2\sum_j r_j^2-|B|^2\ \ge\ |B|^2 .
```

For $p\nmid h$, apply the square-modulus large sieve with coefficients $1_B$, modulus parameter $2Q$ and interval length at most $2H$. Baier and Zhao's Theorem 1 gives, for any $\rho>0$, a bound
```math
 \ll_\rho (QH)^\rho (Q^3+H+H\sqrt Q)|B|.
```
Here we only used the first branch in the minimum in that theorem. For $p\mid h$, the nonzero frequencies reduce to fractions with denominator $p$. The ordinary additive large sieve bounds their contribution by $O((H+Q^2)|B|)$ since these reduced fractions are spaced by at least $1/(4Q^2)$ on the circle. [Baier–Zhao, equations (1.2) and (1.7)](https://arxiv.org/abs/math/0512271)

Since $\sigma<1/2$, the bracket in the first bound is $O(Q^3)$. Take $\rho$ small enough that $(QH)^\rho\ll Q^{\sigma/3}$. After summing the lower bound over the primes and cancelling $|B|$, we obtain
```math
 |B|\ll_{\sigma}Q^{2+\sigma/3}\log Q.
```
This contradicts $|B|\ge\delta H$ for sufficiently large $Q$. The cases of bounded $N$ or fewer than two marks are absorbed into the constant (for bounded $N$ use $\delta L\le N$). This proves the progression estimate. Its uniformity in the translation matters because the indexed progression need not lie inside $[1,N]$.

## Passing from progression fibers to the set

Put $m=|A|$. For $m=1$ the bound holds directly. Choose $0<\epsilon\le1$ small enough that $\lfloor\log_2 K+\epsilon\rfloor=\lfloor\log_2 K\rfloor$. Green and Tao's Theorem 1.7 covers $A$ by at most $T=O_K(1)$ translates of a progression of rank $r\le\lfloor\log_2 K\rfloor$ and volume $V\le m$. One translate contains at least $m/T$ distinct marks. For each such mark take one representing point in the index box of side lengths $L_1,\ldots,L_r$. The chosen representatives occupy at least a fraction $1/T$ of the box. This argument also works if the progression has repeated representations. [Green–Tao, Definition 1.1 and Theorem 1.7](https://arxiv.org/abs/math/0511069)

For each coordinate $j$ some line of the box in that direction has at least $L_j/T$ chosen representatives. They give distinct marks on an arithmetic progression. A zero step allows at most one representative on that line and then $L_j\le T$. For each nonzero step the progression estimate gives $L_j\ll_{K,\eta}(\log(3N))^{2+\eta}$. Finally $m\le TV=T\prod_j L_j$. Rank zero gives $m\le T$. This proves the theorem.

The next obstruction is that a Sidon set can have doubling comparable to its size. The argument requires a positive fraction of the marks to occupy one progression of bounded rank. The squarefree condition alone has yet to supply such a concentration or an alternative estimate for dispersed sets. [Truncated-sieve Sidon construction](../erdos-open-problem-screening/1109-sidon-sieve.md)
