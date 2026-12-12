# Counting short returns across rational targets

The continuum question in [Erdős #261](https://www.erdosproblems.com/261) asks whether **some rational** has continuum many representations as a sum of distinct terms $j/2^j$. The bounds here are upper bounds. Even a very sparse sequence of binary choices could give continuum many paths.

Write $x=p/(q2^v)$ in lowest terms with $q$ odd. At step $K$ of a representation, call it a **branch** if either digit can be followed by a valid continuation, allowing finite sums too. Fix $q$ and let $B_q(X,t)$ be the set of integers $X\le K\lt 2X$ for which **some** such target and **some single path** have branches at $K$ and $K+t$, with $v\le K$. We allow intervening branches. Throughout this note logarithms have base two.

**Theorem.** For $X\ge 2$ and every integer $t\ge 1$,
```math
 \#B_q(X,t)\ll_q (X2^t)^{1/4}(\log X)^2 .
```
Consequently, for every fixed rational $x$, the number of branches up to step $T$ on any path is at most
```math
 \frac{T}{3\log T}
 \left(1+O_x\left(\frac{\log\log T}{\log T}\right)\right).
```
This improves the leading constant $2/3$ in [Yu, version 5, Appendix A, Corollary S3](https://zenodo.org/records/25107538/files/main.pdf) to $1/3$. The extra ingredient is a count of possible **starting positions**. It uses the bounded total variation of a binary digit correction on suitably spaced starts.

## Exact transition equation

Write $e_j$ for the chosen digits. The scaled residual
```math
 R_j=2^j\left(x-\sum_{i=1}^j i e_i 2^{-i}\right)
```
is in $[0,j+2]$, and $R_j=2R_{j-1}-je_j$. The intervals for the two choices cover the full preceding interval, so any residual in range admits a continuation. The error tends to zero on the original scale. The branch condition is $K\le 2R_{K-1}\le K+2$.

As in Yu's equation (3), complement the entire representation if needed to take digit one at $K$. At $K+t$ take digit one as well, changing that digit and its continuation if needed. Then $R_K=c/q$ and $R_{K+t}=b/q$ with integers $0\le c,b\le 2q$. Encode the $t$ digits after $K$ by the odd integer $N=\sum_{j=1}^t e_{K+j}2^{t-j}$. Write
```math
 S(N)=\sum_{i\ge 0} i\,2^i\,\mathrm{bit}_i(N)
     =\sum_{i\ge 1}2^i\left\lfloor N/2^i\right\rfloor .
```
Each bit in position $j$ contributes $2^j$ in each of the first $j$ floor terms, proving the identity. In particular $S$ is nondecreasing. Iterating the residual recursion gives
```math
 C:=\frac{2^tc-b}{q}=(K+t)N-S(N),\qquad
 KN\le C\le (K+t)N .
 \tag{1}
```
Thus $c\ge 1$. Since $K\ge v$, the residual at $K$ differs from $2^K x$ by an integer, so $\gcd(c,q)=1$. Conversely, any such solution of (1) with odd $1\le N\lt 2^t$ gives the required pair. Use $x=(qK+c)/(q2^K)$, take zeros before $K$, then digit one and the word for $N$. From the final residual $b/q$ the recursion backwards keeps every intermediate state in range. Both indicated steps allow either digit. The reduced odd denominator is exactly $q$.

## Counting the starts for fixed endpoints

Fix $c,b$. We may assume $t\le 3\log X$, since beyond this the bound is trivial. Put
```math
 H=2^t/X,\qquad D=(X^2/H)^{1/4}\ge 1 .
```
The goal is $O_q((X/D)(\log X)^2)$. By (1), $N\le 2H$, and each $N$ fixes $K$. This proves the bound when $H\le X^{2/3}$, since then $H\le X/D$. Henceforth $H\gt X^{2/3}$, so $D^3\le X$. For sufficiently large $X$ depending on $q$ we have $C\asymp_q XH$.

Choose one solution $N_K$ for each possible $K$. Write
```math
 N_K=F(K)+E_K,\qquad F(u)=\frac{C}{u+t},\qquad
 E_K=\frac{S(N_K)}{K+t}.
```
Group the starts by residue modulo $t+1$, in increasing order within each group. For consecutive starts $K,K+h$ in a group, $h\ge t+1$, hence
```math
 N_{K+h}\le\frac C{K+h}\lt\frac C{K+t}\le N_K.
```
It follows that $E_K$ is nonincreasing in each group. Since $0\le E_K\le 2tH/X$, the sum of all drops is at most $2t(t+1)H/X$.

Discard the last start in each group and those whose next gap $h$ exceeds $D$. This costs $O((t+1)(1+X/D))$ starts. Discard also pairs with drop greater than $D^{-2}$. Their number is at most
```math
 2t(t+1)HD^2/X=2t(t+1)X/D^2 .
```
For every remaining start the integer difference $N_K-N_{K+h}$ shows that
```math
 G_h(K):=F(K)-F(K+h)=\frac{Ch}{(K+t)(K+h+t)}
```
lies within $D^{-2}$ of an integer.

Fix $1\le h\le D$. Over $[X,2X]$ the function $G_h$ is decreasing, of size $O_q(hH/X)$, and its derivative has magnitude comparable to $hH/X^2$ with constants depending only on $q$. Thus there are $O_q(1+hH/X)$ relevant integers. For each, the preimage of its $D^{-2}$ neighborhood is an interval containing $O_q(1+D^{-2}X^2/(hH))$ integer starts, by the mean value theorem. The number $M$ of remaining starts therefore satisfies
```math
 M\ll_q D+\frac{D^2H}{X}+\frac XD+
       \frac{X^2}{D^2 H}\log(2D)
 = D+\frac{X}{D^2}+\frac XD+D^2\log(2D)
```
by summation over $h\le D$. Since $D^3\le X$, the bound follows after adding the discarded starts and summing over the fixed finite set of endpoints.

## From exceptional positions to path counts

By a geometric sum, only $O_q(X/(\log X)^2)$ starting positions in this interval can return within
```math
 3\log X-16\log\log X
```
steps. For large $T$, ignore the first $T/(\log T)^2$ steps, which include the fixed exponent $v$. Cover the rest by dyadic intervals $[X,2X)$ meeting the remaining range. Each has $X\ge T/(2(\log T)^2)$, so the displayed threshold is at least $3\log T-24\log\log T$ for sufficiently large $T$. There are $O_q(T/(\log T)^2)$ exceptional positions in total. Every other gap between consecutive branches in this range exceeds that common threshold. The sum of the gaps is at most $T$, proving the claimed path bound.

In particular the number of extendible prefixes of length $T$ is at most two raised to the path bound. Indeed a binary tree in which every root-to-leaf path has at most $m$ forks has at most $2^m$ leaves, by induction at its first fork. This gives no lower bound on recurring forks for any rational. In particular the [zero-return problem for one](dyadic-branching.md) remains open.

[Exact finite check](branch.py) · [Scope and sources](continuum-sources.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1124)
