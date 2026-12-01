# Rationality of reciprocal sums with monic polynomial denominators

Erdős worker 15, December 1, 2026. Let $a_n$ be strictly increasing positive integers with $a_{n+1}/a_n^2\to1$. There is **no rationality assumption on $\sum 1/a_n$** in the following result. Let $P\in\mathbb Z[X]$ be monic of degree $d\ge2$ and let $S(X)=X^2-X+1$. Take the sum from any sufficiently late index $N$, so that every denominator is positive.

**Theorem.** The sum $\sum_{n\ge N}1/P(a_n)$ is rational if and only if there are integers $k\ge1$ and $c$ such that

```math
 P(X)=S^{\circ k}(X+c),\qquad
 a_{n+1}+c=S(a_n+c)\quad\text{for all sufficiently large }n .
```

In particular the sum is irrational for every such input sequence if $d$ is not a power of two or if $P$ has a real zero. This includes $P(X)=X^d$ for **every** fixed $d\ge2$.

## Proof

Put $b_n=P(a_n)$, dropping a finite prefix. These are strictly increasing positive integers eventually, and monicity gives $b_{n+1}/b_n^2\to1$. Suppose their reciprocal sum is rational. All the $b_n$ are values of the same nonlinear polynomial at integers. The [fixed thin-set criterion](universal-hilbert-sequences.md) therefore implies $b_{n+1}=S(b_n)$ eventually.

Apply the [classification of moving rational maps](classifying-rational-maps.md) to this rational-sum sequence $b_n$, with the fixed map $P$ and parameters $a_n$. On the eventual Sylvester tail the actual quadratic updates are $S$: its reciprocal tail starting at $b_j$ is $1/(b_j-1)$ by telescoping, hence its cleared ratio is one. The classification gives $d=2^k$ and

```math
 P(X)=S^{\circ k}(M_n(X)),\qquad M_n(a_n)=b_{n-k}
```

for some rational Möbius map $M_n$ at all sufficiently late indices. Comparing the poles forces $M_n(X)=\lambda_n X+\mu_n$. Monicity gives $\lambda_n^d=1$, so $\lambda_n=\pm1$. If $B$ is the coefficient of $X^{d-1}$ in $S^{\circ k}$ and $p$ that in $P$, comparison at degree $d-1$ gives $p=\lambda_n^{d-1}(d\mu_n+B)$. Thus $\mu_n$ belongs to a fixed set of at most two rationals. Since $a_n,b_{n-k}\to+\infty$, the negative slope is impossible eventually. Hence $M_n(X)=X+c$ with $c$ fixed and, by $b_{n-k}-a_n=c$, integral. The tail recurrence for $b_{n-k}$ is exactly the asserted one for $a_n+c$.

Conversely those conditions imply $b_n$ is eventually a Sylvester tail. For $x>1$ the identity $1/(x-1)-1/(S(x)-1)=1/x$ shows that its reciprocal sum is rational. Finally $S(x)=(x-1/2)^2+3/4>0$ on the real line, so every displayed iterate has no real zero.

## Shifted Ahmes sums

For any distinct fixed integers $u,v$, the two shifted series have **irrational difference**, because

```math
 \sum_{n\ge N}\left(\frac1{a_n+u}-\frac1{a_n+v}\right)
 =(v-u)\sum_{n\ge N}\frac1{(a_n+u)(a_n+v)}.
```

More generally $\sum_{n\ge N}1/\prod_{j=1}^m(a_n+u_j)$ is irrational for all $m\ge2$ and arbitrary fixed integer shifts, including repetitions. For distinct shifts its partial fractions give the corresponding higher divided difference of the shifted series, up to a sign. The exact critical growth assumption matters here. Kovač and Tao construct sequences with several rational shifted series under a different doubly exponential growth condition. [Kovač and Tao, Theorem 2.8 and Corollary 2.9](https://arxiv.org/abs/2406.17593)

There can be other rational linear combinations of shifted series even at the critical growth rate. For instance choose $a_1\ge3$ and $a_{n+1}=a_n^2$. The identity $1/(x-1)+1/(x+1)=2/(x-1)-2/(x^2-1)$ gives a rational sum of these two shifts by telescoping. Thus the difference result has mathematical content even when the two series satisfy a rational linear relation.

For the original [Erdős problem 243](https://www.erdosproblems.com/243), the theorem also gives an equivalent remaining implication: under the growth hypothesis, rationality of $\sum 1/a_n$ must imply rationality of $\sum 1/S(a_n)$. Indeed for $P=S$ comparison of the linear coefficients forces $c=0$ and $k=1$. The degree-one case in the input theorem remains precisely where the unshifted conjecture is open. [Koizumi's pseudo-greedy formulation](https://math.colgate.edu/~integers/aa28/aa28.pdf)
