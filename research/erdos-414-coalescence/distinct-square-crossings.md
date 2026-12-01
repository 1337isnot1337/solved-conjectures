# Many paths cross a typical square in distinct residues and stay apart

**Partial theorem for Erdős 414.** Fix $0<\alpha<\log2$. For large $Y$ put $L=\log Y$, $\ell=\log L$ and $Q=2^{\lfloor\alpha\ell/\log2\rfloor}$. There exist $b,c>0$ depending only on $\alpha$ with the following property. Apart from $O_\alpha(YL^{-b})$ roots $Y\lt s\le2Y$, all but $O_\alpha(QL^{-b})$ of the deficits $1\le d\lt Q$ have both properties below for $h(n)=n+\tau(n)$ and $k=\lfloor c\log\ell\rfloor$.

1. The first step from $s^2-d$ crosses strictly above $s^2$.
2. Every point from time 0 through time $k$ on that trajectory is congruent to $s^2-d$ modulo $Q$.

Thus the indicated segments are pairwise disjoint even when compared at different iterate counts. Their first successors give $\gg_\alpha(\log Y)^\alpha$ distinct elements of Li's square frontier for almost every root. The time here counts individual applications of $h$. Traversing the whole next square annulus is a much longer operation. [Li, Propositions 5.4 and 5.8](https://arxiv.org/abs/2606.17926)

**Prior scope.** The Omega Institute's preregistration already gives an ordinary proof outline that the static frontier exceeds every fixed size on a density-one set and refutes the linear first-moment bound in Li's Remark 8.25. It uses square deficits, prime factors of multiplicity one, and distinct residues. Here the modulus grows, almost the whole interval of starts crosses, and the residues persist along actual subsequent steps. Mian and Siddique give finite measurements of the static and annular widths. [Omega issue 25602, steps 1–5](https://github.com/the-omega-institute/trureturing/issues/25602) · [Mian and Siddique, §6](https://arxiv.org/abs/2609.22298)

## Divisibility at any one offset

Uniformly for nonzero integers $|j|\le L^5$ with $-j$ not a square, the fraction of roots $Y\lt s\le2Y$ at which either $Q\nmid\tau(s^2+j)$ or $\tau(s^2+j)>L^4$ is $O_\alpha(L^{-b_0})$ for some $b_0>0$.

The upper bound on size follows from the uniform first moment in the [square-neighbor proof](square-neighbor-delay.md). The same divisor-pairing proof applies verbatim to both signs when $-j$ is nonsquare. The terms are positive, the primitive quadratic character is nonprincipal with conductor at most $4|j|$, and $\log(2|j|+2)\ll\log(2L)$ in the expanded range. The exceptional proportion is $O(L^{-3}(\log(2L))^A)$.

For divisibility, choose fixed $0<\delta<1-\alpha/\log2$. Retain primes in the interval

```math
 P_0=\exp(L^\delta)\lt p\le Z=Y^{1/\ell^2}.
```

For large $Y$ these primes are coprime to $2j$. Let $N$ count the retained primes which divide $s^2+j$ to exponent exactly one. For each retained prime the exact proportion of residue classes modulo $p^2$ satisfying this condition is

```math
 u_p=(1+\chi(p))(1/p-1/p^2),
 \qquad \mu=\sum_{P_0\lt p\le Z}u_p=(1-\delta)\ell+O(\log\ell).
```

Here $\chi$ is the character above. For the last equality, Mertens' estimate gives $\log\log Z-\log\log P_0=(1-\delta)\ell-2\log\ell$. The character contribution is $O(1)$ uniformly. Indeed at all $x\ge P_0$ its conductor is at most $(\log x)^{6/\delta}$ for large $Y$. Siegel–Walfisz for nonprincipal character sums over primes, followed by partial summation, bounds the corresponding reciprocal sum. [Koukoulopoulos, *The Distribution of Prime Numbers*, Chapter 12](https://dms.umontreal.ca/~koukoulo/documents/publications/primes.pdf)

For fixed $0\lt r<1$, averaging over the integer roots in the dyadic interval gives

```math
 \mathbb E r^N \le \exp(-(1-r)\mu)+O(L^{-3}).
```

We include the truncation argument because the prime divisibilities on an interval are not exactly independent. Use the even Bonferroni truncation of $(1-(1-r))^N$ through $M=2\lceil C\ell\rceil$, with $C$ a sufficiently large absolute constant. This is an upper bound, as follows also by Taylor's formula on $[0,1]$. Its terms are $(r-1)^i\binom Ni$. For any selected $i$ distinct primes the Chinese remainder theorem gives the product of their local probabilities plus an error $O((2Z)^i/Y)$, by counting the at most $(2Z)^i$ qualifying residue classes in the interval. Summing these errors through $M$ gives $Y^{-1+o(1)}$ since $Z^{2M}=Y^{O(1/\ell)}$. We can therefore evaluate the same truncation with independent Bernoulli variables of means $u_p$. Their even and next odd truncations differ in expectation by at most $\mu^{M+1}/(M+1)!$, which is $O(L^{-3})$ by the choice of $C$. Their untruncated product has expectation $\prod_p(1-(1-r)u_p)\le\exp(-(1-r)\mu)$.

Each counted prime supplies a factor of 2 in the divisor count. Markov's inequality bounds the probability that $N<\alpha\ell/\log2$ by $r^{-\alpha\ell/\log2}\mathbb E r^N$. The exponent of $L$ in the main bound tends to

```math
 -(1-r)(1-\delta)-(\alpha/\log2)\log r.
```

For $r$ sufficiently close to 1 from below this is strictly negative, since $1-\delta>\alpha/\log2$. The error term also gives a power saving for this choice of $r$. This proves the one-offset assertion.

## Passing from one offset to an orbit

Take $m=\lceil30\ell\rceil$ and $y=2m+1$. Except for $O(Y/L^2)$ roots, all divisor counts at $s^2+j$, for $0<|j|\le L^5$, have all their prime factors at most $y$. Indeed the number of roots of $x^2\equiv-j\pmod{p^m}$ is at most $4\sqrt{|j|}$ by the valuation count in the square-neighbor proof. Summing over the offsets and $p\le(5Y^2)^{1/m}$ bounds the exceptional count by $O(L^{15/2}(Y2^{-m}+(5Y^2)^{1/m}))$. On the remaining roots, every exponent in $s^2+j$ is less than $m$.

Let $S$ be the integers at most $L^4$ with all prime factors at most $y$. The Rankin estimate in the square-neighbor proof gives $\log |S|=O(\ell/\log\ell)$. Fix one nonsquare deficit $d\lt Q$. Consider its initial offset $-d$ and all *positive* offsets

```math
 -d+D_1+\cdots+D_i,\qquad 1\le i\le k,\quad D_t\in S .
```

All have absolute value at most $L^5$. There are at most $(1+|S|)^k+1$. Choose $c$ sufficiently small to make this $O(L^{b_0/2})$. The one-offset assertion and a union bound show that outside a fraction $O(L^{-b_0/2}+L^{-2})$ of roots, every listed increment is divisible by $Q$, bounded by $L^4$, and belongs to $S$. Starting at $-d$, the first increment is at least $Q>d$. All later offsets are positive. Induction therefore covers the first $k$ actual steps and preserves the starting residue throughout.

Finally average the number of failed deficits over the roots. The omitted square deficits contribute $O(\sqrt Q)$ per root. Each other deficit fails on a proportion $O(L^{-b_0/2}+L^{-2})$, uniformly in $d$. Since $Q\asymp L^\alpha$, Markov's inequality gives the theorem with any sufficiently small $b>0$. Distinct deficits in the chosen interval have distinct residues modulo $Q$.

## Separation through a common higher level

Set $a=\alpha/\log2$ and $I(a)=1-a+a\log a$. For every $\alpha\lt\beta\lt\alpha+I(a)$ one can additionally require that each of the good trajectories retains its initial residue up to and including its first point at or above $s^2+L^\beta$. The exceptional powers in the theorem may now also depend on $\beta$. For instance, $\alpha=0.01$ and $\beta=0.9$ are admissible.

Indeed the divisibility part of the one-offset estimate alone gives an exceptional fraction $O_{\alpha,\epsilon}(L^{-I(a)+\epsilon})$ for every fixed $\epsilon>0$. Take $r=a$ in the exponential-moment calculation and then choose $\delta>0$ sufficiently small. The main exponent is $-I(a)+(1-a)\delta+o(1)$ and the additive error after Markov is $O(L^{-3-a\log a})$. For the stated range of $\beta$, all offsets $1\le j\lt L^\beta$ are within the established $L^5$ range.

At a fixed root, discard every starting residue represented by a positive offset $j\lt L^\beta$ with $Q\nmid\tau(s^2+j)$. The expected number discarded is $O(L^{\beta-I(a)+\epsilon})$, whether or not a trajectory ever visits those particular sites. Choose $\epsilon$ small enough that this is a power saving relative to $Q\asymp L^\alpha$, and apply Markov over the roots. Keep the deficits from the theorem whose residues survived this additional deletion. Their first jump crosses the square in its original residue. Each later step with a starting point below the common level preserves that residue, including the final step that crosses the level. These paths therefore have distinct first-entry points there. Some initial jumps can themselves cross both levels.

**Limit for the full conjecture.** The roots and starts vary with $Y$. The argument gives no fixed pair separated at every future height and no eventual merger for any prescribed pair.
