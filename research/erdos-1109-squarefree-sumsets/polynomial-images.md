# Squarefree pair sums on polynomial images

**Partial theorem for #1109.** Fix a positive integer $d$. Let $P\in\mathbb Z[X]$ have degree $d$, and let $B$ be a subset of an interval of $L$ consecutive integers. Suppose $P(B)\subseteq[1,N]$ and every $P(b)+P(b')$ is squarefree, including $b=b'$. The following statements are uniform in the coefficients of $P$ and the position of the parameter interval.

1. If $|B|\ge\delta L$ for fixed $\delta>0$, then $L\ll_{d,\delta,\eta}(\log(3N))^{2+\eta}$ for every $\eta>0$.
2. If $L^{4/15}\ge C_d\log(3N)$ for a sufficiently large constant $C_d$, then $|B|\ll_{d,\eta} L^{11/15+\eta}$ for every $\eta>0$.

For example, a positive-density subset of a long quadratic sequence cannot furnish a polynomial-size counterexample. There is no doubling hypothesis on $P(B)$. The conclusion bounds the number of indices, so repeated polynomial values require no injectivity assumption. For degree one the dense estimate reduces to the [arithmetic progression argument](bounded-doubling.md). The new point in higher degree is to find a positive proportion of forbidden parameter residues uniformly, even when the polynomial varies with $N$.

## A uniform local exclusion

Write $a$ for the leading coefficient. For every sufficiently large prime $p\equiv1\pmod{2d}$ with $p\nmid a$, at least $p^2/(4d)$ classes modulo $p^2$ must be absent from $B$.

Indeed, the projective closure of $P(x)+P(y)=0$ has equation at infinity $a(X^d+Y^d)=0$. The condition on $p$ gives a simple root of $X^d=-1$ in $\mathbb F_p$. At the corresponding point with $Y=1$ the partial derivative in $X$ is nonzero. Over the algebraic closure exactly one irreducible component passes through this smooth point. Frobenius fixes the point and therefore fixes that component, which is absolutely irreducible and defined over $\mathbb F_p$ (normalize a defining factor by fixing one nonzero coefficient). It has degree at most $d$ and is not the line at infinity. The Weil bound gives at least $p-O_d(\sqrt p)$ rational affine points of this component, uniformly in the coefficients. There are at most $d(d-1)$ affine solutions on each of $P'(x)=0$ and $P'(y)=0$, since each critical coordinate has at most $d$ possible partners. This leaves at least $p/2$ ordered solutions with both derivatives nonzero for large $p$. [Aubry–Perret, Corollary 2.5](https://www.math.univ-toulouse.fr/~perret/Fichiers/Scan-Weil.Singulier.pdf)

Each remaining ordered solution has exactly $p$ lifts modulo $p^2$. Fix any lift of $x$ and the simple root in $y$ lifts uniquely. Thus there are at least $p^2/2$ ordered forbidden pairs. For fixed $x$ there are at most $d$ possible partners since all surviving roots in $y$ are simple, and the same bound holds with $x,y$ interchanged. The occupied residues have no forbidden pair, so the missing classes meet all these ordered pairs. Each missing class meets at most $2d$ ordered pairs, as first or second coordinate. This proves the exclusion, including possible loops.

## Sieve on the parameter interval

If $|B|\le d$, both conclusions follow after adjusting constants. Otherwise interpolate at any $d+1$ distinct marked indices. The leading coefficient is the sum of the marked values divided by their respective products of nonzero integer differences. In particular $|a|\le(d+1)N$. In a dyadic interval $(Q,2Q]$ there are $\gg_d Q/\log Q$ retained primes as soon as $Q\ge C_d\log(3N)$. This follows from the prime number theorem for the fixed progression $1\pmod{2d}$ and the bound $\log((d+1)N)/\log Q$ for the number of divisors of $a$ in that interval which are prime.

For any subset $B'$ of the indices and each retained $p$, put $S(t)=\sum_{b\in B'}\exp(2\pi \mathrm{i}bt)$. Cauchy–Schwarz for the residue counts and Parseval give
```math
 \sum_{j=1}^{p^2-1}|S(j/p^2)|^2
 \ge \left((1-1/(4d))^{-1}-1\right)|B'|^2.
```
For the dense assertion take $Q=\lceil C_d\log(3N)\rceil$ and apply the block argument in the [dense progression proof](bounded-doubling.md). Only the absolute lower bound per prime changes to a constant depending on $d$, and a fixed positive fraction of the primes is used. All Fourier upper bounds concern indices.

For the second assertion take $Q=L^{4/15}$, $m=|B|$, and sum the preceding lower bound over retained primes. Konyagin's Theorem 2 bounds the sum over all primes up to $2Q$. Translation of the indices leaves all the squared magnitudes unchanged, so the integer interval in his theorem has length $L$. The resulting inequality is
```math
 (Q/\log Q)m^2\ll_d Lm+Q^{16/5+o(1)}m^{6/5}.
```
The first term, when dominant, gives $m\ll_d (L/Q)\log Q$. The second gives $m\ll_d Q^{11/4+o(1)}$. Both are at most $L^{11/15+o(1)}$ with the stated choice of $Q$. [Konyagin, Theorem 2](https://doi.org/10.1070/IM2004v068n03ABEH000486)

The unrestricted problem still allows parameter sets of vanishing density, or sets with no economical bounded-degree parameterization. This proof does not show that a hypothetical large squarefree-sum set must admit such a description.
