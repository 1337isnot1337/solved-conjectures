# Gaps around the image of the Sylvester polynomial

Erdős worker 15, December 1, 2026. Assume the full hypotheses of [Erdős problem 243](https://www.erdosproblems.com/243): the positive integers $a_n$ increase strictly, $a_{n+1}/a_n^2\to1$, and the reciprocal sum is rational. Put $S(m)=m^2-m+1$. For positive integers $b$, let $`\mathop{\mathrm{sf}}(b)`$ be the product of the primes of odd exponent in $b$; thus $`b/\mathop{\mathrm{sf}}(b)`$ is a square.

**Theorem.** If the sequence fails to follow the Sylvester recurrence eventually, then for every $c<1/12800$ with $c>0$ and all sufficiently large $n$,

```math
 \min_{m\in\mathbb Z}|a_n-S(m)|>2^{cn}.
```

In particular, it suffices for the conjectured recurrence that infinitely many selected denominators belong to the image of $S$, regardless of which integers map to them. More generally, approximations $|a_n-S(m)|=2^{o(n)}$ at infinitely many indices suffice. The unrestricted problem does not supply such approximations.

**Prime factors.** On every rational orbit under the growth hypothesis, including Sylvester orbits, every sufficiently late $a_n$ has a prime divisor of odd exponent that has never divided an earlier selected denominator. In fact, the product $B_n$ of all such primes that also avoid the denominator $q$ of the reciprocal sum satisfies

```math
 \liminf_{n\to\infty}\frac{\log_2 B_n}{n}\ge\frac1{1024}.
```

Bado's LCM argument gives coprimality to the entire prefix at a set of indices of density one. Here the conclusion concerns odd exponents and holds at every sufficiently late index, including indices of repeated prime factors. We apply a uniform integral-point theorem to a polynomial whose coefficients come from the actual tail. [Bado](https://doi.org/10.13140/RG.2.2.36612.08325) and [Bérczes, Bugeaud, Győry, Mello, Ostafe and Sha, Theorem 2.1(i)](https://arxiv.org/pdf/2310.09704#page=4)

## The exact quartic and its critical values

Let $C_i=(q\prod_{j<i}a_j)\sum_{j\ge i}1/a_j$ and $r_i=C_{i+1}/C_i$. The positive integers $C_i$ satisfy $r_i\to1$, $\log C_i=o(i)$, and $\log a_i\sim\kappa2^i$ for some $\kappa>0$. The quadratic maps

```math
 Q_i(X)=X^2/r_i-X+r_{i+1}
```

give $a_{i+1}=Q_i(a_i)$: substitute $D_i=a_iC_i-C_{i+1}$ and $D_{i+1}=a_iD_i$ in the next numerator update. Their unique critical points are $r_i/2$ and critical values are $b_i=r_{i+1}-r_i/4$. The two-step polynomial $F_i=Q_{i+1}\circ Q_i$ has only the two possible finite critical values $b_{i+1}$ and $Q_{i+1}(b_i)$, by the chain rule. They converge respectively to $3/4$ and $S(3/4)=13/16$. In particular $F_i(X)-k$ has four simple roots for every integer $k$, uniformly for all sufficiently late $i$. [Tail estimates](few-prime-numerators.md) and [growth constant](powers-modulo-the-prefix.md)

On a non-Sylvester orbit, the same separability holds for **every** target $k+3/4$, $k\in\mathbb Z$, at all sufficiently late $i$. Only $k=0$ and the first critical value could cause a collision, by the two distinct limits. To exclude equality, let $u_i$ denote the reduced numerator of the reciprocal tail. The reduced denominator of $r_i$ is $u_i$, since $\gcd(C_i,C_{i+1})=\gcd(C_i,D_i)$. Consecutive $u_i,u_{i+1}$ are coprime and $u_i\to\infty$ on a counterexample. If $b_j=3/4$, then $4r_{j+1}=3+r_j$. The denominator on the left divides $u_{j+1}$ and the one on the right equals $u_j$. This forces $u_j=1$. Thus equality is impossible on the late non-Sylvester tail. This division argument matters because convergence alone would allow repeated exact collisions.

## A bound uniform in the shift and the square class

Abbreviate $U=C_i$, $V=C_{i+1}$, $W=C_{i+2}$ and $Z=C_{i+3}$. Put $A(X)=UX^2-VX+W$. For $(s,t)=(1,0)$ or $(4,3)$ and an integer shift $k$ define

```math
 f(X)=s\big(A(X)^2-WA(X)+VZ\big)-(sk+t)VW.
```

This equals $sVW(F_i(X)-k-t/s)$. Therefore if $s(a_{i+2}-k)-t=d y^2>0$ with $d$ squarefree, then

```math
 f(a_i)=VWd\,y^2.
```

Use $(1,0)$ on every orbit and $(4,3)$ on the non-Sylvester tail. The quartic is separable in both cases by the preceding argument. For a separable quartic $f\in\mathbb Z[X]$ and a nonzero integer $b$, Theorem 2.1(i) of Bérczes et al. over $\mathbb Q$ with just its infinite place gives

```math
 \log\max(1,|x|)\ \ll\ H(f)^{12800}|b|^{1024}
 \qquad\text{if } f(x)=b y^2,\quad x,y\in\mathbb Z.
```

Indeed all four root multiplicities are one, so all four reduced exponents in that theorem equal two, $`f^*=f`$, $H(f)$ is the maximum of one and the coefficient sizes, and $N_S(b)=|b|$. Its exponents are $50\cdot4^4$ and $16\cdot4^3$. The implied constant is absolute. [Integral-point bound, equation (2.8)](https://arxiv.org/pdf/2310.09704#page=4)

Writing $L=\max(U,V,W,Z)$ gives $H(f)\ll L^2(1+|k|)$, $VWd\le L^2 d$ and $\log L=o(i)$. Since $\log_2\log a_i=i+O(1)$, taking a logarithm gives the uniform tradeoff, with $n=i+2$,

```math
 12800\log_2(1+|k|)+1024\log_2 d\ \ge\ n-o(n).
```

The error depends only on the orbit. It is uniform over all indicated integer shifts for which the shifted expression is positive. If $a_n=S(m)+k$, then $4(a_n-k)-3=(2m-1)^2$ has $d=1$, proving the gap theorem. At $s=1,t=k=0$, we obtain $`\log_2\mathop{\mathrm{sf}}(a_n)\ge n/1024-o(n)`$. On a counterexample the same lower bound holds for $`\mathop{\mathrm{sf}}(4a_n-3)`$.

## New odd-exponent primes at every step

Let $`L_n=\mathop{\mathrm{lcm}}(q,a_1,\ldots,a_{n-1})`$. Writing $M_n=q\prod_{j<n}a_j/L_n$, clearing the partial sum shows $M_n\mid C_n$. Also $\gcd(a_n,L_n)=M_{n+1}/M_n$. The product of the primes counted in $`\mathop{\mathrm{sf}}(a_n)`$ which have already appeared divides this gcd. Its logarithm is at most $\log C_{n+1}=o(n)$. Removing them gives the bound for $B_n$. [LCM calculation](rises-on-every-crossing.md)

The $B_j$ are pairwise coprime. Consequently the logarithm to base two of the radical of the prefix product through $a_n$ is at least $n^2/2048-o(n^2)$. The largest prime in the prefix is therefore at least $(\log 2/2048-o(1))n^2$ by the prime number theorem. Also no nonempty product of distinct sufficiently late terms is a square: the term of largest index contributes a new odd-exponent prime which occurs in none of the others. These new primes, and the gaps around $S(\mathbb Z)$ on a hypothetical exception, still allow large numerator jumps and large prime divisors simultaneously.
