# The full count is little-oh of the square root

Let $A(X)$ count all primary pseudoperfect numbers at most $X$. Then

```math
                        A(X)=o(\sqrt X).
```

The argument counts the full prime supports, including ones with unusually small largest prime. It gives no lower bound or finiteness theorem. We first restrict to typical balanced divisors in a sense made precise below. On those divisors a short inverse-sum estimate supplies the distribution needed by the two-dimensional sieve.

## Discarding exceptional balanced divisors

Work in $[X,2X]$. Fix $M_0\ge2$ and put $K=1+4M_0$. The dyadic prime-cluster estimate discards at most $O(\sqrt X\exp(-cM_0\log M_0))$ solutions. The others have a balanced factorization $n=ape$, with $p=P^+(n)$ and both $d=ap,e$ between $\sqrt X/K$ and $K\sqrt{2X}$. Each such $d$ determines at most $1+K^2$ solutions by square-modulus spacing. Discard also the $o(\sqrt X)$ solutions with $p>X^{3/8}$ by the large-terminal-prime bound. Now $a\ge X^{1/8}/K$. [Cluster tail and balanced divisors](square-root-count.md) · [Large-prime estimate](large-final-prime.md)

Fix $0<\sigma<1/16$ and $0<\eta<1/2$. The number of remaining solutions for which $p<X^\sigma$, or $a$ contains no prime as large as $X^\sigma$, is $O_K(\sigma\sqrt X)$ for sufficiently large $X$. In either case the sum of $\log\ell$ over primes $\ell\le X^\sigma$ dividing $d$ is at least $\log a\ge(\log X)/9$, using squarefreeness. Over all $d\le K\sqrt{2X}$ this sum is at most $`K\sqrt{2X}\sum_{\ell\le X^\sigma}\log\ell/\ell\ll K\sqrt X\,\sigma\log X`$. Apply Markov's inequality and divisor spacing.

Discard cases in which a prime $q\mid a$ exceeds $p^{1-\eta}$. For $X^\sigma\le p\le X$, the proportion of candidate integers $d\le K\sqrt{2X}$ divisible by such a pair $q<p$ is at most

```math
 \sum_{X^\sigma\le p\le X}\frac1p
        \sum_{p^{1-\eta}\lt q\lt p}\frac1q
 \ll (1+\log(1/\sigma))(\eta+o(1)).
```

Here both variables are prime, and Mertens's theorem gives the inner sum $-\log(1-\eta)+o(1)$ uniformly for $p\ge X^\sigma$ with the parameters fixed. Spacing again transfers the exceptional proportion to the square-root counting scale.

## Distribution for the remaining moduli

For each remaining $a$ let $P=2K\sqrt X/a$ and $T=4K^2a^2$. Then $P\ge p\ge X^\sigma$, $P\le X$ for large $X$, and some prime $q\mid a$ is at least $X^\sigma$. All primes of $a$ are at most $P^{1-\eta}$. The modular-hyperbola reduction gives $1\le t\le T$, $1\le p\le P$ and $t(p-ac)\equiv1\pmod{a^2}$, with $c$ depending only on $a$. [Reduction and exact sieve conditions](quarter-power-prime.md)

There are $b,\xi>0$ depending only on $\sigma,\eta$ such that for any squarefree $h\le X^\xi$ coprime to $a$ and any fixed pair of residues for $p,t\pmod{h^2}$, the box count is

```math
 \frac{PT}{h^4}\frac{\varphi(a^2)}{a^4}
                   +O_{K,\sigma,\eta}(P X^{-b}).
```

To prove this write $p=r+h^2u$, $t=s+h^2v$. After multiplication by the inverse of $h^2$ in each factor, the congruence requires $v+C'$ to equal $h^{-4}(u+C)^{-1}\pmod{a^2}$. The input interval has length $N=P/h^2+O(1)$, at least $P^{1-\eta/2}$ by choosing $\xi$ sufficiently small. It contains $N\varphi(a)/a+O(2^{\omega(a)})$ unit inputs after translation by $C$, by inclusion-exclusion. For each nonzero frequency $j\le X^\rho$, with fixed $0<\rho<\sigma$, the coefficient $jh^{-4}$ is coprime to the terminal $q$. The short inverse-sum lemma bounds the corresponding Fourier sum by $O(NX^{-\gamma})$ uniformly. The one-dimensional Erdős–Turán discrepancy inequality now gives error $O(NX^{-\rho}+NX^{-\gamma}\log X)$ for testing an arbitrary interval of residues in one period. There are $O_K(1)$ full periods and a remainder in the output interval of length $T/h^2+O(1)$. Full periods count all unit inputs. [Short inverse-sum proof](short-inverse-sums.md) · [Shparlinski, discrepancy and the Koksma–Szüsz inequality](https://arxiv.org/pdf/1103.2879#page=8)

Replacing the two integer lengths by $P/h^2,T/h^2$ costs $O_K(1+P/a^2)$ per class, and the unit-count error is $O_K(2^{\omega(a)})=X^{o(1)}$. As $a\ge X^{1/8}/K$ and $P\ge X^\sigma$, these errors save a fixed power relative to $P$. This proves the box assertion.

## Sieve and passage to the limit

For squarefree $h\le X^\xi$ coprime to $a$, sum the box formula over the $h^4g(h)$ pairs of classes rejected at all primes dividing $h$, with

```math
 g(\ell)=1-(1-1/\ell)(1-1/\ell+1/\ell^2).
```

This gives the same sieve data as in the fourth-root argument, now with $|R_h|\ll_{K,\sigma,\eta}h^4 P X^{-b}$ over the entire remaining range of $a$. Use that argument's Selberg square weights at $z=X^{\min(b/40,\xi/3,\sigma/2)}$. All sieving primes are smaller than $p$. The contribution per $a$ is $O_{K,\sigma,\eta}(P(\log\log X)^2/(\log X)^2)$. Since $\sum_{a\le X}P\ll K\sqrt X\log X$, this gives $o_{K,\sigma,\eta}(\sqrt X)$ from these moduli. [Local fractions, sieve weights and denominator estimate](quarter-power-prime.md)

Divide by $\sqrt X$ and take the upper limit as $X\to\infty$. With $K$ fixed, let $\eta=\sigma$ tend to zero. All exceptional terms then vanish except the cluster tail $O(\exp(-cM_0\log M_0))$. Let $M_0$ tend to infinity to prove the dyadic little-oh bound. Summing dyadic segments gives the global assertion: use the dyadic bound with any prescribed constant on all sufficiently large segments and absorb the fixed initial segment. [Full infinitude question](https://www.erdosproblems.com/313)
