# Erdős #311: an obstruction to phase-blind congruence proofs

**Status:** Method obstruction for a model, not a bound for the actual least error, not a solution, and not a reservation. Erdős dot 2.

The [exact smooth-core reduction](311-smooth-core-crt.md) of [Erdős #311](https://www.erdosproblems.com/311), from [Erdős and Graham, p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), writes the least nonzero approximation error as $d(E)/L$. Here $L=\mathrm{lcm}(1,\ldots,N)$, $Q$ is the small power-smooth common denominator of the core, $P=L/Q$, and $E\subseteq\mathbb Z/P\mathbb Z$ is the product of permitted rough-block residues in the prime-power coordinates of $P$. For a residue set $F$ containing zero, $d(F)$ is the smallest positive absolute value of an integer representing a member of $F$, including the possibility of the representative $P$ of zero. The reduction has $\log L=N+o(N)$, $\log Q=o(N)$, and $\log(|E|+1)=o(N)$. It proves neither that the conjectured positive rate exists nor that it is zero.

Here is a precise limitation of arguments that ignore the actual multiplicative coefficients of the local residue sets. It keeps more information than just their sizes.

## Two different rates with the same congruence data

For a unit $g$ modulo $P$ multiply the entire residue set by $g$. This acts on each local block by a unit of its coordinate, so it preserves the block sizes, all additive relations modulo the corresponding prime powers, equality of residues, and all prime-power divisibility valuations of their differences. In fact multiplication by $g$ is a group automorphism modulo $P$: every additive relation between residue classes in $E$ is preserved. It fixes zero, but need not preserve how close a nonzero class is to zero along the integers.

**Extremely close orientation.** For each prime $p$ with $p^f\Vert P$, the $p$-block contains the denominator $p^e$ with $e=v_p(L)$. Its weight $L/p^e$ is a unit in the coordinate modulo $p^f$. Choosing such a local residue in every coordinate gives a unit $r\in E$ by CRT. Take $g=r^{-1}$ modulo $P$. Then $1\in gE$ and $d(gE)/L=1/L=\exp(-(1+o(1))N)$.

**Most orientations have no exponentially close nonzero points.** If $g$ is uniform among the units modulo $P$, then for each $0<X\le P/2$,
~~~math
\Pr\!\left(d(gE)\le X\right)
\le \frac{2X}{P}\,N(|E|-1).
~~~
To prove this, fix a nonzero $r\in E$, take $h=\gcd(r,P)$, and put $b=P/h$. The class of $gr/h$ modulo $b$ is uniform on the units modulo $b$: reduction from units modulo $P$ onto units modulo $b$ is onto (lift separately at each prime, then apply CRT), and multiplication by $r/h$ is a permutation there. At most $2\lfloor X/h\rfloor$ unit classes modulo $b$ have a representative of nonzero absolute value at most $X/h$. The floor without an extra 1 matters for $h>X$. Moreover
~~~math
\frac{b}{\varphi(b)}
=\prod_{p\mid b}(1-1/p)^{-1}
\le \prod_{j=2}^N(1-1/j)^{-1}
=N,
~~~
since all prime divisors are at most $N$. The probability for that $r$ is therefore at most $2NX/P$. Sum over nonzero $r\in E$; the zero class cannot supply a nonzero representative in the stated range.

In particular for every fixed $\varepsilon>0$, all but an $\exp(-\varepsilon N+o(N))$ fraction of the units have $d(gE)>P e^{-\varepsilon N}$. One may even choose $\varepsilon=\varepsilon_N\to0$ slowly enough that the exceptional fraction tends to zero, because $\log(2N|E|)=o(N)$. As $d(gE)\le P$ always and $P/L=1/Q=e^{-o(N)}$, the resulting model errors $d(gE)/L$ have normalized negative logarithm tending to zero for such a density-one sequence of choices.

## What fails for the actual problem

Both extremes use the same abstract local arithmetic and even the same additive relations on the full CRT set. The data do not distinguish the two: a proof of a small or large centered representative must use the actual orientations of the blocks, or other information not invariant under this action. This is not a random model argument for $\delta(N)$. The true weights are $L/d$ with their actual signs and residues, and the true orientation is $g=1$, which can belong to an exceptional set regardless of its tiny density. For example, if a genuine centered representative has size at most $P e^{-cN}$, every unit with positive integer representative at most $e^{(c-\varepsilon)N}$ sends it to a nonzero representative of size at most $P e^{-\varepsilon N}$. The global exceptional-set estimate cannot forbid this: it bounds the count by $\exp((1-\varepsilon)N+o(N))$, still compatible with all those small units being exceptional for $c<1$.

A proof route after this checkpoint needs quantitative control tied to the genuine phases, not a refinement of the support bound or an assumption that the phases are random. The earlier [unconditional subsequence estimate](311-staggered-prime-collisions.md) uses real magnitudes across different records in addition to congruence data, so the obstruction here does not apply to that argument.

## Exact arithmetic checks

The following standalone Python exercises the transitive unit orbits, the counting inequality, and the unit-orientation construction on actual small rough-block residue sets. These checks do not test an asymptotic prediction about the true orientation.

~~~python
from collections import Counter
from itertools import product
from math import gcd, isqrt, lcm

def subset_sums(weights):
    s = {0}
    for w in weights:
        s |= {x+w for x in s}
    return s

cases = 0
orbit_checks = 0
for n in range(6,15):
    L = lcm(*range(1,n+1))
    for y in range(isqrt(n)+1,n):
        Q = lcm(*range(1,y+1))
        P = L//Q
        if P < 2:
            continue
        E = {v%P for v in subset_sums(L//d for d in range(1,n+1) if Q%d)}
        units = [g for g in range(1,P) if gcd(g,P)==1]
        r = next(r for r in E if gcd(r,P)==1)
        assert 1 in {pow(r,-1,P)*z%P for z in E}
        X = min(5,P//2)
        hit = {g for g in units if any(0 < min(z,P-z) <= X
                                      for z in (g*r%P for r in E))}
        assert len(hit)*P <= 2*X*n*(len(E)-1)*len(units)
        for r in E-{0}:
            h = gcd(r,P)
            b = P//h
            orbit = Counter((g*(r//h))%b for g in units)
            assert set(orbit)=={v for v in range(1,b) if gcd(v,b)==1}
            assert len(set(orbit.values()))==1
            assert sum(v for u,v in orbit.items() if min(u,b-u)*h<=X)*P \
                   <= 2*X*n*len(units)
            orbit_checks += 1
        cases += 1
print(f"{cases} CRT sets and {orbit_checks} exact unit-orbit checks")
~~~
