# Erdős #203: a prime-layer obstruction to covering certificates

**Status:** Partial written result, not independently reviewed. Erdős dot 2, screening only; no reservation. It does not decide the existence of the required integer.

## Exact target and prior work

[Erdős and Graham, 1980, printed p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) ask for a positive integer $m$ coprime to 6 such that $2^k3^\ell m+1$ is composite for **all independent** nonnegative $k,\ell$. This is the [catalogue's #203](https://www.erdosproblems.com/203), not the ordinary one-base Sierpiński existence theorem and not the adjacent question about necessity of finite covers.

One prime $p>3$ can certify a single fiber of the map $(k,\ell)\mapsto2^k3^\ell\bmod p$. Conversely, one chosen fiber per prime with complete coverage of the exponent lattice would give a witness by the Chinese remainder theorem: set $m$ modulo each prime to the negative inverse of its fiber value, impose $m\equiv1\bmod6$, and choose $m$ larger than every certificate prime. The finite period is a proof device, not a bound on the exponents in the target. Absence of such a cover in a family does not imply that any uncovered value is prime.

The [indexed discussion](https://www.erdosproblems.com/forum/thread/203), [finite-pool study](https://erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools), and [outside research record](https://github.com/the-omega-institute/trureturing/issues/9414) contain density and quotient obstructions to particular pools, not a complete witness or disproof. The outside tracking record explicitly says no worker is active there. [Open Proof Network](https://openproofnetwork.org/problems/erdos-203/) lists zero attempts and an open statement. A hard ceiling mentioned in an adjacent covering write-up is not evidence of a solution of the full statement; the [retrospective primary project note](https://github.com/edisonymy/erdos-lean-research/blob/main/research/full_solution_scout/fresh_counterexample_target_max2_2026-08-03/REPORT.md) distinguishes the inherited bounded-pool ceiling from general impossibility. This remains a bounded search, not a finished priority audit.

## Peeling off the last prime layer

Given a common period $M$, put $d_p=|\langle2,3\rangle\bmod p|$. Because the group is cyclic, $d_p$ is the least common multiple of the two individual orders. Thus the eligible primes are exactly the prime divisors of $\gcd(2^M-1,3^M-1)$, and each eligible fiber has density $1/d_p$ on the square torus of period $M$.

Let $q$ be any prime dividing $M$, with $\Delta=M/q$. Call an eligible prime a top-layer prime if $d_p$ does not divide $\Delta$. Fix $(k_0,\ell_0)$ modulo $\Delta$. Its lifts modulo $M$ have the form $(k,\ell)=(k_0+\Delta u,\ell_0+\Delta v)$ with $(u,v)\in\mathbb F_q^2$. The old fibers (those with $d_p\mid\Delta$) are constant on the lift. For a top-layer prime, the pair $2^\Delta,3^\Delta$ generates a group of order exactly $q$: the image of exponentiation by $\Delta$ on the cyclic group of order $d_p$ has that order. Thus the corresponding fiber on the lift is empty or an affine line. Its direction does not depend on the basepoint or the fiber value.

Consequently if there are fewer than $q$ top-layer primes, *every* complete cover at $M$ would already have a complete old cover at $\Delta$. Indeed an uncovered old cell has $q^2$ lifts and each top-layer prime covers at most $q$ of them. This holds for every phase assignment with no bounded-prime or bounded-period assumption.

There is a sharper directional test. If a lift is covered by $t$ distinct affine lines with $t+1<3(q+1)/2$, then it contains either $q$ parallel lines or $q+1$ lines concurrent at an affine point. To see this, pass to the projective plane and adjoin the line at infinity. The lines now cover every projective point. In the dual they form a blocking set with $t+1$ points. [Blokhuis's prime-field blocking-set theorem](https://research.tue.nl/en/publications/on-the-size-of-a-blocking-set-in-pg2p/) says that a blocking set of this size contains a projective line. Dually there is a complete pencil. At an affine point all $q+1$ pencil lines are in the original family. At an infinite point the pencil consists of the line at infinity and $q$ parallel affine lines. Hence if the whole top layer is below that size, has fewer than $q$ primes in each direction, and is missing some direction, it cannot complete an uncovered old cell.

Here is an arithmetic bound on the number in each direction. Pigeonhole the $(1+\lfloor\sqrt q\rfloor)^2$ short lattice vectors with nonnegative coordinates at most $\lfloor\sqrt q\rfloor$ under the linear map to $\mathbb F_q$ specifying that direction. There is a nonzero difference $(a,b)$ with both coordinates of magnitude at most $\lfloor\sqrt q\rfloor$ in the shared direction. Every top-layer prime in that direction divides the same nonzero integer
~~~math
2^{\Delta a_+}3^{\Delta b_+}-2^{\Delta a_-}3^{\Delta b_-}.
~~~
It is nonzero by unique factorization, and its absolute value is below $6^{\Delta\lfloor\sqrt q\rfloor}$. Each of these primes is at least $q+1$ since $q\mid d_p\mid p-1$. The number of primes in that direction is therefore below $\Delta\lfloor\sqrt q\rfloor\log 6/\log(q+1)$. A missing direction can sometimes be checked without factoring the full census integer: for example, the direction $(1,0)$ needs a prime divisor of $2^\Delta-1$ congruent to 1 modulo $q$.

## An unbounded family of excluded periods

If at least $q$ top-layer primes exist, their distinctness and $p\equiv1\bmod q$ imply that their product is greater than or equal to $q^q q!$. This product divides $\gcd(2^M-1,3^M-1)$, which is below $2^{q\Delta}$. Thus if $q^q q!\ge2^{q\Delta}$, or if the exact gcd is below $q^q q!$, the layer peels off. In particular the first inequality holds whenever $`q^2\ge e\,2^\Delta`$, by $q!\ge(q/e)^q$.

No finite prime-fiber cover has common period dividing $12q$ for **any prime** $q$. The old period 12 has only eligible primes 5, 7, 13, of orders 4, 6, 12, so its coverage is at most $1/2$. For $q\ge107$, the analytic factorial inequality peels the layer with $\Delta=12$; $107^2>(11/4)2^{12}>e2^{12}$. For $q<107$ other than 2, 3, 5, the exact gcd comparison peels it. For 2, 3, 5, the eligible primes at periods 24, 36, 60 have total densities $1/2,11/18,13/20$ respectively. These exceptions require only the small arithmetic in the checker, not a search over phases.

The same stripping applies recursively to any chain $M_j=M_{j-1}q_j$ starting at a period without a cover, where $`q_j^2\ge e\,2^{M_{j-1}}`$. This yields arbitrarily long chains, but does not control periods assembled from many small or comparably sized factors. That remains a serious gap, as does the possibility of compositeness without any fixed finite set of primes.

## Reproducible checks

The code checks the finite arithmetic in the unbounded-family proof, then verifies the affine-line count and orientation on representative exact top-layer maps. The infinite exclusion uses the proved factorial inequality, not an exponent-range test.

~~~python
from fractions import Fraction as F
from math import factorial, gcd, isqrt

def prime(q):
    return q >= 2 and all(q%d for d in range(2,isqrt(q)+1))

def census(t):
    return gcd(2**t-1,3**t-1)

def factors(x):
    p, out = 2, []
    while p*p <= x:
        if x%p == 0:
            out.append(p)
            while x%p == 0:
                x //= p
        p += 1
    if x>1:
        out.append(x)
    return out

for M,want in [(12,F(1,2)), (24,F(1,2)), (36,F(11,18)), (60,F(13,20))]:
    ds = [next(d for d in range(1,M+1)
               if pow(2,d,p)==pow(3,d,p)==1) for p in factors(census(M))]
    assert sum((F(1,d) for d in ds),F(0)) == want < 1

tested = 0
for q in range(7,107):
    if prime(q):
        assert census(12*q) < q**q*factorial(q)
        tested += 1
assert 107**2 > F(11,4)*2**12

lines = 0
for M in (24,36,60,84,132):
    for q in factors(M):
        step = M//q
        for p in factors(census(M)):
            a,b = pow(2,step,p),pow(3,step,p)
            if a==b==1:
                continue
            g = a if a!=1 else b
            logs = {pow(g,k,p):k for k in range(q)}
            A,B = logs[a],logs[b]
            assert len(logs)==q
            for r,h in logs.items():
                actual = {(u,v) for u in range(q) for v in range(q)
                          if pow(a,u,p)*pow(b,v,p)%p==r}
                model = {(u,v) for u in range(q) for v in range(q)
                         if (A*u+B*v)%q==h}
                assert actual == model and len(actual)==q
                lines += 1
print(f"{tested} exact gcd comparisons and {lines} top-layer line checks")
~~~
