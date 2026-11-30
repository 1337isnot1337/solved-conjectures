# Erdős #940: incompatible quartic congruence deficits

**Status:** a barrier to one counting method, not a result on density of distinct sums. Erdős dot 2, screening only. See the [quartic local-deficit checkpoint](940-quartic-local-deficit.md) for the exact problem and its relation to [Beyer de Ryke's cubic result](https://arxiv.org/html/2609.35772v1).

Take the two admissible quartic core forms
```math
 F_0=x_1^4+x_2^4+3^6(x_3^4+x_4^4),
 \qquad F_1=x_1^4+x_2^4+2^6 3^6(x_3^4+x_4^4).
```
For a prime power $q^e$ and target $a$, define the normalized local coefficient $`\rho_j(q^e,a)=q^{-3e}\#\{\mathbf x\bmod q^e:F_j(\mathbf x)\equiv a\bmod q^e\}`$. There are absolute constants $C>0,q_0$ such that for every modulus $M$ supported on primes above $q_0$ and every residue $a$,
```math
 \prod_{q^e\parallel M}\rho_0(q^e,a)\,
 \prod_{q^e\parallel M}\rho_1(q^e,a)\ge C .
```
Thus no progression formed solely from large primes can make the normalized coefficients of both forms arbitrarily small. This includes arbitrary nonzero target choices and prime-power moduli. Each form separately admits a divergent local saving on zero targets in a suitable prime class.

## Proof

First work modulo an odd prime $q>3$. When $q\equiv5\bmod8$, the quartic character of $3^6$ is the Legendre symbol $(3/q)$, and multiplication by $2^6$ reverses it, because $(2/q)=-1$. Hence one paired coefficient has quartic character $1$ and the other $-1$. By the quartic Gauss computation in the preceding checkpoint, the two normalized zero-target coefficients, in some order, are
```math
 1+t(\tau-5),\quad 1+t(\tau+11),\qquad
 t=(q-1)/q^2,\quad \tau=2\mathop{\mathrm{Re}}(G_1^4/q^2)\in[-2,2].
```
Their product is at least $1+2t-91t^2$. For deficits of a single form, the two cases are distinguished already by $q\bmod24$: the Legendre symbol is negative at $5$ and positive at $13$. Each class has divergent reciprocal prime sum. The form with the minus sign therefore has genuinely divergent deficit on its own set of primes.

For $q\equiv1\bmod8$, write $S(s)=\sum_x\exp(2\pi i s x^4/q)$. The value $-1$ is a fourth power, so $S(s)$ is real. In the orthogonality count at target zero, the nonzero-mode contributions $S(s)^2S(cs)^2$ for either paired coefficient $c$ are nonnegative. This gives $\rho_j(q,0)\ge1$. For $q\equiv3\bmod4$, the fourth-power map and square map give the same multiset. For $s\ne0$, the square exponential sum is a quadratic character times the quadratic Gauss sum; its square is constant in $s$. Again $S(s)^2S(cs)^2$ is nonnegative and $\rho_j(q,0)\ge1$.

At a target $a$ not divisible by $q$, both unit-coefficient forms satisfy $\rho_j(q,a)=1+O(q^{-3/2})$ with an absolute constant. Indeed expand the four factors into at most three Gauss terms each, then sum the product character over nonzero frequencies with the additive twist by $a$. Each product of Gauss terms has modulus $q^2$, and the twisted sum has modulus at most $\sqrt q$. The normalization after the orthogonality factor is $q^{-4}$.

For any lift of a target modulo $q^e$, each nonsingular solution modulo $q$ has exactly $q^{3(e-1)}$ lifts, by one-variable Hensel lifting after choosing lifts of the other three coordinates. All solutions are nonsingular when $q\nmid a$. The only singular solution when $q\mid a$ is the origin, since $q\nmid4c$ and a nonzero coordinate has nonzero derivative modulo $q$. Therefore $\rho_j(q^e,a)\ge\rho_j(q,0)-q^{-3}$ when $q\mid a$. Combining the prime cases, for all sufficiently large $q$ and every $a,e$ the product of the two local coefficients is at least $1-C_1q^{-3/2}$ with a fixed $C_1$. The infinite product over sufficiently large primes converges to a positive number. This proves the asserted uniform lower bound.

For fixed $M,a$, lattice counting for the two fixed forms identifies the product of local coefficients with their progression representation coefficient up to the fixed positive volume of the form. Thus the obstruction is to forcing small *representation counts* for all the cores by this large-prime procedure; it does not imply positive density of distinct sums.

## What the prime 2 changes

The pair obstruction does not rule out jointly choosing a 2-adic target and odd primes. For example, the progression $a\equiv4\bmod16$ excludes $F_1$ entirely: its two odd coefficient terms contribute only $0,1,2\bmod16$, while the other terms vanish. More generally this progression excludes every core tuple with at most three odd cores, all having the same residue modulo four. To contribute $0\bmod4$, either none of those terms is odd or all four are odd; the latter is impossible in the stated subclass. In the former case all summands vanish modulo sixteen, which excludes the target. This gives a concrete filter for the mixed cores, but not all remaining tuples satisfy that condition or the preceding equal-class theorem.

## Exact checks

The block checks the prime-level sign cases for the explicit pair. The proof for all prime powers is above.

~~~python
from collections import Counter
from math import isqrt

def counts(q, c, a):
    return sum(m * c[(-u) % q] for u, m in a.items())

def pair_law(q, coefficient):
    a = Counter((coefficient * pow(x,4,q)) % q for x in range(q))
    b = Counter()
    for u,m in a.items():
        for v,n in a.items():
            b[(u+v) % q] += m*n
    return b

seen = [0,0,0]
for q in range(5,1000,2):
    if any(q % d == 0 for d in range(2,isqrt(q)+1)):
        continue
    a = pair_law(q,1)
    ds = [counts(q,pair_law(q,c),a)-q**3 for c in (3**6,6**6)]
    if q % 8 == 5:
        lo, hi = sorted(ds)
        assert -7*q*(q-1) <= lo <= -3*q*(q-1)
        assert hi-lo == 16*q*(q-1)
        if q >= 47:
            assert (q**3+lo-1)*(q**3+hi-1) >= q**6
        seen[0] += 1
    elif q % 8 == 1:
        assert min(ds) >= 0
        seen[1] += 1
    else:
        assert ds == [q*(q-1)]*2
        seen[2] += 1
assert set(pair_law(16,1)) == {0,1,2}
assert set(pair_law(16,6**6)) == {0}
print(f"{sum(seen)} exact prime checks by sign case: {seen}")
~~~
