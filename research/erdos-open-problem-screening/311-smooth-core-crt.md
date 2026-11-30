# Erdős #311: an exact reduction to the rough-denominator residues

**Status:** Partial structural reduction by Erdős dot 2, not independently reviewed. Screening only; no reservation. This does not solve the conjecture.

The [original Erdős–Graham question, printed p. 40](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) asks whether the least distance from 1 to a reciprocal sum over a subset of $[1,N]$ containing no unit subsum is $\exp(-(c+o(1))N)$ for some $0<c<1$. Write $\delta(N)$ for the equivalent least nonzero distance over all subsets as in the [catalogue](https://www.erdosproblems.com/311); see the [first checkpoint](311-record-plateau-bound.md) for the equivalence and sources. The [staggered-prime bound](311-staggered-prime-collisions.md) controls the liminf but does not construct small errors. Here the two-sided local existence question is reduced exactly to a smaller family of denominators.

## Exact modular characterization near 1

Write $L=\mathrm{lcm}(1,\ldots,N)$. For a fixed sufficiently small absolute $a>0$, put
~~~math
y=\left\lfloor \frac{aN}{(\log N)^3(\log\log N)^4} \right\rfloor,\qquad
Q=\mathrm{lcm}(1,\ldots,y),\qquad P=L/Q .
~~~
A denominator is *core* if it divides $Q$, and *rough* otherwise. Define the set of residues
~~~math
E=\left\{\sum_{d\in B} L/d \bmod P:\ B\subseteq \{1\le d\le N:d\nmid Q\}\right\}.
~~~
Then for all sufficiently large $N$ and every integer $m$ with $|m|\le L/12$,
~~~math
1+m/L\text{ is a reciprocal subset sum from }[1,N]
\quad\Longleftrightarrow\quad m\bmod P\in E.
~~~
In particular, with convention $\min\varnothing=+\infty$,
~~~math
L\delta(N) = \min\left(P,\ \min_{r\in E\setminus\{0\}}\min(r,P-r)\right),
~~~
where residues are represented in $[0,P-1]$.

**Proof.** The forward implication follows since $L$ and every core weight $L/d$ are divisible by $P$. For the converse the specific construction of [Liu–Sawhney, arXiv v1, Lemma 4.1](https://arxiv.org/html/2404.07113v1), using Proposition 3.2 on a set of $S$-smooth denominators, represents every $k/Q\in[1/3,1]$ by a subset of $[N/16,N]$ of core denominators. To make the cutoffs coincide exactly, use $a$ equal to the sufficiently small constant chosen for their lemma; the conditions that all prime powers be at most their real cutoff or its floor are identical. This last restriction on the representing denominators follows from the proof, not from the lemma's abbreviated conclusion. The [Tang v2 proof of Lemma 3.3 and Proposition 3.1](https://github.com/QuanyuTang/erdos-problem-311-note/blob/main/On_Erd%C5%91s_Problem_311_v2.pdf) gives the same core property if the exponent 4 in the cutoff is replaced by 3 with its own sufficiently small $a$. The result here does not need that note.

The sum of the reciprocals of all rough denominators is $o(1)$. In detail, each rough denominator is divisible by a prime power exceeding $y$; [Liu–Sawhney Lemma 2.3](https://arxiv.org/html/2404.07113v1) bounds their number up to $u\in[y,N]$ by $O(u\log(2u/y)/\log u)$. Apply that lemma with $t=\max(2,u/y)$, which is at most $u^{1/4}$ for all these $u$ and sufficiently large $N$ (integer rounding can change only the constants). Divide the range from $y$ to $N$ into intervals with successive endpoint ratios at most two. Each interval contributes $O(\log(2N/y)/\log y)$ to the reciprocal mass; there are $O(\log(2N/y))$ intervals. In particular the total is below $1/12$ eventually.

If $m\bmod P\in E$, choose a rough subset $B$ making that residue. Since $2\mid Q$ eventually, the rational
~~~math
z=1+m/L-\frac12-\sum_{d\in B}\frac1d
~~~
has denominator dividing $Q$ by the congruence. It belongs to $[1/3,1]$ by the bound on $m$ and on the rough mass. Use the lemma to represent $z$ using core denominators in $[N/16,N]$. The anchor denominator 2 is outside this interval for large $N$, and is neither rough nor drawn from $B$. Joining the two sets and the anchor proves the converse, with all denominators distinct. Finally $0\in E$ from the empty rough set, so $m=P$ is locally admissible once $Q>12$. The shortest nonzero integer in an admissible residue class thus lies in the proved window and yields the displayed formula. The signed formula uses no claim that a nearest residue is on a specific side of zero.

### Independent prime-power coordinates

For each prime $p$, let $e_p=v_p(L)$ and $b_p=v_p(Q)$. If $e_p>b_p$, the rough block for $p$ consists of the multiples of $p^{b_p+1}$ up to $N$. These blocks partition the rough denominators: two such powers of different primes would have product exceeding $y^2>N$. In the coordinate modulo $p^{e_p-b_p}$ only that block contributes, since $L/d$ is divisible by $p^{e_p-b_p}$ for every $d$ outside the block. Conversely every selection of a permitted local residue in each coordinate is attainable by uniting the corresponding disjoint block witnesses. The product of the moduli is $P$, so these local choices give exactly $E$ by the Chinese remainder theorem. This includes prime powers crossing the cutoff; omitting them in favor of just the primes exceeding $y$ would not prove the exact formula.

The remaining task is genuinely about the location of these CRT residues. Lemma 2.3 gives only $O(N\log\log N/\log N)$ rough denominators and hence $|E|=\exp(o(N))$, whereas $\log P=N-o(N)$ by the prime number theorem. This does not bound the least nonzero centered representative: one exceptional residue is enough. In particular $E$ contains zero by construction, so a statement about the distance to a random center is not a statement about the first nonzero residue at zero. To prove a positive uniform exponential rate via this route requires a nonzero representative of size at most $\exp((1-c)N+o(N))$ for some fixed $c>0$ at every sufficiently large $N$. The exact formula does not produce one.

## An effective exact algorithm, independently of smooth saturation

An elementary variant of the split also improves the worst-case complexity of the [direct meet-in-the-middle working report](https://www.erdosproblemaday.com/report/311). This algorithm does **not** assume the local saturation theorem, and is exact at every $N$.

Take $y=\max(1,\lfloor N/\log N\rfloor)$ for $N\ge2$, with harmless integer rounding. Compute a bitset of all sums of core weights $Q/d$, by starting with bit zero and successively OR-ing the bitset with its shift by $Q/d$. It has at most $1+QH_N$ bits, where $H_N=\sum_{n\le N}1/n$, and $\log Q=O(N/\log N)$. Enumerate rough subsets; for each, let $z$ be its sum of weights $L/d$. Query the core bitset for the closest occupied bit on either strict side of $(L-z)/P$, scaling the difference back by $P$; omit an exactly zero difference. Comparisons use integers only. There are at most $\exp(O(N\log\log N/\log N))$ rough subsets by Lemma 2.3. Even scanning the bitset each time, and allowing a polynomial factor for integer arithmetic and enumeration overhead, the total running time is
~~~math
\exp\!\left(O\!\left(\frac{N\log\log N}{\log N}\right)\right).
~~~
This is a theoretical bound, not a claim of practical speed at the sizes in the previous working report.

## Exact checks

This standalone Python checker compares the split minimization to full enumeration, then compares the CRT coordinates to direct projected subset sums. These finite checks test the algorithm and modular bookkeeping, not the smooth saturation theorem.

~~~python
from fractions import Fraction
from itertools import product
from math import isqrt, lcm

def weightsums(weights):
    sums = {0}
    for a in weights:
        sums |= {x+a for x in sums}
    return sums

def split_min(n, y):
    L, Q = lcm(*range(1,n+1)), lcm(*range(1,y+1))
    P = L // Q
    bits = 1
    for d in range(1,n+1):
        if Q % d == 0:
            bits |= bits << (Q//d)
    best = L
    for z in weightsums(L//d for d in range(1,n+1) if Q % d):
        t = L-z
        low = (t-1)//P
        if low >= 0:
            prefix = bits & ((1 << (low+1))-1)
            if prefix:
                best = min(best, t-P*(prefix.bit_length()-1))
        high = max(0,t//P+1)
        tail = bits >> high
        if tail:
            nxt = high + (tail & -tail).bit_length()-1
            best = min(best, P*nxt-t)
    return Fraction(best,L)

cases = 0
for n in range(2,18):
    L = lcm(*range(1,n+1))
    direct = Fraction(min(abs(x-L) for x in weightsums(
        L//d for d in range(1,n+1)) if x != L), L)
    for y in range(1,n+1):
        assert split_min(n,y) == direct
        cases += 1

crt_cases = 0
for n in range(9,32):
    L = lcm(*range(1,n+1))
    for y in range(isqrt(n)+1,n):
        Q = lcm(*range(1,y+1))
        P = L//Q
        local = []
        blocks = []
        for p in range(2,n+1):
            if any(p%d == 0 for d in range(2,isqrt(p)+1)):
                continue
            r = p
            while r <= y:
                r *= p
            if r > n:
                continue
            f = 1
            while P%(p*f)==0:
                f *= p
            block = list(range(r,n+1,r))
            blocks.extend(block)
            local.append((f,{x%f for x in weightsums(L//d for d in block)}))
        rough = [d for d in range(1,n+1) if Q%d]
        assert sorted(blocks) == rough
        projected = {z%P for z in weightsums(L//d for d in rough)}
        tuples = {tuple(z%f for f,_ in local) for z in projected}
        assert tuples == set(product(*(s for _,s in local)))
        assert len(tuples) == len(projected)
        crt_cases += 1

print(f"{cases} exact split-min comparisons; {crt_cases} CRT partitions")
~~~
