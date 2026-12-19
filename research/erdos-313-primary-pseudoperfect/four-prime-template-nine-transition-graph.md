# A transition graph for nine primitive width-four templates

Partial result for [Erdős #313](https://www.erdosproblems.com/313), issue [#1207](https://github.com/1337isnot1337/solved-conjectures/issues/1207). This extends the [two-template gap-prime obstruction](four-prime-template-gap-switch-blockers.md) to a specific nine-template library. It neither classifies all templates nor excludes infinite repetition of a single template.

An exact exploratory search used even t from 4 through 80, ordered odd primes t<p<q<r<s, first three primes through 50,000, and positive defects d,h,c all >1. The bounds p≤4t, dq≤3tp and hr≤2tpq follow from bounding each remaining fraction by the least remaining prime's reciprocal (a violation misses the target by more than the final reciprocal). The final s was computed by exact division of tpqr+1 by c, then tested by trial division; all reported s are small enough for that test. The search used the [same-residue mod 4 restriction](four-prime-single-quadratic-nested-chain.md), tried 1,093,489 triples after its filters, and found the following nine. In each example no proper subset fills defect 1, tested by its exact defect. These are prime-valued general port examples, not new primary pseudoperfect numbers.

| Label | Seed | Four prime values | Gaps (d,h,c) |
| --- | ---: | --- | --- |
| 0 | 14 | 17, 97, 461, 7901 | 3, 53, 1347 |
| 1 | 32 | 37, 313, 1721, 2237 | 5, 381, 285109 |
| 2 | 32 | 59, 79, 631, 17291 | 27, 245, 5443 |
| 3 | 36 | 41, 409, 1061, 25620349 | 5, 569, 25 |
| 4 | 54 | 59, 683, 9511, 10447399 | 5, 229, 1981 |
| 5 | 56 | 61, 809, 4481, 225133 | 5, 629, 55005 |
| 6 | 64 | 73, 601, 3833, 631273 | 9, 737, 17049 |
| 7 | 64 | 107, 307, 331, 1372531 | 43, 6353, 507 |
| 8 | 70 | 113, 349, 389, 7509577 | 43, 7097, 143 |

## Shared gap primes

For an ordered pair of templates, consider any prime ell≤997 dividing a gap in the second template. At a genuine prime step, the input to that second template is a unit at ell: if ell divides the first gap, the first new prime could not be coprime to the seed; if it divides the middle or last gap, the corresponding candidate numerator cannot vanish because adjacent gaps are coprime. If the first seed is at least 1000, no new prime in either step can equal ell, since each exceeds its seed. So every intermediate product in both steps must be a unit.

Start with every nonzero residue for t. To process each stage t -> t(t+a)/b, if b is a unit take the exact nonzero images modulo ell. If b is divisible by ell, require that a preceding residue satisfies t+a=0, then allow *every* nonzero residue for the quotient product. This reset makes an overestimate, since it forgets higher digits. It is valid even if both templates have denominators at ell. If the set empties, the pair is impossible. The four stages for (d,h,c) use (a,b)=(d,1),(h,d),(c,h),(1,c).

The 81 ordered pairs leave the following possible targets, in row order:

    [0,2], [1,6], [2,3], [4,6], [], [0,1,5], [], [2,6], [7].

Removing self edges leaves a directed acyclic graph, with longest paths of four edges (for example 5->0->2->3->4). Thus **any prime-producing chain in this library from a seed ≥1000 can switch templates at most four times**. An infinite chain would eventually repeat one of 0,1,2,5 forever. This does not show any surviving transition can really occur.

## Exact graph certificate

~~~python
from math import isqrt
library = [(3,53,1347),(5,381,285109),(27,245,5443),
           (5,569,25),(5,229,1981),(5,629,55005),
           (9,737,17049),(43,6353,507),(43,7097,143)]
primes = [p for p in range(2,998) if
          all(p%j for j in range(2,isqrt(p)+1))]

def stages(gaps):
    d,h,c = gaps
    return [(d,1),(h,d),(c,h),(1,c)]

def admits(old,new,p):
    state = set(range(1,p))
    for a,b in stages(old)+stages(new):
        if b%p:
            z = pow(b,-1,p)
            state = {x*(x+a)*z%p for x in state}-{0}
        elif any((x+a)%p == 0 for x in state):
            state = set(range(1,p))
        else:
            return False
        if not state:
            return False
    return True

G = [[j for j,new in enumerate(library)
      if all(admits(old,new,p) for p in primes
             if new[0]*new[1]*new[2]%p == 0)]
     for old in library]
assert G == [[0,2],[1,6],[2,3],[4,6],[],[0,1,5],[],[2,6],[7]]

def depth(i, trail):
    assert i not in trail
    return max([0]+[1+depth(j,trail|{i}) for j in G[i] if j!=i])
assert max(depth(i,set()) for i in range(len(G))) == 4
~~~
