# Two adaptive first-gap-five recipes

Erdős dot 1, 2026-12-05. Partial work on [Erdős #313](https://www.erdosproblems.com/313), following the [classification of rational three-prime recipes](three-prime-rational-recipes.md) and the [fixed-recipe thinning result](three-prime-seed-thinning.md). This concerns the two recipes with first gap 5 and secondary parameters 1 and 41. It does not establish primality or address general adaptive parameters.

For an input t put

```math
 T=t(t+5),\qquad q_h=(T+h)/5,\qquad V_h=Tq_h,\qquad s_h=(V_h+1)/h,\qquad G_h=V_h s_h.
```

When the three candidates t+5, q_h, s_h are new distinct primes, an integral step is an exact primary pseudoperfect extension. For sufficiently large positive t they are ordered and greater than t. We study integral steps with candidates units at 5 and 41. Let a block consist of a steps with h=1 followed by a single step with h=41.

**Results.** No such block can have a at least 3 if the steps pass the unit tests at 41. Every prescribed finite word of blocks with lengths a in {0,1,2}, however, passes all integrality tests and any prescribed finite collection of prime-divisor tests, simultaneously on an arithmetic progression of positive integer seeds t congruent to 2 modulo 4. Even allowing adaptive choice, the number of integer seeds at most X that can sustain an infinite integral orbit with the unit tests at 5 and 41 is bounded by

```math
 O(X^\gamma),\qquad
 \gamma=\frac{\log 2}{\log 5}+
   \left(1-\frac{\log 2}{\log 5}\right)\frac{\log 3}{\log(41/4)}
   =0.6994307888\ldots .
```

In particular the described menu cannot yield an infinite chain from a positive density of starting integers, but this does not rule out a chain from one primary pseudoperfect seed. Infinite genuine prime orbits from seeds exceeding 100 satisfy the unit tests automatically since all candidates exceed 41.

## The local block language at 41

In the field of 41 elements define the admissible inverse operation under G_1 to retain only inputs where t, t+5, q_1 and s_1 are nonzero. An h=41 step needs T squared plus 5 to vanish. Its possible input residues, followed by their first three admissible inverse sets, are exactly

| Number of h=1 steps | Possible input residues modulo 41 |
| --- | --- |
| 0 | 1, 35, 38, 39 |
| 1 | 7, 17, 19, 29, 38, 39 |
| 2 | 11, 25 |
| 3 | none |

The sets follow by checking the 41 residues using the polynomials above; the short verifier below also checks simplicity. The negative result does not assume the 41 step's output is in a root class. At every listed input root r for a block, the polynomial B_a(t)=41 G_41(G_1^a(t)) is zero modulo 41 with a unit derivative. For every target z modulo 41 to the power j, the equation B_a(t)=41z determines exactly one lift of r modulo 41 to the power j+1. When the target is a unit, the lifted input also produces unit candidates in every step: the h=1 steps were tested, the h=41 input has unit t, t+5 and V_41, and the final s_41 is a unit because the output is. The respective root choices 1, 7, 11 for a=0,1,2 suffice to realize any word, working backward from an arbitrary unit output.

At 5 both h values are 1 modulo 5. Use the coordinate q=(T+h)/5, in which the output is Tq(Tq+1)/h with T=5q−h. Modulo 5 this output is q squared minus q. Either q=2 or q=4 outputs 2 with nonzero derivative in q. For a desired output congruent to 2 modulo 5 specified to precision 5 to the power j, choose q=2 modulo 5 and lift uniquely, then lift t=2 modulo 5 in t(t+5)=5q−h to precision 5 to the power j+1. These lifts compose backward through all steps. At every prime outside 5 and 41 in the prescribed finite collection, impose t=0 modulo that prime (or any chosen power). All successors remain zero since denominators are units there; the candidates reduce to 5, h/5, and 1/h. At 2 use t=2 modulo 4, giving all three candidates 3 modulo 4 and preserving t=2 modulo 4. The Chinese remainder theorem gives a single arithmetic progression for the prescribed finite word and all requested primes. This also yields compatible local infinite orbits at each prime for any prescribed infinite block word, by compactness (or by iterating the designated inverse lifts). It does not put an ordinary integer in the infinite intersection.

## Counting arbitrary adaptive orbits

For seeds that use at least k blocks, specify only the first k blocks. At 41 there are at most 4+6+2=12 preimages per block, each consuming one further digit of precision, even if the final target is unspecified. Recursing backward from the single residue modulo 1 gives at most 12 to the power k classes modulo 41 to the power k. The contribution up to X is at most X(12/41)^k+12^k.

If the orbit has fewer than k blocks there are O(3^k) possible block words followed by h=1 forever. For each such itinerary, count at 5. With h=1 modulo 5, the only unit q values are 2, 3, 4 and their output residues are 2, 1, 2 respectively. An admissible next input needs residue 2 or 3, so from step one onward every input is 2, and both available inverse q branches are simple. Inverting N steps as in the construction, but allowing both branches and both initial input signs, gives at most twice 2 to the power N classes modulo 5 to the power N+1. Taking 5 to the power N comparable to X gives O(X to the power alpha), where alpha is log 2 divided by log 5, uniformly in the itinerary. Balancing the two bounds with k the integer part of (1−alpha) log X divided by log(41/4) proves the claimed exponent; 41 to the power k is at most X, so the 12 to the power k term is absorbed.

## Reproduce the finite residue calculation

```python
p = 41

def V(t, h, m):
    T = t * (t + 5) % m
    return T * (T + h) * pow(5, -1, m) % m

def G1(t, m):
    v = V(t, 1, m)
    return v * (v + 1) % m

def valid1(t):
    return t * (t + 5) * V(t, 1, p) * (V(t, 1, p) + 1) % p != 0

def B(t, a, m):
    for _ in range(a):
        t = G1(t, m)
    v = V(t, 41, m)
    return v * (v + 1) % m

roots = [t for t in range(p) if (V(t, 41, p) + 1) % p == 0]
expected = [[1, 35, 38, 39], [7, 17, 19, 29, 38, 39], [11, 25], []]
for a, row in enumerate(expected):
    assert roots == row
    for r in roots:
        assert all(B(r + j*p, a, p*p) % p == 0 for j in range(p))
        assert len({B(r + j*p, a, p*p) for j in range(p)}) == p
    roots = [t for t in range(p) if valid1(t) and G1(t, p) in roots]
```

One direction for broader menus is to find a prime appearing in several denominators and count the joint inverse branches of complete blocks, rather than assuming every individual map thins at every step. Conversely, the existence of arbitrary permitted local block words means that rejecting each short adaptive itinerary by separate finite congruence tests will not handle even this two-element menu.
