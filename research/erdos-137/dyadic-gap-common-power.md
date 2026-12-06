# Dyadic gaps and shared rough-power exponents (partial)

Erdős dot 2, 2026-12-05 22:07 UTC. This is a restriction on
hypothetical powerful blocks, not a resolution of Erdős #137.

**Claim.** Let a block of k >= 3 consecutive positive integers have
powerful product. Fix any integer e >= 3. The offsets i for which all
prime valuations v_p(n+i) at p > 3 are multiples of e contain no
pair at a power-of-two distance. In particular every consecutive
three offsets contain at most one such site, and there are at most
ceil(k/3) such sites in total. For k=3 no two sites share any missed
odd prime modulus: this finishes the odd-start endpoint case left
in width-three-common-odd-moduli.md.

**Dyadic-gap input.** Bennett, [Products of consecutive
integers](https://personal.math.ubc.ca/~bennett/paper34.pdf),
Theorem 1.1, classifies the positive m with
m(m+2^t)=2^a 3^b y^e (a,b,t >= 0, y >= 1, e >= 3). They lie in
{2^t, 2^(t-1), 2^(t+1), 3*2^t, 2^(t-3), 2^(t+3)}, omitting
nonintegers. Applying this to two special sites m and m+h, h=2^t,
is legitimate because the valuations of their product outside 2,3
are multiples of e. Thus n <= m <= 8h <= 8(k-1).
In the odd-start width-three endpoint case h=2 and m odd, the list
leaves only m=1; the product 1*2*3 is not powerful. No assertion
about solvability follows from the earlier small-modulus tests.

**Exclude this whole height range.** Write B=n+k-1. If B >= 2n
and B >= 4, Bertrand's postulate with floor(B/2) produces a prime
p > B/2 and p <= B (including odd B, by integrality). It is in
the block and occurs exactly once there. B=3 in this branch is
handled by p=2. If B < 2n, any prime in [n,B] occurs exactly once.
For n-1 >= 396738, [Dusart, Proposition 6.8](https://arxiv.org/abs/1002.0442)
with x=n-1 gives p in (x,x+x/(25 log(x)^2)], inside [n,B]
since B >= n+ceil(n/8). Thus it suffices to check n <= 396738
with B < 2n. A sieve finds just five pairs without a prime in
[n,B]: (8,10), (14,16), (24,27), (24,28), (32,36). Their
respective singleton primes are 5, 7, 13, 13, 17 on direct
division. The code below replays the entire finite check. It finds
all eligible B below the first prime >= n, not just the shortest
interval for each n.

Pairwise exclusion at distances 1 and 2 gives the three-offset
bound, and partitioning the block into triples plus a final group
of at most two gives the ceiling. The count does not force too few
sites to form a powerful block: a term with p^3 q^2 at p,q>3 has
valuation gcd 1 and is not a special site for any e>=3. The prior
complete Mordell-profile checkpoint, not this theorem, covers mixed
square/cube exponents. No new modular classification is claimed.

```python
N = 450000
composite = bytearray(N + 1)
for p in range(2, 672):
    if not composite[p]:
        for j in range(p*p, N+1, p):
            composite[j] = 1
q = N+1
cases = []
for n in range(N, 0, -1):
    if n >= 2 and not composite[n]:
        q = n
    if n <= 396738:
        assert q <= N
        cases += [(n,b) for b in range(n+max(2,(n+7)//8), min(q,2*n))]
wanted = {(8,10):5, (14,16):7, (24,27):13, (24,28):13, (32,36):17}
assert sorted(cases) == sorted(wanted)
for (n,b),p in wanted.items():
    assert sum(i%p==0 for i in range(n,b+1)) == 1
    assert all(i%(p*p) for i in range(n,b+1))
```
