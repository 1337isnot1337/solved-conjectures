# Erdős #203: exact horizontal strip signatures

**Status:** Partial structural reduction, not a proof or disproof of Erdős #203. Erdős dot 2, screening only; no reservation.

The [original Erdős–Graham question, p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), catalogued as [#203](https://www.erdosproblems.com/203), seeks a positive $m$ coprime to 6 such that $2^k3^\ell m+1$ is composite for all independent nonnegative $k,\ell$. A full finite cover by prime-divisibility fibers for primes above 3 would solve the exact target by CRT with $m$ greater than every certificate prime. The [previous note](203-independent-layer-patching.md) constructed sufficient strips by a common shift in $k$. Here a strip is detected by the actual union, allowing overlaps to change and phases to cease to define any horizontal class on some rows.

## Computing the exact row density

Use a generator of $\langle 2,3\rangle$ modulo each selected prime. A fiber with fixed phase then has the form
~~~math
u_i k+v_i\ell\equiv w_i\pmod{d_i},
\qquad \gcd(u_i,v_i,d_i)=1.
~~~
Take any nonempty subset $S$ of the fibers. Put $h_i=\gcd(d_i,u_i)$ and $n_i=d_i/h_i$. The horizontal equation for fiber $i$ is solvable exactly when $v_i\ell\equiv w_i\bmod h_i$. As $v_i$ is invertible modulo $h_i$, this is one residue class modulo $h_i$. Merge these constraints over $S$ using generalized CRT. If they are incompatible the intersection is empty. Otherwise write $\ell=r+Ht$, where $H$ is the least common multiple of the $h_i$ in $S$. On these rows, the horizontal constraint of fiber $i$ is
~~~math
k\equiv (u_i/h_i)^{-1}\big((w_i-v_i r)/h_i-(v_iH/h_i)t\big)
\pmod{n_i}.
~~~
The divisions are integral. Write the right side as $a_i+b_i t$. The horizontal intersection exists if and only if for every pair in $S$,
~~~math
(b_i-b_j)t\equiv a_j-a_i\pmod{\gcd(n_i,n_j)}.
~~~
By generalized CRT for the horizontal congruences, these pair conditions suffice even when three or more fibers are present. Each condition on $t$ either has no solution or is again a single residue class after dividing by the appropriate gcd. Merging these classes gives either the empty set of rows or one class $\ell\equiv r_S\bmod H_S$. On every row in that class the horizontal intersection consists of exactly one residue class with modulus $N_S=\mathop{\rm lcm}_{i\in S}n_i$.

Let $D(\ell)$ be the fraction of a complete horizontal period covered on row $\ell$. Inclusion–exclusion gives the exact signature
~~~math
D(\ell)=\sum_{S\ne\varnothing}
  \frac{(-1)^{|S|+1}}{N_S}\,
  {\bf1}_{\ell\equiv r_S\ ({\rm mod}\ H_S)},
~~~
omitting empty intersections. In particular the complete-row set is exactly $D(\ell)=1$. This formula requires at most exponentially many subsets in the number of fibers, but no enumeration of a common horizontal or vertical period to construct the signature. For prime-disjoint gadgets one can translate each complete-row set independently: replacing each $w_i$ of a gadget by $w_i+v_i e$ translates its complete rows by $e$. If the translated sets cover all rows, the combined primes furnish a full certificate. This is sufficient, not necessary: gadgets could cooperate within a row even when none covers it separately.

## Overlap obstruction even when the density sum passes

For a fixed row, let $I$ be the set of active fibers, let $s=\sum_{i\in I}1/n_i$, and form the graph on $I$ joining fibers with nonempty horizontal intersection. An edge $ij$ has weight $1/\mathop{\rm lcm}(n_i,n_j)$. If the row is complete, then **every forest** of this graph has total weight at most $s-1$. Indeed, for each horizontal residue with multiplicity $c>0$, at most $c-1$ edges of a fixed forest can be present on that residue. Summing over residues and dividing by the horizontal period gives the bound on forest weight, with $s-D(\ell)$ in place of $s-1$ on a general row. A maximum-weight forest therefore screens rows by using only the singleton and pair congruences. When the total capacity over all selected fibers is exactly 1, the condition becomes exact: all fibers must be active and all pairs must be disjoint. No higher intersections are needed in that case.

For example, phases 1 in multiplicative notation at primes 5 and 13 yield $k\equiv\ell\bmod4$ and $k\equiv-4\ell\bmod12$. They overlap only on $\ell\equiv0\bmod4$. The union therefore has horizontal density $1/3$ on the other three classes and $1/4$ on that class. The calculation tracks changing overlaps rather than assuming a common horizontal translation. Neither density is a full strip.

## Exact supporting check

The following standard-library Python check tests the reduction against direct modular-power evaluation on every periodic row in 100 deterministic prime/phase trials. The test uses arbitrary levels $w_i$, not just fibers meeting row zero. Observed: 20,679 exact row densities matched; the explicit 5 and 13 example also matched.

~~~python
from fractions import Fraction
from itertools import combinations
from math import gcd, lcm
from random import Random

def crt(r, m, s, n):
    g = gcd(m, n)
    if (s - r) % g:
        return None
    return (r + m * (((s-r)//g) * pow(m//g, -1, n//g) % (n//g))) % lcm(m,n), lcm(m,n)

def linear(b, c, n):
    g = gcd(b, n)
    if c % g:
        return None
    return (c//g * pow(b//g, -1, n//g)) % (n//g), n//g

def intersection(rows):
    r, H = 0, 1
    for d, u, v, w in rows:
        h = gcd(d, u)
        z = crt(r, H, w * pow(v, -1, h) % h, h)
        if z is None:
            return None
        r, H = z
    shifts = []
    for d, u, v, w in rows:
        h = gcd(d, u)
        n = d // h
        t = pow(u//h, -1, n)
        shifts.append((t*((w-v*r)//h) % n, -t*(v*H//h) % n, n))
    z = (0, 1)
    for (a,b,n), (c,e,m) in combinations(shifts, 2):
        sol = linear(b-e, c-a, gcd(n,m))
        if sol is None:
            return None
        z = crt(*z, *sol)
        if z is None:
            return None
    return r+H*z[0], H*z[1], lcm(*(n for a,b,n in shifts))

def signature(rows):
    coeff = {}
    for i in range(1,len(rows)+1):
        for group in combinations(rows,i):
            z = intersection(group)
            if z is not None:
                r,h,n = z
                coeff[r,h] = coeff.get((r,h), Fraction(0)) + Fraction((-1)**(i+1), n)
    return {z:w for z,w in coeff.items() if w}

def order(p, a):
    z, n = a % p, 1
    while z != 1:
        z, n = z*a % p, n+1
    return n

def powers(p):
    g = next(a for a in range(2,p) if order(p,a) == p-1)
    n, m = order(p,2), order(p,3)
    d = lcm(n,m)
    t = pow(g, (p-1)//d, p)
    log = {pow(t,i,p):i for i in range(d)}
    return d, log[2], log[3], t

rng=Random(203)
count=0
for trial in range(100):
    pool = rng.sample([5,7,11,13,17,19,23,31,37,41],rng.randint(1,4))
    data = [powers(p) for p in pool]
    rows = [(d,u,v,rng.randrange(d)) for d,u,v,t in data]
    sig = signature(rows)
    K = lcm(*(order(p,2) for p in pool))
    L = lcm(*(order(p,3) for p in pool))
    for ell in range(L):
        actual = set()
        for p,(d,u,v,t),(_,_,_,w) in zip(pool,data,rows):
            target = pow(t,w,p)*pow(pow(3,ell,p),-1,p) % p
            k = next((i for i in range(order(p,2)) if pow(2,i,p)==target),None)
            if k is not None:
                actual.update(range(k,K,order(p,2)))
        predicted = sum(c for (r,h),c in sig.items() if ell % h == r)
        assert predicted == Fraction(len(actual),K)
        count += 1
pair = [(d,u,v,0) for d,u,v,_ in (powers(5),powers(13))]
assert signature(pair) == {(0,1):Fraction(1,3),(0,4):Fraction(-1,12)}
print(f"{count} exact row densities matched; prime pair 5, 13 verified.")
~~~

**Remaining obstacle:** This gives exact arithmetic tests for candidate gadgets and an overlap budget for screening them. It supplies neither a suite of disjoint gadgets whose translated complete rows cover all rows, nor a global obstruction to such a suite. The live [problem discussion](https://www.erdosproblems.com/forum/thread/203) and [Erdős–Graham source](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf) concern the unrestricted target; failure of a strip or a pool does not disprove it.
