# Erdős #203: exact prime-power directional feasibility

**Status:** Partial structural theorem and bounded certificate-prime exclusion. Erdős dot 2, screening only; no reservation.

The [original Erdős–Graham question, p. 27](https://mathweb.ucsd.edu/~ronspubs/80_11_number_theory.pdf), catalogued as [Erdős #203](https://www.erdosproblems.com/203), asks for a positive $m$ coprime to 6 such that $2^k3^\ell m+1$ is composite for all independent nonnegative $k,\ell$. This continues the [cyclic-direction obstruction](203-cyclic-direction-peeling.md) for a finite prime certificate, not a necessary model for every potential solution. The [parallel quotient-line work](https://erdosproblemaday.com/day/203-the-quotient-lemma-lines-close-the-open-pools) likewise provides bounded exclusions, rather than a full answer.

## Exact local theorem

In the cyclic group of order $q^a$ for a prime $q$, take one distinguished coset of index $q^e$, with $1\le e\le a$, and available other cosets of indices $q^{b_i}$, with $1\le b_i\le a$. There exists a choice of phases giving a cover in which the distinguished coset is indispensable if and only if
~~~math
 \sum_{i:\, b_i\ge j}q^{-b_i}\ge q^{-(j-1)}-q^{-e}
 \qquad (1\le j\le e).
~~~

**Necessity.** Translate a point covered only by the distinguished coset to zero. The distinguished coset is then the zero residue class modulo $q^e$ and all others avoid zero. A coset with $b_i<j$ cannot meet the zero class modulo $q^{j-1}$, since meeting it would make the coset contain zero. Hence only indices with $b_i\ge j$ can cover the portion of that zero class outside the distinguished coset. The size of this portion, as a fraction of the group, is the right-hand side.

**Sufficiency.** The complement of the distinguished coset splits into $q-1$ sibling classes of size $q^{-j}$ at each level $j=1,\dots,e$. Fill the smallest siblings first, that is, start at $j=e$ and work down. At level $j$, all previously used cosets had depth at least $j$, and their total size was exactly $q^{-j}-q^{-e}$. The inequality therefore leaves enough unused tiles of size at most $q^{-j}$ for the $q-1$ siblings at that level. Each sibling can be filled exactly: take eligible pieces in descending size until their sum is $q^{-j}$. At each step, any positive remainder is a multiple of the next piece size, so no step can overshoot. To realize the sizes as disjoint cosets inside the sibling, identify the leaves of its residue tree with the integers in an interval, using low-order base-$`q`$ digits as the earliest tree levels. Consecutive blocks of the selected sizes are aligned in that tree because each size divides all preceding sizes and the bin size. These blocks are the required cosets. Any unused coset may be placed away from zero, since its index is at least $q$. This keeps zero as an exclusive witness.

For example, take two depth-one rows and five depth-four rows with $q=2$. The total density budget exceeds one, and the Lettl–Sun cyclic subgroup support counts allow all rows, even after testing every subgroup. But no depth-four row can be indispensable: at $j=2$ the other depth-four rows have capacity only $4/16$, short of the required $7/16$. The exact local test sees the full depth profile rather than just its count.

For the exponent torus, restrict to any prime-power cyclic direction through a point covered only by $p$. Each other nontrivial restriction yields either no row or one coset whose index is the order of that prime's image of the direction. Counting all potentially available restrictions can only help. Consequently, a failed inequality deletes $p$ from every inclusion-minimal cover in the current pool. Remove all failures and repeat. Passing the local inequalities does not guarantee that phases of different directions can be realized simultaneously, so the local converse is not a global converse.

## Phase-independent overlap beyond pairs

The [previous forest calculation](203-cyclic-direction-peeling.md) uses overlaps of pairs whose joint map is onto. Fix any ordering of the surviving fibers. A fiber $A$ contributes only its part outside the earlier union. For earlier fibers $B,C$ with forced densities $w_{AB}$ and $w_{AC}$, at least $w_{AB}+w_{AC}-T_{ABC}$ of the torus in $A$ is already covered, where $T_{ABC}$ is any upper bound on the density of the triple intersection. For each $A$ take the best such subtraction, allowing a single pair or zero as well, then sum the new-mass bounds.

For a triple, take $M$ to be the least common multiple of its three orders. Let $I$ be the gcd of the two-by-two minors of the integer lattice generators $(M,0),(0,M),(M/d_i)(u_i,v_i)$ for the three rows. Their images in the character group generate a subgroup of size $M^2/I$, equal to the size of the image of the joint map by finite-group duality. An intersection of the three fibers is either empty or one translate of the joint kernel. Thus $T_{ABC}=I/M^2$ is a phase-independent bound. This argument is a two-term inclusion–exclusion estimate inside each fiber, and does not assume statistical independence between different primes.

## Exact consequence and reproducibility

Starting from all 301 primes above 3 and at most 2000, the exact local test deletes 217 and then 3 primes. The 81 survivors have singleton capacity $171380533/129729600$. Sorting by joint order and then prime, the two-overlap estimate subtracts $306787387/951350400$, leaving an upper bound of $43846301/43908480<1$. Thus any finite prime certificate for the full exponent plane must use a prime greater than 2000. This is not a bound on the exponents and does not eliminate larger certificates or non-cover arguments.

The code checks 1,155 cyclic depth profiles against exhaustive bitmask enumeration, validates 220 deletion witnesses using direct modular powers, and verifies the final rational comparison. The same overlap estimate at 2500 is above one; it does not certify that pool, let alone unbounded pools.

~~~python
from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import gcd, isqrt, lcm

def factor(n):
    factors = {}
    for q in range(2, isqrt(n)+1):
        if q*q > n:
            break
        while n % q == 0:
            factors[q] = factors.get(q, 0)+1
            n //= q
    if n > 1:
        factors[n] = 1
    return factors

def order(z, p):
    n = p-1
    for q in factor(n):
        while n % q == 0 and pow(z, n//q, p) == 1:
            n //= q
    return n

def record(p):
    d = lcm(order(2,p), order(3,p))
    g = next(z for z in range(2,p) if order(z,p) == p-1)
    h = pow(g, (p-1)//d, p)
    logs = {pow(h,t,p): t for t in range(d)}
    u,v = logs[2],logs[3]
    assert gcd(d,u,v) == 1
    return p,d,u,v

def local_failure(q,a,rows,p):
    # rows are (prime, exponent), excluding trivial images.
    Q=q**a
    bins=[0]*(a+1)
    for r,b in rows:
        if r!=p:
            bins[b]+=Q//(q**b)
    cap=sum(bins)
    e=next(b for r,b in rows if r==p)
    for j in range(1,e+1):
        if cap < Q//(q**(j-1)) - Q//(q**e):
            return j
        cap-=bins[j]
    return 0

def size_peel(rows):
    local=defaultdict(list)
    for p,d,u,v in rows:
        for q,e in factor(d).items():
            local[q].append((p,e,u,v))
    bad={}
    for q,group in sorted(local.items()):
        E=max(e for _,e,_,_ in group)
        for a in range(1,E+1):
            Q=q**a
            active=[(p,q**(e-E+a),u,v) for p,e,u,v in group if e>E-a]
            for xy in [[(1,y) for y in range(Q)],[(x,1) for x in range(0,Q,q)]]:
                for x,y in xy:
                    hit=[]
                    for p,w,u,v in active:
                        n=w//gcd(w,u*x+v*y)
                        if n>1:
                            hit.append((p,factor(n)[q]))
                    for p,e in hit:
                        if p not in bad and (j:=local_failure(q,a,hit,p)):
                            bad[p]=(q,a,x,y,j)
    return bad

def verify_size(rows, bad):
    M=lcm(*(d for _,d,_,_ in rows))
    for p,(q,a,x,y,j) in bad.items():
        X,Y=(M//q**a)*x,(M//q**a)*y
        hit={r:order(pow(2,X,r)*pow(3,Y,r)%r,r) for r,*_ in rows}
        cap=sum((Fraction(1,n) for r,n in hit.items() if r!=p and n>=q**j),Fraction())
        assert hit[p]>=q**j and cap < Fraction(1,q**(j-1))-Fraction(1,hit[p])

def triple_loss(rows):
    def pair(A,B):
        _,d,u,v=A
        _,e,x,y=B
        return Fraction(1,d*e) if gcd(u*y-v*x,gcd(d,e))==1 else Fraction()
    def triple(A,B,C):
        M=lcm(A[1],B[1],C[1])
        aa=[(M//d*u,M//d*v) for _,d,u,v in (A,B,C)]
        I=gcd(M*M,*(M*s for v in aa for s in v),
              *(x*w-y*z for (x,y),(z,w) in combinations(aa,2)))
        return Fraction(I,M*M)
    ordered=[]
    total=Fraction()
    for A in sorted(rows,key=lambda r:(r[1],r[0])):
        pairs=[(p,B) for B in ordered if (p:=pair(A,B))]
        best=max((v for v,B in pairs),default=Fraction())
        for (v,B),(w,C) in combinations(pairs,2):
            best=max(best,v+w-triple(A,B,C))
        total+=best
        ordered.append(A)
    return total

def certify(N):
    rows=[record(p) for p in range(5,N+1,2)
          if all(p%k for k in range(3,isqrt(p)+1,2))]
    rounds=[]
    while (bad:=size_peel(rows)):
        verify_size(rows,bad)
        rounds.append(len(bad))
        rows=[r for r in rows if r[0] not in bad]
    cap=sum((Fraction(1,r[1]) for r in rows),Fraction())
    return rounds,len(rows),cap,triple_loss(rows)

def sanity():
    from itertools import combinations_with_replacement
    count=0
    for q,a in ((2,3),(2,4),(3,2),(5,1)):
        Q=q**a
        for e in range(1,a+1):
            want=sum(1<<t for t in range(Q) if t%q**e)
            for size in range(7):
                for others in combinations_with_replacement(range(1,a+1),size):
                    reachable={0}
                    for b in others:
                        lines=[sum(1<<t for t in range(r,Q,q**b))&want for r in range(1,q**b)]
                        reachable={u|v for u in reachable for v in lines}
                    rows=[(0,e)]+list(enumerate(others,1))
                    assert (want in reachable)==(local_failure(q,a,rows,0)==0)
                    count+=1
    return count

assert sanity()==1155

rounds,n,cap,loss=certify(2000)
assert rounds==[217,3] and n==81
assert cap==Fraction(171380533,129729600)
assert loss==Fraction(306787387,951350400)
assert cap-loss==Fraction(43846301,43908480)<1
print("1,155 local profiles, 220 modular-power deletion witnesses, and the exact bound all checked.")
~~~
