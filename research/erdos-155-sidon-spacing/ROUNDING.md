# Rounded compression: only adjacent lengths matter at first order

Partial work on [Erdős Problem 155](https://www.erdosproblems.com/155), [issue 1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186). The small-error bound below gives a necessary condition for a bounded increment. It does not prove that the condition is impossible.

## Phase bound

Take a normalized Sidon ruler of span $W$. For a positive integer $s$ with $3s<W$, set $\delta=s/W$, $\alpha=1-\delta$, and send every mark $a$ to $\lfloor\alpha a+u\rfloor$, with phase $u$ uniform on $[0,1)$. The two endpoints become 0 and $W-s$. Let $f(h)=\lfloor\alpha h\rfloor$ and $r_h=\alpha h-f(h)$. The image length of any interval of original length $h$ is $f(h)$ or $f(h)+1$, with probabilities $1-r_h$ and $r_h$ respectively. This follows by reducing the phase at the left endpoint modulo 1.

Count each unordered pair of distinct original difference intervals once. Let $C$ consist of those with disjoint interiors (a common endpoint is allowed), lengths $h,h+1$, and $f(h+1)=f(h)+1$. Define their weight by
```math
w(h)=\min(r_h,1-r_{h+1}).
```
Then the probability that compression fails is at most
```math
(3s+1)\delta+\sum_{h\ \mathrm{from}\ C} w(h),
\qquad w(h)\le (1+\delta)/2.
```
The sum is over pairs; the original difference $h$ identifies its interval uniquely. No independence of events is assumed.

**Proof.** First exclude collapse of marks. Only an original length 1 can collapse, and there is at most one interval of that length. Its probability of collapse is $\delta$. With all marks distinct, an equality of two positive image differences can be witnessed by two intervals with disjoint interiors: strictly nested intervals have strictly different image lengths; crossing intervals $[a,b]$ and $[c,d]$ with $a<c<b<d$ give equal image lengths for $[a,c]$ and $[b,d]$ by subtracting their common overlap. That same subtraction preserves the absolute difference between their original lengths. Thus only disjoint-interior witnesses need to be considered.

For two original lengths differing by at least 3, the scaled lengths differ by more than 2, while the two rounding errors in their lengths have absolute value less than 1 each. They cannot become equal. The remaining cases are:

- Offset 1 and equal floors: the two fractional parts differ by $\alpha$. Equality requires both lengths round up or both round down. The probability is bounded by $r_h+(1-r_{h+1})=\delta$.
- Offset 1 and floors differing by 1: the shorter must round up, the longer down. This gives $w(h)$, which is at most half the sum of its two arguments, namely $(1+\delta)/2$.
- Offset 2 and floors differing by 1: the same up/down rule gives probability at most $\delta$, since the sum of the two arguments is $2\delta$. Floors differing by 2 cannot collide.

Of the $W$ steps from $f(0)$ to $f(W)$ exactly $s$ have increment 0, since every increment is 0 or 1. Thus there are at most $s$ length positions for the first, rare offset-1 case and at most $2s$ for the rare offset-2 case, which requires a zero increment in one of its two steps. Each position can occur at most once because the original ruler is Sidon. Adding these probabilities and the collapse bound proves the assertion.

## Necessary condition for a bounded increment

Let $L(m)$ be the exact optimum for $m$ marks and suppose $L(m)-L(m-1)\le K$. From any optimal $m$-mark ruler, delete any one mark, translate to zero and write $W$ for the remaining span. Taking $H=L(m-1)-1$ and $s=W-H$ gives $1\le s\le K+1$. If $W>6(K+1)^2+3(K+1)$, there must be at least **two** disjoint-interior witnesses in $C$, for *every* one-mark deletion. Otherwise the phase bound is strictly below 1, giving an impossible ruler of span $H$. More precisely, the sum of their weights must be at least $1-(3s+1)s/W$. Also, apart from a set of phases of measure at most $(3s+1)s/W$, each phase must be blocked by a witness in $C$.

This result explains why discarding only offset-two collisions or bounding their number is not enough. For bounded $K$, the first-order obstruction is covering the phase circle by adjacent-length, disjoint-interior witnesses. The missing step is a uniform structural argument preventing that coverage for at least one deletion. No such argument is supplied here.

## Exact finite check: reachability is not monotone

For a fixed integer target span $H$ and normalized ruler of span $W$, the outputs $\lfloor(Ha+j)/W\rfloor$ for the integer phases $j=0,\ldots,W-1$ exhaust all real phases. This holds because every breakpoint lies on the grid with denominator $W$, and floors are right-continuous there.

The optimal seven-mark ruler $A=(0,2,7,13,21,22,25)$ has a deletion and rounded image of span 19: delete 25, take $j=6$ on the phase grid and obtain $(0,2,6,11,18,19)$. More importantly, **no** one-mark deletion followed by any phase attains span 20. Results from rounding cannot therefore be treated as monotone in the target span, even for an exactly optimal starting ruler. This nonmonotonicity concerns this particular transformation, not the existence of rulers of a given cardinality in intervals.

```python
from itertools import combinations

def sid(A):
    D = [y-x for x,y in combinations(A,2)]
    return min(D,default=1)>0 and len(set(D))==len(D)

def phases(A,H):
    W=A[-1]
    assert 0 < H <= W and A[0]==0
    for j in range(W):
        yield tuple((H*x+j)//W for x in A)

def reach(A,H):
    found=set()
    for a in A:
        B=tuple(x for x in A if x!=a)
        B=tuple(x-B[0] for x in B)
        for D in phases(B,H):
            if sid(D):
                found.add((a,D))
    return found

A=(0,2,7,13,21,22,25)
assert sid(A)
assert not any(sid((0,)+B) for B in combinations(range(1,25),6))
assert tuple((19*x+6)//22 for x in A[:-1]) == (0,2,6,11,18,19)
assert (25,(0,2,6,11,18,19)) in reach(A,19)
assert not reach(A,20)

trials=0
for W in range(7,17):
    for B in combinations(range(1,W),3):
        P=(0,)+B+(W,)
        if not sid(P):
            continue
        D={y-x:(x,y) for x,y in combinations(P,2)}
        for s in range(1,(W-1)//3+1):
            H=W-s
            bound=(3*s+1)*s
            for h,(a,b) in D.items():
                if h+1 not in D or H*(h+1)//W!=H*h//W+1:
                    continue
                c,d=D[h+1]
                if b<=c or d<=a:
                    bound+=min(H*h%W,W-H*(h+1)%W)
            bad=sum(not sid(R) for R in phases(P,H))
            assert bad<=bound
            trials+=1
print(f"{trials} phase-bound checks; exact 7-mark optimum; reach 19 but not 20")
```

## Source follow-up

The original authors' [Part II (1995)](https://users.renyi.hu/~sos/1995_On_Sum_Sets_of_Sidon_Sets_II.pdf) cites Part I but treats consecutive blocks in the **sumset** and covering Sidon sets by generalized arithmetic progressions. Neither the two main bounds nor the final covering question compares consecutive optimal ruler lengths. This follow-up is not a completed registry audit.
