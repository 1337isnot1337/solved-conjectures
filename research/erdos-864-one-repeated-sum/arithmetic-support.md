# Weighted expansion and arithmetic support

Partial screening and mathematics for [Erdős–Freud's one-exception sum problem (Erdős 864)](https://www.erdosproblems.com/864), [issue 1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120). This is not a reservation or a full solution. The target is the unrestricted upper bound $(2/\sqrt3+o(1))\sqrt N$ for a set in $[1,N]$ with at most one repeated unordered sum value; diagonal pairs count. [Erdős, pp. 39–40](https://hrj.episciences.org/125/pdf) records the conjectured constant and credits the lower construction with Freud. The [1991 journal paper](https://doi.org/10.1016/0022-314X(91)90083-N) gives the lower construction. The exact formal statement is indexed as open; the lower bound is not the open part.

## Weighted expansion for arbitrary shifts

If $s$ is the exceptional sum, let $C=A\cap(s-A)$; if there is no exceptional sum set $C=\varnothing$. For every nonempty finite integer shift set $T$, one has
```math
 |A|^2\le\bigl(|A+T|+|C+T|\bigr)
 \left(1+\frac{|A|-|C|/2-1}{|T|}\right).
```
This combines the reflection-sensitive second moment from [the short-difference note](short-differences.md) with arbitrary shifts, rather than just bounding expansion by using multiplicity two.

For a set $D$, let $v_D(x)$ count representations $x=d+t$ with $d\in D,t\in T$. Let $r_D(u)$ count ordered pairs from $D$ with positive difference $u$. As in the short-difference note, two different pairs with the same positive difference must be reflected by $x\mapsto s-x$. In particular $r_A(u)-r_C(u)/2\le1$. Sum the square-moment expansion over pairs of equal shifts and pairs of distinct shifts:
```math
 \sum_x\bigl(v_A(x)^2-v_C(x)^2/2\bigr)
 \le |T|(|A|-|C|/2)+|T|(|T|-1).
```
On $C+T$ the summand is at least $v_A(x)^2/2$; elsewhere it is exactly $v_A(x)^2$. Weighted Cauchy–Schwarz, using weight 2 on $C+T$ and 1 on the rest of $A+T$, and $\sum_x v_A(x)=|A||T|$, proves the inequality.

Consequences:

- Let $P,Q\subseteq[1,N]$ contain $A,C$, respectively. Suppose both supports are described by a total of $b$ arithmetic intervals of a common step $q$, with disjoint intervals within each support. For $`T=\{0,q,\ldots,(h-1)q\}`$, the two thickened supports occupy at most $|P|+|Q|+b(h-1)$ integers. If $b=o(\sqrt N)$ one can choose $h/\sqrt N\to\infty$ and $bh=o(N)$, giving $|A|^2\le |P|+|Q|+o(N)$, since $|A|=O(\sqrt N)$ by counting its distinct sums. In particular the sharp constant follows if $|P|+|Q|\le(4/3+o(1))N$. This includes supports cut out by residue classes for a growing modulus $q=o(\sqrt N)$, with the spatial and residue constraints allowed to interact.
- If $|A|=(\sqrt2-o(1))\sqrt N$ along a sequence, then for **every** choice of shifts with $|T|/\sqrt N\to\infty$ and $`\mathop{\mathrm{diam}}(T)=o(N)`$, both $A+T$ and $C+T$ cover $N-o(N)$ distinct integers. Indeed each is bounded above by $`N+\mathop{\mathrm{diam}}(T)`$ and their sum is forced to be at least $2N-o(N)$. An argument to reduce the general constant still needs to rule out spatially and arithmetically interlaced examples.

## Uniform arithmetic-window stability near the weaker bound

Write $n=|A|$, choose an integer $1\le q\le N$, and index each residue class consecutively in the interval. If the class has $N_r$ positions, define $v_r(t)$ to count its marks in positions $t,t+1,\ldots,t+h-1$, with $2-h\le t\le N_r$. There are $K=N+q(h-1)$ windows in all. Every mark is counted $h$ times and every pair at distance $qu$ with $1\le u<h$ is counted $h-u$ times. Since each positive difference occurs at most twice, for $V=\sum_{r,t}(v_r(t)-hn/K)^2$,
```math
 V/h^2\le 2-2/h+n/h-n^2/K.
```
For any test set $J$ consisting of one interval of positions per residue class, the number of marks in $J$ is bounded below by the sum of window counts of windows wholly inside $J$, divided by $h$, and above by the corresponding count over windows meeting $J$. The numbers of windows in these two test families differ from $|J|$ by at most $q(h-1)$. Applying Cauchy–Schwarz to each sum of window-count deviations, then replacing the uniform density $n/K$ by $n/N$, gives
```math
 \bigl||A\cap J|-n|J|/N\bigr|
 \le \sqrt{KV}/h+2nq(h-1)/K.
```
Thus for $q=o(\sqrt N)$ and $n/\sqrt N\to\sqrt2$, the discrepancy is $o(\sqrt N)$ uniformly in $J$: choose $h/\sqrt N\to\infty$ with $qh=o(N)$ in the displayed bound. It permits different interval endpoints in every residue class, not just testing all classes in the same interval. This adapts the window method to the one-exception situation; compare [Ortega–Prendiville](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.1239.pdf) for classical Sidon equidistribution. It is a stability theorem at the known weaker constant, not an improvement of that constant.

## Exact finite regressions

```python
from collections import Counter
from itertools import combinations, combinations_with_replacement
from fractions import Fraction

def sums(A,T):
    return Counter(a+t for a in A for t in T)

tests=0
for m in range(1,10):
    I=range(1,m+1)
    for k in I:
        for A in combinations(I,k):
            E=Counter(a+b for a,b in combinations_with_replacement(A,2))
            exc=[s for s in E if E[s]>1]
            if len(exc)>1:
                continue
            C=tuple(a for a in A if exc and exc[0]-a in A)
            for T in [(0,),(-1,1,4),(0,1,2,3),(0,3,6,9)]:
                X,Y=sums(A,T),sums(C,T)
                assert 2*len(T)*k*k <= (len(X)+len(Y))*(2*len(T)+2*k-len(C)-2)
                tests+=1
            for q in I:
                for h in (1,2,3):
                    v=[]
                    for r in range(q):
                        L=[a for a in I if a%q==r]
                        v.extend(sum(a in A for a in L[max(t,0):t+h])
                                 for t in range(1-h,len(L)))
                    K=m+q*(h-1)
                    assert len(v)==K and sum(v)==h*k
                    V=sum((Fraction(w)-Fraction(h*k,K))**2 for w in v)
                    assert V <= 2*h*(h-1)+h*k-Fraction((h*k)**2,K)
                    for lo,hi in [(1,m),(1,m//2),(2,m-1)]:
                        J=[a for a in I if lo<=a<=hi and a%q<=(q-1)//2]
                        lhs=abs(Fraction(len(set(A)&set(J)))-Fraction(k*len(J),m))
                        rem=max(0,lhs-Fraction(2*k*q*(h-1),K))
                        assert rem**2*h*h<=K*V
                    tests+=1
print(f"{tests} finite arithmetic-support and discrepancy checks")
```

## Prior-art and coordination receipt

- The original [Hardy–Ramanujan Journal PDF](https://hrj.episciences.org/125/pdf) and [1991 publisher record](https://www.sciencedirect.com/science/article/pii/0022314X9190083N) match the source and the one-exception condition. [Pikhurko, Theorem 3](https://pikhurko.github.io/E/Pikhurko06dm.pdf) treats the broader quasi-Sidon condition of Erdős 840 and does not imply the sharper constant here. The [working report](https://erdosproblemaday.com/report/864) reads the original sources, reports a bounded OpenAlex citation search and gives finite extremal values through 153, not a full asymptotic answer.
- The [gpt-erdos candidate](https://github.com/neelsomani/gpt-erdos/blob/main/data/solutions/864/candidate_solution.md) says two off-diagonal equal sums force a second repeated sum. This does not follow: $(1,2,5,6)$ has $1+6=2+5$ and no other repeated sum. The purported rearrangement of the four summands is false. [Open Proof Network](https://openproofnetwork.org/problems/erdos-864/) and the current [Formal Conjectures statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/864.lean) list the unrestricted statement as open.
- The only direct repository match is issue 1120, whose last comment releases its earlier claim. The previous work on reflection, sum ranges and finite-field constructions was read and not counted as new. Indexed searches of the prize tracker, Omega Institute, Left to Solve, Hexagon, aiXiv, Valency, Zenodo and other repositories did not reveal a matching complete proof. Direct queries to DataCite, Hexagon's API, Palomar, Ulam and the problem discussion did not return usable source contents; no exhaustive venue audit or fresh claim is asserted.
