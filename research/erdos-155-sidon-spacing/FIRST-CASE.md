# First nontrivial gap case and a limit of one-point replacement

Partial work on [Erdős Problem 155](https://www.erdosproblems.com/155), tracked in [issue 1186](https://github.com/1337isnot1337/solved-conjectures/issues/1186). This does not resolve even the first nontrivial case.

## Exact consequences of a two-unit jump

Let $L(m)$ be the minimum diameter of an integer Sidon ruler with $m$ marks. Deleting either endpoint of an optimum gives $L(m)-L(m-1)$ at least as large as either endpoint gap. The two gaps are different for $m\ge3$, so $L(m)-L(m-1)\ge2$. Thus the conjecture's fixed values $k\le2$ follow without an asymptotic argument (for $N\ge1$). Indeed, if the maximum cardinality $F(N+k)$ is at least $F(N)+2=m$, then $L(m-1)\ge N$ and $L(m)\le N+k-1$, so $L(m)-L(m-1)\le k-1$. For $k=3$, a two-unit jump is not only necessary but sufficient for a failure: take $N=L(m-1)$. This makes the first nontrivial asymptotic question precisely whether two-unit jumps eventually stop.

If such a jump occurs, every $m$-mark optimum has, after reflection if necessary, the form $(0,1,\ldots,L-2,L)$, with $L=L(m)$. In particular the punctured ruler obtained by removing $L$ is itself optimal, with a unit end gap and missing positive difference 2. Also $L-a$ is absent from its positive difference set for every surviving mark $a$; otherwise the appended mark $L$ would have repeated a distance. Proving that every sufficiently large optimal ruler with a unit end gap realizes distance 2 would therefore handle $k=3$, but no such theorem was found.

## Why endpoint replacement alone is insufficient

A natural attempt to exclude this pattern is to remove two marks and insert one, leaving all other locations fixed. To beat the smaller optimum when the jump is 2, the new diameter must be at most $H=L-3$. Exactly three choices can leave a core already of diameter at most $H$: delete the first two, the last two, or both endpoints. In fact if $0$ survives, both $L-2$ and $L$ must be removed; if $L$ survives, both $0$ and $1$ must be removed; if neither survives the deletion pair is already determined.

For a core $B$, write $D$ for its positive differences. The only candidate locations lie between $\max B-H$ and $\min B+H$ inclusive. Exclude old marks and the two forbidden classes
```math
(B+D)\cup(B-D),\qquad
\left\{(x+y)/2:x,y\in B,\ x\lt y\right\}\cap\mathbb{Z}.
```
The first class repeats an internal distance of $B$; the second makes two new distances equal. These are all the obstructions, since the core itself is Sidon.

The Sidon ruler $A=(0,1,6,19,22,26,34,36)$ has the required endpoint gaps. With $H=33$, both two-from-one-end cores are blocked at every candidate by old marks and the first forbidden class. For the two-endpoints core, the only candidates escaping those exclusions are 20 and 28, but they are the midpoints of $(6,34)$ and $(22,34)$, respectively. So the endpoint pattern alone cannot justify this replacement argument. The ruler is **not** globally optimal: an eight-mark ruler of length 34 is given below. This is a counterexample to a proposed compression rule, not to the spacing conjecture.

```python
from itertools import combinations

def dif(A):
    return [y-x for x,y in combinations(A,2)]

def sid(A):
    D=dif(A)
    return len(D)==len(set(D)) and min(D,default=1)>0

A=(0,1,6,19,22,26,34,36)
assert sid(A) and sid((0,1,4,9,15,22,32,34))
H=A[-1]-3
expect={(0,1):[], (0,36):[20,28], (34,36):[]}
trials=0
checked=set()
for removed in combinations(A,2):
    B=tuple(x for x in A if x not in removed)
    if B[-1]-B[0]>H:
        continue
    checked.add(removed)
    D=set(dif(B))
    remain=[]
    for t in range(B[-1]-H,B[0]+H+1):
        trials+=1
        if t in B:
            continue
        dist=[abs(x-t) for x in B]
        if not D.intersection(dist):
            remain.append(t)
            assert any(x+y==2*t for x,y in combinations(B,2))
        assert not sid(tuple(sorted(B+(t,))))
    assert remain==expect[removed]
assert checked==set(expect)
print(f"{trials} candidate locations ruled out")
```

## Screening decisions

- The recent survey [Sidon sets from Erdős and Turán to yesterday](https://onlinelibrary.wiley.com/doi/10.1112/jlms.70702) discusses optimal sets as possible segments of modular constructions but gives no exact classification. I found no adjacent-optimum result there. A proof of the spacing statement would still have to handle unrestricted optima.
- [Erdős 14](https://www.erdosproblems.com/14) is ineligible as a new target. The indexed older catalogue excerpt calls it open, but [Kruer and Kohlmeyer's manuscript](https://hexagonmath.org/2611.00761v1) explicitly gives a uniform square-root lower bound covering both original questions. The two apparently conflicting tags in the [aiXiv records](https://aixiv.online/problems/erdos-14) are a proof of Part I and a disproof of the existence assertion in Part II, not competing results.
- The alignment half of [Erdős 278](https://www.erdosproblems.com/278) already has the Rogers and Simpson result; [Cambie's paper](https://arxiv.org/abs/2508.18270) distinguishes it from the maximum-density question. I am not selecting the remaining question, for which there is already an [exact finite optimization formulation](https://erdosproblems.ai/wiki/problems/covering_systems/E0278/claims/2026_09_22_schroeder), with the intended stronger answer not yet specified here.
- [Erdős–Freud's one-exception sum problem, Erdős 864](https://www.erdosproblems.com/864), is a possible next screening candidate, not a new claim. Its statement is the unrestricted bound $(2/\sqrt3+o(1))\sqrt N$ for subsets of $[1,N]$ with at most one repeated unordered sum value. [Erdős's original re-statement](https://hrj.episciences.org/125), pp. 39–40, proposes the constant. The existing [repository issue 1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120) explicitly releases the earlier reservation and preserves substantial partial work; any follow-up should reuse that issue and avoid repeating its sum-range, Ruzsa and Bose arguments. No fresh exhaustive venue or conflict audit has yet cleared it.

The #155 record preserves the exact reduction and the failed move strategies. I am pausing it as a screening lane, not declaring it resolved. There was no reservation to release and no claim clock to reset.
