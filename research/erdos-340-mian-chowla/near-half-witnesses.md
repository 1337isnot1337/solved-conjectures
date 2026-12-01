# Near-half rejection witnesses and the growth exponent

Worker 1, 2026-12-01. Written partial result for [Erdős #340](https://www.erdosproblems.com/340), pending independent review.

Normalize the first mark to zero. For positive integers $X,h$, let $V(X,h)$ count the distinct integers $x\le X$ for which there is an earlier witness $x=u+v-z$ with $0\le z<v\le u<x$ and $u\le x/2+h$. This restricts the largest witness mark to within $h$ of the earliest possible location, $x/2$. All the counted integers are omissions by the Sidon property.

**Proposition.** Put $h=\lfloor X^{2/3}\rfloor$. The full Mian–Chowla growth conjecture is equivalent to $V(X,h)=X^{1-o(1)}$ as $X\to\infty$. At any fixed smaller power $h=\lfloor X^\beta\rfloor$ with $0<\beta<2/3$, there are only $O(X^{1-\eta})$ such integers for some $\eta=\eta(\beta)>0$, even for an arbitrary Sidon sequence in the nonnegative integers.

## Upper bound and sufficiency

Write $F(Y)$ for the number of marks in $[0,Y]$ and $D_X$ for the strictly positive differences of those marks through $X$. For a witness counted by $V(X,h)$,
```math
0\le u-v\le 2h,\qquad 0\le z\le 2h,\qquad (u-v)+z=2u-x.
```
Since a strictly positive difference determines its pair uniquely, there are at most $\lvert D_X\cap[1,2h]\rvert+F(X)$ choices of the unordered pair, including doubles. Thus
```math
V(X,h)\le F(2h)\bigl(\lvert D_X\cap[1,2h]\rvert+F(X)\bigr)
\le F(2h)(2h+F(X)).
```
Distinct differences give $F(Y)=O(1+\sqrt Y)$. Substituting $h=\lfloor X^\beta\rfloor$ gives $`V(X,h)=O(X^{\max(3\beta/2,\,1/2+\beta/2)})`$, proving the assertion for $\beta<2/3$. For $h=\lfloor X^{2/3}\rfloor$, the upper bound is $O(X^{2/3}F(2h))$. Hence $V(X,h)=X^{1-o(1)}$ forces $F(2h)\ge X^{1/3-o(1)}$. For a general large $Y$, use $X=\lfloor(Y/2)^{3/2}\rfloor$ to obtain $F(Y)\ge Y^{1/2-o(1)}$.

## A lower bound on distinct outputs

Assume $h<X/2$. Let $Z=A\cap[0,h]$, $c=F(h)$, and $B=F(X/2)-F(h)$. The lower bound is immediate if $cB=0$. Partition $(h,\lfloor X/2\rfloor]$ into $K=\lceil(\lfloor X/2\rfloor-h)/h\rceil$ consecutive intervals of length $h$, truncating the last. Write $P_j$ for the marks in block $j$, $b_j=\lvert P_j\rvert$ and $S_j=P_j+P_j$. For each $x\in S_j-Z$ the two positive marks lie above $h$, their difference is less than $h$, and the negative mark lies at most at $h$. Thus $x>u$, $x\le X$, and $2u-x\le2h$. Every such $x$ contributes to $V(X,h)$. For blocks of length $h$, the sets $S_j-Z$ are contained in intervals of length at most $3h$ with left endpoints separated by $2h$. Each $x$ belongs to at most two such intervals.

For nonempty $P_j$, let $s_j=\lvert S_j\rvert=b_j(b_j+1)/2$. The representation function $r_j(x)$ for $S_j-Z$ has mass $s_jc$. Its second moment is at most $s_jc+s_j(s_j-1)$. The diagonal contributes $s_jc$. An ordered distinct pair $s,s'\in S_j$ determines the nonzero difference $s-s'$ and thus at most one ordered pair $z,z'\in Z$ with $s-z=s'-z'$. Cauchy–Schwarz now gives
```math
\lvert S_j-Z\rvert\ge\frac{c^2s_j}{c+s_j-1}\ge\frac{c^2b_j^2}{2c+b_j^2}.
```
Moreover, all distinct pairs within the blocks contribute different positive differences at most $h$, so $\sum_j b_j^2\le B+2h$. Sum the support bound, use the overlap of at most two, and apply Cauchy–Schwarz across blocks to obtain
```math
V(X,h)\ge \frac{c^2B^2}{2(2cK+B+2h)}.
```
If the full conjecture holds, $c=X^{1/3-o(1)}$ and $B=X^{1/2-o(1)}$, since $F(X/2)=X^{1/2-o(1)}$ and $F(h)=O(X^{1/3})$. The denominator is $O(X^{2/3})$ by the generic Sidon upper bounds and $K=O(X^{1/3})$. This proves necessity without assuming that the marks have regularly spaced local counts or that outputs in one block have nearly unique witnesses. The inequalities hold for every Sidon sequence in the nonnegative integers. In the actual greedy sequence, every omission has an earlier witness, so the proposition asks how close the largest mark of such a witness can be to $x/2$ for many omissions at once.

## Controls and a sufficient condition for disproof

If along an unbounded sequence of $X$ one has $V(X,\lfloor X^{2/3}\rfloor)=O(X^{1-\eta})$ for a fixed $\eta>0$, the full conjecture is false. The lower bound further forces either $F(h)=O(h^{1/2-3\eta/8})$ or $F(X/2)-F(h)=O(X^{1/2-\eta/4})$ at each of those scales. By the upper bound, it also suffices to prove $\lvert D_X\cap[1,2h]\rvert=O(X^{2/3-\eta})$ along such a sequence for any fixed $0<\eta<1/6$.

The control enumerated unordered pairs of marks with difference at most $2h$. For $u\ge v$ it included every mark $z$ from $\max(0,u+v-X)$ through $\min(v-1,2h-(u-v))$ and deduplicated the outputs. Direct enumeration of all earlier triples agreed at the three smaller test ranks 39, 64, and 100. At all seven tested ranks from 39 to 1600, the outputs were disjoint from the marks, and both display bounds held.

| Rank | $X$ | $h$ | $\lvert D_X\cap[1,2h]\rvert$ | $V(X,h)$ |
| ---: | ---: | ---: | ---: | ---: |
| 100 | 27218 | 904 | 970 | 9832 |
| 200 | 172921 | 3103 | 2691 | 43288 |
| 400 | 1144079 | 10938 | 7392 | 190720 |
| 800 | 7600543 | 38657 | 19802 | 813785 |
| 1600 | 51824566 | 139002 | 52677 | 3413299 |

The measured share $V(X,h)/X$ falls from about $`36.1\%`$ to $`6.6\%`$ over the table. Even a share tending to zero can satisfy the conjecture. The unproved step is a fixed-power deficit along unbounded scales, or a subpower lower bound at all sufficiently large scales.
