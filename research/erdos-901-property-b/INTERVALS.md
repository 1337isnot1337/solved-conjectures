# Opposing demands in two intervals of a random order

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1607>

**Research candidate.** This note gives a necessary condition for a small hypergraph to fail Property B. The order of the minimum number of edges in <https://www.erdosproblems.com/901> remains open. The order suggested by Erdős and Lovász on page 610 of <https://users.renyi.hu/~p_erdos/1975-34.pdf#page=2> is $`n2^n`$.

Give the vertices independent uniform ranks. Ask every edge for a positive vertex in its first occupied interval and a negative one in its last. With a suitable partition only two intervals require choices. In either interval, a pair of opposing demands almost surely shares at most one vertex in the range considered below. The main point is that a small collection of demands cannot account for the failure. Even after choosing an arbitrary unsatisfiable subsystem and discarding many rows, the remaining pairs carry substantial weight.

## Statement

Let $`H`$ consist of $`m`$ distinct $`n`$-sets on a finite vertex set. Use natural logarithms and fix

```math
 0<\theta<1,\qquad 0<\delta<\min(1/6,\theta/2),\qquad
 L=\log n,\quad B=L^{1-\theta},\quad D=B/3,\quad \eta=B^{-1/4}.
```

Suppose $`M=m2^{-n}\le\sqrt n\,L^\delta`$. Let $`Q`$ count **ordered** pairs of original edges meeting in one point. Take independent uniform ranks $`U_v`$ in the unit interval and, independently, choose $`c`$ uniformly from $`[1/2-L/(8n),1/2+L/(8n)]`$. Cut the unit interval at

```math
 l=\tfrac12-L/(3n),\qquad c,\qquad h=\tfrac12+L/(3n).
```

Ignore the null event of ties. In either middle interval $`I=(a,b)`$, write $`w=n(b-a)`$. Thus $`5L/24\le w\le11L/24`$. The rows below keep their original edge labels, even when the sets agree.

* A **minus row** is the trace of an edge whose maximum rank lies in $`I`$. It needs at least one negative vertex.
* A **plus row** is the trace of an edge whose minimum rank lies in $`I`$. It needs at least one positive vertex.

The trace consists of the vertices with ranks in $`I`$. Join opposite rows when they intersect. Call a joined pair a contact. Its sizes are $`i+1,j+1`$, minus first. Define

```math
 \omega_{ij}=\int_0^1 u^i(1-u)^j\,du=\frac{i!\,j!}{(i+j+1)!}.
```

Write $`d=D/w`$. For a given pair let $`J_{ij}`$ consist of the $`u\in[d,1-d]`$ satisfying

```math
 |i-2wu|\le 2\eta wu,\qquad |j-2w(1-u)|\le 2\eta w(1-u).
```

**Theorem.** With probability tending to one, opposite rows in each interval system intersect at most once. Moreover, in **every** unsatisfiable subsystem there is a probability distribution on contacts. Each contact has mass at most

```math
 2\int_{J_{ij}} u^i(1-u)^j\,du ,
```

and each individual row has incident mass at most $`2e^{-D}`$.

If the original family has no proper two-coloring, at least one interval system is unsatisfiable with probability tending to one. One can choose a realization with all these properties and with

```math
 \sum_{\text{contacts in both intervals}}\omega_{ij}
 \le \frac{12LQ}{n4^n}.                                                   \tag{1}
```

The last assertion is an existence statement. In (1) a contact is counted once with its minus row first.

**Consequences.** In any of the unsatisfiable subsystems, removing at most $`e^D/4`$ rows in any combination of the two signs leaves contacts with $`J_{ij}\ne\varnothing`$ of total weight at least $`1/4`$. Indeed the deleted rows carry at most half the probability. Thus the contact graph has a matching of size at least $`\lfloor e^D/8\rfloor`$, by taking edges greedily and deleting their two endpoints. The matched pairs use distinct rows. They need not use distinct vertices of the underlying hypergraph. There is no assertion that deleting rows preserves unsatisfiability.

In fact at least $`(w/D)^D/4`$ contacts survive those deletions for large $`n`$. To see this, put $`s=i+j`$ and $`r=\min(i,j)`$. On a nonempty $`J_{ij}`$ we have $`s\ge2(1-\eta)w`$ and $`2(1-\eta)D\le r\le s/2`$. Then

```math
 \omega_{ij}\le\binom{s}{r}^{-1}\le(r/s)^r\le (D/w)^D .
```

The middle bound follows by multiplying the factors $`(s-t)/(r-t)\ge s/r`$ for $`0\le t<r`$. For the last one minimize the concave function $`r\log(s/r)`$ at the endpoints of the indicated interval, using $`D/w\to0`$.

## 1. The partition and the contact weights

Except with probability at most $`2ml^n\le2Mn^{-2/3}=o(1)`$, no edge lies entirely in an outer interval. Color the lowest interval positive and the highest negative. If both middle systems are satisfiable, combine the two signings with these outer colors. Each edge receives both required signs. This proves the assertion about the existence of an unsatisfiable system.

Condition on $`c`$. Suppose $`E,F`$ meet in $`r\ge1`$ points. To give a minus row from $`E`$ in contact with a plus row from $`F`$, all common points must be in $`I`$. The other points of $`E`$ are below $`b`$ and those of $`F`$ are above $`a`$. The probability equals

```math
 (w/n)^r[b(1-a)]^{n-r}
 \le 4^{-n}(4w/n)^r e^{2w}.
```

Here $`b(1-a)\le(1+w/n)^2/4`$. This includes $`E=F`$. The expected number with $`r\ge2`$ in the two intervals is $`O(M^2(L/n)^2 n^{11/12})=o(1)`$.

Consider now $`E\cap F=\{x\}`$. Call the contact ordered if $`x`$ is last in the minus row and first in the plus row. Conditional on the interval memberships and $`c`$, ranks within $`I`$ are independent uniforms there. The conditional probability of this order is $`\omega_{ij}`$, by integrating over $`u=(U_x-a)/(b-a)`$. Before exposing memberships the probability of the ordered contact is

```math
 \int_a^b [t(1-t)]^{n-1}\,dt\le\frac{4w}{n4^n}.
```

Consequently the expected sum of weights for original singleton pairs across the two systems is at most $`8LQ/(3n4^n)`$. Markov's inequality gives (1) with positive probability bounded away from zero after intersecting with the events of probability tending to one. If $`Q=0`$ the weight of singleton pairs vanishes identically.

We will need a simultaneous restriction on ordered contacts whose point is in $`[a+D/n,b-D/n]`$. Conditional on $`U_x=t`$ and the order inequalities, the two counts $`i,j`$ are independent binomials with respective means

```math
 (n-1)(t-a)/t,\qquad (n-1)(b-t)/(1-t).
```

These are $`2wu`$ and $`2w(1-u)`$ up to relative errors $`O(L/n)=o(\eta)`$. Each is at least $`D`$ there for large $`n`$. By binomial tail bounds the conditional chance of missing $`J_{ij}`$ is at most $`4\exp(-c_0\sqrt B)`$ for an absolute $`c_0>0`$. The expected number of ordered contacts from singleton pairs is $`O(LM^2/n)=O(L^{1+2\delta})`$. Integrating the tail bound and summing over pairs excludes all these exceptions with probability tending to one.


## 2. Votes near the common cut

For $`I=(c,h)`$ a point is blocked for a plus vote if it forms a singleton minus row in the full system. Each plus row votes for its **first unblocked point**. For $`I=(l,c)`$ reverse the order and the signs. In that system a singleton plus row blocks its point for a minus vote, and each minus row votes for its **last unblocked point**. Only one sign votes in each system.

We prove the following assertions for $`(c,h)`$ with probability tending to one.

* Every plus row votes. If its first point is blocked, the replacement has rank at most $`c+D/n`$.
* No minus row lying entirely in the first $`D/n`$ of the interval is covered by plus votes.

We use the ordinary, unconditioned priorities of Sections 2–4, in particular (9), of <https://github.com/1337isnot1337/solved-conjectures/blob/13ea11dbe08b9fd80cc9267bc2d3cf54426eb685/research/erdos-901-property-b/BIASED-CUTS.md> . Only the short cutoff is needed. We spell out the application, since the votes in an interval are made after deleting blocked points.

For $`I=(c,h)`$ call all points above $`c`$ red. The red bias is $`p=1-c`$ and the red priorities are $`(U_x-c)/p`$. This is the reversed-rank version of that note. Given the colors, the priorities are independent uniforms. A plus row comes from an all-red edge. A red point in the interval is blocked for a plus vote exactly when it is the only red point in an edge. Every other red point of the all-red edge outside the interval is later than every point inside it.

Choose a fixed $`\xi>0`$ with $`6\delta+3\xi<1`$, put $`K=(4\delta+\xi)\log L`$, and let $`f_F`$ denote the fraction of blocked points in an all-red edge $`F`$, counting the full edge. With probability tending to one,

```math
 \max_F f_F\le L^{-2\delta-\xi},\qquad \sum_F f_F\le L^{3\delta}.           \tag{2}
```

The maximum bound is the second part of (9) in the opposite orientation. The sum bound follows from the singleton-pair estimate in Section 2 of that note. Indeed the expected sum is at most $`m^2p^n(1-p)^{n-1}/n=O(L^{2\delta})`$.

Under (2), the conditional probability that the earliest point of $`F`$ is blocked and no unblocked priority is at most $`K/n`$ is at most

```math
 f_F\bigl(K e^{-(1-f_F)K}+e^{-K}\bigr).
```

For a blocked priority below $`K/n`$, use the union bound over blocked points and independence of the unblocked points. Above this cutoff, use that the winner is uniform, independent of the minimum. The sum of these bounds is $`o(1)`$, since $`K\max f_F=o(1)`$. Thus any required replacement is within $`pK/n<D/n`$ of the left end. It belongs to the row.

Suppose a minus row within the first $`D/n`$ were covered by plus votes. Its size is at least two by blocking. Its original edge $`E`$ has red part precisely this row. For each red point $`x`$ of $`E`$ there is a voting all-red edge meeting $`E`$ only at $`x`$, by the intersection property of Section 1. The priority of $`x`$ is at most $`D/(np)\le B/n`$. It is either at most $`K/n`$ or earlier than every other point of that voting edge. These are exactly the sufficient rank inequalities for the short box $`D_E^B`$ of Section 2 of the cited note. In particular a link exists even in the small-priority case. The first part of (9) excludes this event with probability tending to one. To pass from its conditional sum to the ordinary probability, bound the conditional union probability by the minimum of one and that sum.

For $`I=(l,c)`$ apply the same argument with the original ranks, red points below $`c`$, bias $`p=c`$ and priorities $`(c-U_x)/p`$. This gives the two assertions for minus votes at the common end.

## 3. Interior contacts and their distribution

With probability tending to one there is no original edge entirely below $`l+D/n`$ or entirely above $`h-D/n`$. The union bound costs at most

```math
 2m(l+D/n)^n\le 2M n^{-2/3}\exp(2D)=o(1).
```

Let the good event consist of these two exclusions, the two conclusions of Section 2 and their reversals, the intersection property and the restriction on interior ordered contacts from Section 1. First expose only $`c`$ and the interval membership of every point. These determine both systems. With probability tending to one over these data, the conditional probability of the good event is at least $`1/2`$, by Markov's inequality on the conditional failure probability. Fix any such data.

Take **any** unsatisfiable subsystem of $`(c,h)`$. With ranks still random inside the intervals, consider a good outcome. Give a positive sign to the points voted for by its plus rows, using the blocking rule of the full system. Give all other points negative signs. Every plus row is satisfied, so some minus row is entirely covered. Its last point $`x`$ has rank above $`c+D/n`$ by Section 2. One of the subsystem's plus rows voted for $`x`$. This was an ordinary first point, since replacements lie nearer $`c`$. Thus $`x`$ is the minimum of the original edge giving the plus row. The outer exclusion gives $`U_x<h-D/n`$. We have found an ordered contact with an interior point.

In $`(l,c)`$ use the minus votes instead. The first point of the failed plus row lies below $`c-D/n`$. It is the ordinary last point of a minus row, hence the maximum of the original edge giving that row. The outer exclusion puts it above $`l+D/n`$.

Choose the first eligible contact in a fixed ordering on each good outcome. Use its distribution conditional on the fixed data and on the good event. Before conditioning on goodness, each pair has probability at most $`\int_{J_{ij}}u^i(1-u)^j\,du`$ of being ordered at an allowed rank. Conditioning costs at most a factor of two.

For a fixed minus row of size $`i+1`$, selection requires its last scaled rank $`u`$ to lie in $`[d,1-d]`$ and satisfy $`i\ge 2(1-\eta)wu`$. If this range is nonempty let $`u_0`$ be its upper endpoint. Under the ordinary conditional distribution of ranks, the probability is at most

```math
 u_0^{i+1}
 \le \exp\bigl(-2(1-\eta)wu_0(1-u_0)\bigr)
 \le \exp\bigl(-2(1-\eta)D(1-d)\bigr)\le e^{-D}.
```

We used $`d=o(1)`$ uniformly in the interval widths. The same calculation with $`1-u`$ applies to the first point of a plus row. Conditioning on goodness gives the required incident mass bounds. The good event did not depend on which subsystem was chosen. The distribution may depend on it. No union bound over subsystems is required.

## 4. Scope

The rank order is related to the random greedy coloring in <https://arxiv.org/pdf/1310.1368#page=2> . The count of singleton intersections studied in <https://arxiv.org/pdf/1903.04968#page=1> concerns pairs of original edges. The contact conditions here refer to opposing traces after the cuts. The earlier biased-cut argument supplies the endpoint estimates. We use them to locate an ordered pair in every unsatisfiable subsystem and to limit the probability assigned to an individual row. No statement about a fixed mid-rank cut is used.

To improve the square-root bound by this route one would need a stronger lower bound on the total contact weight, or another reason the resulting signed systems cannot occur. In particular (1) permits a total weight of order $`L^{1+2\delta}`$, whereas the distribution alone forces a constant lower bound.


## 5. Review and checks

On 27 December 2026 an independent OpenAI Codex session checked the argument at draft SHA-256 `50f83f76c636e2b58add8d5edc81827cda7a52103e39cd5c3ac18e22d5682bfb`. The review used (9) in the biased-cut note as a lemma. It checked the reversed ranks, the links for replacement votes, the conditioning for all subsystems, the two probability bounds, the weight estimate and the matching. Section 3 now spells out which voting edge gives each outer exclusion. There is no Lean verification.


The companion program `check_intervals.py` compares the ordered-contact probability with enumeration of orders through seven points and with an exact integration over rank windows. It tests the deterministic vote implication on all three-point pairs of nonempty row families with the intersection restriction and on an unsatisfiable system with an additional blocked point. The outer exclusion checks a plus row's minimum in the right interval. A singleton making a late vote illustrates why checking only the failed minus row there would be insufficient. These tests do not establish the asymptotic probability estimates.
