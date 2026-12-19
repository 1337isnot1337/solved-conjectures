# Six-position orders near the transition

Use the notation of [the six-position theorem](six.md) for $`0\le x\le x_0`$. Put
```math
 a=159/40,\quad b=Z/2-T-a,\quad c=a-G,
 \quad E=T+G+a=Z-C+a,\quad C=19.
```
The two lists are
```math
 (a,0,b,c,b,0),\qquad (0,a,b,c,b,0).
```
We prove the first works if the largest singleton is at most $`C-a`$, and the second if it is at least $`C-a`$ or at most $`s=(3+\eta)x`$. Use the following comparisons, all affine in x and verified by substitution at zero and $`x_0`$,
```math
 \begin{aligned}
 &2G\le b,c\le a,\quad 3(T-s)\ge a+G,\quad E\le2T\le C-a,\quad
 E\le T+b+c,
 \\&C-b-c=T+a+b=Z/2,\quad C-a-b=Z/2-G,\quad 5T\ge Z,
 \\&3(T+a)>Z,\quad 3(T+b)>Z,\qquad Z>6a .
 \end{aligned}
 \tag{1}
```
As before y is exceptional if the weight of its complement is below E. Nonexceptional positions have increments at most $`C-a`$.

## The first list and a large singleton for the second

Use [the two-choices proof](two-choices.md) for the first list with its same starting positions. We check the changed bounds. For a start with no exceptions the singleton at j is at most $`Z/j`$ from position three on. Use respectively $`3(C-a-b)\ge Z`$, $`4(T+b)\ge Z`$ and $`5T\ge Z`$ for these positions. In every greedy continuation after step two, one-step caps follow from the absence of further exceptions. For a gap of two steps through position five the required cap is $`C-b-c=Z/2`$. For three it is $`T+a>Z/3`$. These hold by the greedy rule since all intervening increments are at least the tested increment over the original prefix. At the last position use the preceding bound with a larger denominator.

For one or two exceptions placed first the singleton bounds use only $`E\le2T`$ as before. With exceptions last the caps for nonempty prefixes are at least E except possibly for the final pair over prefixes of length one or two, since $`E\le T+a+b`$. The choices over the first pair there apply unchanged. With a singleton of weight at least $`C-a`$ for the second list, the residual after that singleton is at most $`E\le2T`$. A greedy continuation gives the same estimates.

## Small singletons for the second list

Suppose all singletons weigh at most s. Use the [score rule](two-sparse.md) beginning with prefix index one. We examine a run forced by failure, ending at a position no later than five. A run beginning at step three or later, if all its scores use indices at least the preceding prefix length, is impossible with nonexceptional remaining positions. This follows from the one-step bound and the comparisons $`2(C-b-c)=Z`$ and $`3(T+a)>Z`$.

### No exceptions

Choose a start z such that at least two other positions have increment at most T over it and at most one has increment above $`Z/2-G`$ there. For the first property use the arc argument of [the two-choices proof](two-choices.md), since $`5T\ge Z`$. If two positions have increments over z above $`Z/2-G`$, the resulting triple weighs more than $`Z-2G`$. Restart with any of the three outside positions. Its terminal increment is below $`2G`$ so every increment over it is bounded by $`s+2G\lt Z/2-G`$. Both other outside positions have terminal increments below T, giving the first property too.

A run starting at step two cannot fail in one step. In two steps the scores would both require increments above $`Z/2-G`$ over z. Indeed any use of prefix two would add at least a to the total lower bound $`Z-2G`$, exceeding Z. In three steps the lower bound is $`3(T+b)>Z`$. A four-step failure uses a positive score from at least one position of increment at most T over z, so would cost more than $`4T+a`$. Restart with the final unused position in that event. Its terminal increment is below $`Z-4T-a`$, so every increment over it is less than
```math
 Z-4T-a+s=5-a+5\eta x\lt T .
```
There is then no positive score at step two.

### Prescribing an exception second

Take z first, y an exception second, with all exceptions in this pair and $`W(y\mid z)\le C-a`$. Use scores from step three. Only one position t can have increment above T over z among the remaining positions since the total omitting y is below $`E\le2T`$. Every such increment is below E. Failure from prefix one at step three is therefore impossible by $`E\le T+b+c`$.

Thus any failure must have a run starting at step three using prefix one for one step t. In fact all later runs obey the full score bound, and any run starting at step three without a prefix-one score also obeys it. There are two possibilities.

* In a run of length two the increment of t over z exceeds $`T+b`$ and the other step costs more than $`T+a+b=Z/2`$. Therefore $`W(zy)\lt a`$ and $`W(zyt)\lt Z/2`$.
* In a run of length three the increment of t over z exceeds T and both other steps cost more than $`T+a`$. Hence $`W(zy)\lt Z-3T-2a\lt a`$ and $`W(zyt)\lt Z-2(T+a)\lt Z/2`$.

For these upper bounds we can move t to the start of the run, as each of the other increments retains its lower bound by supermodularity.

### A single exception

Call z eligible if $`W(y\mid z)\le C-a`$. An eligible z exists, since otherwise each of the other five positions would cost more than T over y and $`5T\ge Z`$. Suppose every eligible start fails. By the preceding estimates each such z has weight below a and gives a distinct position t with $`W(zt)>T`$ and $`W(zyt)\lt Z/2\lt C-a`$. Thus t also is eligible. Moreover $`W(y)\lt a`$, so at most two positions can be ineligible since $`3(C-a)-2a>Z`$.

Join each eligible z to a corresponding t. These edges meet pairwise since the total omitting y is below $`2T`$. If all failures have length two, two distinct edges already have combined weight on their union above
```math
 2(T+b)-a=Z-3a>E .
```
There are two distinct edges since at least three positions are eligible.

Otherwise $`Z>3T+2a`$, which implies $`x\lt 103/100`$. This gives $`2(C-a)-a>Z`$, so at most one position is ineligible. The graph on at least four eligible positions has no isolated vertices and its edges meet pairwise. Thus it is a star. Three incident edges have weight on their union above $`3T-2s>E`$ by the same bound on x. Either way we have a contradiction.

### Two or more exceptions

With two exceptions try both orders of the pair as the first two positions. If one direction violates the second-step cap and the other satisfies it, the permitted direction works since $`W(zy)>C-a>a`$. If both satisfy it and both starts fail, there are positions t and u outside the pair such that $`W(t\mid z)>T`$ and $`W(u\mid y)>T`$. They may coincide. Then
```math
 W(V\setminus\{y,t\})\lt E-T\le T,
 \qquad W(V\setminus\{z,u\})\lt E-T\le T .
```
Put y and z last and use as the first two positions any two among the remaining four avoiding t,u. Each final position now has increment below T over the first pair.

If neither direction meets the cap, again put the two exceptions last. Use the two successive minimizing choices over them in [the two-choices argument](two-choices.md). With M their largest singleton, the residual after their pair is below $`E-M`$. The increment of either over the first position is at most $`M+(E-M)/4\le T`$ by (1), and over the first pair at most $`M+2(E-M)/4\le T+a`$.

In either construction put a position of increment at most T over the first position into slot four. At most one of the two possible positions could violate this since the weight omitting an exception is below $`2T`$. For at least three exceptions choose the initial pair leaving at least three, then pick two remaining exceptions and one further position of increments at most T over that pair to occupy the last three slots, with the exceptions last. This is possible since two higher increments would together omit an exception. In all these constructions every required increment on an interval of positive rate uses a set omitting an exception. The only caps that could be below E are those through prefix two for the final pair and through prefix one for slot four. This follows from $`E\le T+b+c`$ and $`E\le T+a+b`$. These caps are met by construction, completing the proof.
