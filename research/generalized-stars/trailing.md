# Trailing levels of degree one

**Partial answer to [Bucić, Draganić, Sudakov and Tran, Question 6.4](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=28).**
Use the [generalized star](README.md) with last splitting level $`b`$, so
$`d_b>1`$ and all later degrees are one. Write $`D=\prod_{i=1}^b d_i`$.
The [conditional support reduction](reduction.md) of
[PR 1920](https://github.com/1337isnot1337/solved-conjectures/pull/1920)
compares its Turán number $`E_r`$ with the maximum size $`M_r`$ of an
obstructing relation in $`[n]^r`$. The comparison constants depend only on
$`r`$. Use $`n\ge 2r`$ for the hypergraph conclusions. The relation results
hold for every positive $`n`$. If $`D\ge n`$ the full relation works, so
$`M_r=n^r`$. Assume $`D\lt n`$ below.

**Stabilization.** Keep the same degrees through $`b`$.
A sufficient cutoff for all $`b`$ is $`\lceil(94b+86)/37\rceil`$.
To include smaller ranks, take the least nonnegative integer $`e`$
with $`\binom{e+2}{2}\ge b`$ and set
```math
 s=
 \begin{cases}
 5 & b=2,\\
 \lceil(5b+e)/2\rceil & b\le78,\quad b\ne2,\\
 \lceil(94b+86)/37\rceil & b\ge79.
 \end{cases}
```
For every $`r\ge s`$,
```math
 \frac{M_r}{n^r}=\frac{M_s}{n^s},
 \qquad E_r\asymp_r n^{r-s}E_s.
```
This reduces the [previous threshold](stability.md) of $`b(b+2)`$ to a
linear one. There can be any number of earlier splits. This common
density is the minimum over all ranks $`u\ge b+1`$.

**Two splits.** Suppose only $`a\lt b`$ split, with $`A=d_a`$, $`B=d_b`$,
$`g=b-a`$, $`t=\min(g,a+1)`$ and $`d=r-2b\ge1`$. Set
```math
 p=\min(d,g),\qquad
 L=p+2d-1+\sum_{j=1}^{d-1}\lfloor j/p\rfloor.
```
If $`L\ge a-g`$ then
```math
 E_r\asymp_r G,\qquad M_r\le G,\qquad
 G=\max\{n^{r-b-1}D^{b+1},\ n^{r-a-1}D^{a+1-t}A^t\}.
```
Several cases give $`M_r=G`$ below. The [separated split result](chains.md)
already gives the order for $`g\ge a+1`$.

For $`1\le g\le a`$, two convenient sufficient conditions follow.
First, $`L\ge3d-1`$ as shown below, so it suffices that
```math
 r\ge 2b+\lfloor(a-g)/3\rfloor+1.
```
Second, for fixed $`g`$ one needs only $`2b+O_g(\sqrt b)`$ levels since
$`L\ge d(d-1)/(2g)`$ by bounding each floor below by its argument
minus one. For adjacent levels the test is exactly $`d(d+3)/2\ge a-1`$.

## Safe sets and individual extensions

In an obstructing relation $`R`$ on a set $`V`$ of $`r`$ coordinates, every
order has a test. Given the prefix through some splitting level $`i`$, the
maximum conditional support of the coordinate in a later position $`j`$
is at most $`\prod_{p=i}^{j-1}d_p`$. Call that coordinate the target.
Specifying one coordinate at cost $`q`$ means it has at most $`q`$ choices
given those already specified. Further conditioning preserves this bound.
Multiplying the costs bounds $`|R|`$, with cost $`n`$ available everywhere.

On ground set $`X\subseteq V`$ call $`U\subseteq X`$ safe at $`q`$ if
$`\Delta_R(x\mid X\setminus U)>q`$ for every $`x\in U`$. Safe sets are
union-closed. A set containing no nonempty safe subset can be specified
successively at cost $`q`$ per point after the rest of $`X`$ is known.
Indeed, each nonempty remainder fails safety somewhere. Unless otherwise
stated, use $`X=V`$ and $`q=D`$.

## Stabilization for any number of splits

We prove $`M_r/n^r\le M_u/n^u`$ for $`r\ge s`$ and $`u\ge b+1`$. Reversing
the roles when both ranks are at least $`s`$ gives equality, then the
reduction gives the hypergraph comparison.

**The first level alone.** For $`b=1`$ we have $`M_2=nD`$ by one test and
the matching construction restricting the sum modulo $`n`$ to $`D`$ residues.
For $`r\ge3`$ the maximum is $`n^{r-2}D^2`$. Indeed, for each possible first
coordinate $`x`$ choose a target $`y`$ with $`\Delta_R(y\mid\{x\})\le D`$,
and draw an arrow from $`x`$ to $`y`$. A directed path on three distinct
points gives two successive costs of $`D`$. If there is no such path,
every arrow is reciprocated. There must then be two disjoint pairs,
again giving two costs of $`D`$. Restricting two coordinates to $`D`$
symbols each attains the bound. This proves the comparison also for
$`u=2`$ since $`D\lt n`$.

**General case.** Take $`b\ge2`$.

In rank $`u`$ one can restrict $`b+1`$ coordinates to $`D`$ symbols, testing
their last member from the earliest split. Hence $`M_u/n^u\ge(D/n)^{b+1}`$.
Consider an obstructing $`R`$ of rank $`r`$ exceeding this density.
Choose $`I\subseteq V`$ inclusion-maximal containing no nonempty safe
subset. Write $`h=|I|`$. Then $`h\le b`$, since otherwise specifying
$`I`$ after its complement contradicts the density assumption. For each
$`x\notin I`$ choose $`J_x\subseteq I`$ with $`\{x\}\cup J_x`$ safe.
Such a set exists by maximality. Put $`H=\bigcup_xJ_x`$, $`f=|H|`$.

Choose a smallest set $`P`$ of indices whose $`J_x`$ cover $`H`$.
Write $`p=|P|\le f`$, $`N=V\setminus(I\cup P)`$ and $`Y=I\setminus H`$.
Thus $`P\cup H`$ is safe and remains safe when any member of $`N`$ is
adjoined, by union closure.

### Transferring the order

Take $`b\ge3`$ and $`r\ge s`$.

**Fixing coordinates.** Adapt the [earlier transfer argument](stability.md).
Fix the coordinates outside $`I`$ to a choice leaving a fiber on $`I`$
of size at least $`|R|/n^{r-h}`$, and adjoin $`u-h`$ unrestricted
coordinates. The new relation has at least the same density.
Suppose it admits a successful order, meaning an order with no test.
We will construct one for the original relation. This will contradict
obstruction, proving that the new relation is obstructing as required.

We retain all of $`Y`$ and some members of $`H`$. This means that
a retained point among the first $`b`$ stays in its original position
and a retained point after $`b`$ stays after $`b`$. Call positions
through $`b`$ outside $`Y`$ the **slots**, and let $`B`$ be their number.
Members of $`H`$ that we do not retain go after $`b`$. All remaining slots
will be filled by members of $`N\cup P`$, whose coordinates were fixed.
After $`b`$ use the remaining points in any order.

No test can target any retained point. Indeed, among the points of
$`I`$ in its conditioning prefix we have only a subset of those in the
successful order. Every other coordinate of this prefix was fixed on
the fiber. Thus the original support is at least the corresponding
support in the successful order. The test product is unchanged, even
if the target moved from one position after $`b`$ to another.

If $`B\le|N|`$, retain just $`Y`$ and use $`B`$ elements of $`N`$.
No test can target the remaining points. The union $`P\cup H`$ is
safe and remains safe on adjoining any one index of $`N`$.
Suppose, then, that
```math
  1\le v=B-|N|\le\delta=b-|N|.
```

**Private points.** Each $`x\in P`$ has a point $`i_x\in J_x`$
belonging to no other $`J_y`$ with $`y\in P`$, by minimality.
Reserve one representative in $`P`$ for each point of
$`H\setminus\{i_x:x\in P\}`$, choosing a representative covering it.
The set $`A`$ of unreserved indices has size
```math
  |A|\ge 2p-f\ge 2r-5b+2\delta,
```
since $`p=r-h-b+\delta`$ and $`h,f\le b`$.
For any $`S\subseteq A`$, the remaining $`P\setminus S`$ cover
exactly $`H\setminus\{i_x:x\in S\}`$.
In particular each $`y\in N`$ has $`i_x\in J_y`$ for at most
one $`x\in A`$. Two such indices could be replaced by $`y`$
in the minimum cover. Call $`y`$ attached to that $`x`$ when it exists.

Choose indices $`S\subseteq A`$, retaining the corresponding $`i_x`$
in the successful order. Put each $`x\in S`$ in a slot before
$`i_x`$. If $`i_x`$ occurs by $`b`$, put all attached indices there
before $`i_x`$ as well. Use arbitrary other members of $`N`$ to fill
the remaining slots. Such an arrangement rules out all tests.

* The retained points have already been dealt with.
* The union of the remaining representatives with the points of $`H`$
  they cover is safe and disjoint from the first $`b`$ positions.
* A prefix for a test targeting $`x\in S`$ avoids $`\{x\}\cup J_x`$,
  since its only possible retained point is $`i_x`$ and that comes later.
  For $`y\in N`$ the prefix avoids $`\{y\}\cup J_y`$ for the same reason,
  including the case with no retained point. These sets are safe.

**Fitting the positions.** If at least $`v`$ of the $`i_x`$ for
$`x\in A`$ come after $`b`$, select any $`v`$ of those indices.
Use them and all of $`N`$ as slot fillers. Otherwise select all
$`a\lt v`$ of these late indices. We also need
$`k=\lceil(v-a)/2\rceil`$ early indices.
Order the $`l=|A|-a`$ early candidates by the slots of their points
$`i_x`$ in the successful order. Candidate $`j`$ has deadline at
least $`j`$ in slot numbers, and requires $`2+\lambda_j`$ slots
through that deadline, counting its $`i_x`$, its representative and
its $`\lambda_j`$ attachments. The attachment sets are disjoint.

We claim that some $`k`$ of these candidates fit. It suffices that
in each prefix of the selected candidates the total slot requirement is
at most the deadline of the last one. Indeed put their $`i_x`$ exactly
at their deadlines and assign each candidate's other points to earlier
empty slots, working in increasing order.

Put $`z=2r-5b`$, so $`z\ge1`$,
$`l\ge z+2\delta-a`$ and $`2k\le\delta-a+1`$.
Consider a candidate as a job of size $`w_j=2+\lambda_j`$
with deadline reduced to $`j`$. Use the [Moore–Hodgson scheduling rule](https://doi.org/10.1287/mnsc.15.1.102).
Process the jobs in order, keeping each new job but deleting one longest
job whenever the retained workload would exceed $`j`$. One deletion
suffices since it removes at least the size just added. By induction
the retained jobs meet the reduced deadlines. Earlier prefix constraints
still hold and the newest constraint holds by construction.

Suppose no $`k`$ candidates fit. For any integer $`t\ge2`$, let
$`q_t`$ count all jobs seen so far with size at most $`t`$, and let
$`W_t`$ be the total size of the retained jobs of size at most $`t`$.
At every step
```math
 W_t>q_t-t.
```
This holds initially. If a job of size at most $`t`$ is deleted at
step $`j`$, all jobs present have size at most $`t`$. The remaining
workload is greater than $`j-t\ge q_t-t`$. Otherwise, if $`q_t`$
increases, $`W_t`$ increases by at least as much, and if $`q_t`$
is unchanged so is $`W_t`$.

At termination sum $`q_t\le W_t+t-1`$ over $`2\le t\le T`$.
Each job contributes $`\max(0,T+1-w_j)\ge T-1-\lambda_j`$ to the
left. Each retained job contributes at most
$`A_T=\lfloor(T+1)^2/4\rfloor`$ to the workload sum, by maximizing
$`w_j\max(0,T+1-w_j)`$. There are at most $`k-1`$ retained jobs. Hence
```math
 b-\delta=|N|\ge\sum_{j=1}^l\lambda_j
 \ge (T-1)l-A_T(k-1)-\binom{T}{2}. \tag{1}
```

Use (1) twice with $`T=13`$ and once with $`T=14`$. Then
```math
 3(b-\delta)\ge37l-154k-93
 \ge37z-3\delta+40a-170,
```
so $`37r\le94b+85`$. This contradicts the assumed failure whenever
$`r\ge\lceil(94b+86)/37\rceil`$.

For $`3\le b\le78`$ take $`T=e+2\le13`$ in (1), noting
$`z\ge e`$. For $`2\le T\le13`$ one has $`2(T-1)\le A_T\le4T-2`$.
Substituting the bounds on $`l,k`$ yields
```math
 b\ge (T-1)z+(2T-1-A_T/2)\delta+
 (A_T/2-T+1)a+A_T/2-\binom{T}{2}
 \ge1+\binom{e+2}{2},
```
using $`\delta\ge1`$ and $`a\ge0`$. This is again impossible.

**Finishing the placement.** We have $`k`$ candidates meeting their
deadlines. After assigning the $`a`$ late representatives and the
$`2k`$ early points and representatives, the number of positions for
members of $`N`$ is $`B-a-2k`$, either $`|N|`$ or $`|N|-1`$.
If the chosen early candidates require all of $`N`$ as attachments,
every unchosen early candidate has none. There are
$`l-k\ge k+\delta\ge2k`$ such candidates, so instead take every
second one among their first $`2k`$. These fit, since each needs
only two positions. Thus at least one member of $`N`$ can be left
out if necessary, using $`|N|\ge r-2b\ge1`$. Fill all remaining slots
as described, completing the forbidden successful order.

### Last split at level two

Take $`b=2`$ and $`r\ge5`$. If $`|N|\ge2`$, the transfer above works
by retaining just $`Y`$. Otherwise $`p\le f\le h\le2`$ forces
$`p=f=h=2`$, $`r=5`$ and $`|N|=1`$. All $`J_x`$ have size at most one,
or one index alone would cover $`H`$. There are two disjoint safe
pairs $`\{i,x_i\}`$, $`i\in I`$, and one unused index $`y`$.

Choose $`i\notin J_y`$ in $`I`$ and write $`j`$ for its other element.
Put $`i,x_i`$ first. The other pair together with $`y`$ is safe, so
the only possible test starts at level one and targets $`x_i`$.
Thus $`d_1>1`$ and $`x_i`$ has cost $`d_1`$ given $`i`$. Next consider
the order beginning $`y,j`$. The union of both pairs is safe,
ruling out level one. Only $`x_j`$ can be targeted from level two.
Specifying $`I\cup\{y\}`$ first now yields
$`|R|\le n^{r-2}d_1 d_2\le n^{r-2}d_1 D`$.
The [cyclic construction](large.md) gives $`M_u\ge n^{u-2}d_1 D`$.
On two coordinates use $`D`$ symbols with sum modulo $`D`$ in a fixed
set of $`d_1`$ residues. Test their last member from level one.
This proves the comparison.

## Two splits

The [polynomial constructions](common-index.md#strict-improvement-over-the-polynomial-formula)
give the lower bound up to constants. Put $`c=r-b`$. Here $`r-a\ge b+1`$ and
$`n^b B^c\le n^{r-b-1}D^{b+1}`$. Suppose $`|R|>G`$.

Call a set *free* if it contains no nonempty safe subset. Choose a largest
free set $`I`$ and put $`h=|I|`$. We have $`h\le b`$ by specifying
$`I`$ last at cost $`D`$ per point. For each outside point $`x`$, choose $`J_x\subseteq I`$
with $`\{x\}\cup J_x`$ safe by maximality.

Use the [set selection fact](large.md#a-set-selection-fact)
based on [Frankl–Katona, as stated by Bradač, Bucić and Sudakov,
Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).
On a ground set of size $`m`$, if a union-closed family containing
the empty set has no member of size $`s`$ with $`1\le s\le m`$,
some set of $`\min(s,m-s+1)`$ points contains no nonempty member.

In particular a safe $`c`$-set exists, since
$`h\le b\lt\min(c,b+1)`$. For any safe $`c`$-set $`C`$, put $`Z=V\setminus C`$. Then

* every $`a`$-subset of $`Z`$ yields a test at cost $`A`$ into the rest
  of $`Z`$, by taking $`Z`$ first and using safety of $`C`$,
* $`|I\cap C|\le a-g`$.

Indeed, on ground set $`Z`$ at threshold $`A`$ the first assertion
excludes every safe set of size $`g`$. The set selection fact therefore
gives $`t=\min(a+1,g)`$ points in $`Z`$ specifiable at cost
$`A`$ after the rest of $`Z`$. If $`t=a+1`$ this already contradicts
$`|R|>G`$. We may assume $`g\le a`$ and $`t=g`$. Then $`I\cap C`$ can
be specified last at cost $`D`$ per point. Having at least $`a+1-g`$
of them would imply $`|R|\le n^{r-a-1}D^{a+1-g}A^g`$.

**Extending a cover.** Put $`T=c-h-1\ge0`$. For any
$`P\subseteq V\setminus I`$ of size at most $`T`$, put
$`H=\bigcup_{x\in P}J_x`$ and $`S=P\cup H`$. Then $`S`$ is safe.
It extends to a safe $`c`$-set avoiding any prescribed
$`N\subseteq V\setminus S`$ with $`|N|\le b-h`$.

To prove this, on $`V\setminus(S\cup N)`$ call $`K`$ admissible if
$`S\cup K`$ is safe. These sets are union-closed and include the empty
set. A subset $`F`$ containing no nonempty admissible set has
$`|F|\le h-|H|`$. Otherwise $`F\cup H`$ contains a nonempty safe set by
maximal size of $`I`$. That safe set meets $`F`$ since $`H\subseteq I`$.
Taking its union with $`S`$ shows that its intersection with $`F`$
is admissible, impossible. Both
```math
 c-|S|\ge h-|H|+1,\qquad
 r-|S|-|N|-(c-|S|)+1=b-|N|+1\ge h+1
```
hold, so the set selection fact gives an admissible $`(c-|S|)`$-set.

**How many indices can be covered?** In particular $`|P|\le T`$
implies $`|H|\le a-g`$, by extending and using the bound on
$`I\cap C`$. Put $`q=\min(g,b-h)`$. We claim that there cannot be $`q`$
additional indices $`y`$ with $`J_y\subseteq H`$. This statement also
excludes $`q=0`$.

Suppose otherwise. Take these indices as $`N`$ and extend $`S`$
to a safe $`c`$-set $`C`$ avoiding $`N`$. Each $`C\cup\{y\}`$ with
$`y\in N`$ is safe. Hence no test in the first assertion about $`Z`$
can target a point of $`N`$. If $`q=g`$, use $`Z\setminus N`$ as the
$`a`$-subset, a contradiction.

Suppose $`q\lt g`$, so $`h=b-q>a`$. First specify $`V\setminus I`$
freely. Start specifying $`I`$ in its order at cost $`D`$, stopping
as soon as exactly $`g`$ points of $`Z`$ remain unknown. This is possible
since $`|I\cap Z|\ge h-(a-g)>g`$. When the number of unknown points of
$`Z`$ is $`g-j`$ for $`0\le j\le q`$, form an $`a`$-subset of $`Z`$ by
omitting those unknown points and $`j`$ arbitrary members of $`N`$.
Here $`N\cap I=\varnothing`$. This known subset gives a test to one of
the unknown points at cost $`A`$. We get $`q+1`$ successive costs of
$`A`$. Finish the original order at cost $`D`$, skipping known points.
Write $`T_j=n^{r-j}D^j(A/D)^{b+1-j}`$. We have
$`|R|\le T_h`$, and $`T_h^g=T_{a+1}^{b+1-h}T_{b+1}^{h-a-1}`$
gives $`T_h\le\max(T_{a+1},T_{b+1})=G`$.
This proves the claim.

**Greedy count.** Thus $`1\le q\le g`$. Select $`T`$ indices successively,
each maximizing the number of new points of $`I`$ that its $`J_x`$ covers.
After $`i\lt T`$ choices covering $`H`$, consider the remaining sets
$`J_x\setminus H`$. Choose a subcollection covering their union by
taking one index for each point, at most $`h-|H|`$ indices. At least
$`q`$ indices remain outside the subcollection since
```math
 r-h-i-(h-|H|)\ge r-h-T-h=b+1-h\ge q.
```
If the largest remaining set had size at most $`\lfloor(T-i)/q\rfloor`$,
the union of any $`q`$ outside sets would have at most $`T-i`$ points.
It could then be covered by at most $`T-i`$ members of the subcollection.
Together with the first $`i`$ choices this would cover $`q`$ additional
indices, a contradiction. Consequently the $`T`$ chosen sets cover at
least
```math
 \sum_{j=1}^{T}(1+\lfloor j/q\rfloor)
 \ \ge\
 \sum_{j=1}^{d+q-1}(1+\lfloor j/q\rfloor)
 =q+2d-1+\sum_{j=1}^{d-1}\lfloor j/q\rfloor
```
points, since $`T=d+b-h-1\ge d+q-1`$.
The final expression is nonincreasing up to $`q=d`$. Increasing
$`q\lt d`$ by one decreases the sum by at least one, from the term with
$`j=q`$ alone. The expression increases after $`q=d`$, where its value
is $`3d-1`$. Its minimum over $`1\le q\le g`$ is therefore $`L\ge3d-1`$.
Since $`|H|\le a-g\le L`$, the greedy count and the bounds leading
from it to $`L`$ must all be equalities.

**The equality case.** Let $`P`$ consist of all $`T`$ chosen indices,
so $`|H|=a-g=L`$. We have $`T=d+q-1`$, so
$`h=b-q`$. Write
```math
 k=h-|H|=2g-q\ge q,\qquad w=L+q\ge3,\qquad b=w+k.
```
For each of the $`b+1`$ remaining indices let $`F_x=J_x\setminus H`$
on the $`k`$ uncovered points. Fewer than $`q`$ of these sets are
empty by the claim, so at least $`h+2`$ are nonempty. Each has size
at most $`1+\lfloor1/q\rfloor`$, since the last greedy step attained
its lower bound and can only decrease the other sizes.

Adding one index $`y`$ with $`|F_y|=k`$ to $`P`$ gives a safe union
of size $`T+1+h=c`$ meeting $`I`$ in more than $`L`$ points, impossible.
In particular $`k\ge2`$. Some uncovered point $`z`$ lies in at most
$`w+1`$ remaining sets. For $`q\ge2`$ the average incidence is at
most $`(w+k+1)/k\lt w+2`$. For $`q=1`$, $`k`$ is odd and at least
three, so the average is at most $`2(w+k+1)/k\le2+2(w+1)/3\lt w+2`$.

Since $`w+1\lt h+2`$, choose an index $`y`$ with $`F_y`$ nonempty
and avoiding $`z`$. Put $`f=|F_y|`$. There are at least
$`b-(w+1)=k-1\ge k-f`$ further indices avoiding $`z`$.
Choose $`k-f`$ of these. On the $`k-f-1`$ points outside
$`F_y\cup\{z\}`$ among the uncovered points, apply the
[Frankl–Katona intersection lemma](large.md#a-set-selection-fact)
to the complements of their $`F_x`$ in this ground set. Some $`j`$
of them have intersection of size $`j-1`$. Thus those indices
bring $`k-f-j`$ fresh points of $`I`$ beyond $`H\cup F_y`$.
Taking the safe union for $`P`$, $`y`$ and those $`j`$ indices gives
```math
 T+1+j+|H|+f+(k-f-j)=c
```
points and meets $`I`$ in at least $`|H|+f>L`$ points.
This contradicts the bound on $`I\cap C`$ and proves the theorem.

### Exact relation maxima in some cases

If the first term gives $`G`$, the alphabet restriction on $`b+1`$ points
already gives $`M_r=G`$. The second term is also attained exactly whenever
$`g=1`$, $`g\ge a`$, or $`B`$ is a prime power at least $`a+1`$.

Indeed, put $`p=a+1`$ and $`k=p-t`$. On $`p`$ marked coordinates use symbols
in $`[A]\times[B]`$, with arbitrary first entries and second entries drawn
from $`B^k`$ words determined by any $`k`$ positions. Use one constant word
for $`k=0`$, all constant words for $`k=1`$, or words summing to zero modulo
$`B`$ for $`k=p-1`$. For the prime power case use evaluations of polynomials
of degree below $`k`$ at $`p`$ distinct field elements, as in the
[earlier construction](small.md#proof-of-every-lower-bound).

All unmarked coordinates are unrestricted. If the last marked position
is after $`b`$, its alphabet gives a test from $`a`$. Otherwise at most $`g`$
marked positions occur after $`a`$. The prefix through $`a`$ contains at least
$`\max(0,p-g)=k`$ marked positions, so it determines the last marked
second entry. This leaves at most $`A`$ choices, giving a test from $`a`$.
The count is $`n^{r-p}A^pB^k`$. These exact counts concern relations.
The hypergraph conclusion remains up to factors depending on $`r`$.

### Strict improvements

For $`a\ge2`$, $`1\le g\le a`$, $`d\ge1`$ and $`L\ge a-g`$ take
$`A=B=x`$, $`n=x^{r+3}`$ with integer $`x\ge2`$. Then
$`n^r/G=x^{(a+1)(r+1)+g}`$. The [recursive bound](chains.md) is at
least $`x^gG`$. Taking the first split as pivot gives a term
$`n^r/x^{(a+1)(r+1)}`$, and taking the last as pivot gives a child term
$`n^r/x^{g(r+2)}`$. The [suffix bound](suffix-entropy.md) also contains
the former term. The [large-product estimate](large.md) contains
$`n^r/x^{2r+4}`$. At $`g=1`$ the [consecutive-split entropy estimate](adjacent-entropy.md)
still contains $`n^r/x^{3r+1-a}`$. Each estimate leaves a polynomial gap
in this family.

## Finite checks and scope

Run `python3 trailing_check.py` with Python 3.10 or newer. At $`b=1`$, $`n=3`$ and
$`D=2`$ the [standard-library script](trailing_check.py) enumerates the
possible tests and their allowed sets of symbols, giving $`M_2=6`$ and
$`M_3=12`$. It checks 26,953 cases of
covering and maximal enlargement in union-closed families on at most
four points and 1,440 assignments of unused indices to the safe pairs
or singletons at $`r=3b-1`$ for $`2\le b\le5`$.

For the transfer, 87,380 lists of job sizes test the workload invariant
and the bound against a minimum-slot recurrence. The script also checks
20 tight deadline examples and 56,180 slot bounds through $`b=500`$. In 740 seeded examples
through $`b=40`$ it constructs the prefix, then checks at every cut that earlier
retained coordinates occur in the original prefix and each unretained
target belongs to a safe set disjoint from that cut.

The script tests 119,298 cover extensions on sets with at most three
points in $`I`$ and 25,164 steps of the greedy estimate on lines over
the fields of orders two, three and five. It checks 3,833 residual
set systems in the equality case, 3,080 cutoff
comparisons through $`a=20`$, 8,855 steps giving the smaller cost, the
interpolation identity, 2,713 gap comparisons and 146 injective projections
of the words used in the exact examples.

These are finite checks of written proofs. The constant-factor answer
for unrestricted degree lists remains open here.
See [sources and credits](sources.md#trailing-levels-of-degree-one).
