# Majority coloring from separation of short directed walks

Let a finite loopless digraph have exactly $k$ incoming and $k$
outgoing arcs at every vertex, with no repeated arcs. At each vertex
choose one of three labels. Each arc may specify an arbitrary
permutation translating the head's labels to the tail's labels, and
matches when the translated label equals the tail's label. This
includes ordinary color matching. It also includes arbitrary
three-element lists, since shared colors specify a partial matching
of labels which can be completed to a permutation on each arc.

Let $g$ be a lower bound on the combined length of any two different
directed walks having the same start and the same end. Walks of length
zero are allowed in this condition. Every oriented graph of underlying
undirected girth at least $g$ satisfies the condition. Indeed the union
of two walks of smaller combined length lies in an oriented forest.

**Theorem.** For odd $k$ in the table, the indicated $g$ suffices
to choose the labels with at most $\lfloor k/2\rfloor$ outgoing
matches at every vertex. The same bound on $g$ works for the next
even degree $k+1$.

| Odd degree | Sufficient $g$ |
|---|---:|
| 3 | 11 |
| 5 | 13 |
| 7, 9, 11 | 14 |
| 13, 15 | 15 |
| 17, 19 | 16 |
| 21 | 17 |
| 23 | 19 |
| 25 | 20 |
| 27 | 22 |
| 29 | 25 |
| 31, 33 | 29 |
| 35 | 21 |
| 37 | 19 |
| 39 | 17 |
| 41 | 15 |
| 43, 45 | 13 |
| 47 through 53 | 11 |
| 55 through 63 | 9 |
| 65 through 85 | 7 |
| 87 through 147 | 5 |
| 149 and higher | No restriction |

For the even degree, take a perfect matching of the regular bipartite
graph joining a left and right copy of the vertices by the arcs.
Hall's condition holds by counting edges out of any left subset.
Deleting these arcs reduces both degrees by one and preserves the
walk condition. Restoring the arcs increases the allowance by one.
Degree one itself needs no hypothesis, since each directed cycle can
be colored greedily leaving the last vertex to avoid at most two
labels. Thus the same applies in degree two.

Degree zero is immediate. In particular the single sufficient bound $g=29$ works for every
regular degree. The table records what the arguments here prove,
without claiming the thresholds are necessary. The [unrestricted correspondence estimate](REGULAR-PIVOTAL.md) already applies from degree 85. We include the last two rows to keep this proof self-contained.

We now assume $k=2s+1$. The two constructions below use independent
random choices at the vertices. When exploring an outward tree we may
transport labels along its unique paths, so that every permutation
becomes the identity in the transported coordinates. The random
choices have laws invariant under independent changes of these
coordinates. All calculations on such a tree therefore use three
ordinary labels.

## A local lemma with a support count

Use a finite family of events, each determined by the variables
at a specified nonempty support of vertices. When an exploration
reads a data-dependent set of vertices, split its event by the exact
set read. The resulting pieces are each determined by their own
support, since the next request and the decision to stop depend
only on the data read so far. Alternatively one may include every
witness event separately, even when several witnesses can occur.

For an arbitrary vertex $y$ consider the sum

```math
\sum_{B:y\in S_B}\Pr(B) z^{|S_B|},
 \tag{1}
```

where $S_B$ is the support of event $B$. Both constructions below
give a polynomial $F$ with nonnegative coefficients such that (1)
is at most $zF'(z)$ for $z\ge1$. It suffices, for some $b>0$, that

```math
z=1+1/b,\qquad (b+1)zF'(z)<1.
 \tag{2}
```

Indeed set $\mu_B=\Pr(B)z^{|S_B|}$. The product of $1+\mu_C$ over
events touching any one vertex is at most
$\exp(1/(b+1))\le1+1/b$. Hence

```math
\Pr(B)\prod_{C:S_C\cap S_B\ne\varnothing}(1+\mu_C)\le\mu_B.
```

This is the asymmetric local lemma with $x_B=\mu_B/(1+\mu_B)$.
To recall its proof, bound the probability of each event conditional
on excluding an arbitrary subfamily of other events by $x_B$.
Induct on the size of that subfamily. Excluding the non-neighbors
alone leaves the probability equal to $\Pr(B)$ by independence.
The additional probability of excluding the neighbors, conditional
on exclusion of the non-neighbors, is at least the product of their
$1-x_C$ by applying the smaller cases in sequence. Division gives
the bound. Positivity of every conditioning event follows at each
step by the same smaller cases, and the conclusion is positive
probability of avoiding every event.

## Shrinking palettes, degrees 3 through 31

Independently at each vertex select a uniformly random two-element
palette, a uniformly random order of its successors, and a continuous
uniform priority. Its possible set initially equals its palette.
In each synchronous round an unassigned vertex may permanently
choose a palette label if at most $s$ successor sets contain that
label after translation. A choice made this way stays safe, since
possible sets only shrink.

Use the following precise rule, which also limits the data needed to
evaluate a choice. In round one inspect the initial successor palettes
one at a time in the chosen order. As soon as $s+1$ inspected palettes
omit a label of the vertex's palette, assign that label and stop.
In any later round $t$, begin with the successor information through
round $t-2$, and replace it one successor at a time by the information
through round $t-1$, again in the chosen order. Stop and assign at
the first safe choice. Such a step removes at most one possible label
from one successor, so the newly safe choice is unique. A vertex that
still has no assignment has inspected all successors through the
latest available round. Reuse prior data in every request.

At termination any unassigned vertex has both labels threatened by
at least $s+1$ successors. Thus at least one unassigned successor
has the same palette after translation, since $2(s+1)>k$.
If anything is left unassigned there is a directed cycle of these
arcs, of length at least $g$ by the walk hypothesis.

### Path events

Choose integers $l<r$ in the range $1,\ldots,g-2$ as specified by
the checker. Set $n=r-l$ and

```math
t_i=\min(l+i,g-1-l-i)\qquad (0\le i\le n).
```

For every directed path $v_0,\ldots,v_n$ use the joint event below.

* Its palettes coincide after transport along the path, and $v_0$
  has the least priority on the path.
* For $i<n$, after round $t_i-1$ each of the two palette labels
  of $v_i$ occurs in at least $s$ possible sets among the $k-1$
  successors other than $v_{i+1}$.
* The terminal vertex $v_n$ is unassigned after round $t_n$.

The vertex of least priority on a remaining cycle starts such a path.
Thus avoiding these events suffices.

Read the path vertices and the required successor states at the
specified horizons, using the stopping rule above inside each request.
Make all specified off-path requests even if part of the test has
already failed. At $v_n$ use the single request for its own state.
The full outward trees of depths $t_i$, excluding the next path edge
at the nonterminal roots, have disjoint vertices and no repetitions.
A collision would give two distinct walks from the earlier root to
the repeated vertex, using the intervening path segment on one
walk. Their combined length is bounded by
$\max_{i,j}(t_i+|i-j|+t_j)\le g-1$, including the case of a common
root. The exclusion of the next path edge ensures distinct walks
when the roots differ.

### Counting requests

A weighted probability means the expectation of the event indicator
times $z$ raised to the number of vertices read. Let $U_t$ be the
weighted probability of being unassigned after a request of horizon
$t$, and $A_t$ the weighted probability of first assigning in round
$t$ for that request. Put $D_t=\sum_{j=1}^t A_j$. Assignment stops
exploration, so $D_t$ counts all resolved requests at horizon $t$.
Start with $U_0=z$, $D_0=0$. Conditional on any of these statuses
and the support size, the omitted label is uniform by color symmetry.
For a resolved request, the assigned label is likewise uniform.

For $m=k$ or $k-1$, fix a set of $i$ unresolved positions among
the $m$ children. Write $a_{mi}$ for the number of label choices
(one omitted label at each of these $i$ positions and one assigned
singleton at every other position) such that both designated parent
labels occur in at least $m-s$ possible sets. The choice of the
positions themselves is counted separately in $P_m$. One has

```math
a_{mi}=\sum_{j=0}^i\sum_{h=0}^{m-i}
 \binom ij\binom{m-i}h
 \sum_{a=\max(0,m-s-j)}^{\min(m-j-h,s-h)}
 \binom{m-j-h}a.
```

Here $j$ children threaten both labels and $h$ neither. The other
children each threaten one. Define

```math
P_m(u,d)=3^{-m}\sum_{i=0}^m \binom mi a_{mi}u^i d^{m-i}.
```

For $t\ge1$ the unresolved and off-path test polynomials are

```math
U_t=zP_k(U_{t-1},D_{t-1}),\qquad
 E_t=zP_{k-1}(U_{t-1},D_{t-1}).
```

The latter includes the nonterminal path root conditional on its
palette. For the former, if both labels remain threatened then neither
could have become safe earlier, so all successor requests are read
through horizon $t-1$.

For first-round assignment the last child inspected is the
$`(s+1)`$st to omit the chosen label, and either label can win.
Consequently

```math
A_1=2\sum_{j=s+1}^k
 \binom{j-1}s \frac{2^{j-1-s}}{3^j}z^{j+1}.
```

For $t\ge2$ let $a_i=a_{ki}$. Then

```math
A_t=\frac{z A_{t-1}}{3^k}
 \sum_{i=0}^{k-1}\sum_{j=0}^i\sum_{h=0}^{k-1-i}
 \binom ij\binom{k-1-i}h (a_{j+h+1}-a_{j+h})
 U_{t-1}^jD_{t-1}^{i-j}U_{t-2}^hD_{t-2}^{k-1-i-h}.
```

Indeed, the child triggering the assignment is the $`(i+1)`$st
inspected in that round and must itself first assign at $t-1$.
The earlier $i$ requests have horizon $t-1$, the later $k-1-i$
requests horizon $t-2$. Of these, $j$ and $h$ respectively are
unresolved. Just before and after the trigger there are $j+h+1$
and $j+h$ unresolved children. Its old palette and new singleton
have uniform respective marginals conditional on first assigning
in round $t-1$ and on support size. Since threat sets shrink, the
difference of the two counts gives precisely the cases where the
trigger makes a choice safe. Being unsafe just before the trigger
also guarantees the vertex was unsafe throughout all preceding
rounds and inspections. This establishes the formula, including its
nonnegative coefficients.

The path event has weighted probability

```math
f(z)=\frac{U_{t_n}(z)}{(n+1)3^n}\prod_{i=0}^{n-1}E_{t_i}(z),
 \qquad F(z)=k^n f(z).
 \tag{3}
```

The palette and priority tests give the denominator.

To see the bound (1), group possible read positions by root index
and depth. Within each such type the weighted probability of being
read on the event is constant by branch symmetry, including the
uniform inspection order. At a prescribed root index a vertex $y$
occurs at most $k^n$ times over all paths. At depth $d>0$ and a
nonterminal index $i$, tracing a branch and prefix backwards from $y$
and extending the path forwards gives at most
$k^d k^i (k-1) k^{n-i-1}$ occurrences. At terminal depth $d$ there
are at most $k^d k^n$. These are $k^n$ times the multiplicities of
the respective types in one path exploration. Summing over positions
weights each piece by its actual support size, giving the desired
bound $zF'(z)$.

## Expanding from a primary label, degrees 33 through 147

Independently at each vertex draw an ordered pair of different labels
uniformly. Call them primary and backup. Start the possible set at
the singleton primary. In every synchronous round **promote** any
unpromoted vertex whose primary is threatened by at least $s+1$
successor sets, adding its backup to its possible set. The sets only
grow.

Fix a round count $h$ and take $g=2h+3$. Each outward exploration of
depth $h+1$ is a full tree with distinct vertices, since a collision
would violate the walk condition. We will exclude two possibilities.

* Some vertex is first promoted in round $h+1$.
* After round $h$ some vertex has both its primary and backup
  threatened by at least $s+1$ successor sets each.

The first exclusion guarantees stability at round $h$. Every
unpromoted vertex can keep its safe primary. A promoted vertex
has a safe choice by the second exclusion. These choices can be
made simultaneously since the final labels are in the tested sets.

### Certificates of promotion

At a root with $a$ successor primaries matching its own primary,
put $r_a=\max(0,s+1-a)$. A certificate chooses exactly $r_a$
successors with other primaries and backup matching the root
primary. Each chosen successor must in turn have a certificate of
promotion. If $r_a=0$ no further certificate is needed. A leaf
with no chosen successor has height one. Otherwise the height
is one plus the largest chosen child height.

A certificate of height at most $j$ implies promotion by round $j$.
Conversely, first promotion in round $j$ gives a certificate of
height exactly $j$. Indeed, if $r_a>0$, select $r_a$ qualifying
children promoted by round $j-1$. At least one was first promoted
in round $j-1$, or the root would already have been promoted
earlier. Apply the same reasoning recursively.

Read all $k$ children of every certified vertex, including leaves.
Take as events all possible certificates with the stated choices,
allowing several witnesses for one coloring. Formally an event may
specify at each certified vertex the integer $a$ and the selected
child indices, requiring the stated counts and backup matches.
Only the selected children need their own certificates.

Let $T_j(z)$ be the sum of weighted probabilities of certificates
of height at most $j$ at a prescribed root, excluding the root from
the support size in this definition only. Conditional on its own
ordered pair this polynomial is the same for all pairs, by symmetry.
With $T_0=0$,

```math
T_{j+1}=z^k P(T_j),\qquad
 P(x)=3^{-k}\sum_{a=0}^k\binom ka 2^{k-a}
             \binom{k-a}{r_a}(x/2)^{r_a}.
 \tag{4}
```

Indeed the primary matches have the indicated binomial law.
Conditional on the primary labels, each selected child with a
different primary has the required backup independently with
probability $1/2$. Its certificate contributes $T_j$ even after
conditioning on that backup, and different subtrees are independent.
The factor $z^k$ charges all children, so each selected child's root
has already been counted by the parent.

The weighted sum for all certificates of height exactly $h+1$,
including the root, is $z(T_{h+1}-T_h)$. The subtraction simply
restricts to heights not counted at the preceding step.

### Certificates for a simultaneous threat

At a root let $a,b'$ count the successor primaries matching its
primary and its backup. To certify both threats, choose $r_a$ and
$r_{b'}$ children with the corresponding backup matches, disjointly,
each with a promotion certificate of height at most $h$. Every
actual pair of threats admits these choices, since a child has
just one backup. Read all $k$ children as before.

For an upper bound on the number of disjoint choices, multiply
the two unrestricted numbers of choices. For every actual disjoint
choice the backup events are independent with individual probability
$1/2$. Hence the polynomial giving the weighted sum over such
certificates is bounded coefficient by coefficient by $z^{k+1}G(T_h)$,
where

```math
G(x)=3^{-k}\sum_{a+b'\le k}
 \binom ka\binom{k-a}{b'}
 \binom{k-a}{r_a}\binom{k-b'}{r_{b'}}
 (x/2)^{r_a+r_{b'}}.
 \tag{5}
```

Thus use

```math
F(z)=z\left(T_{h+1}(z)-T_h(z)+z^kG(T_h(z))\right).
 \tag{6}
```

For the support bound (1), the weighted sum of certificates using a
given tree position depends only on its depth. For a fixed vertex
$y$ there are at most $k^d$ walks of length $d$ ending at $y$,
by the indegree bound. A full exploration at one root has exactly
$k^d$ positions at this depth. Consequently summing over all roots
and all certificates using $y$ costs at most the weighted sum at
one root multiplied termwise by support size. Formula (6) dominates
the actual sum coefficient by coefficient, so its derivative gives
the required bound. The local lemma now excludes both kinds of
certificates.

## Completing the infinite range

For odd $k\ge149$ choose independent uniform labels. The probability
$p_k$ of a violation at any vertex is the upper tail of a binomial
with parameters $k,1/3$ from $s+1$ onwards, by conditioning on the
vertex label. Successive masses there have ratio less than $1/2$.
Thus

```math
3(k+1)^2p_k\le6(k+1)^2\binom{k}{s+1}2^s/3^k<1.
```

The final inequality holds at $k=149$ by integer comparison, and
on increasing $k$ by two the upper bound is multiplied by less than
$(8/9)((k+3)/(k+1))^2<1$. Indeed the binomial coefficient grows by
a factor less than four. Each event uses at most $k+1$ variables,
each in at most $k+1$ events. The local lemma applies with a common
$\mu=1/(k+1)^2$, since the product over overlapping events is at
most $e<3$.

## Arithmetic

Run `python3 check_regular_walks.py` with assertions enabled. The [checker](check_regular_walks.py) uses only the Python standard library. The arrays
`WALKS` and `PROMOTIONS` contain all parameters. For a path row the
entries are $k,g,l,r,b$. For a promotion row they are the endpoints
of an odd degree interval, $h,b$. The checker evaluates each
polynomial at $z=1+1/b$, keeping a pair of bounds on $f(z)$ and
$zf'(z)$. The pair for a product is $(ac,ad+bc)$ when the input
pairs are $(a,b)$ and $(c,d)$, here using local symbols for the four
entries. Sums use the ordinary componentwise rule.

Both entries are rounded outwards in units of $10^{-120}$ using
integer arithmetic. Every product and sum inside the recurrences
uses nonnegative quantities. In (6) the subtracted $T_h$ uses
lower bounds for both entries and the other terms use upper bounds.
The difference itself is a polynomial with nonnegative coefficients.
The code verifies (2) by strict integer comparison for every odd
degree from 3 through 147. It also verifies the two endpoint
comparisons for the infinite range. The displayed decimals are informational.
