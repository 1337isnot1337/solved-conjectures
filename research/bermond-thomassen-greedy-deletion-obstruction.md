# Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Say a tournament has property # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

## Simultaneous obstruction for logarithmically many deletion counts

One can take the common-predecessor parameter # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

q=\lfloor(\log_2 n)/2\rfloor`$ in the same bound. Indeed # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

\log\binom nq\le q\log n=O((\log n)^2)`$ whereas
```math
2^{-q}\frac{n-q-\binom q2}{2q^2+1}
\ \ge\ c\,\frac{\sqrt n}{(\log n)^2}
```
for some positive absolute constant and large odd # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

n`$. Apply # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

1-z\le e^{-z}`$ to see that the failure probability still tends to zero. Property # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

S_q`$ implies every # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

S_j`$ for # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

1\le j\le q`$ by enlarging a # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

j`$-set to a # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

q`$-set. Therefore a single tournament on each sufficiently large order # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

n\equiv3\pmod4`$ defeats, simultaneously, deleting a batch of # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

t`$ disjoint cycles and preserving minimum out-degree # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

d-2t`$ for every # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

1\le t\le\lfloor(q-1)/2\rfloor`$ and every batch with nonempty complement. Apply the set-deletion statement with # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

j=2t+1`$ to the union of the cycles, which contains at least # Regular tournaments obstruct loss-bounded greedy cycle deletion

**Status:** complete counterexample family to a stronger greedy deletion statement, not to Bermond–Thomassen. Direct written self-audit; no independent review, formalization or priority claim.

Call a tournament $`S_q`$ if every set of $`q`$ vertices has a common predecessor outside that set (Schütte's property). For every fixed $`q\ge2`$ and every sufficiently large odd $`n`$, there is a regular circulant tournament on $`n`$ vertices such that deleting any proper vertex set $`U`$ of size at least $`q`$ drops minimum out-degree by at least $`q`$. In particular, there are arbitrarily large tournaments at the exact degree $`2k-1`$ for which removing **any** directed cycle with nonempty complement drops minimum out-degree by at least three. The integral packing theorem for tournaments still holds.

## Regular circulants with Schütte's property

In the group $`\mathbb Z/n\mathbb Z`$ choose one sign independently and uniformly for every unordered nonzero pair $`\{r,-r\}`$. Draw $`u\to v`$ exactly when the chosen sign of their difference is $`v-u`$. This is a tournament of out-degree $`d=(n-1)/2`$ at every vertex.

Fix a $`q`$-set $`T`$. A candidate $`u\notin T`$ for common predecessor is good when the $`q`$ pairs $`\{t-u,u-t\}`$ are distinct as $`t`$ runs through $`T`$. A collision for distinct $`t,t'`$ requires $`2u=t+t'`$ and excludes at most one vertex, since $`n`$ is odd. There are at least $`n-q-\binom q2`$ good candidates. Each already has probability $`2^{-q}`$ of dominating $`T`$. For two candidates $`u,w`$, an overlap of their sign variables means $`t-u=\pm(t'-w)`$ for some $`t,t'\in T`$. For fixed $`u`$ these equations give at most $`2q^2`$ values of $`w`$. The conflict graph on the good candidates therefore admits an independent family of at least $`(n-q-\binom q2)/(2q^2+1)`$ candidates: choose a vertex and discard it and all neighbors repeatedly. Their domination trials use pairwise disjoint fair sign variables. A union bound over all $`T`$ shows that the probability that $`S_q`$ fails is at most
```math
\binom nq(1-2^{-q})^{(n-q-\binom q2)/(2q^2+1)}.
```
For fixed $`q`$ this tends to zero as odd $`n`$ grows. This is an existence proof for all sufficiently large odd orders, not a numerical case check.

## Every large enough deletion costs too much

Let $`U`$ be proper and have $`s=|U|\ge q`$. In a regular tournament the total number of arcs from its complement into $`U`$ is $`s(n-s)/2`$: the $`s`$ vertices of $`U`$ have combined in-degree $`sd`$, of which $`\binom s2`$ arcs lie inside $`U`$. If $`s\ge2q-1`$, the average number of deleted out-neighbors of a remaining vertex is at least $`q-\tfrac12`$, so some remaining vertex loses at least $`q`$.

If $`q\le s\le2q-2`$, choose a vertex with at least $`\lceil(s-1)/2\rceil`$ **out-neighbors** in $`U`$ and start with that vertex and all other vertices not receiving an arc from it. Now every vertex of $`U`$ outside the set receives an arc from the first vertex and cannot dominate the set. Enlarge freely to a $`q`$-set $`T\subseteq U`$. Any common predecessor of $`T`$ given by $`S_q`$ must be outside $`U`$. It sends at least $`q`$ arcs into $`U`$, as needed. Since all vertices originally have degree $`d`$, the residual minimum is at most $`d-q`$.

For cycle deletion take $`q=3`$ and choose the infinitely many available orders congruent to 3 modulo 4, so $`d=(n-1)/2`$ is odd and equals $`2k-1`$ for an integer $`k`$. Every directed cycle in a tournament has at least three vertices. The construction therefore refutes the strategy “always remove one cycle while losing at most two out-neighbors per surviving vertex” even on a class for which [Bang-Jensen, Bessy and Thomassé](https://doi.org/10.1002/jgt.21740) proved the desired cycle packing. More generally for fixed $`t\ge1`$ take $`q=2t+1`$; any proper union of $`t`$ disjoint cycles is large enough that deletion loses more than the $`2t`$ units permitted by a first-failure induction.

3t\ge j`$ vertices. This obstruction is already in tournaments; it does not contradict their exact packing theorem.

Attribution: [Graham and Spencer (1971)](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F6DDB2DE033EE8AD7B5E9BE0EBEDE0D6/S0008439500057842a.pdf/div-class-title-a-constructive-solution-to-a-tournament-problem-div.pdf) give an explicit construction for Schütte's property using quadratic residues; the argument here gives an independent random-circulant existence proof and uses the property to expose a deletion obstruction. The broader probabilistic strategy goes back to Erdős. No priority is asserted for the obstruction. Checked internal sign collisions, between-candidate dependence, exterior cut counting and the small deletion range.
