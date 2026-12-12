# A matching obstruction for the remaining forbidden graph

This continues [the separator reduction](PATH-THREE-THREE-ISOLATES.md)
and [the leaf argument](PATH-THREE-THREE-ISOLATES.md#degree-two-exclusion) for
[Cameron and Clow's classification question](https://arxiv.org/pdf/2506.19100v1#page=3),
tracked in [#1794](https://github.com/1337isnot1337/solved-conjectures/issues/1794).

**Partial theorem.** In a vertex-critical graph with no induced
$`P_3+3P_1`$, suppose a cut $S$ is inclusion-minimal subject to
$`c(G-S)\ge |S|+2`$. Remove the forced branches defined below.
Of the remaining branches, at least two must each have at least
two remaining exceptional connectors and be unable to meet their
color demand using the forced connectors alone. This excludes,
at every chromatic number, all patterns in which the remaining
omissions form only isolated vertices, disjoint edges and
single stubs. In particular the original omission graph cannot
be a union of stars, even with arbitrarily many connectors
complete to every branch.

The proof gives a strict Hall inequality for a separate bipartite
graph defined by nonadjacencies *inside* $S$. This is a necessary
condition for a bad cut. By the [cut criterion](TRACEABILITY-CUT.md), it now suffices
to decide whether such a bad cut exists at all.

## Color demand

Use the notation of the linked reductions. The components of
$G-S$ are clique branches. A connector $x$ in $S$ is exceptional
at $C$ when it has some nonneighbor in $C$. It is exceptional
at most twice. Write $E_C$ for the exceptional connectors at $C$.

Let $`K=\chi(G)-1`$. A private partition for $C$ is a partition
of $S$ into independent classes using at most $K$ colors which
extends to every branch except $C$. Such a partition comes
from deleting a vertex of $C$. Write $p$ for the number of unused
colors. Every branch with a single exceptional connector has
the same size $d$, and there are at least six such branches
with distinct connectors. Put $b=d-1$. In any private partition
$p\ge b$, since at least one such branch must fit. At a private
failure of a branch with a single exception, $p=b$, its connector
is in a nonsingleton class, and every other such connector is
in a singleton class.

For $`X\subseteq S`$ let $`r_C(X)`$ be the maximum size of a
matching between vertices of $C$ and distinct connectors in $X$
using nonedges. Set $`h_C=|C|-b`$. This demand is positive,
by privacy. The actual matching test at $p=b$ needs $h_C$
distinct classes, each anticomplete to its matched vertex of $C$.
Each class can be represented by **any** of its members in a
matching by connectors. In particular, when $x$ is in a
nonsingleton class, we can represent every usable class without
using $x$. In the other direction, a matching using singleton
classes suffices, and an increase of $p$ by one lowers demand
by one.

## A forced forest

Start with all branches remaining, no marked connectors and
$T=S$. Write $F=S\setminus T$ for the marked connectors.
While possible, choose a remaining branch $C$ for which both

* a private partition for $C$ exists with $p=b$, and
* at most one connector in $E_C$ is in $T$.

As proved next, there is exactly one such connector $x$ in $T$.
Move it to $F$, remove $C$ from the remaining list and call
$C$ the owner of $x$.

At every step each marked $x$ must be a singleton in **every**
partition with $p=b$ extending to its owner. To prove this
inductively, take the private partition in the first condition.
All previously marked connectors are singletons since their
owners fit. Thus $`r_C(F)\lt h_C`$, or $C$ would also fit.
But $`r_C(S)\ge h_C`$ by taking a private failure of a different
single-exception branch and representing its classes by connectors.
Consequently $x$ exists. If $x$ were nonsingleton in any partition
extending to $C$ with $p=b$, the choice of representatives avoiding
$x$ would contradict $`r_C(E_C\setminus\{x\})\lt h_C`$.
This proves the induction. In the chosen private partition
$x$ itself is nonsingleton, since otherwise all of $E_C$ would be
singleton classes. All single-exception branches are removed
by this process. Their unique connectors cannot have been marked
by another owner, by their own private partitions.

Draw a directed edge from the owner of $x$ to its other exceptional
branch, or to a private terminal if there is no other one.
An edge always goes toward a later removal or an unremoved root,
since an earlier owner has no later marked exceptional connector.
The components are trees directed to roots or terminals. Call
the connectors of one such tree its group. No marked connector
can serve a branch in a different tree.

## At most one group needs an exception

Any two marked connectors in different groups are adjacent.
Otherwise use a private partition of a single-exception branch
whose connector differs from the selected two. Both are
singletons. Merge them, raising $p$ to $d$. No successful
branch loses more than one class, and the private failure
now fits from the unused colors alone.

In fact **at most one group fails to be a clique**. If two
different groups each contained a nonadjacent pair, choose a
single-exception branch whose connector is outside the four,
using the six available choices. Merge both pairs. Each branch
can use connectors from at most one of these pairs, so loses
at most two classes. The two freed colors suffice everywhere,
a contradiction.

## Roots protected by one extra color

Call a remaining root $C$ protected if either
$`r_C(F)\ge h_C`$ or $`|E_C\cap T|\le1`$. In either case no
private partition for it can have $p=b$. In the first case
every member of $F$ would be singleton since its owner fits.
In the second case the removal procedure would not have stopped.

A protected root fits at $p\ge d$ when all but at most one of
its marked exceptional connectors are singleton classes,
irrespective of $T$. For the first condition this follows by
losing at most one edge of a matching. For the second, if a
marked connector $f$ is lost, use the earlier private partition
of its owner with $p=b$. That partition extends to $C$, and
$f$ is nonsingleton. Choosing representatives gives a matching
of size $h_C$ avoiding $f$. Dropping the possible one member
of $T$ leaves at least $h_C-1$ marked connectors as required.
With none lost just use $`r_C(S)\ge h_C`$ and discard the
possible one member of $T$. Every removed branch also tolerates
one loss at $p\ge d$, since its entire exception set was marked.

## Strict Hall inequality

Let $Q$ consist of the protected roots whose groups are cliques.
Join $C$ in $Q$ to $t$ in $T$ if $t$ is nonadjacent to some
marked connector of the group of $C$. Then for every nonempty
$`A\subseteq Q`$,

```math
|N(A)|\ge |A|+1.
```

Suppose otherwise and choose an inclusion-minimal violating $A$.
There is a matching assigning each member of $N(A)$ to a distinct
neighbor in $A$. Indeed, if a subset $Y$ of $N(A)$ has fewer
than $|Y|$ neighbors in $A$, delete those neighbors from $A$.
A nonempty subset remains, with strictly fewer neighbors than
vertices, contradicting minimality. This includes the case
of empty $N(A)$ by the empty matching.

Take a private partition for any root in $A$. It has $p\ge d$.
The marked connectors of these groups form a clique together
and are adjacent to every marked connector outside their groups.
In all classes containing one of these marked connectors,
remove the members of $T$ and put each removed $t$ alongside
a compatible marked connector of its assigned group. All removed
vertices belong to $N(A)$. No class disappears since its marked
connector remains. No new conflict arises since the assignments
use distinct groups. Each affected group now has at most one
marked connector in a nonsingleton class.

All branches of the affected trees fit by the one-loss argument.
Outside these trees no changed class could originally be used,
since it contained a marked connector from an affected group.
Hence this partition extends everywhere, a contradiction.

## Counting consequence

Let $R$ be the remaining roots. Each removal used exactly one
connector, so $`|R|-|T|\ge2`$. If $Q$ is nonempty the inequality
gives $`|Q|\le |T|-1`$. If $Q$ is empty, $T$ is still nonempty.
Indeed in a private partition for a single-exception branch,
its nonsingleton connector must share a class with an unmarked
vertex since all other marked connectors are singletons.
There is at most one protected root outside $Q$. Thus at most
$|T|$ roots are protected. At least two are unprotected, proving
the claim.

For a union of stars with no stubs, the initial leaves mark
every edge, so all remaining roots would be protected. The
same proof applies after any number of layers of forced
removals. Cases with several unprotected roots remain open.
