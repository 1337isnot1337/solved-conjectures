# Keeping pair representations through a change of classes

We use [richness and uniqueness as defined in the construction](lower.md). In particular, uniqueness at $`x`$ forbids any nontrivial equality $`x+a=u+v`$, even when $`a=x`$ or $`u=v`$.

## An elementary selection estimate

In a countable simple graph of degree bounded by $`\Delta`$, select vertices independently with probability $`1/2`$ and keep a selected vertex only if no neighbor was selected. This gives an independent set. In any family of $`R`$ pairwise disjoint pairs of distinct vertices, none of which is an edge, the probability that fewer than $`\eta R`$ pairs survive is at most $`\exp(-\eta R)`$ for some $`\eta\gt0`$ depending only on $`\Delta`$.

Indeed, greedily keep pairs whose closed neighborhoods are disjoint. One choice rules out at most $`2(1+\Delta)^2`$ pairs, counting itself, since each vertex within distance two of an endpoint lies in at most one pair. For the resulting subfamily, survival events are independent and each has probability at least $`2^{-2(1+\Delta)}`$. The usual lower-tail Chernoff inequality gives the estimate after reducing $`\eta`$. It also holds when some isolated vertices are kept unconditionally.

## Thinning lemma

Let $`T`$ be rich in class $`c`$ modulo $`q`$. Fix a bound $`K`$. We may choose $`L`$ arbitrarily large and then $`J\gt L`$ so that the following is possible for data specified **after both cutoffs**.

* A finite set $`F\subseteq\mathbb N_0`$ has size at most $`K`$ and is disjoint from $`T\cap[0,J]`$. The marks $`C\subseteq F`$ all lie outside class $`c`$.
* Optionally, a mark $`b`$ alone in its class in $`F`$ and an integer $`n\equiv b+3c\pmod q`$ specify a forbidden sum of four terms avoiding $`b`$.
* In $`F\cup(T\cap[0,J])`$ we already have uniqueness at all marks and, when specified, the forbidden sum is absent.

There is a rich $`T'\subseteq T`$ disjoint from $`F`$, keeping all of $`T\cap[0,L]`$, such that the same conditions hold in $`F\cup T'`$. Moreover, each $`s\ge L/2`$ in class $`2c`$ is a sum of two distinct elements of $`T'`$ unless it is on the following list.

```math
x+f\quad(x\in C,\ f\in F),\qquad
n-f-g\quad(f,g\in F\setminus\{b\}).
```

Omit the second list when there is no forbidden sum.

### Proof

Delete vertices of $`T`$ in $`F`$. In a nontrivial pair equality involving a mark $`x`$, at most two occurrences can be from the remaining $`T`$, since $`x+c\not\equiv2c`$. In the forbidden four-term sum there are also at most two, since four would give $`4c`$ and three would force the other summand into the class of $`b`$.

For constraints involving just one vertex of $`T`$, delete it. This includes a repeated vertex with twice its value prescribed. The number of deletions is bounded in terms of $`K`$ alone. In a nontrivial pair equality one may cancel any common term, in which case no nontrivial equality remains. So the constraints on one vertex really do fix its value.

On the remaining vertices put edges between distinct entries whose sum is on the displayed list, or whose ordered difference in either direction is $`x-f\ne0`$ for $`x\in C,\ f\in F`$. These are exactly the types of two-vertex constraints just considered. The degree is bounded by a constant depending only on $`K`$. No deleted vertex is at most $`J`$ and no edge lies wholly below or at $`J`$, by the finite hypotheses. Protect vertices through $`L`$ by deleting their neighbors, all above $`J`$. This costs at most $`\Delta(L+1)`$ more vertices, where $`\Delta`$ is the degree bound.

By richness take $`\delta\gt0`$ such that each sufficiently large $`s\equiv2c`$ has at least $`\delta s`$ distinct pairs before deletion. If $`s`$ is off the list, pairs with sum $`s`$ are not sum edges. Each prescribed difference removes at most one unordered pair at that sum. Each deleted vertex spoils at most one pair, and for $`s\le J`$ it spoils none. Thus at least $`\delta s/2`$ disjoint pairs remain eligible for all $`s\ge L/2`$ off the list in class $`2c`$. First take $`L`$ sufficiently large to handle the difference bound and the original threshold, and then take $`J`$ sufficiently large compared with the entire deletion bound.

Apply the selection estimate, keeping the protected isolated vertices. We may take $`L`$ large enough in advance that

```math
\sum_{s\ge L/2}\exp(-\eta\delta s/2)\lt1.
```

Hence with positive probability all the required sums are present. For each additional residue specification in the definition of richness, at all sufficiently large compatible sums the fixed finite deletion costs and difference constraints again leave linearly many pairs. The sum list is finite. The same estimate gives summable failure probabilities for retaining a positive proportion. By the first Borel–Cantelli lemma, almost surely each specification holds eventually, simultaneously for the countably many specifications. Take an outcome satisfying both requirements. This proves the lemma.

## Changing the modulus

Use the data $`E,C,M,V,m,d,N`$ just after a mark has been added in the [construction](lower.md), and fix $`b\in C`$. Thus $`m\gt8(|C|+1)`$. We explain how to obtain $`O,T,q,c`$ there.

Choose a prime $`p\gt\max(3,M,8(|C|+2))`$ coprime to the integer $`D`$ in the richness of $`V`$. Choose $`c`$ modulo $`p`$ outside the classes $`x,2x-b`$ for every $`x\in C`$. Temporarily keep just

```math
V_0=\{v\in V:v\not\equiv x,\,2c-x\pmod p\text{ for all }x\in C\}.
```

More than half the classes are allowed. Every residue is therefore a sum of two allowed classes, by intersecting that set with a reflected translate. By richness with $`k=p`$, each sufficiently large $`s\equiv2d\pmod m`$ has linearly many pairs from $`V_0`$. Consequently $`3(E\cup V_0)`$ covers all integers above some $`J_0\ge M`$. Also keep all of $`V\cap[0,J_0]`$ so that coverage holds from $`N`$ onward.

Take $`q`$ a power of $`p`$ greater than $`J_0`$ and fix any lift of $`c`$ modulo $`q`$. Start $`P`$ with $`E\cup(V\cap[0,J_0])`$. For each class missing modulo $`q`$ add to $`P`$ one member of $`V`$ above $`J_0`$ in that class, using richness with $`k=q`$. Put $`W=V_0\setminus P`$. In $`P\cup W`$ the marks are alone in their respective classes modulo $`q`$, the old uniqueness holds, and coverage holds from $`N`$ onward. Finitely many transfers leave linearly many pairs in $`W`$ at each sufficiently large sum in class $`2d`$ modulo $`m`$.

### Overlap of the two infinite sets

Take a new set $`T_0`$ of all sufficiently large integers in class $`c`$ modulo $`q`$, excluding the following classes modulo $`m`$.

```math
d,\quad x,\quad 2d-x\qquad(x\in C).
```

The exact starting point will be chosen below. More than half of the classes modulo $`m`$ remain. Thus $`T_0`$ is rich, with $`D=mq`$. For any extra congruences, first express the sum modulo $`m`$ in two allowed classes, and then use the Chinese remainder theorem. Also $`W,T_0`$ are disjoint.

Consider a pair equality $`x+a=u+v`$ with $`x\in C`$. If all three of $`a,u,v`$ come from $`W\cup T_0`$, the possibilities are ruled out by residues. Three from the same set would force the mark into its class. The four mixed possibilities are

| Equality type | Forbidden residue it would force |
| --- | --- |
| $`x+W=W+T_0`$ | A term of $`T_0`$ is $`x`$ modulo $`m`$ |
| $`x+W=T_0+T_0`$ | A term of $`W`$ is $`2c-x`$ modulo $`p`$ |
| $`x+T_0=W+W`$ | A term of $`T_0`$ is $`2d-x`$ modulo $`m`$ |
| $`x+T_0=W+T_0`$ | A term of $`W`$ is $`x`$ modulo $`p`$ |

Here an equality type denotes an equality between individual sums chosen from the indicated sets. With at least one of $`a,u,v`$ from $`P`$, a new violation must involve $`T_0`$. Take the starting point above $`2\max P`$. The only possible violations then involve a difference of two variable entries equal to a nonzero difference between a mark and an element of $`P`$. Forbid these by edges, using only edges with at least one endpoint in $`T_0`$. The degree bound depends only on $`P`$.

Apply the selection estimate on $`W\cup T_0`$. Every pair from $`W`$ is eligible. For some fixed $`K_0`$, with positive probability the retained $`W'`$ supplies a pair for every $`s\ge K_0`$ in class $`2d`$ modulo $`m`$. Indeed the failure probabilities are bounded by a summable exponential tail as above, uniformly in the starting point of $`T_0`$. As before the retained $`T`$ is rich almost surely, since the finite difference list costs only boundedly many pairs per sum.

Choose the starting point of $`T_0`$ greater than $`K_0+3\max P+M+1`$. Then vertices of $`W`$ through $`K_0+\max P`$ are isolated and can be kept unconditionally. Fix a successful selection. Every integer from $`N`$ through $`K_0+\max P`$ retains its representation in $`3(P\cup W')`$. Above that interval use one representative in $`P`$ modulo $`m`$ and a pair from $`W'`$. We also have uniqueness at every mark throughout $`P\cup W'\cup T`$.

Finally $`3(P\cup T)`$ covers every integer above some $`J_1`$, since $`P`$ represents all classes modulo $`q`$. Put $`O=P\cup(W'\cap[0,J_1])`$. This retains coverage through $`J_1`$ as well. All new entries exceed $`M`$, and the choices of $`p,c,q`$ give the required exclusions for marks. This completes the change of modulus.
