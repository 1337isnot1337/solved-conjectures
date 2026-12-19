# The minimum cost for a prescribed order of disjoint visits

Fix a semi-transitive orientation $`D`$ of $`G`$. We want a uniform representing word in which each edge $`x\to y`$ alternates starting with $`x`$. A **visit** to $`u`$ is a contiguous part of the word consisting of $`u`$, then its neighbors once each in some order, then $`u`$ again. It certifies nonalternation with every nonneighbor of $`u`$.

Let $`A`$ be any subset of the sources of $`D`$. List all the other vertices in any order $`u_1,\ldots,u_m`$, with $`m\ge1`$. Require disjoint visits to these vertices in that order. There may be extra letters before, between and after the visits.

Let $`\delta(x,y)`$ be the minimum number of backward steps in a walk from $`x`$ to $`y`$ along the edges, with value $`+\infty`$ if there is no walk. Compute

```math
 t_i=\max\left(\{0\}\cup
 \{t_j+2-\delta(u_i,u_j):1\le j\lt i\}\right).
```

**Theorem.** The minimum number of copies per letter subject to these requirements is

```math
 k=2+\max_{1\le i\le m} t_i.
```

In particular $`R(G)\le k`$. The minimum here concerns the word with the prescribed disjoint visits and edge directions. A representing word without these requirements can be cheaper.

For instance, take $`0\to1\to2\to3`$ and $`0\to4`$ with no other edges. Omit the source $`0`$ and visit $`1,4,3,2`$ in that order. The levels $`t_i`$ are $`0,1,0,2`$. Making the levels nondecreasing would require at least $`0,1,1,3`$ and cost an extra copy.

For a linear extension of the reachability order on the listed vertices, $`\delta(u_i,u_j)\ge1`$ for $`j\lt i`$. Thus $`t_i\le i-1`$, giving the general bound $`m+1`$ for that choice of order. To save copies one may also divide this linear extension into consecutive groups so that $`\delta(u_i,u_j)\ge2`$ for every earlier $`j`$ and later $`i`$ within a group. Numbering groups from zero gives feasible upper bounds on the levels and hence a bound of one plus the number of groups.

## Counts and distances

A count vector $`h`$ satisfies the [edge inequalities](tour.md) precisely when

```math
 h(y)-h(x)\le\delta(x,y)
```

for every ordered pair. This follows by summing along walks in one direction and considering single steps in the other. Call such vectors legal. Coordinatewise minima and maxima of legal vectors are legal.

If $`x,y`$ are distinct, the sum of the distances in both directions is at least one by acyclicity. It is exactly one for an edge. Conversely if it is one, concatenating two minimizing walks gives a closed walk with one backward step. Deleting this step leaves a directed path whose endpoints are adjacent. All vertices on that path are mutually adjacent by semi-transitivity, including $`x,y`$. In particular the sum is at least two for a nonedge.

For necessity, let $`r_i`$ be the number of occurrences of $`u_i`$ before its visit. All prefix counts are legal. Just before visit $`i`$, the letter $`u_j`$ with $`j\lt i`$ has already occurred at least $`r_j+2`$ times. Thus

```math
 r_i\ge r_j+2-\delta(u_i,u_j).
```

Induction gives $`r_i\ge t_i`$. Each visit then requires two more copies.

## Realizing the levels

Start at the legal vector with one copy of each letter in $`A`$ and none elsewhere. We can choose their initial order later since they are sources. At visit $`i`$ abbreviate $`u=u_i`$ and $`t=t_i`$. From the present vector $`h`$ use the following two vectors in succession,

```math
 g(z)=\max\{h(z),t+2-\delta(z,u)\},\qquad
 f(z)=\min\{g(z),t+\delta(u,z)\}.
```

The order of traversal is $`h\to f\to g`$. Here $`h(u)\le t`$, since $`h`$ is the maximum of the initial vector and the terms $`t_j+2-\delta(\cdot,u_j)`$ from earlier visits. Each vector is legal by the triangle inequality and closure under minima and maxima. Infinite distances leave the old value unchanged in the displayed operations. Legality of $`h`$ gives $`h(z)\le t+\delta(u,z)`$, so $`h\le f\le g`$.

At $`u`$ the two new values are $`t,t+2`$. At each neighbor $`z`$ they are $`t+\delta(u,z),t+1+\delta(u,z)`$, since the sum of opposite distances is one. At all nonneighbors the values agree since that sum is at least two.

Use [legal unit increments](tour.md) to interpolate from $`h`$ to $`f`$ and then from $`f`$ to $`g`$. In this second interval every neighbor has to move between the two moves of $`u`$ by alternation. Thus the interval is precisely a visit. Continue with $`h=g`$.

No count ever exceeds $`k`$. Interpolate finally to the constant vector $`k`$. All edges alternate with the required direction and every missing pair meeting a visited vertex fails to alternate. Since $`k\ge2`$, each letter in $`A`$ has a last copy outside the initial prefix. Choose the prefix in reverse order of those last copies. For any two letters of $`A`$, an alternating projection with equal multiplicities would put the first and last copies in the same relative order. This rules out all remaining pairs and proves sufficiency.

## Executable illustration

Run `python3 check_schedule.py` from this directory with assertions enabled. [The script](check_schedule.py) uses [the orientation test](check_tours.py), constructs each word, and checks multiplicities and every two-letter projection directly. It omits all sources, enumerates all forward arc subsets and visit orders through five vertices, then uses fixed samples through nine. It skips edgeless graphs and orientations that fail semi-transitivity.

```text
n   orders   cheaper than m+1   with a drop
2        1                  0             0
3       10                  0             0
4      181                  9             0
5     7582                512            76
6     7160               1399           299
7     5792               1605           408
8     4664               1722           587
9     3944               1754           561
```

These are 29,334 checks of the construction. They do not test unrestricted optimality or prove the general half-order conjecture. The written proof has no independent review or formal verification.
