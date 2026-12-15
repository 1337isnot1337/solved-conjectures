# Eight slots with two large outdegrees per strong component

**Theorem.** Let $D$ be a finite loopless digraph with no repeated arcs. Opposite arcs are allowed. Suppose that each strong component has at most two vertices of outdegree greater than two, counting **all** outgoing arcs. Then eight majority-stable sets cover each vertex exactly three times if and only if no terminal strong component is isomorphic to a directed triangle.

We give each vertex three distinct slots from eight. For each of its slots, at most half its successors may have that slot. This gives a fractional majority coloring of cost $8/3$ by giving each slot weight $1/3$. A terminal directed triangle needs nine distinct slots. The [example of Ben-Ameur and Maddaloni](EIGHT-THIRDS.md#sharpness) shows sharpness even with one large outdegree. We prove sufficiency, using an integer computation in one part of the proof.

## Extending over a component

Process the strong components in reverse topological order. The [one-vertex argument](SPARSE.md#assigning-the-components) handles components with at most one large outdegree. Fix a component with two such vertices $u,v$, called roots. Call the other vertices ordinary. An ordinary vertex is safe once its triple avoids that of one specified successor. **We can forbid two more slots there**, since at least three slots will remain.

First assign the ordinary vertices that can reach the exterior without passing through a root. Process them in increasing distance to the exterior, avoiding the triple at a successor one step closer. Call these assignments and the earlier exterior ones fixed. Each remaining ordinary vertex has a path to a root through the remaining region. Designate one successor a step closer to a root on such a shortest path. Once the roots have triples we can assign the remaining ordinary vertices by increasing distance, with up to two extra prohibitions at each.

At a root of even outdegree discard one outgoing arc temporarily. Reinsertion increases the allowance by one and the actual count in any slot by at most one. This leaves the ordinary paths unchanged. Both working outdegrees are odd and at least three.

### At most one root has fixed successors

We use two observations.

1. If both roots have at least two successors in the remaining region, the [two exceptional vertices argument](EIGHT-THIRDS.md#two-exceptional-vertices-of-outdegree-at-least-two) gives a cover there, temporarily ignoring arcs to fixed successors. Its only extension hypothesis is that for either binary precoloring of the roots, alike or opposite, we can make all the other vertices safe. Assign each ordinary vertex the color opposite its designated successor.
2. For a single remaining root of degree $D\ge3$ with $f$ fixed successors, give it the three least used slots among these successors. Each load is at most $\lfloor f/2\rfloor$, since six loads are at least the third smallest and their total is at most $3f$. If $f\gt0$, the two smallest sum to at most $6f/8\lt f$, leaving capacity at least $2\lfloor D/2\rfloor-(f-1)\ge D-f$. For $f=0$ use $3\lfloor D/2\rfloor\ge D$. At each outstanding successor forbid two of the root's slots, distributing permissions for the third within capacity. As in the [single-root construction](SPARSE.md#a-component-with-one-large-outdegree), first assign any ordinary vertices able to reach the fixed region without the root.

If neither root has fixed successors, observation 1 suffices. Suppose only $v$ has fixed successors, numbering $b\gt0$. Permuting all eight labels in the unassigned region lets us give $v$ the three least used labels on those successors. Each added load is at most $\lfloor b/2\rfloor$, so a valid assignment with those arcs omitted stays valid after permutation and restoration. The fixed ordinary vertices stay safe by their specified successors.

If $v$ has at least two remaining successors use observation 1, then permute. If it has none, fix $v$ with the three least used labels and apply observation 2 at $u$. If it has one and can reach $u$ in the remaining region, treat $v$ as ordinary of degree one and use observation 2 at $u$, then permute.

Otherwise $v$ has one remaining successor which can reach only $v$ among the roots. Take the resulting cycle through $v$. Here $b$ is even. Give $v$ the three least used slots, naming them $123$ with slot 1 loaded strictly below $b/2$, possible by averaging. Starting at the predecessor of $v$ and moving backwards, alternate $456$ and $178$ on the other cycle vertices. At $v$ the one extra successor can charge only slot 1, which has space. Now fix that cycle and use observation 2 at $u$.

## Capacity calculation with two positive fixed counts

Let $a,b\ge1$ count fixed successors at $u,v$ respectively. Let $d,e$ indicate the arcs $u\to v,v\to u$ and let $m,n$ count the remaining ordinary successors of $u,v$. The allowances are

```math
k=(m+a+d-1)/2,\qquad \ell=(n+b+e-1)/2.
```

For slot $i$ the loads on fixed successors satisfy

```math
0\le x_i\le a,\qquad\sum_i x_i=3a,\qquad
0\le y_i\le b,\qquad\sum_i y_i=3b.
```

For proposed root triples $P,Q$ require nonnegative residual capacities

```math
c_i=k-x_i-d[i\in Q] \quad(i\in P),\qquad
f_i=\ell-y_i-e[i\in P] \quad(i\in Q).
```

A target of $u$ alone can use at most one specified slot of $P$ by forbidding the other two. Charge that slot whether used or not. The analogous rule applies at $v$. A common target can be charged any $4-t$ slots from $P\cup Q$, with $t=|P\cap Q|$, by forbidding the other two. A charged shared slot uses one place at both roots.

Interchange roots to have $m\le n$. Pair off private targets on opposite sides and treat each such pair as a common target. Forbid the same two slots at both actual targets. This leaves $m$ common targets and $n-m$ private targets of $v$ for the calculation.

### Reducing the parameters

1. Whenever $n\ge m+2$, set aside two private targets of $v$ and reduce $\ell$ by one. Restoring the pair adds one place in each slot of $Q$. Permit a different slot at each restored target. Thus $n=m+p$ with $`p\in\{0,1\}`$ suffices.
2. Suppose $a\ge m+d+3$. If at least three $x_i$ vanish, use those three slots at $u$. Since $k\ge m+d$, the remaining vertices cannot overload them. Choose the three least loaded slots at $v$ counting $u$ as fixed if $e=1$. The capacity inequality of observation 2 with $f=b+e\gt0$ works even at reduced degree one.
3. Otherwise at least six $x_i$ are positive. Reduce $a$ by two and $k$ by one. Start the new loads at $\min(k,\max(0,x_i-1))$, using the old $k$. Their sum is at most $3(a-2)$, and $k\le a-2$. Increase entries as needed to reach sum $3(a-2)$, keeping each at most $a-2$. Slots with $x_i\ge k+1$ are unusable in the reduced instance. For the others, residual capacities can only increase on returning to the old loads. These are abstract loads, so we never change an exterior assignment.

Step 3 is under the same hypothesis $a\ge m+d+3$ as step 2. Repeat on either side until

```math
a\le m+d+1,\qquad b\le n+e+1.
```

### A sufficient test

For each slot $i\in P\cup Q$ let $s_i$ be the minimum of $m$ and the applicable residual capacities $c_i,f_i$. Put $S=\sum_i s_i$. It suffices that

* $S\ge(4-t)m$, and
* when $p=1$, either the inequality is strict or some $i\in Q$ has $f_i\gt s_i$.

Indeed, if there is an extra private target, reserve a spare place at $v$ if possible. Otherwise reducing a positive capacity on $Q$ by one loses at most one in $S$. A positive one exists in the strict case since only $3-t$ slots are outside $Q$. Trim the remaining counts to sum $(4-t)m$. For $m\gt0$ distribute all occurrences in one pass around a cyclic list of the $m$ common targets, with each slot's occurrences consecutive. No count exceeds $m$, so each target receives $4-t$ distinct permissions. For $m=0$ there is nothing to distribute.

## Controlling large parameters

Set

```math
A_i=k-d-x_i,\quad B_i=\ell-e-y_i,\quad
z_u=[a=m+2],\quad z_v=[b=n+2],\quad z=z_u+z_v.
```

The reductions imply $A_i\le m$, $B_i\le n$, $z_u\le d$ and $z_v\le e$. Seek four distinct slots for the roles below, all with nonnegative values.

| Role | Value at slot $i$ |
| --- | --- |
| Private to $P$ | $A_i+d-z_u$ |
| Private to $Q$ | $B_i+e-z_v$ |
| Shared, two roles | $\min(A_i,B_i)$ |

A sum at least $2m+p$ suffices by the preceding test with $t=2$. The private values are bounded by $m,n$ respectively. Only the private $Q$ value can exceed $m$, and if it does there is a spare place at $v$.

### At least four slots usable at both roots

Let $G$ consist of slots with $A_i,B_i\ge0$. Suppose $|G|\ge4$. Start with a fractional assignment of mass one per role, total mass one half per slot, temporarily allowing negative values. Put $`U=\{i:A_i\le B_i\}`$ and let $V$ be the other slots.

If $s=|U|\ge4$, put $q=1-2/s$. At each slot price $q/2$ mass at $A_i$ and $(1-q)/2$ at $B_i$, before the private bonuses.

* On $U$ use the $B_i$ mass for the private $Q$ role. It totals one.
* On $V$ use the $A_i$ mass for the private $P$ role. This uses $(8-s)q/2\le1$. Fill the role to one from the $A_i$ mass on $U$, possible since the total is $4q\ge1$.
* The remainder uses the smaller value at each slot. Split it equally between the shared roles.

If $|U|\lt4$, interchange the sides and let $q$ denote the resulting proportion priced at $A_i$. In both cases $1/4\le q\le3/4$. Move every negative assignment to spare capacity at slots in $G$, preserving its role. At most $(8-|G|)/2$ needs to move, and $|G|/2$ is available, so the value does not decrease.

There is an integral assignment at least as valuable. Fill unused capacity with four dummy roles of unit mass each and clear denominators. The resulting regular bipartite multigraph decomposes into perfect matchings by repeated use of Hall's theorem. One matching attains at least the average on the real roles.

Writing $H=d-e+p$, the value before moving any mass was

```math
\frac q2\sum_i A_i+\frac{1-q}2\sum_i B_i+d+e-z
=2m+p+\frac{qa+(1-q)b}{2}-2+(1-2q)H-z.
```

By integrality it suffices to exceed $2m+p-1$. Checking the two endpoints of the interval for $q$ gives the sufficient conditions

```math
3a+b\gt8+4H+8z,\qquad a+3b\gt8-4H+8z.
```

### Fewer than four such slots

Assume $|G|\le3$ and $m\ge4$. Put $`X=\{i:A_i\lt0\}`$ and $`Y=\{i:B_i\lt0\}`$. The parameter bounds, odd parity and $x_i\le a$ leave only these possibilities for $i\in X$.

| $d$ | $a$ | $k-d$ | Required $x_i$ |
| --- | --- | --- | --- |
| 0 | $m+1$ | $m$ | $m+1$ |
| 1 | $m$ | $m-1$ | $m$ |
| 1 | $m+2$ | $m$ | at least $m+1$ |

Thus $|X|\le3$ by the load sum, and likewise $|Y|\le3$. Their union has size at least five, so each has at least two members and one has three. Put $R_X=\sum_{i\notin X}x_i$ and similarly $R_Y$. The table gives $R_X\le3$ for three members and $R_X\le m+4$ for two. Each bound improves by at least three for the middle row. The same holds at $v$ with $n$ replacing $m$. Let $h=1$ if either side uses the middle row and zero otherwise.

Choose two shared slots from $G$, a private $P$ slot from $Y\setminus X$ and a private $Q$ slot from $X\setminus Y$. These values are nonnegative. The private values are at least $m-x_i$ and $n-y_i$ respectively, and a shared value is at least $m-h-x_i-y_i$.

If $|G|=2$, both bad sets have size three. The total value is at least $4m+p-2h-R_X-R_Y\ge4m+p-6$, enough. If $|G|=3$, choose uniformly within the indicated sets. Each difference set has at least two members, so each relevant load is charged with probability at most $2/3$. Since $R_X+R_Y\le m+p+7-3h$, the expected value is at least

```math
4m+p-2h-\tfrac23(R_X+R_Y)
\ge4m+p-\tfrac23(m+p+7)\ge2m+p,
```

where $m\ge4$ and $p\le1$ give the last inequality.

## Finite cases

If $m\ge3(\max(a,b)+2)+2$, take $P=Q$ to be any triple. The common capacities are at least $(m-\max(a,b)-2)/2$, giving total at least $m+1$. Otherwise we need only $m\le3$ or a failed endpoint inequality. A failed inequality implies $\max(a,b)\le29$ since $|H|\le2$, $z\le2$ and $a,b\ge1$. For $m\le3$ the parameter bounds already give this. Hence $m\lt95$.

The [C++17 checker](check_two_high.cpp) enumerates the remaining parameters and all eight pairs of loads up to simultaneous slot permutation. It checks **741 parameter choices and 30,037,011 load profiles**. For each it tries root triples and reserves the extra private target first when needed. It builds the cyclic distribution of the remaining permissions and checks the resulting loads directly. Exactly four profiles need the argument below. Run with assertions enabled.

```sh
g++ -O3 -std=c++17 check_two_high.cpp -o check_two_high
./check_two_high
```

### The four remaining profiles

Up to interchanging the roots, $m=n=4$, $d=0$, $e=1$, $a=1$, $b=2$. There are three slots $1,2,3$ with loads $(x_i,y_i)=(0,1)$ and a fourth slot 4 with loads $(1,0)$. Use $P=123$, $Q=124$. Residual capacities in those orders are $(2,2,2)$ and $(1,1,3)$. Undoing the fixed-load reductions only increases capacities.

Write $34$ for permission to use slots 3 and 4 within $1234$, forbidding the other two. Consider first the targets set aside in pairs.

* If $2r$ private targets of $u$ return, $r\ge1$, each capacity at $u$ increases by $r$. Use $34,34,14,23$ on the four common targets. The loads are $(1,1,3)$ on both sides, leaving at least $2r$ places at $u$.
* If instead $2r$ private targets of $v$ return, use $34,34,14,24$. The loads are $(1,1,2)$ at $u$ and $(1,1,4)$ at $v$. The increased capacities leave at least $3r-1\ge2r$ places at $v$.

These assignments also work for artificially paired targets. If no targets were set aside but some pair was artificial, use $34,34,14$ on the other three. For the last pair permit only 2 at the respective parents, forbidding the other two slots of each parent's triple.

Finally suppose the four targets are genuinely common and none were set aside. Choose a target $w$ of least directed distance to a root. Its designated path has no other target in its interior. We can make the triple at its successor meet $134$.

* At distance one the root already has slot 1.
* At distance two give the intermediate vertex a triple disjoint from the root, containing 4 for root $u$ or 3 for root $v$.
* At greater distance give the vertex two steps after $w$ a triple that also avoids 1, working backwards from the root. Its predecessor on this path can then receive a triple containing 1.

Now $w$ can avoid both its designated successor's triple and $134$, since their union has size at most five. It charges at most slot 2 of $1234$. Give the other targets permissions $34,34,14$. This respects all capacities. Completing the ordinary paths proves the extension and the theorem.
