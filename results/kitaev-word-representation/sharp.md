# The half-order bound for word-representable graphs

**Theorem.** Let $`G`$ be a word-representable finite simple graph of order $`n\ge4`$. Then

```math
 R(G)\le\lfloor n/2\rfloor.
```

Here $`R(G)`$ is the least multiplicity of a uniform word representing $`G`$. Each vertex occurs that many times, and two letters alternate in their two-letter projection exactly when the vertices are adjacent.

In particular, for $`m\ge2`$ the maximum at order $`2m+1`$ is $`m`$. The matching lower bound is the crown graph with a universal vertex, by [Halldórsson, Kitaev and Pyatkin, Theorem 4](https://arxiv.org/pdf/1501.07108#page=10). Thus this gives an affirmative answer to [Akgün, Gent, Kitaev and Zantema, Conjecture 7](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf#page=6) and the upper bound in [Kitaev's question](https://arxiv.org/pdf/1705.05924#page=35). It makes no uniqueness assertion.

The [ceiling theorem](ceiling.md) proves the even case. Its reductions can end at odd order with one good odd tour and a collection of even tours. For a **matching** of graph edges in place of those even tours, the [odd-tour argument](fractional.md#an-odd-tour-with-no-cheap-insertion) gives the desired bound. The key here is to retain the origin of the even tours. We set aside certain groups of vertices and restore them in reverse order, always keeping one good odd tour and a matching. If a restoration fails, a neighborhood bound gives the theorem directly.

## Ingredients

We give the argument for odd $`n\ge5`$. The result for a disconnected graph follows by the ceiling theorem on each component of order at least four, since the component has at most $`n-1`$ vertices. Small components need at most two copies. Pad all words to $`(n-1)/2`$ copies by prefixing permutations in order of first occurrence, and concatenate. Two distinct components have nonalternating cross pairs because there are at least two copies.

We may also assume no leaf and no two nonadjacent vertices with the same neighborhood. Deleting one such vertex leaves an even-order word-representable graph. Use the even bound and pad as necessary to $`k=(n-1)/2`$. For a leaf at $`u`$, put one new copy immediately before the first $`u`$ and one immediately after each of its first $`k-1`$ occurrences. The first two new copies enclose only $`u`$. For a twin replace each occurrence of its partner by the two letters together, reversing the order after the first occurrence. Hence we now have a connected graph of minimum degree at least two, without such twins.

Fix a semi-transitive orientation, available by [Halldórsson, Kitaev and Pyatkin, Theorem 3](https://arxiv.org/pdf/1501.07108). Write $`u\prec v`$ for strict reachability. Use its [cost matrix](tour.md) $`c`$ on the entire graph. For distinct vertices the cost is zero for forward reachability, two for reverse reachability on a nonedge and one otherwise. The diagonal is zero. Costs satisfy the triangle inequality and

```math
 c(u,v)+c(v,u)=2-[uv\in E(G)]\qquad (u\ne v).
```

A tour is a cyclic list of at least two vertices without repetitions, paying also for the last step back to the first. An even tour is **balanced** if it costs at most half its length. An odd tour is **good** if it costs at most the floor of half its length. Edges are balanced two-vertex tours. The following facts will be used.

**1. Tours.** Any three disjoint good tours combine into one good tour by the [triple rule](fractional.md#combining-odd-tours). A good tour and a matching of the remaining vertices give the theorem by the [odd-tour argument](fractional.md#an-odd-tour-with-no-cheap-insertion). The latter can change the cost matrix and is applied only at the very end.

**2. Trees.** A [tree on independent vertices](tree.md#the-two-outcomes) has a distinct label for each tree edge, adjacent to both endpoints and outside the tree vertex set. Give the vertices integer potentials by

```math
 t_y-t_x=c(x,s)+c(s,y)-1
```

along each edge $`xy`$ labeled $`s`$. Thus $`t=-g`$ in the sign convention of the linked tree proof. The expanded path from $`x`$ to $`y`$ through $`j`$ labels costs $`j+t_y-t_x`$. Either some path of positive length closes to a good tour or the set is **admissible** with these potentials, meaning

```math
 c(x,y)=1+t_y-t_x\qquad(x\ne y).
 \tag{1}
```

Indeed the two closed costs in opposite directions sum to $`2j+2`$, and equality between them is exactly (1). One matches away from any chosen path by pairing each remaining vertex with the label of its first tree edge toward the path. A path can consist of a single vertex.

**3. Omission.** Suppose an admissible independent set $`A`$ has $`s=|N(A)|\ge2`$ and $`\sigma=|A|-s\ge1`$. If the vertices outside $`A\cup N(A)`$ are partitioned into balanced tours, good tours and at most $`\sigma`$ singletons, the [omission bound](components.md#the-partition-and-a-budget) gives $`R(G)\le\lfloor n/2\rfloor`$. For $`\sigma=0`$ and $`s\ge3`$, a partition into balanced tours and one good tour also suffices by the [first insertion fact](forest.md#two-insertion-facts), since the remaining order is then $`n-2s`$.

For clarity, the tree and omission arguments depend on (1) for the actual costs in use. We never replace costs by those obtained by computing reachability in a smaller graph.

## Recording the reductions

Use the [setup of the ceiling proof](ceiling.md#setup). Choose an independent set $`X_0`$ of maximum surplus, of smallest size among such sets. Write $`S_0=N(X_0)`$ and $`T_0=V(G)\setminus(X_0\cup S_0)`$. We have a matching of $`S_0`$ into $`X_0`$ and a partition of $`T_0`$ into graph edges and odd graph cycles. Use the cheaper orientation of each cycle, a good tour. During the reductions $`X`$ is the remaining subset of $`X_0`$, $`S=N(X)`$ has a matching into $`X`$, and $`d=|X|-|S|`$. All removed vertices can already be partitioned into balanced and good tours. Keep **additional** records as follows.

* Trimming tight sets removes matched edges. Retain those edges.
* If $`d\ge2`$ and $`X`$ contains an induced $`2+2`$ in the order, apply the [four-letter reduction](ceiling.md#four-letters).
  * A drop by three gives a good tour and matched edges by the reversed tree. Retain them.
  * A drop by four removes only four independent vertices $`K`$, cyclically ordered $`a,b,f,e`$ with precisely $`a\prec b`$ and $`f\prec e`$ among them. Keep this group for restoration. The cost-two tour covers it in the meantime.
  * A drop by two removes a nonadmissible set $`Y\subseteq X`$ and a set $`U\subseteq S`$ of $`|Y|-2`$ labels. Retain the two disjoint trees spanning $`Y`$ and using $`U`$ as labels for restoration. We have a partition of $`Y\cup U`$ into **balanced even tours** by the [two-tree case](ceiling.md#some-triple-cannot-be-exposed). In particular, if one path gave an odd tour, the spare root was inserted to make it even.
* Stop the four-letter reductions when $`d\le1`$ or there is no induced $`2+2`$. If $`d\ge3`$, the [last step of the ceiling proof](ceiling.md#finishing-at-even-order) gives $`s+1+\lceil t/2\rceil`$ copies with $`s=|S|`$ and $`t=n-2s-d`$. That construction itself has no parity hypothesis. Since $`d\ge3`$, this is at most $`\lfloor n/2\rfloor`$, and we are done.
* Otherwise trim any remaining tight sets. At $`d=0`$ keep the remaining matching. For $`d=1,2`$, if $`X`$ is admissible, use ingredient 3 with $`A=X`$. We have $`s\ge2`$ by minimum degree. If it is not, grow a tree or two trees using the matching, starting from the unmatched vertices, as in the [tree proof](tree.md#a-tree-with-one-edge-through-each-neighbor). The absence of tight sets guarantees every vertex is reached. For one tree nonadmissibility guarantees a successful path. Retain its good tour and the matching off it. For two trees keep $`X,S`$ as one final group for restoration, with the same balanced even partition as in the drop by two.

Unless we have already finished, the only groups awaiting restoration have even size. All other vertices are partitioned into graph edges and good odd tours. Since $`n`$ is odd there is an odd number of good tours. Combine them three at a time to leave one good tour $`C`$.

**Why the order matters.** At every removal the removed labels have no neighbors among the remaining independent letters. This holds for the tight-set trim and both reductions that remove labels. Every retained matching edge in $`X_0\cup S_0`$ uses one vertex on each side from the same removal or from the terminal matching. Thus, in **reverse** removal order, a letter in the group currently being restored or in a later removal has no neighbor in an earlier group awaiting restoration. It has no neighbor in $`T_0`$ either.

In particular, when growing from any such unmatched independent letter, each neighbor outside the designated tours is an available matched label in $`S_0`$, with partner in $`X_0`$ from the current or a later removal. Partner changes during restoration will always use a label and a letter both from the part being processed or already restored. At the next step both endpoints of every changed pair are therefore in later removals. This proves the same assertion inductively. Earlier groups can be left completely untouched, with their balanced even partitions ready in case ingredient 3 is needed.


## One unmatched letter

We record a way to finish a restoration. Suppose there are now two disjoint good tours $`C,Q`$ and one unmatched independent letter $`x`$ in the part being processed. All other available vertices are matched, with the neighbor property just proved. The earlier groups are still set aside.

Grow one tree from $`x`$. Whenever a tree vertex has a matched neighbor outside the tree and its labels, append that neighbor's mate, using the neighbor as label. We use only matching edges in $`S_0\times X_0`$. Indeed, each extension starts from a letter in the current group or a later removal. At termination all neighbors of the tree vertices $`A`$ lie among the tree labels $`B`$ or on $`C,Q`$.

If a path succeeds, we have a third good tour. Match off the path and apply the triple rule. If there is no such path, $`A`$ is admissible. Apply the [second insertion fact and its strengthening](forest.md#two-insertion-facts) to $`C,Q`$ and the tree. Either a good tour covers both tours and an expanded path, so again we can match off the path, or **at most one vertex in the union of the two tours has a neighbor in** $`A`$. Indeed, at most one per tour does, and at least one tour is an unattached triangle.

In the exceptional case we can finish the entire proof immediately.

* If there is no attachment, $`N(A)=B`$ and $`\sigma=1`$. Use ingredient 3 with both good tours, the remaining matching and the earlier balanced tours.
* If the only attachment is $`v`$, we have $`N(A)=B\cup\{v\}`$ and $`s=|A|`$. This is at least three. Minimum degree excludes one, and at two the two tree vertices would have identical neighborhoods. Delete $`v`$ from its tour, taking the direct step across the gap. By the triangle inequality this leaves a balanced even tour. Use ingredient 3 with $`\sigma=0`$, the other good tour, this even tour, the remaining matching and the earlier balanced tours.

Thus whenever this procedure is used, either the whole theorem follows or we have restored a single good tour and a matching on all available vertices.

## Restoring four exposed letters

Consider a group $`K`$ of four with its cyclic order $`a,b,f,e`$. Choose the first vertex $`s`$ after $`a`$ on a directed path from $`a`$ to $`b`$. The path is not a single edge, since $`X_0`$ is independent. We have $`s\in S_0`$ and

```math
 c(a,s)=c(s,b)=c(a,b)=0.
```

Since $`s`$ is a neighbor of $`a`$, it is available. If it lies on $`C`$ with incoming step $`u\to s`$, exchange the steps $`u\to s`$ and $`a\to b`$ for $`u\to b`$ and $`a\to s`$. This joins the two tours without extra cost since $`c(u,b)\le c(u,s)+c(s,b)`$. Adding four letters for at most two preserves goodness.

Otherwise $`s`$ is matched to an available independent letter $`x`$. Break this pair and insert $`s`$ between $`a,b`$. This gives a good tour $`Q`$ on five vertices of cost two. We have exactly the situation of one unmatched letter, so apply the preceding procedure.

## Restoring two trees

Begin with the two trees on $`Y`$ with labels $`U`$. Grow them by the same matching procedure, annexing an available matched label and its mate at each extension. Denote the resulting tree vertex sets by $`A_1,A_2`$ and their respective label sets by $`B_1,B_2`$. Every neighbor of $`A_1\cup A_2`$ belongs to $`B_1\cup B_2`$ or to $`C`$. The union $`A_1\cup A_2`$ is still nonadmissible since it contains $`Y`$. In this section $`Y`$ includes the possibility of the terminal two trees, where it denotes the final $`X`$.

If either tree has a successful path, take the resulting good tour as $`Q`$. Match off its path, and match the other tree toward any root, leaving just that letter unmatched. Apply the one-unmatched-letter procedure.

Suppose then that each tree is admissible. If a label $`s`$ in one tree is adjacent to a vertex $`z`$ in the other, the [edge switch](forest.md#the-two-trees) produces a successful path. In detail, call the ends of the edge labeled $`s`$ in the first tree $`a,b`$. Shift the second tree's potentials by a constant so

```math
 t_z-t_a=c(a,s)+c(s,z)-1.
```

The same holds with $`b`$ in place of $`a`$, by the edge equation and $`c(s,b)+c(b,s)=1`$. As the union is nonadmissible, there is a pair across the two trees violating (1). Remove the edge $`ab`$ and join the endpoint in the component containing the first member of this pair to $`z`$, still using $`s`$. The pair now lies in a single tree with unchanged potentials, and its path succeeds in one direction. Use the preceding procedure on the new two trees.

We are left with no such cross adjacency. If $`A_i`$ has no neighbor on $`C`$ for some $`i`$, its neighborhood is exactly $`B_i`$. Apply ingredient 3 with $`\sigma=1`$, leaving a singleton in the other tree by matching toward a root, and keeping $`C`$, the remaining matching and the earlier balanced tours.

### Inserting both paths into one tour

It remains that both trees have a neighbor on $`C`$. Write $`\ell=2p+1`$ for its length. Inserting any one letter into any tour costs at most one extra at a suitable step, since the mean increase is at most two minus the mean step cost, which is strictly less than two. Here and below a tour of distinct letters has positive cost, by the triangle inequality and positive opposite sums. If $`C`$ costs less than $`p`$, insert one vertex from each tree in succession and match off them. So assume the cost is $`p`$.

Use the two trees' potentials and put

```math
 \begin{aligned}
 \rho_i(u)&=\min_{x\in A_i}(c(u,x)-t_x),
 \\ \lambda_i(u)&=\min_{x\in A_i}(t_x+c(x,u)),
 \\ L_{ij}&=\min_{x\in A_i,\,y\in A_j}(t_x+c(x,y)-t_y)\qquad(i\ne j).
 \end{aligned}
```

For all cross pairs the expression minimized for $`L_{12}`$ and its reverse sum to two. The first expression cannot be constant, since a constant value $`h`$ would allow us to add $`h-1`$ to all potentials of the second tree to make (1) hold throughout the union. Hence its integer range has width at least one, and

```math
 L_{12}+L_{21}\le1.
 \tag{2}
```

For each step $`u\to v`$ of $`C`$ define

```math
 I_i(u,v)=\rho_i(u)+\lambda_i(v)-c(u,v).
```

This is the minimum, over expanded paths inserted in that step from tree $`i`$, of the increase in cost minus the number of labels used. Indeed the entrance and exit vertices independently attain the two minima, and we use their unique tree path. If $`I_i(u,v)\le0`$ anywhere, insert the corresponding path, say with $`k`$ labels, then insert any vertex of the other tree for at most one more. This adds $`2k+2`$ vertices for at most $`k+1`$ extra cost, and the unused parts can be matched off.

We may thus suppose every $`I_i(u,v)\ge1`$. For each $`u`$ on $`C`$ we have $`\rho_i(u)+\lambda_i(u)\le2`$ by testing the same tree vertex in the two minima. At a neighbor of $`A_i`$ the bound improves to one. Thus for each $`i`$

```math
 \sum_{u\to v\text{ on }C} I_i(u,v)\le2\ell-1-p.
```

At least $`p+1`$ of the $`\ell`$ steps have $`I_i=1`$. There is consequently a common step $`u\to v`$ with $`I_1=I_2=1`$.

Insert a path from tree $`i`$ followed by a path from tree $`j`$ in this same step. The least increase beyond the total number of path labels is

```math
 J_{ij}=\rho_i(u)+L_{ij}+\lambda_j(v)-c(u,v).
```

To realize it, take the entry to the first path from the first minimum, the exit from that path and entry to the next from the cross minimum, and the last exit from the last minimum. A coincident entry and exit within a tree simply gives a path with zero labels. By (2),

```math
 J_{12}+J_{21}=I_1(u,v)+I_2(u,v)+L_{12}+L_{21}\le3.
```

In some order the increase is therefore at most $`k+1`$ for $`k`$ labels and $`2k+2`$ new vertices. This gives the required good odd tour. Match off the two paths.

## Conclusion

Each restoration either proved the bound directly or returned one good odd tour and a graph matching, keeping the original costs throughout. After the last restoration these cover the graph. The odd-tour argument in ingredient 1 now gives $`R(G)\le(n-1)/2`$, completing the proof.

## Scope and checks

This is a proposed written resolution of [issue 1451](https://github.com/1337isnot1337/solved-conjectures/issues/1451). It uses the earlier lemmas linked above, all for the same problem. The odd-order assertion is [Conjecture 2 of the preprint](https://arxiv.org/abs/1808.01215) and Conjecture 7 of the journal article. The bipartite crown problem, independently treated by [Colbrook and Drysdale](https://arxiv.org/abs/2609.35842), has different hypotheses. The present proof gives an upper bound at each even order. It does not assert that this bound is attained at every even order. At orders two and three a noncomplete graph already requires at least two copies. The [Lean proof](README.md#lean-verification) verifies the upper bound. In the leaf case it places the later copies immediately before the third and subsequent occurrences of the neighbor. This preserves the alternating projection on those two letters and the initial witness against all other letters.

Run [check_sharp.py](check_sharp.py) with Python 3.12 and assertions enabled. This is a finite cross-check. The proof does not use any computer search.

* The fixed-seed examples start with independent letters with distinct neighborhoods, a saturation of the labels, and a remaining triangle or two pairs. The checker filters the forward orientations for semi-transitivity. The argument only needs these initial conditions, so it need not optimize the initial surplus in the examples. At a two-unit drop it can rematch the removed labels and pick a fresh spanning pair of trees. It checks the full partition and the matching after restorations.
* Separate examples start directly at the one-root and two-tree steps. For the two-tree calculation the checker enumerates the paths, compares actual costs with the formulas for the minima and tests both orders. In a family of 25 examples only one order fits on the chosen common step. For a small number of attachments the checker may choose the omission argument as soon as its hypotheses hold, even if a direct join is also possible.
* For each input it checks the final word for uniformity and tests alternation for **every** pair of letters. On homelab, 1,132 word checks passed. Of these, 624 finished by an odd tour with a matching, 241 by the group construction and 267 by omission. There were 198 inputs on which a second or subsequent group was reached, 66 edge switches, 337 four-letter restorations using an available pair and 103 using a vertex of the current tour. The counts refer to checks and operations, without claiming distinct isomorphism types.
