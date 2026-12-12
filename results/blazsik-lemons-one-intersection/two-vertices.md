# A two-vertex color class is impossible

Fix an even $k\ge 6$. Suppose that some finite hypergraph with edges of size at least two is a union of $k$ types and has no proper weak $k$-coloring. Here no two edges of one type meet in exactly one vertex.

**Theorem.** Take such a counterexample of minimum order and saturate each type as in the [one-hole argument](hole.md). In every proper coloring leaving just one vertex uncolored, every color is used at least three times. In particular the original counterexample has at least $3k+1$ vertices.

This strengthens the singleton exclusion in [the earlier note](hole.md). It is a necessary condition for a counterexample to [Blázsik and Lemons, Conjecture 3.1](https://arxiv.org/pdf/2406.12118v1#page=5). The full conjecture remains open here.

## Three tools

Saturation preserves failure of colorability and does not add vertices, so the saturated example is still a minimum-order counterexample. Every vertex can be the hole in a proper partial coloring by minimality. Call any such partial coloring a state.

1. At a hole, each color has blockers, meaning edges through the hole with all other vertices in that color. The types of the blockers are a permutation of the $k$ types indexed by colors. By the [exchange lemma](hole.md#the-exchange-lemma), for each color one can exchange the hole with at least one vertex of that color. Exactly the vertices common to all its blockers other than the hole can be used. Call them partners for that color. The blockers and partners depend only on the hole and that color class. The type of a move is unchanged when it is reversed. In particular a neighbor in the pair graph, the graph of two-element edges, is the **unique** partner of its color. Two neighbors of the hole cannot have the same color.
2. No $k$ positions induce a pair graph missing at most a matching, by the [projection theorem](projection.md) and minimality.
3. Every two-connected subgraph of the pair graph other than a cycle has at most $k$ vertices. We prove this next.

Put the hole in such a subgraph $B$. Sliding along its edges preserves propriety by tool 1. When $|B|\ge k+1$, the permutations realized with a fixed hole within $B$ are doubly transitive by [Wilson, Theorem 2, p. 89](https://dmf.unicatt.it/paolini/lincei/2019/wilson.pdf#page=4). The exceptional seven-vertex graph even has a triply transitive action. Thus if $|B|\ge k+1$, the tokens all have distinct colors, as otherwise we could bring two equal colors onto an edge away from the hole. Consequently $|B|=k+1$ and all $k$ colors occur.

Keep the exterior fixed. At a hole $x$ in $B$, for a color $j$ placed at $y$, a blocker must contain $y$, since $x$ can itself be given $j$ by sliding to a different hole and permuting. Its type depends only on $x,y,j$ and is symmetric in $x,y$. Form the square array with rows $y$ and columns $j$. Two occurrences of the same type cannot be in different rows and different columns, since double transitivity would realize both at once. Each type therefore occurs at most $k$ times, so each occurs exactly $k$ times, filling one row or one column. An actual pair from $x$ gives a constant row, so all rows are constant. The row labels now properly edge-color the complete graph on $k+1$ vertices in $k$ types, impossible since each matching has at most $k/2$ edges. This proves tool 3.

## Triples and changes of type

It suffices by the singleton exclusion and the insertion argument to rule out a state with a color $A$ used twice. Consider only moves from such a state, so the sizes of the color classes stay fixed. At each hole the blockers of $A$ contain either a pair or a triple. We first rule out a state with **no pair** blocking $A$.

In such a state the two positions of $A$ and the hole form a triple edge $E$ of some type $a$. The three positions have no pair among them by propriety and the absence of a pair blocker. Any of them can be the hole, with $A$ at the other two, since all edges inside these three positions are the triple itself. We call this a triple state, with all three choices of hole understood. For each other color $j$, write $B_j$ for its vertex set and $b_j(x)$ for its blocking type at $x\in E$. In a fixed row $x$, these $k-1$ entries are all the types other than $a$.

Take a move from $x\in E$ to a partner $y\in B_j$. The new set of color $j$ is $B_j-y+x$, where single letters in set differences and additions stand for singletons. The hole is now at $y$.

**Change of type.** Suppose we again have a triple state, on $E-x+y$, but its type $c$ differs from $a$. Call this move a switch. Then $xy$ is an actual pair. The other two rows $u$ of $E$ both have $b_j(u)=c$, with $y$ a partner at both rows. After the move the entry for $j$ at both positions is $a$. The inverse is a switch as well.

Indeed, write $b=b_j(x)$. At $y$ the two types for $A,j$ are $c,b$, so $a,b,c$ are distinct. At either common position $u$ of the two triples the other $k-2$ classes are unchanged. Thus the two available types there for $A,j$ are $a,c$, proving the stated exchange of entries. Every original blocker for $j$ at $u$ contains $y$, since otherwise it would persist after the change of type. Hence we can move from $u$ to $y$ in the original triple.

After this latter move the blocker for $A$ at $y$ has type $b$, since the new blocker for $j$ has type $c$ and the other $k-2$ classes at $y$ are the same as after the move from $x$. It has to use $x$, since otherwise the blocker would have been present with type $b$ after the move from $x$ too. It cannot use the third position of $E$ as well. At that third position the $k-2$ fixed classes already block all types except $a,c$, and their blockers would meet the proposed triple only there. Thus the blocker is the pair $xy$.

We use two consequences.

- In a column $j$ without a switch, any move from $x$ to $y$ resulting in a pair blocker $yu$ for $A$ forces the pair $yx$ too. In fact we can move from $u$ to $y$ along $uy$. The new blocker of $A$ must have type $b_j(x)$ by the same two-type comparison at $y$. The third position of $E$ cannot be paired to $y$, since $y$ would have had two neighbors of color $A$ after the move from $x$. A triple would change type, so the pair $yx$ is forced. Thus moves giving pairs in a column without a switch come in disjoint groups of two rows sharing one pair neighbor. **Each column without a switch has at least one move giving a triple of the original type** since there are three rows.
- If two moves yield triples of the original type, replacements at distinct rows must use the same new vertex. Otherwise the new triples meet exactly in the third old position. In particular if at least two different columns have such moves, every such move is at one fixed row.

**All switches at a triple state are at one row.** In one column a switch uses a pair whose outside endpoint is a partner at all three positions. No other row can have a pair into that column, since its partner would be unique and the new triple of the switch has no pair. Now suppose there are switches at $p,q$ in distinct columns $j,l$, to $y,z$ respectively. Write $r$ for the third position. After replacing $q$ by $z$, we may move from $r$ to $y$ since $B_j$ is unchanged. Thus $yz$ is not a pair, since $py$ is a pair and both $p,z$ would have color $A$ at the hole $y$. After first replacing $p$ by $y$, move from $q$ to $z$ along their pair. The positions $y,r,z$ now form a triple state since $zr$ and $zy$ are absent. With the hole at $r$, colors $j,l$ both block by type $a$ by the change-of-type rule applied to the two original switches separately. This is impossible.

## Counting the columns

Let $S$ be the columns with switches and $D$ those without. If $S$ is nonempty, let $p$ be the common switch row and write $`E=\{p,q,r\}`$. For $s\in S$ put $y_s$ for the partner in the switch. In particular $py_s$ is a pair, neither $qy_s$ nor $ry_s$ is a pair, and $y_s$ is a partner at both $q,r$.

### At least two columns without switches

Suppose $|D|\ge2$. The moves giving triples of the original type must all use a fixed row $x$. Thus in every column $l\in D$ the two other positions have a common pair neighbor $u_l\in B_l$. The vertices $u_l$ are distinct. If $S$ is empty, we obtain a complete bipartite pair subgraph with parts of sizes two and $k-1$, contrary to tool 3.

If $x=p$, choose two different columns $l,m\in D$. Put the hole at $q$ and go around the cycle $q,u_l,r,u_m,q$. Do this both before and after the switch in any column $s\in S$, starting in each case with the hole at $q$. After the cycle, the positions $u_l,u_m$ carry $A,l$ respectively and $r$ carries $m$. In both runs the other colors apart from $s$ and $m$ have the same blocking types at $q$, since $A,l$ are blocked by their actual pairs and the other classes are fixed. The type blocking $s$ changed from the new triple type to $a$. Yet color $m$ has exactly the same vertex set in both runs. This contradicts the bijection at $q$.

In the remaining case rename the positions so that $x=q$. Thus $p,r$ are paired to $u_l$ for every $l\in D$. A move from $q$ in that column replaces it by some $z_l\ne u_l$ and gives a triple of type $a$. Fix any $s\in S$. After replacing $q$ by $z_l$, we can move from $r$ to $y_s$ as before. Hence $z_l$ cannot be paired to $y_s$, since $p$ is paired to $y_s$.

Now start instead with the switch from $p$ to $y_s$. In the new triple the inverse switch is at $y_s$, so switches at $q$ and $r$ are impossible. For every $l\in D$ we can still move from $q$ to $z_l$. This gives a triple of the current type since $z_l$ is paired to neither $y_s$ nor $r$. Thus all moves preserving the triple type are at $q$, as there are at least two such columns. Moving from $r$ to $u_l$ must therefore give a pair blocker. Since $q$ has the distinct partner $z_l$, this forces the pair $y_su_l$. Varying $s,l$ produces a complete bipartite subgraph with parts
$`\{p,r\}\cup\{y_s:s\in S\}`$ and $`\{u_l:l\in D\}`$. Its order is $k+1$ and both parts have size at least two, contradicting tool 3.

### At most one column without a switch

Now $|D|\le1$. Set $`C=\{p\}\cup\{y_s:s\in S\}`$. Each $u\in C$ gives a triple state on $`\{u,q,r\}`$ obtained by the corresponding switch, or by doing nothing at $p$. Their types $a_u$ are all distinct, since $a_p=a$ and $a_{y_s}=b_s(q)$. In each such state there is a switch at $u$, using the inverse move when $u\ne p$.

For any different $v\in C$, both $q$ and $r$ have $v$ as a partner in the column now containing $v$. This follows from the original switches and their inverses, since every other column is unchanged. Also no $v\in C$ is paired to $q$ or $r$. If $uv$ is not a pair, moving from either $q$ or $r$ to $v$ therefore gives a triple of type $a_u$. There cannot be two such nonneighbors $v$ of $u$, since the two rows could then be replaced by distinct vertices in separate moves, contrary to the one-point intersection restriction. Thus $C$ is missing at most a matching. If $D$ is empty then $|C|=k$, contradicting tool 2.

It remains that $D$ consists of a single column $h$ and $|C|=k-1$. In all these states, $B_h$ is unchanged. At $q,r$ the entries for $h$ are equal, since in the original state their other entries coincide, including their triple type. Let $Y_q,Y_r$ be the nonempty sets of partners in $B_h$ at $q,r$ respectively, which are independent of $u$.

Suppose $y\in Y_q$ and $z\in Y_r$ are distinct. First, $C$ must be complete. Otherwise at a nonedge $uv$ we have seen two moves retaining type $a_u$ at rows $q,r$ in the column of $v$. No such move is possible in column $h$, so that column must have a switch at $u$. Its endpoint must be the only partner in that column at both $q,r$. Indeed, a different partner at either row could not be paired to $u$ or to the other row, since both have the switch endpoint as a partner. It would therefore give a triple without a switch, which was excluded. This contradicts $y\ne z$.

Furthermore, each $u\in C$ must be adjacent to $y$ or $z$. Otherwise the moves from $q$ to $y$ and from $r$ to $z$ would give triples of type $a_u$, an impossibility. Here $y$ cannot be paired to $r$ since $r$ has partner $z$, and likewise $z$ cannot be paired to $q$. If both $y,z$ have at least two neighbors in the complete graph on $C$, adjoining them gives a two-connected noncycle of order $k+1$, violating tool 3. If either has at most one neighbor there, the other is adjacent to all but at most one vertex of $C$, violating tool 2.

Finally $`Y_q=Y_r=\{y\}`$ for one vertex $y$. It is paired to neither $q$ nor $r$. If it is paired to $q$, moving from $r$ to $y$ gives the pair $yq$ blocking $A$ at $y$. The move in column $h$ must use a different type from that pair, contrary to equality of the entries at $q,r$. The case with $r$ paired is identical.

If $u$ is not adjacent to $y$, the moves from $q,r$ to $y$ retain type $a_u$. Every move from $u$ in column $h$ has to go to $y$ as well. Indeed a different partner cannot be paired to $q$ or $r$, so would give a triple. A switch would require that partner at both $q,r$, and retaining the type would give replacements of different rows by different vertices. Thus $`\{y,q,r\}`$ is a triple of type $a_u$, which can happen for at most one $u$ since the types are distinct. Such a vertex $u$ has no nonneighbor within $C$, since the moves retaining the type at $q,r$ in column $h$ preclude those moves in a second column. It follows that $`C\cup\{y\}`$ misses at most a matching on $k$ vertices, contrary to tool 2. This excludes triple states.

## When the two tokens move only along pairs

Every reachable state must now have a pair blocking $A$. Thus the two tokens of $A$ move only by sliding along pairs, and in every reachable state the hole has exactly one neighbor holding an $A$ token. Other colors can still make nonpair moves.

We first show that the hole and the two tokens can be confined to a union of two disjoint cliques $L,R$ with one token in each. We allow edges between the two cliques. Every other color must have a representative in this union. Its move into the hole would have to leave its former position as a neighbor of an $A$ token, and the union we construct consists of whole components.

We use the following elementary observation. In a connected pair graph with one marked token and one hole, if all slides are permitted and the hole always sees the token as a neighbor, the graph is complete. With hole $v$ and token $u$, every vertex reachable from $v$ avoiding $u$ must neighbor $u$. There are no other components after removing $u$, since after sliding the token onto $v$ we could enter such a component from $u$ and the hole would not neighbor $v$. Thus $u$ is universal. The same reasoning applies after placing the hole at any other vertex and sliding the token onto it.

If the two marked tokens lie in different connected components, every component in which the hole ever occurs is therefore a clique. There must be two such components, as a single one would contain the hole and all $k$ colors and violate tool 2. This gives the required $L,R$.

Suppose instead both tokens lie in the same connected component $K$. Every hole then lies in $K$, so $K$ contains the two marked tokens, the hole and representatives of the other $k-1$ colors. In particular $|K|\ge k+2$.

Take any maximal two-connected subgraph $B$ of order at least three. We can reach a state with hole in $B$ by sliding. Outside vertices have at most one neighbor in $B$, by maximality. As we slide within $B$, it cannot contain zero marked tokens, since then the two outside tokens could not neighbor every possible hole. If there are two inside and $B$ is not a cycle, Wilson's double transitivity contradicts propriety by placing them on an edge. For order four, even the alternating group on three letters is transitive on unordered pairs, which suffices. If there are two inside a cycle, walk the hole around the cycle repeatedly. This rotates all the colored tokens and every consecutive pair of them must contain exactly one marked token, since these pairs appear as neighbors of the hole. Thus the cycle has five vertices. If the cycle has an outside neighbor, moving the hole to its attachment and sliding in the outside token would leave the new hole with no marked neighbor. This contradicts $|K|\ge k+2$.

Hence $B$ contains exactly one marked token when the hole is inside it. The token can be put at any position and the hole at any other position in $B$. Indeed removing any one vertex of $B$ leaves it connected, so we can route the hole around the token, slide the token along any desired path and reposition the hole at the end. No exterior marked token can neighbor any position of $B$, since the interior one can also be made its neighbor. The observation about one marked token therefore makes $B$ a clique.

If no such block exists, $K$ is a tree. At a hole of degree at least three, two nonmarked neighbors would each have to be adjacent to the other marked token, by moving the hole to them in turn. This would give a four-cycle. Hence $K$ is a path. Sliding from end to end shows that the sequence of tokens begins and ends with a marked token and alternates marked and nonmarked, so there are only four vertices. This is impossible.

Now take one clique block $B$. Two clique blocks cannot meet at a vertex, since with the hole there each block would supply a marked neighbor. Every vertex outside $B$ adjacent to it must neighbor the exterior marked token. To see this, slide within $B$ to its attachment and then across the edge to that vertex. There cannot be two such outside vertices. If attached at different positions, the path via the exterior marked token extends the two-connected block. If attached at the same position, the resulting cycle lies in a second block sharing that position. There is thus a unique edge leaving $B$, since $K$ is larger than the clique $B$ by tool 2. Move the hole across it. The endpoint left inside $B$ is unmarked, and $K-B$ is connected. Sliding within $K-B$ and applying the one-token observation makes it a clique. This supplies $L,R$ in the last case too. Since both are cliques, further moves can never place both marked tokens in one of them.

## The two cliques cannot support the moves

Put the hole in $L$. Every color occurs in $L\cup R$, either once or twice, and a repeated color occurs once on each side. A color represented in the same clique as the hole can move only by its unique pair there. A color absent there must move from its single position in the opposite clique, since all holes stay in the union. Consequently the multiplicities and exterior colors stay fixed.

All arrangements of the tokens respecting these multiplicities are possible with the hole at a specified position $x\in L$. We can permute inside the clique with the hole by successive exchanges. To permute $R$, bring a single-occurrence color from $R$ into $x$, permute using the new hole and return that color to any desired position of $R$. To exchange two single-occurrence colors on opposite sides, return the other color instead and reposition the hole within $L$. There are single-occurrence colors on both sides, as shown by the counts below.

Write $d$ for the number of repeated colors, including $A$, and $m=k-|L|+1$ for the number of colors absent from $L$. Tool 2 gives $|L|,|R|\le k-1$. We have
```math
m\ge 2,\qquad |R|=m+d\ge m+1,\qquad
(k-d)-m=k-|R|\ge1.
```
The neighbors of $x$ within $L$ account for $|L|-1$ fixed types. For a single-occurrence color $j$ placed at $y\in R$, the blocking type at $x$ depends only on $j,y$ and the fixed exterior. Every choice of $m$ distinct single-occurrence colors placed at $m$ distinct positions of $R$ is possible. Their entries must always use the remaining $m$ types exactly once.

But any two entries can be compared by keeping $m-1$ other entries fixed. There are at least $m+1$ positions and at least $m+1$ single-occurrence colors, so these other entries can avoid both specified colors and both specified positions. The two entries must agree since the same one type is left for them. Constancy contradicts $m\ge2$, finishing the proof.

## Checks and scope

Run `python3 results/blazsik-lemons-one-intersection/check_two.py` with NetworkX 3.6.1 for [two finite checks](check_two.py). The local check fixes the three positive column entries up to a choice from three labels, allows an extra unused positive label at the new hole, and enumerates possible partner and pair sets. It checked 225 moves preserving the triple type, 144 moves to pair blockers and 18 switches. The graph check searches for two nonadjacent marked tokens and a hole that maintain the neighbor rule under all slides. Among the 994 connected unlabeled graphs of orders three through seven, seven admitted such a state. Only the five-cycle among those seven could not be partitioned into two cliques. These are checks of local necessities and small graphs. The proof above handles the general case.

The order bound leaves existence unresolved. The [odd-color question](https://github.com/1337isnot1337/solved-conjectures/issues/842#issuecomment-7647304657) behaves differently. This is a written argument with author checks only.
