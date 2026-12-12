# One shared color in lists of size at most two

**Theorem.** On a finite simple graph let Bob move first. Each vertex has one or two available colors, with a color 0 available everywhere. If Alice wins, she still wins after adding any positive number of new colors to every list.

The original colors other than 0 can be different at every vertex. The graph and the number of colors are unbounded. The common color is crucial. The [bipartite examples](groups.md) with four old colors have two choices per vertex and give the opposite outcome without a common color.

This applies at any Bob turn of the ordinary [coloring game](README.md) by taking the graph on the remaining blanks and the lists still available there. In particular it applies if all but one of the old colors have appeared and every blank sees all but at most one of the colors already used. It does not require the graph before these moves to be bipartite.

## Constraints from the first two moves

Assume Alice wins the original game. Every Bob opening must admit a proper completion. Moreover if blanks remain, Alice has a reply after which **every** legal Bob move admits a proper completion. These follow by continuing the supposed winning strategy.

A vertex with only 0 is isolated, since otherwise Bob could block it immediately. Write the other lists as $`\{0,p(v)\}`$. Keep just the edges joining vertices with equal second colors. Call each nonsingleton connected component of this graph a block, and each remaining two-choice vertex a satellite. A satellite can always use its second color, since no neighbor has it.

Each block is an induced connected bipartite graph. Its two sides must take opposite colors in every completion, with a single play anywhere in the block determining the orientation. Write $p$ for its second color. Between different blocks an edge can only forbid joint use of 0 in the original game.

**Observation.** After an opening with 0, if a blank is forced to take 0 in every proper completion, its second color is still locally legal. Alice must either color that blank or rule out its second color by playing it on a neighbor in the same block. Otherwise Bob can play the second color next. Consequently such forced blanks cannot occur in two different blocks. If two or more occur in the same block, Alice must use its second color there.

It follows at once that a satellite can touch at most one block, and there only one side. Indeed an opening with 0 at the satellite would force the opposite side to 0 in each block it touches. Seeing both sides of one block would prevent any completion.

### Edges between blocks

Suppose $u,v$ are adjacent in different blocks. An opening $u=0$ forces 0 on the side of $u$ and on the side opposite $v$. By the observation $u$ is alone on its side. The same holds for $v$. Thus these two blocks are stars with centers $u,v$, allowing a single edge as a star. Neither center meets a third block, since it could open with 0 and force zeros in both other blocks. Nor can a center see both sides of any block.

If a leaf $l$ at $u$ has a neighbor $w$ other than $u$, then $w=0$ forces $u=0$, and hence every leaf at $v$ to be 0. So $w$ must itself be the only leaf at $v$. Applying the singleton-side conclusion to the edge $lw$ shows that $l$ is also the only leaf at $u$. Exchanging the roles of the two edges now excludes any additional neighbors of $u,v$ as well. This is an isolated four-cycle. In every other linked pair of stars all leaves have degree one. Only the centers can have satellite neighbors and no satellite can touch both.

### Blocks with at least two vertices on each side

Call these blocks large. They have no edges to other blocks.

1. **Parity.** For every nonempty collection of large blocks, the number of vertices outside their union is even. In the old game Bob can insist on playing outside as long as possible, using the second color at any satellite incident with the collection. Alice cannot be the first to play inside a block in the collection. Bob could then play the other color on a second vertex of the same side, making completion impossible. Nor can she first use 0 on an incident satellite. Bob could use the block's second color on the opposite side, which is forced to 0. Thus all the blocks stay untouched until Bob starts one. An odd exterior would leave Alice to start.
2. **Shape.** For each vertex $x$ of a large block there is a vertex $y$ on the opposite side such that $x$ sees all of that side except possibly $y$, and $y$ sees all of the first side except possibly $x$. To prove this, suppose the side $S$ of $x$ has at least three vertices. Bob opens with $x=0$. At least two other vertices are forced to 0. Alice must play $p$ at a vertex $y$ opposite $x$ adjacent to every other vertex of $S$. Every vertex opposite $x$ missed by $x$ would still allow 0 unless it is $y$ itself. This proves the assertion for $x$. In particular the missing edges form a matching if at least one side has size at least three, by applying this argument to every vertex of that side. With two on each side connectedness already gives that conclusion. For $`\lvert S\rvert=2`$, take the unique nonneighbor on the other side if there is one, and otherwise take a common neighbor of the two vertices, which exists by connectedness.

The shape is related to the [known restriction on a winning three-color opening's neighborhood](https://github.com/Okidoki9903/unsolved-science/pull/3692). The argument here also has to control satellite moves and the timing between blocks.

### Satellite contacts

When a side $S$ of any block has size at least three, each satellite meeting $S$ sees **all** of $S$. Otherwise Bob opens with 0 at a missed vertex of $S$. At least two other vertices of $S$ are forced to 0. Alice must use $p$ inside the block, leaving 0 legal at the satellite, so Bob can violate the forced orientation there.

Suppose a satellite $s$ touches a large block on side $S$, with opposite side $T$. The opening $s=0$ forces all of $T$ to 0, so Alice must play $p$ at some $x$ in $S$ adjacent to all of $T$. Every vertex of $S$ except possibly $x$ must see $s$, since otherwise it still allows 0. Every satellite meeting $T$ must also see $s$, since otherwise it can take 0 next. We will use all three properties of this reply.

## The strategy with more colors

Call 0 and the new colors common. There are at least two of them. Each block also has its second color. Call a blank protected if it has a legal choice available at no blank neighbor. That choice remains available until the blank is colored. A satellite is always protected by its second color. In particular a satellite played with that color affects no other vertex.

A block with no edge to another block stays fresh until a vertex of it is played or an incident satellite takes a common color. All its lists stay full until then. Alice leaves fresh large blocks alone, including avoiding common colors at their incident satellites. First consider Bob's first move affecting such a block.

- **A common color $c$ at $x$ in side $S$.** If $`\lvert S\rvert=2`$, play $c$ at the other vertex of $S$. All vertices opposite are protected by $p$. Otherwise take the opposite vertex $y$ supplied by the shape property and play $p$ there. The rest of $S$ are protected by $c$, since all other opposite vertices see $x$ and all satellites meeting $S$ see $x$. The rest of the opposite side are protected by $p$, since every remaining vertex of $S$ sees $y$ and no incident satellite has $p$.
- **The second color $p$ at $x$ in $S$.** Play a common color $c$ at the corresponding $y$ in $T$. The remaining vertices of $S$ are protected by $p$. If $`\lvert T\rvert\ge3`$, those of $T$ are protected by $c$ as above. Otherwise the one remaining vertex in $T$ still has at least two common choices. Mark it for attention.
- **A common color $c$ on a satellite $s$ touching $S$.** Use the vertex $x$ from the satellite contact argument and play $p$ there. Now $S$ apart from $x$ is protected by $p$, and $T$ by $c$. Indeed every other vertex of $S$ and every satellite touching $T$ saw $s$ take $c$.

Here are the remaining cases.

- In an unlinked star, fix a center, choosing either end for a single edge. On the first move affecting it, if the center is still blank, Alice takes it with a common color. At most one choice has been lost there. Alice can also start a fresh star this way. A center receiving a common color leaves all blank leaves protected by $p$. If Bob starts by playing $p$ at the center, Alice plays a common color at one leaf. With at least three leaves the satellite contact property protects all others by this color. With one or two leaves mark the at most one remaining leaf, which still has at least two common choices.
- In a linked pair of stars, apart from the isolated four-cycle, the only vertices needing attention are the centers. Each starts with at least three choices. If Bob colors one, take the other if still blank. If Bob colors a leaf or a satellite next to a blank center, take that center. A single such move affects only one center. Alice may take a center early on a free turn. A surviving blank center has lost at most one choice, from the other center, before the next Bob turn. Leaves have degree one. An isolated four-cycle needs no attention at all since its degrees are only two.

To finish the scheduling argument, a marked vertex keeps at least two choices until the next move at a neighbor. If Bob makes such a move, color the marked vertex immediately. These replies never compete. Within each resolved block there is at most one mark. Outside the block only a satellite touching that block can affect the mark, and it touches no other block. The same separation applies to all required first replies, treating a linked pair as one unit.

If Alice has no required reply and blanks remain, she can play outside all the still fresh large blocks. Indeed the number of moves so far is odd. If those blocks are nonempty as a collection, all moves were outside them, and their exterior has even size by the parity property. On a free turn she may use a satellite's second color, take a mark or a blank center before other vertices of its unit, or play in an already safe part. In particular she never needs to initiate a fresh large block. A vertex of degree less than its list size always has a legal choice. All other blanks are protected, fresh, or covered by the replies just given. This completes the strategy. $\square$

## Scope

This is a written partial result for [Zhu's question](https://github.com/1337isnot1337/solved-conjectures/issues/1567), checked by the author without independent review or Lean. The proof uses no computational premise. After a prescribed opening with three colors, vertices not adjacent to the opener still have three choices. The theorem does not handle that general position.
