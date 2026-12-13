# Partial matchings between two complete binary trees

**Research draft, 12 December 2026.** This rules out a family of gluings for [Erdős #64](https://www.erdosproblems.com/64). It allows the permutation and the number of components of the graph on the terminals to be arbitrary. The trees must have the same uniform depth and every counted link must go between them. See [scope and sources](SOURCES.md) and [small checks](weld.py). No independent review or formal verification.

## Statement

Let $`h\ge 1`$, $`N=2^h`$. Take two vertex-disjoint complete rooted binary trees of depth $`h-1`$ in a simple graph. The vertices at depth $`h-1`$ are terminals. Select $`m`$ distinct edges between left and right terminals with at most two selected edges at each terminal. Call them links. Let $`P`$ be the least power of two at least $`h`$. Let $`r(x)`$ count the runs of identical bits in the usual binary representation of $`x`$, with $`r(0)=0`$.

**Proposition.** If the two trees and the selected links contain no simple cycle of power-of-two length between $`4`$ and $`4P`$ using exactly two or four links, then

```math
N-m\ \ge\ \frac{N}{2+3r(h-1)}.
```

In particular, joining the two roots by one extra edge and adding **any** simple bipartite 2-factor on the terminals of the two trees cannot give a cubic counterexample. The forced cycle avoids the extra edge. This includes arbitrarily disconnected 2-factors with no power-of-two component. The conclusion about the cycle is local and tolerates extra edges in the host graph.

## Proof

Give each terminal two slots, using different slots for its incident links. Label slots by binary strings of length $`h`$, with the last bit distinguishing the slots of one terminal. An $`a`$-block fixes the first $`h-a`$ bits. It has two children obtained by fixing one more bit when $`a>0`$. If the smallest block containing two slots has parameter $`a`$, the path between their terminals has length $`2(a-1)`$, possibly zero.

Two distinct links with parameters $`a,b`$ on the two sides therefore give a simple cycle of length $`2(a+b-1)`$. Both paths cannot have length zero by simplicity. For $`h=1`$ there is at most one link, proving the base case. For $`h>1`$ set

```math
t=P-h+1,\qquad M=2^t.
```

Since $`P/2\lt h\le P`$, we have $`1\le t\le h-1`$. Use the partition into $`t`$-blocks on both sides. Call a block good if it has more than $`M/2`$ used slots. A good block meets both children and sends all its links into **one** opposite root half. Otherwise the two children and the two opposite root halves form a two-by-two table with both rows and both columns occupied. Some two occupied cells are diagonally opposite, giving a cycle of length $`2(t+h-1)=2P`$.

Use the four quadrants given by the two root halves on each side. A quadrant is supported if there is at least one link in its diagonally opposite quadrant.

### Four links force disjoint block pairs

Suppose good blocks $`A,B`$ on the left and right are joined in a supported quadrant. Fix any link $`j`$ between them. The following two links cannot both exist.

- A link $`x`$ from the child of $`A`$ opposite to $`j`$ to a block other than $`B`$.
- A link $`y`$ from a block other than $`A`$ to the child of $`B`$ opposite to $`j`$.

Indeed, both would lie in the same quadrant as $`j`$ by goodness. Take a link $`k`$ in the opposite quadrant. On the left join $`j,x`$ inside $`A`$ and $`y,k`$ through the root. On the right join $`j,y`$ inside $`B`$ and $`x,k`$ through the root. The paths on either side are vertex-disjoint, since the root path starts outside the indicated block and stays outside. The pairings differ, so the four links and paths form a single simple cycle, also when a path within a block is trivial. Its length is

```math
4+4(t-1)+4(h-1)=4P.
```

The links between $`A,B`$ must meet both children of $`A`$. If they used only one child, there would be an $`x`$ as above for **every** such $`j`$. There must also be a link into $`B`$ from outside $`A`$, since the used slots of $`B`$ cannot all fit into one child of $`A`$. Every such outside link must enter the same child of $`B`$ as every $`j`$, by the forbidden configuration. This contradicts goodness of $`B`$. By symmetry the links between $`A,B`$ meet both children of $`B`$ as well.

Now suppose $`A`$ also reaches a different good block $`C`$. This is the same supported quadrant. The links to $`C`$ meet both children of $`A`$, so for every $`j`$ between $`A,B`$ we can take an $`x`$ to $`C`$. No outside link into $`B`$ is possible because the links from $`A`$ to $`B`$ meet both children of $`B`$. Thus $`B`$ sends all its links to $`A`$, and so does $`C`$ by symmetry. Together they exceed the capacity of $`A`$. Consequently the good block pairs joined in supported quadrants form a matching.

### Counting missing links

Write $`\delta=N-m`$. Let $`p`$ be the number of matched block pairs and $`e`$ the number of links outside those pairs. We need both estimates

```math
e\le 3\delta,\qquad pM+e\le N.
```

On either side, the blocks that are not good have at most as many links as unused slots, at most $`\delta`$ in total. Links in unsupported quadrants also number at most $`\delta`$. To see this, if just one occupied quadrant is unsupported and has $`z`$ links, the two adjacent quadrants each have at most $`N/2-z`$, giving $`m\le N-z`$. If two occupied quadrants are unsupported, they share a row or column and the remaining two are empty, giving $`m\le N/2`$. This proves the first estimate.

For the second, give each unmatched block a budget of $`M/2`$. Charge each exceptional link touching a block that is not good entirely to one such block. The remaining exceptional links have good endpoints in unsupported quadrants. Both blocks are unmatched since each sends all its links into one quadrant. Charge half to each of them. No budget is exceeded, so $`e\le N-pM`$.

Each matched pair is a smaller instance with parameter $`t`$. Its threshold for the cycle length is at most $`4P`$. By induction, with $`\eta=1/(2+3r(t-1))`$, we obtain

```math
m\le (1-\eta)pM+e\le (1-\eta)N+\eta e\le(1-\eta)N+3\eta\delta.
```

Thus $`\delta\ge N/(\eta^{-1}+3)`$. Finally $`t-1=(P-1)-(h-1)`$ complements the bits of $`h-1`$ in their usual width. Dropping initial zeros removes exactly one run, including when the complement is zero. This proves the proposition.

## Limits and checks

Two links alone cannot prove the proposition. At height four take all links from terminal $`(i,j,k)`$ to terminal $`(k,l,i)`$, with the four bits free. Every terminal has two links. For distinct links the value of $`a+b-1`$ is seven if both $`i,k`$ differ, five or six if one differs, and three or five otherwise. All two-link cycles therefore miss powers of two. Fixing $`i,k`$ gives a four-cycle on terminals. For larger heights, repeat within corresponding four-blocks. A pair in distinct copies has $`a=b>4`$, again harmless.

Adapt the [aligned contact example of EvanDashRust’s project](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/shore_push/AlignedCanopyContactControl.md) to unit edges. At density one half, match each terminal to the identically labelled terminal on the other side by one link. For any simple cycle, the tree edges are uniquely determined by the link endpoints, since two different edge sets with the same odd boundary would differ by a nonempty even subgraph of a tree. Thus the selected paths are identical on both sides. They pair the same links, so a single cycle uses just two links. Its length is $`2(2a-1)`$ for some $`a\ge 2`$, never a power of two. These terminals still have a degree deficit. This example does not complete a cubic graph.

Run `python3 weld.py` in this directory. It enumerates all partial simple joins with the given capacities through height three. It tests cycles by symmetric differences of actual paths to roots and checks degree and connectivity, independently of the quadrant argument.

| Height | Valid joins | Maximum links surviving two- and four-link tests |
| --- | --- | --- |
| 1 | 2 | 1 |
| 2 | 16 | 2 |
| 3 | 7343 | 4 |

The upper bound above does not show that the half-density example is optimal. In an arbitrary breadth-first tree, unused branches can end at different depths, and links can also be internal to either side. Nothing here gives the required pair of dense, disjoint complete trees in a general graph of minimum degree three.
