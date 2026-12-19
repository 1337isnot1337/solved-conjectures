# A complete graph criterion for the sail problem

Fix a positive integer $t$. Color the pairs of an $n$-element set with $t$ colors. Call a matching **admissible** if its edges have the same color and none of them lies in a triangle of that color whose vertices all belong to the matching. Equivalently, between any two distinct edges of the matching, the cross edges of their color form a matching as well. There can be two such cross edges.

Let $m_t(n)$ be the minimum number of admissible matchings that partition the edges of $K_n$, minimized over the colorings too. The matchings need not be perfect or of equal size.

**Theorem.** The following statements are equivalent.

1. For every fixed number of block colors, every sufficiently large Steiner triple system in every such coloring contains a monochromatic sail.
2. For each fixed $t$, the ratio $m_t(n)/n$ tends to infinity.

This is an equivalence for the question with a universal quantifier over the number of colors. The construction in the second direction can increase the number of colors. Neither statement is proved here.

## From a system to matchings

Color each pair by its unique block. For each point $z$ and color $c$ use one matching, consisting of the pairs $xy$ completing $z$ to a block of color $c$. For a partition of the pairs, assign each block's three pairs to their respective opposite points. Linearity gives a matching at each point in each color.

Suppose $xy$ lies in a triangle of color $c$ on the endpoints of this matching, with third vertex $p$. The matching gives $pz$ color $c$, so $p$ sees all three points of $xyz$ in color $c$. The three joining blocks are distinct by uniqueness of the block on a pair. They meet off the transversal only at $p$, again by uniqueness. We have a monochromatic sail. Hence a sail-free coloring gives $m_t(n)\le tn$.

## From matchings to a system

Suppose that $m_t(n)\le Cn$ for an unbounded set of orders, with $C$ a fixed positive integer. We may take these orders odd. When an order is even, remove one vertex, restricting every matching, and double $C$ once for the whole sequence. Admissibility survives restriction. In what follows use $C$ for the resulting constant.

Take $b=12(C+2)+3$ groups of $n$ vertices, indexed cyclically modulo $b$. Use the same witness in each group. The total order $N=bn$ is odd and divisible by three.

For each group $i$, inject its matchings into the vertices of the next $C$ groups. If a matching has image $z$, add the block $xyz$ for every one of its edges $xy$. Give these blocks the color $(i,c)$ where $c$ was the matching's color. Each group has enough vertices available for this assignment. Every within-group pair occurs once, and every cross pair occurs at most once. Indeed the cyclic orientation keeps the two possible directions disjoint, and a fixed helper vertex $z$ handles at most one matching for group $i$.

There is no monochromatic sail among the blocks of color $(i,c)$. A center outside group $i$ cannot see the transversal's helper in that color, since every such block has two points in group $i$. For a center $p$ in group $i$ and transversal $xyz$ with helper $z$, the spoke on $pz$ puts $p$ in the matching assigned to $z$. The other two spokes would make $pxy$ a triangle of color $c$ within its endpoints, against admissibility.

Delete the edges of these edge-disjoint triangles from $K_N$. The remaining graph has even degrees and edge count divisible by three, since these statements hold before deletion. Each vertex lost $n-1$ within-group edges, $n-1$ edges to helpers and at most $Cn$ edges while serving as a helper. Thus its remaining degree is at least
```math
 N-1-2(n-1)-Cn \ge (1-(C+2)/b)N \gt 0.9N.
```
For sufficiently large $n$, [Dukes and Horsley, Theorem 3](https://arxiv.org/pdf/1908.11076v2#page=2) gives a triangle decomposition. Its hypotheses hold with $\epsilon=0.048$.

Every new triangle uses three distinct groups. Give it a fresh color indexed by the unordered set of these groups. A transversal of such a color uses all three groups. A center seeing its points in that color would have to belong to one of the three groups, yet could not see the point in its own group. This excludes the last possible kind of monochromatic sail.

The result is a Steiner triple system using at most $bt+\binom b3$ colors, independently of $n$. This proves the converse by contraposition.

## Source and scope

The question is [Sárközy, Problem 1.3](https://real.mtak.hu/162638/1/98.pdf#page=2), following [Granath, Gyárfás, Hardee, Watson and Wu](https://users.renyi.hu/~gyarfas/Cikkek/182_jcd1.pdf). It is the exceptional configuration in the classification through four blocks in [Gyárfás and Sárközy, Theorem 1.9](https://arxiv.org/pdf/2011.13678). The [two-color theorem](../../results/steiner-triple-system-sail/PROOF.md) and [the random-host theorem](random-systems.md) leave the all-color, arbitrary-host quantifiers open.

The matching formulation removes all compatibility conditions between the three pairs of each block. The completion step needs only a linear bound on the total number of matchings, even along a subsequence. The stronger condition of induced matchings would rule out all cross edges of that color and would allow a direct application of the Ruzsa–Szemerédi theorem. The distinction matters here.

Written research reduction, 12 December 2026, [issue 852](https://github.com/1337isnot1337/solved-conjectures/issues/852). Cinna Davis and GPT-6.3 Astra. No Lean verification or independent review claimed.

## A slowly growing palette

There are arbitrarily large Steiner triple systems of order $N$ with a sail-free coloring using $O(\log\log N)$ colors. The matching construction is elementary. Put $P_0=1$, $a_1=64$, $P_1=64$, and for each $j\ge2$ take $a_j=P_{j-1}/2^j$ and $P_j=a_jP_{j-1}$. Indeed $\log_2 P_j=3\cdot 2^{j-1}+j+2$ by induction, so all the radices are integers.

Take all $P_k$ words with coordinate sizes $a_1,\ldots,a_k$. Color a pair by its first differing coordinate $j$. For each fixed prefix of length $j-1$ and unordered pair of distinct symbols at position $j$, the corresponding edges form a complete bipartite graph with $P_k/P_j$ vertices per side. Partition these edges by cyclic offsets of the two suffix indices into $P_k/P_j$ perfect matchings. For fixed symbols and offset, combine the matchings over all prefixes. Different prefixes have no edge of color $j$ between them, and within one prefix the two symbol classes induce a bipartite graph in color $j$. Thus these combined matchings are admissible.

For color $j$ the count is $\binom{a_j}{2} P_k/P_j$, at most $P_k a_j/(2P_{j-1})$. Summing gives fewer than $33P_k$ matchings. Delete one word for odd order and apply the construction above with $C=66$, so $b$ stays constant and the palette has size at most $bk+\binom b3$. The degree threshold for completion is independent of the number of colors. This proves the claim along the sequence $N=b(P_k-1)$.

## A bounded palette leaving sparse pairs

For any fixed positive integer $r$ there are arbitrarily large complete graphs of order $n$ in which $9r$ colors and at most $9rn$ admissible matchings cover all but at most $n^2/(2d^r)$ pairs, where $d$ is of order $\log n$. Here admissibility refers to the colored edges only.

Take vertices $(i_1,\ldots,i_r,x)$ with each index an integer from one through $d$ and $x$ in the vector space of dimension $d$ over the field of four elements. Thus $n=d^r4^d$. Let $B$ be the alternating form whose matrix in the standard basis has zeros on the diagonal and ones elsewhere. For a pair of vertices with different index words, take the first differing position $j$ and write $i,h$ for their respective indices there. With vector parts $x,y$ the polynomial
```math
 B(x+\lambda e_i,y+\lambda e_h)
```
has quadratic coefficient one. Of three fixed distinct field elements, choose the first $\lambda$ making this expression nonzero, with value $s$. Color the pair by $(j,\lambda,s)$.

For this color, put $f(v)=x+\lambda e_i$ for a vertex with vector part $x$ and index $i$ at $j$. Group edges by the coordinatewise sum modulo $d$ of their two index words and by $u=f(v)+f(w)$. Given one endpoint these data recover the other, so each group is a matching, and there are at most $n$ groups per color. Every endpoint $p$ in a group satisfies $B(f(p),u)=s$ by alternation and characteristic two. If it saw both ends of a matched edge in that color the same value would be $s+s=0$, a contradiction. The uncovered pairs lie inside the $d^r$ equal word classes, as claimed. The matching budget needed for those pairs is the unresolved step for this approach.
