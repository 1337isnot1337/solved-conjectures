# A fourth color can change the winner on a bipartite list position

[Zhu's question](README.md) starts with a common palette and an empty board. One possible transfer argument would follow an old winning strategy up to the moment Bob uses a new color. It would then defend from the resulting lists. The [forced-pair restriction](pairs.md) rules out some obstructions to this argument. Here is an infinite family without those pairs in the blank graph.

**Statement.** For every $k\ge 3$ there are bipartite graphs with initial lists from $k$ colors such that Alice wins with Bob starting, but Bob wins if one new color is added to every list. For $k=4$ every old list has size two. The new play is unrestricted in both games apart from the lists and the usual prohibition on equal colors at adjacent vertices.

The construction grew out of [Antamansid's seven-blank example](https://github.com/lefttosolve2/open-math-agents/issues/244564). Instead of one vertex seeing a whole four-cycle, different vertices restrict separate groups. No two distinct vertices of a bipartite graph have to agree in every proper three-coloring. Indeed a bipartition gives a two-coloring, and a single vertex can be recolored with the third color.

## Construction

Start with a complete bipartite graph with parts $X,Y$, where $X$ has at least two vertices. Partition $Y$ into $r\ge 2$ groups $Y_i$ of positive even size and an odd positive number $h$ of additional vertices. Add the following vertices and no further edges.

- A vertex $s$ adjacent to precisely $X$.
- One vertex $t_i$ for each group, adjacent to precisely $Y_i$.
- A set of $d\ge 0$ isolated vertices, chosen so that $r+d$ is odd.

The old lists on $X$ and $Y$ are $`\{0,1\}`$. Each added vertex has as its list all the remaining $k-2$ colors. Denote the new common color by $e$. The blank graph is bipartite since $s$ can be put on the side of $Y$ and every $t_i$ on the side of $X$.

The smallest parameters here are two vertices in $X$, two groups of two, $h=d=1$. They give eleven blanks. With three groups of two and $h=1$, one can take $d=0$, giving a connected example.

## Alice's defense with the old lists

The $1+r+d$ added vertices can each be colored without any effect on a neighbor. Their total is even. Alice pairs moves on these vertices until Bob opens the complete bipartite graph. She responds on the opposite side with the other color. Both sides are now forced consistently, so every remaining move is safe.

## Bob's attack with the new color

Bob plays $e$ at $s$. This leaves $X$ with just 0 and 1. The vertices of $Y$ still have all of $0,1,e$.

First suppose Alice uses 0 or 1 immediately. If she plays in $Y$, Bob gives another vertex of $Y$ the opposite color and blocks $X$. If she plays in $X$, Bob gives another vertex of $X$ the opposite color. All of $Y$ now need $e$. Alice's next move can touch at most one group, counting $t_i$ as part of its group. Bob uses $e$ at an untouched $t_j$ and blocks $Y_j$.

Otherwise call a move a delay if it uses $e$ in $Y$ or plays on an added vertex. Each such move is an actual legal assignment. No player is allowed to pass.

Count one unit for each untouched group together with its $t_i$, one for each additional vertex in $Y$, and one for each isolated vertex. The initial count after $s$ is $r+h+d$, which is even. The first delay in a group replaces its one unit by an even number of individual delays, as follows.

| First delay | Individual delays left in this group |
| --- | --- |
| Color $t_i$ with $e$ | None. No vertex in $Y_i$ can use $e$. |
| Color $t_i$ with an old color | All $`\lvert Y_i\rvert`$ vertices can take $e$. |
| Color a vertex of $Y_i$ with $e$ | The other $`\lvert Y_i\rvert-1`$ vertices can take $e$ and $t_i$ can use an old color. |

After the first delay in a group these individual delays do not interfere with each other or with other groups. Each can be taken exactly once while both players keep delaying. Every delay therefore changes the parity of the number of units.

On Alice's first delay she touches at most one group. Bob answers by using $e$ on an untouched $t_j$. At least two vertices of $Y_j$ must now use 0 or 1 and remain blank throughout the delays. Thereafter Bob answers each delay with any available delay. The count is even before Alice's turn, hence odd and positive whenever he needs such an answer. Since each delay colors a vertex, eventually Alice uses 0 or 1 in the complete bipartite graph.

If she plays in $Y$, another blank vertex there can receive the opposite color, blocking $X$. If she plays in $X$, another vertex there can receive the opposite color, blocking $Y_j$. This proves Bob's win.

## Scope

The lists can be realized by legal precoloring, even with a bipartite ambient graph. For each vertex and each missing old color, attach a private leaf precolored with that color. This does not show that the indicated position occurs under a winning strategy starting with every vertex blank. In particular, the construction gives no strategy to force the leaf colors or their order. The ordinary question remains open here. This is a written argument without independent review or formal verification.
