# Exact clustered BEC from strongly frugal red pieces

**Status:** proved structural partial of the Bollobás–Eldridge–Catlin packing conjecture. Direct written audit only; no independent review, Lean certification, or priority claim.

## Statements

Let $s+2\le L\le3s$, let $R,B$ have $Ls$ vertices and let $\Delta(R)\le s$. Fix $0<\lambda\le1$. Suppose that the red vertex set has a partition into pieces whose sizes are between $\lambda L$ and $L$, with each vertex having at most $r$ red neighbors outside its own piece. Interiors are arbitrary and the sizes need not all be equal. Let $m\ge2$ be an integer with
```math
\frac{4r}{\lambda^2L}+
 \frac{2^m r}{\lambda^m L^{m-1}}\binom{r}{m-1}\le\frac1{16}.
```
Then $R$ has a proper equitable $L$-coloring with each class of size $s$ and at most $m$ neighbors of any one color at every vertex.

Consequently, suppose $B$ has any partition into $L$ clusters of order $s$ and actual external degree $d$. Its interiors, interface shapes and quotient can all be arbitrary if
```math
dm\le s/16.
```
In particular, if $r\le L^{1-\varepsilon}$ for any fixed $\varepsilon>0$, there is a constant $m$ and this allows **linear blue external degree with arbitrary interface shapes**. Red external degree can grow polynomially and its inter-piece quotient need not be sparse. If instead $r\le\lambda^2 L/128$, then for large $L$ one may take $m=\lceil 4\log L/\log\log L\rceil$. This gives arbitrary blue interface shapes for external degree of order $s\log\log s/\log s$, or linear blue external degree if the blue interfaces obey the [stated smoothness or bounded-heavy-quotient conditions](https://github.com/1337isnot1337/solved-conjectures/blob/f93cfc399fbdb59933f5db422c6776177c2a85b7/research/bec-bounded-dense-blue-zones.md). No blue reserve is needed in these cases. When $L=s+2$ and both actual maximum degrees are $s$, the degree product is exactly $Ls+1$.

## Strongly frugal coloring with prescribed pieces

List the red pieces in any order. Traverse the cyclic list of $L$ colors for all $Ls$ slots in this sequence of piece sizes. Give each piece the consecutive colors encountered in its segment of the traversal. No color occurs twice among a piece's slots since its size is at most $L$, and each color occurs in exactly $s$ slots overall because the total number of slots is $Ls$. Independently in each piece assign its palette to its vertices by a uniform bijection. Every color class has exactly $s$ vertices, and at most one neighbor of any vertex in its own piece can receive any fixed color. Let $F$ be the graph of red edges joining distinct pieces; its maximum degree is at most $r$.

Consider two kinds of bad events, omitting a purported event if its specified color is absent from the palette of any vertex it uses. For an edge of $F$ whose endpoints are in distinct pieces and for a color $c$, forbid assigning both endpoints color $c$. Such an event specifies two assignments and has probability at most $(\lambda L)^{-2}$. Edges within a piece are already proper. For any vertex $v$, forbid any specified list of $m$ of its neighbors in $F$ from distinct pieces receiving a common specified color. Such an event specifies $m$ assignments and has probability at most $(\lambda L)^{-m}$. If some color occurs at least $m$ times in $N_F(v)$, these occurrences must be in distinct pieces, so one of the latter events occurs.

Use [Lu–Székely's canonical lopsided dependency graph](https://doi.org/10.37236/981) for the product of the independent piece permutations. Its adjacency can be enlarged to join any events sharing a red vertex or a slot, where a slot specifies a **piece together with a color in its palette**. Put $x_E=(2/(\lambda L))^j$ for an event with $j$ assignments. For a fixed vertex, at most $rL$ proper-color events use it, since an incident edge and common color determine the event. For a fixed slot, at most $Lr$ proper-color events use it, by choosing the slot's vertex in its piece and then an incident edge. Thus each endpoint's sum of $x_E$ for proper events is at most $4r/(\lambda^2 L)$.

For a fixed vertex $u$, at most $r$ centers $v$ have $u\in N_F(v)$; there are $L$ choices of common color and at most $\binom{r}{m-1}$ choices of remaining neighbors. For a slot with a fixed piece and color, there are at most $L$ vertices in the piece and at most $r$ centers per vertex, with the same bound on the remaining choices. Including duplicate descriptions as separate events, or identifying them, can only give the same upper bound. Thus in either case the sum of $x_E$ for frugal events is at most
```math
\frac{2^m r}{\lambda^m L^{m-1}}\binom{r}{m-1}.
```
There are at most $2j$ endpoint contributions to the neighbors of an event with $j$ assignments. The displayed condition bounds their total $x_E$ by $j/8$. Every $x_E$ is at most $1/2$ for large $L$. Therefore the product of $(1-x_{E'})$ over the neighbors is at least $\exp(-j/4)\ge2^{-j}$, by $\log(1-x)\ge-2x$ on $[0,1/2]$. As $x_E\ge2^j\mathbb P(E)$, the asymmetric local lemma gives a piece coloring avoiding all events. Every red edge in a piece is already properly colored, and the events prohibit every monochromatic red edge between pieces. Each red vertex has at most one neighbor of any color within its piece and at most $m-1$ such neighbors outside, giving the stated bound.

## Transfer and parameter bounds

This exact palette has no red chromatic hypothesis or red degree slack. The red quotient on its pieces also need not have bounded degree; the condition is on individual vertices.

Pair the resulting red classes arbitrarily with the blue clusters and choose independent slot bijections. At a red vertex, for each other red class there are at most $m$ red neighbors, and the paired blue cluster has at most $sd$ external edges in total. At a blue slot, at most $d$ external blue neighbors are relevant and each corresponding red class pair has at most $sm$ edges. Thus the endpoint sums of canonical double-assignment probabilities are at most $md/s$. If $md\le s/16$, each event sees at most four such endpoint sums. Taking $x_E=2\mathbb P(E)$ gives the asymmetric local lemma as in the [palette bridge](https://github.com/1337isnot1337/solved-conjectures/blob/f8f59ed076e1ada6e9d2217a47477c16490838c1/research/bec-equitable-frugal-palette-bridge.md), so the graphs pack. With the smooth or bounded-heavy-quotient blue hypotheses, the new palette has $m=O(\log s)$ and in particular $m\le5s^{2/3}$, as required by the reserve-free core lift cited above.

The second term in the frugality condition is at most $(2r/\lambda)(2r/(\lambda L))^{m-1}/(m-1)!$. When $r\le L^{1-\varepsilon}$, taking any fixed $m>2/\varepsilon$ makes both terms tend to zero. When $r\le\lambda^2 L/128$, the first term is at most $1/32$; the factorial bound $(m-1)!\ge((m-1)/e)^{m-1}$ with the stated logarithmic $m$ makes the second term tend to zero. This establishes both parameter regimes.

## Audit and literature

The properness and frugality constraints are imposed simultaneously. Ordinary strong coloring controls the former but does not by itself give the latter. [Haxell](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/abs/on-the-strong-chromatic-number/943BC5E191E2E3ED8624880CA2962604) proves strong coloring at a better palette-to-degree ratio without a frugality claim; [Molloy–Reed and corrigendum](https://www.cs.toronto.edu/~molloy/2427-25/readings/aofc.pdf) give frugality without prescribing these local rainbow palettes and equitable class sizes together. The cyclic slot schedule, followed by independent piece permutations, gives exact sizes even for unequal pieces. For equal pieces of size $L$ the construction uses one occurrence of each color per piece. The $r$ in the piece theorem is **not** a bound on the actual red maximum degree. The relevant prior resolution review remains [Kim–Liu v1](https://arxiv.org/abs/2612.10346v1), [Lin–Yang v1](https://arxiv.org/abs/2612.05794v1), and the [Kun announcement and other source notes](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7649945044). The cited exact bounded-degree results do not use a bounded *external* degree in place of an actual degree cap. No priority claim.
