# Rooted starts with at most four double colours touching the root

Research lemma for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155), 12 December 2026. This is a subproblem of the order-15 case of [Dawkins, Nappo, Tong and Zimbizi, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The [reduction](README.md) adjoins a root to a minimum proper colouring of the fifteen ordinary vertices.

**Lemma.** Fix any one-factorization of $K_{16}$ and prescribe any root $z$. At least thirty distinct choices of six ordinary vertices $S$ satisfy both conditions below.

1. Each colour has at most two edges inside $`\{z\}\cup S`$.
2. At most four colours have two such edges with one incident to $z$.

[Boruszewski's seven-point count](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k16/seven-count.md) guarantees at least 1,540 sets satisfying the first condition, including at least 875 using thirteen or more colours. Here we impose an additional restriction on **which** colours double. We do not impose a minimum number of colours.

Each set in the lemma has at least six unordered splits into two triples $A,B$ for which no colour closes any of $zA,zB,AB$, writing juxtaposition for union. Indeed $AB$ has size six, so closing it would require three pairs. Each colour in condition 2 spoils exactly one of the ten splits by the root test, and these spoiled splits may coincide.

The [endgame score](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/endgame) for a surviving split is $36+h+3j$. The lemma bounds $h$ by four. The quantity $j$ counts double colours whose four endpoints include two from each triple. Controlling $h$ alone does not give the score-39 criterion, and this lemma leaves open whether some split can be finished on the last nine vertices.

## Growing a uniform set

Choose six distinct ordinary vertices in uniform random order. At each step let $k$ be the number chosen. For each colour count the edges wholly among the $k$ vertices. A colour with $i$ such edges is in class $A_i$ if its partner of $z$ is outside the set, and in $B_i$ otherwise. Use the same symbols for class sizes. Record the profile

```math
x=(A_0,A_1,A_2,A_3,B_0,B_1,B_2).
```

These classes suffice since the chosen set has size at most six. The initial profile is $(15,0,0,0,0,0,0)$. At size six a profile qualifies exactly if $A_3=B_2=0$ and $B_1\le4$.

Write $x$ for a source profile and $y$ for its successor at size $k+1$. The move vector $m$ has eight coordinates in the following order.

- The first three count moves $A_i\to B_i$ for $i=0,1,2$ from the new edge to the root. Exactly one of these coordinates is one.
- The next three count moves $A_i\to A_{i+1}$ for $i=0,1,2$ from new ordinary edges.
- The last two count moves $B_i\to B_{i+1}$ for $i=0,1$ from new ordinary edges.

There are $k$ ordinary moves. All $k+1$ moves use distinct colours since the newly added edges share a vertex. In class $A_i$ the number of old ordinary vertices matched to unchosen ordinary vertices is $k-2i$, and in class $B_i$ it is $k-1-2i$. Classes with no such vertex cannot supply an ordinary move. The [checker](start.py) tries all choices subject to these restrictions and moves the indicated class counts **simultaneously**. It may allow additional paths, which can only lower the computed minimum.

## Centred costs in both directions

Define the following vector at the source, with the counts taken from $x$.

```math
U(x)=(A_0,A_1,A_2,\ kA_0,(k-2)A_1,(k-4)A_2,\ (k-1)B_0,(k-3)B_1).
```

Conditional on the chosen $k$-set the next point is uniform among $15-k$ vertices. For a root move each available colour has one possible new vertex. For an ordinary move each old vertex with an unchosen mate in that colour has one possible new vertex. Hence $\mathbb E[(15-k)m\mid x]=U(x)$.

At the target take the counts from $y$ and set

```math
D(y)=(B_0,B_1,B_2,\ 2A_1,4A_2,6A_3,\ 2B_1,4B_2).
```

Given the unordered set of size $k+1$, the last point is uniform in this set. For a root move in reverse it is the partner of the root, and for an ordinary move in reverse it is either endpoint of any internal ordinary edge in the relevant class. Thus $\mathbb E[(k+1)m\mid y]=D(y)$.

For any integer vectors $p(x)$ and $q(y)$ of length eight the step cost

```math
p(x)\cdot (U(x)-(15-k)m)+q(y)\cdot (D(y)-(k+1)m)
```

has expectation zero. The two terms use separate conditionings. No independence assumption between consecutive moves or between colours is used.

## Tracking two colours

In addition, give each unordered pair of colours a price at each step from size two through size five. A colour's label consists of its class at the source, with a suffix `z` for a root move, `+` for an ordinary move and no suffix otherwise. The profile and move vector therefore specify the complete multiset of fifteen labels. In [the pair table](start-pairs.txt), each row gives $k$, two labels and the price for that pair. Unused steps have price zero. Write $P$ for the sum over the 105 pairs at a step.

The expected total price over all steps for a fixed pair depends only on its alternating cycles. Indeed the union of the two perfect matchings is a disjoint union of even cycles of length at least four. Record the length of the cycle containing the root first, then the other lengths in nondecreasing order. This gives eleven possibilities. One can follow the root cycle starting along an edge of the first colour and do the same starting at an arbitrary point on each other cycle. This realizes the canonical pair used by the checker, up to a relabelling fixing the root.

For each such pair and each $k$ from two through five, the checker visits every $k$-set of ordinary vertices and each of its $15-k$ possible new vertices. It reads the two labels directly from the matching edges and divides the sum of their prices by $\binom{15}{k}(15-k)$. Summing these four rational means and taking the least over the eleven cycle types gives $4363/30030$. Hence the expectation of the sum of $P$ over the path is at least $105\cdot4363/30030$.

## The finite certificate

Use the [integer prices](start-prices.txt). Each row is a sign, the seven profile coordinates above, then eight integers in move order. A plus sign gives $p$ and a minus sign gives $q$. Missing rows are zero. These choices came from a linear program, but their validity only requires the following integer computation.

Use the centred step cost above minus $P$. Start with cost zero at the initial profile. At each step retain the least incoming cumulative cost at every successor. This retains the true minimum over the enumerated paths by induction, since each next step cost depends only on its source, target and move vector. At the end add $10^8$ for a qualifying profile and zero otherwise. Run from the repository root with standard Python 3.10 or later.

```sh
python3 research/wild-number-complete-graphs/start.py
```

The layer sizes are 1, 1, 1, 4, 14, 69 and 304. The respective transition counts are 1, 1, 6, 40, 515 and 5,638. The minimum including the final reward is 592,793. Taking expectations cancels the centred costs. Adding the lower bound for the pair prices back to the minimum yields

```math
10^8 \cdot \#\{\text{qualifying sets}\}
\ \ge\ \binom{15}{6}\left(592793 + 105\cdot\frac{4363}{30030}\right)
\ \gt\ 29\cdot10^8.
```

Integrality proves the lemma. No independent mathematical review or Lean verification was performed.
