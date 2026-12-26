# No consecutive omissions along a path

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878), the general position spectrum conjecture. It uses the path orientation and the maximum-score characterization of [Chandran, Di Stefano, Erskine, Haritha, Thomas and Tuite, Lemma 4.9 and Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4).

For a finite simple graph $`G`$, let $`c(G)`$ be the largest order of an induced subgraph admitting a transitive orientation. Take $`c(\varnothing)=0`$. For an orientation $`D`$ let $`g(D)`$ denote the largest size of a set meeting each directed shortest path in at most two vertices. Such a set is in general position. The spectrum of $`G`$ is the set of $`g(D)`$ over all its orientations.

**Theorem.** If $`P`$ is any simple path of $`G`$, every pair of consecutive integers in

```math
[c(G-V(P))+1, c(G)]
```

contains the score of some orientation of $`G`$. In particular, the spectrum of every traceable graph of order at least two starts at two, ends at $`c(G)`$ and has no two consecutive omissions.

A path on one vertex increases $`c`$ by at most one when restored, so the displayed interval then has at most one integer. The assertion is also vacuous if the empty path is allowed. For a graph of order one the spectrum is the singleton $`\{1\}`$.

## Proof

Recall why the largest score of a graph is $`c(G)`$. A general position set induces a transitive orientation, since two consecutive arcs without the forward arc would form a shortest path. Conversely, orient an induced comparability subgraph transitively and direct all its boundary edges outward. No path can leave it and return, so its entire vertex set is in general position. These arguments also give the following two bounds. Any general position set meets an induced subgraph on $`B`$ in at most $`c(G[B])`$ vertices. If all edges across a cut point into $`B`$, every general position set of the orientation restricted to $`B`$ remains in general position.

Suppose that $`t`$ and $`t+1`$ in the claimed interval are both missing. Start with $`B=V(G)\setminus V(P)`$ and move vertices of $`P`$ into $`B`$ from the end. Each step increases $`c(G[B])`$ by zero or one, by heredity. Immediately before the first step reaching $`t`$, we have

```math
c(G[B])=t-1,\qquad c(G[B\cup\{x\}])=t,
```

where $`x`$ is the next vertex to move. Write $`A`$ for the remaining path before $`x`$.

Orient the path on $`A`$ forward and its chords backward. Direct every edge between $`A`$ and $`B\cup\{x\}`$ away from $`A`$. Orient $`B\cup\{x\}`$ to attain $`t`$. The full score is at least $`t`$ and at most $`t+2`$, since the path on $`A`$ is a geodesic. Indeed no arc in it advances more than one position, and no directed path can leave it and return. If $`A`$ is empty or has only one vertex, its contribution is at most its size. Thus the full score equals $`t+2`$. A maximizing set contains two vertices of $`A`$, the vertex $`x`$ and $`t-1`$ vertices of $`B`$. In particular $`A`$ has a last vertex $`p`$, adjacent to $`x`$.

Delete $`x`$. The other $`t+1`$ selected vertices remain in general position. For any two of them, no shortest path had $`x`$ as an internal vertex, so their distances stay unchanged and no new shortest path between them is created. Now reinsert $`x`$ as a source, leaving all other arcs unchanged. The resulting orientation $`D`$ still has score at least $`t+1`$, and at most $`t+2`$ by counting at most two vertices of $`A`$, at most $`t-1`$ of $`B`$ and possibly $`x`$. Hence $`g(D)=t+2`$. Take a maximum set $`S`$ of $`D`$, again containing two vertices of $`A`$, the source $`x`$ and $`t-1`$ vertices of $`B`$.

Reverse only $`x\to p`$, obtaining $`E`$. The path on $`A`$ followed by $`x`$ is now a geodesic, with all boundary arcs outward. Thus $`g(E)\le 2+c(G[B])=t+1`$.

For the lower bound, keep one of the two selected vertices of $`A`$ and all the selected vertices of $`B`$. This gives $`t`$ vertices. Suppose a shortest path of $`E`$ contains three of them and restrict it to the segment joining the first and last of the three. This segment must use $`p\to x`$. Otherwise it already existed in $`D`$ and was shortest there, since the source $`x`$ could not be internal on a shorter route in $`D`$. The segment starts in $`A`$, as no path from $`B`$ can return to the core. Its middle selected vertex and its last vertex $`z`$ therefore lie in $`B`$, both after $`x`$.

The subpath from $`x`$ to $`z`$ is also shortest in $`D`$. A shorter route avoiding $`x\to p`$ would still exist in $`E`$. A shorter route using $`x\to p`$ would start with that arc, so its tail from $`p`$ to $`z`$ would shortcut the segment $`p\to x\to\cdots\to z`$ in $`E`$. Thus a shortest path in $`D`$ contains $`x`$, the selected middle vertex and $`z`$, contradicting the choice of $`S`$. Consequently $`g(E)\ge t`$, a contradiction.

For a spanning path on at least two vertices, orienting that path forward and every chord backward gives score two because any pair is in general position. The argument leaves open the possibility of an isolated missing score.

## Why tracking only maxima on prefixes is insufficient

On the path $`0,1,2,3,4`$ add the edge $`1,3`$. The two leaves force the Hamilton order up to reversal, and reversal is an automorphism. Orient the prefix on $`k`$ vertices as a geodesic with every boundary edge outward and take the maximum score over orientations of the remaining vertices. For $`k=5,4,3,2,1`$ these maxima are $`2,2,4,4,5`$. At $`k=3`$, reversing the single remaining edge changes the score between three and four.

## Lean proof

[GPTraceable.lean](GPTraceable.lean) proves the path statement (`Track.path_no_consecutive`) and the spanning case with both endpoints (`Track.traceable_no_consecutive`). The [combined verification script](INTERVAL.md#lean-verification) checks both signatures, audits the axioms and replays the proofs. The example above is checked separately.

## Finite checks

Run `python3 -I -B check_path_moves.py` from this directory. The [checker](check_path_moves.py) reproduces the example and tests the moves on 42,754 initial orientations through order six and 248 further cases with a five-cycle. Of these, 7,843 reach the source change and 4,621 reach the reversal. All 29,548 tested choices of retained vertices stayed in general position. This is a finite check of the written proof.
