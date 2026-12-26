# Full orientation spectra of traceable comparability graphs

For an orientation $`D`$ write $`g(D)`$ for the largest size of a vertex set in general position, meaning that every shortest directed path contains at most two of its vertices. The spectrum of a graph consists of these scores over all orientations. A transitive orientation has a forward shortcut for every two consecutive arcs. Graphs admitting such an orientation are called comparability graphs.

**Theorem.** Fix a Hamilton path of a finite simple graph $`G`$ of order $`n\ge2`$. Let $`2\le t\le n`$. If the last $`t`$ vertices induce a comparability graph, then $`t`$ is in the spectrum. In fact every score from two through $`t`$ occurs, since transitive orientability is hereditary.

Consequently every traceable comparability graph has spectrum $`[2,n]`$, including every traceable bipartite graph. The scores from two through $`\min(4,n)`$ occur for every traceable graph, without a comparability assumption.

This is a partial result for [#878](https://github.com/1337isnot1337/solved-conjectures/issues/878). We use the geodesic orientation and transitivity arguments of [Chandran et al., Lemma 4.9 and Theorem 4.4](https://arxiv.org/html/2604.15909v1#S4), and the [selected-vertex observation](README.md#remaining-obstacle).

## The cut and the sink move

For a suffix $`B`$ of the Hamilton path, let $`A`$ be the preceding vertices. Orient the path on $`A`$ forward, its chords backward and every edge across the cut from $`A`$ to $`B`$. The path on $`A`$ is geodesic since no arc advances more than one place and no path leaves $`A`$ and returns. Thus at most two vertices of $`A`$ may be selected, also when $`A`$ is empty or a singleton. Shortest paths within $`B`$ are unaffected by the rest of the graph. A transitive orientation of $`B`$ puts all of $`B`$ in general position. Conversely a general position set must induce a transitive orientation, since a directed two-edge path without a forward shortcut is geodesic.

If $`x`$ belongs to a maximum general position set $`S`$, making $`x`$ a sink drops the score by at most one. No shortest path between other vertices of $`S`$ used $`x`$, and every path between them after the change avoids $`x`$ and already existed. Thus $`S\setminus\{x\}`$ remains in general position. Moving $`x\in B`$ this way preserves the cut and the geodesic on $`A`$. In particular, **if $`t`$ is missing**, a score at least $`t+1`$ stays at least $`t+1`$ under any sequence of such moves, using a current maximum set at each step.

## Using a suffix of order $`t-1`$

For now take $`|B|=t-1`$, so $`A`$ is nonempty and the score is at most $`t+1`$. Fix $`a\in A`$. For $`b\in B`$ let $`f(b)`$ be the shortest length of a path from $`a`$ to $`b`$ that first enters $`B`$ at $`b`$, taking infinity if there is no such path. If $`B`$ has a transitive orientation along whose arcs $`f`$ is nonincreasing, then $`\{a\}\cup B`$ is in general position. Indeed a path from $`a`$ to $`b`$ first entering $`B`$ at a different vertex $`u`$ has $`f(u)<\infty`$ and length at least $`f(u)+1>f(b)`$.

**Clique suffix.** Suppose $`B`$ is complete. Take the first vertex of $`A`$ as $`a`$ and orient the clique by nonincreasing $`f`$, breaking ties arbitrarily. This gives score at least $`t`$. If some $`h\in B`$ has no neighbour in $`A`$ and the score exceeds $`t`$, every maximum set contains $`h`$. Make $`h`$ a sink. Every vertex of $`A`$ can reach $`h`$ by following the path into the clique and then going to $`h`$. Since every such route uses another clique vertex, no vertex of $`A`$ can be selected with the entire clique. The score is therefore exactly $`t`$.

Now suppose every vertex of $`B`$ has a neighbour in $`A`$. Extend the initial geodesic by the first vertex $`x`$ of $`B`$, using the same forward path and backward chord rule. Direct all boundary edges outward and keep the order on the remaining clique. The geodesic now bounds the score by $`2+(t-2)=t`$. For equality select $`a,x`$ and the remaining clique. The arcs from $`x`$ to the remaining clique are direct. From $`a`$ each remaining clique vertex $`b`$ still has an entry path of length $`f(b)\le |A|`$, while reaching $`x`$ already takes $`|A|`$ steps. Hence no shortest path from $`a`$ to $`b`$ goes through $`x`$ or, by the same ordering argument, another remaining clique vertex.

**Noncomplete suffix.** If an orientation of this cut has score at least $`t`$, then $`t`$ occurs. Indeed if $`t`$ were missing, every maximum set would use all of $`B`$ throughout the sink moves. Since $`B`$ is connected and not complete, it contains an induced three-vertex path. Make its middle vertex a sink, then make one endpoint a sink. The three vertices now lie on a two-edge geodesic, a contradiction.

In particular this applies when $`B`$ has a universal vertex $`v`$ whose deletion leaves disjoint cliques. If $`v`$ has a neighbour in $`A`$, choose such a neighbour as $`a`$ and make $`v`$ a sink within $`B`$, so $`f(v)=1`$. Otherwise choose any $`a`$ and make $`v`$ a source within $`B`$, so $`f(v)=\infty`$. Orient each remaining clique by nonincreasing $`f`$. This gives the required transitive orientation with $`f`$ nonincreasing. The cases $`t=2,3,4`$ are now complete, since every connected graph on at most three vertices is a clique or a three-vertex path.

## Ordering induced three-vertex paths

Here is a useful observation about a connected graph $`H`$ of order at least five. Suppose its induced three-vertex paths have no common vertex. Then there is a linear order of the vertices such that, with edges directed forward, the **directed** induced three-vertex paths still have no common vertex.

Write a triple for the vertex set of an induced three-vertex path. First there are two triples $`E,F`$ sharing at most one vertex. Otherwise choose distinct triples, necessarily of union size four. Take a vertex outside their union. It lies in a triple $`R`$, since a nonuniversal vertex starts a shortest path to a non-neighbour, and a universal vertex joins any two nonadjacent vertices. As $`R`$ must share two vertices with each of $`E,F`$, its two remaining vertices belong to both. Take one of them, $`w`$, and a triple $`D`$ omitting it. Each of $`E,F,R`$ must be contained in $`D\cup\{w\}`$, contradicting that their union has at least five vertices.

Two paths can be ordered so the middle vertex of each lies between its endpoints. For disjoint paths use their path orders. For intersecting paths first order their shared vertices and insert the private vertices, reversing a path as necessary to respect the shared order.

If $`E,F`$ are disjoint this suffices. If they meet at $`v`$, take a third triple $`R`$ omitting $`v`$. One of $`E,F`$ has a vertex belonging to neither of the other two triples, since otherwise $`E\cup F\subseteq R\cup\{v\}`$. Order the other two paths first, then insert this private vertex to direct its path too. The three directed paths have empty common intersection. All unused vertices may be inserted anywhere.

## Using the final $`t`$ vertices

Now let $`t\ge5`$ and let $`H`$ be the comparability graph induced by the final $`t`$ vertices. Use the cut above with $`B=V(H)`$. Begin with a transitive orientation of $`H`$. If $`t`$ is missing, the score is at least $`t+1`$, and at least $`t-1`$ vertices of $`H`$ are selected in every maximum set throughout the sink moves.

If no vertex meets every induced three-vertex path of $`H`$, take the order just constructed. Give edges of $`H`$ with earlier endpoint of rank $`i`$ weight $`(t+1)^{t-i}`$, with ranks starting at one. Among orientations of this cut scoring at least $`t+1`$, maximize the total weight of forward edges of $`H`$. A selected vertex of rank $`i`$ cannot send an arc to an earlier vertex. Making it a sink would gain at least $`(t+1)^{t-i+1}`$ and lose at most $`(t-1)(t+1)^{t-i}`$ while preserving the score threshold. Hence every edge between selected vertices of $`H`$ points forward. A single omitted vertex cannot meet all the directed induced path triples in that order. This contradicts general position.

It remains to consider a vertex $`v`$ meeting all induced three-vertex paths. Then $`H-v`$ is a disjoint union of cliques, since a shortest path between nonadjacent vertices of a connected component would supply such a triple. There are at most two cliques, since deleting $`v`$ from the given path in $`H`$ leaves at most two paths.

**One clique.** Let $`h`$ be the first vertex of $`H`$ on the Hamilton path and return to the suffix $`B=V(H)\setminus\{h\}`$ of order $`t-1`$. If $`B`$ induces a clique we are done. Otherwise $`h\ne v`$. Take $`a=h`$ and direct $`v`$ as a source in $`B`$. Order the clique $`B\setminus\{v\}`$ with non-neighbours of $`v`$ first and neighbours last. This is transitive, and $`f`$ is nonincreasing because every clique vertex is adjacent to $`h`$ and has value one. The noncomplete suffix argument applies.

**Two cliques.** If $`v`$ is universal in $`H`$, the suffix of order $`t-1`$ still contains $`v`$, since deletion of the first vertex leaves a connected graph. The universal-vertex case above applies. Otherwise name the cliques $`C,D`$ so that $`v`$ misses some $`c\in C`$. It has neighbours in both cliques by connectedness. Choose a neighbour $`w\in D`$. Use the cut with the whole of $`H`$, make $`v`$ a sink, and order each clique with neighbours of $`v`$ first. This is transitive.

If a maximum set contains a neighbour $`u`$ of $`v`$ in $`C`$, make $`u`$ a sink. The geodesic $`w\to v\to u`$ requires one omission, so $`c`$ must be selected. Make $`c`$ a sink. Now $`w\to v\to u\to c`$ is geodesic, since every route from $`D`$ to $`C`$ uses $`v`$ and $`v`$ misses $`c`$. Two omissions are necessary, a contradiction.

Otherwise $`v`$ has a unique neighbour $`u`$ in $`C`$, and a maximum set $`S`$ contains every vertex of $`H`$ except $`u`$. It therefore has exactly $`t+1`$ vertices. Reverse only $`u\to v`$. The same geodesic $`w\to v\to u\to c`$ now bounds the score by $`t`$, since $`u`$ points directly to every other vertex of $`C`$.

For equality, $`S\setminus\{v\}`$ stays in general position. Suppose a shortest path between two of its vertices contains a third one. It must use $`v\to u`$, since $`v`$ was a sink and a shorter old path to an endpoint other than $`v`$ could not have used $`u\to v`$. After $`u`$ it goes directly to its destination in $`C`$. As neither $`u`$ nor $`v`$ is selected, the internal selected vertex lies before $`v`$. The prefix ending at $`v`$ was also shortest in the old orientation. A shorter old route avoiding $`u\to v`$ would still be present. One using that arc would reach $`u`$ earlier and shorten the new path. Thus an old geodesic ending at the selected vertex $`v`$ contained three members of $`S`$, a contradiction. This proves the theorem.

Together with the [five-cycle argument](FIVE-CYCLE.md) this gives all scores through the smaller of five and the maximum in every traceable graph of order at least two. The five-cycle extension is a written proof. The [traceable bipartite case](BIPARTITE-TRACEABLE.md) has a separate Lean proof. The unrestricted interval conjecture remains open.

A bounded search of the original paper, [the survey](https://users.fmf.uni-lj.si/klavzar/preprints/amc_3625.pdf#page=56), the repository and recent papers on orientation spectra did not locate the general traceable comparability result. Clear1nsight used OpenAI Codex for the proofs and checkers, with separate Codex review.

## Lean verification

[GPComparability.lean](GPComparability.lean) proves the entire suffix theorem and the interval for traceable comparability graphs. It uses [first-entry distances and clique suffixes](GPSuffixScores.lean), the [ordering of induced paths](GPPathOrder.lean) and the [two-clique reversal](GPTwoCliques.lean). The theorem `Rank.traceable_through_four` applies to every graph with a Hamilton path. Run the [combined verification](INTERVAL.md#lean-verification).

## Finite checks

Run [the regression](check_comparability.py) with Python 3.10 or later from the repository root.

```sh
python3 -I -B research/general-position-spectrum-interval/check_comparability.py
```

The checker finds a suitable order for every connected labelled graph on five or six vertices with no vertex meeting all induced three-vertex paths, respectively 377 and 23,652 graphs. It checks 4,865 clique suffix cases with one to three preceding path vertices and one to four clique vertices, including 389 sink moves and 3,284 geodesic extensions. It also tests 1,536 seven-vertex configurations for the final reversal. In 115 of them all vertices except $`u`$ are in general position initially. In each case dropping $`v`$ and reversing the arc gives the claimed set of five, and no six vertices are in general position.
