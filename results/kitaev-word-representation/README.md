# Kitaev’s half-order question for word-representable graphs

**Lean status:** [complete for the half-order theorem](#lean-verification).

**[Half-order theorem](sharp.md).** Every word-representable graph on $`n\ge4`$ vertices satisfies

```math
 R(G)\le\lfloor n/2\rfloor.
```

For $`n=2m+1`$ this proves that the largest possible representation number is $`m`$. The witness is the complete bipartite graph on two parts of size $`m`$ with a perfect matching removed and one universal vertex added. The result makes no claim of uniqueness or of equality at every even order.

## Lean verification

[Formal Conjectures, `representation_number_gt_half`](https://github.com/google-deepmind/formal-conjectures/blob/056f89f594851aeec2851ae99654f0fc7237f683/FormalConjectures/Wikipedia/WordRepresentableGraph.lean#L103-L113), asks whether a graph on at least four vertices can require more copies. The answer here is **no**. That snapshot contains an unproved question. The proof below uses this project’s definitions and constructs a word with exactly $`\lfloor n/2\rfloor`$ copies of each letter.

[`KitaevTours.Represents.half_order`](../../lean/Conjectures/KitaevSharp.lean) takes any [representing word](../../lean/Conjectures/KitaevOrientation.lean) of a finite simple graph on at least four vertices. Each letter must occur, and two distinct letters must alternate exactly when their vertices are adjacent. They may occur different numbers of times. Lean proves the existence of a representing word with exactly ⌊n/2⌋ copies of every letter.

The [verification run](https://github.com/1337isnot1337/solved-conjectures/issues/1451#issuecomment-7877875353) rebuilt 77 modules, audited their declarations and replayed them with the pinned Lean kernel. The [author audit](AUDIT.md) records separate finite checks of the written proof. The odd-order maximum also uses the published lower bound for the crown graph with a universal vertex, cited in the [written proof](sharp.md). The Lean theorem covers the upper bound.

**Reading guide.** Start with the [full proof](sharp.md). The [ceiling argument](ceiling.md) removes groups of letters until either an order condition applies or a matching covers most of the rest. At odd orders the last copy matters. Reversing those removals preserves an odd cyclic list of letters whose cost is at most half its length rounded down, together with a matching. If a group cannot be restored directly, the proof omits a whole tree from the list. The [final matching argument](fractional.md#an-odd-tour-with-no-cheap-insertion) can then be used whenever the restoration reaches the entire graph.

## Earlier bounds

**Earlier bipartite result.** [Ke Wang, Theorem 1.3](https://zenodo.org/records/22083624/files/Wiki239_submit_v1.pdf#page=2) gives $`R(G)\le k`$ for a bipartite graph with parts $A,B$ when $`k\ge3`$, $`|A|\le2k`$ and $`\binom{|B|}{2}<2^{k-1}`$. This can give a stronger estimate in its range. The half-order theorem above applies without the bipartite hypothesis.

**The sharp bound holds for all three-colorable graphs.** For $`n\ge4`$ each such graph has a representing word with exactly $`\lfloor n/2\rfloor`$ copies per letter. The [proof](slots.md) uses three matchings to schedule delays and advances of letters in the color classes. The crown graphs with a universal vertex show sharpness at every odd order from five onwards.

**Two further sharp bounds.** For $`n\ge4`$, the same half-order bound holds for every [triangle-free word-representable graph](covers.md) and for every word-representable graph with [independent-set surplus at most two](forest.md). The former includes all cover graphs of finite posets. The latter includes every graph in the problem with a matching missing at most two vertices.

The earlier [linear estimate](paired-triangles.md) gave $`R(G)\le\lfloor(21n+23)/38\rfloor`$ for $`n\ge3`$. An additional estimate $`R(G)\le\lfloor(5n-1)/9\rfloor`$ applies for $`n\ge10`$. The arguments are written proofs with [finite checks and a self-audit](AUDIT.md). They have had no independent mathematical review.

## Primary statements

A word represents a graph if its alphabet is the vertex set and two distinct letters alternate after all the others are erased exactly when their vertices are adjacent. The representation number $`R(G)`$ is the smallest positive number of copies per letter in such a word with equal multiplicities. [Kitaev, Section 9](https://arxiv.org/pdf/1705.05924#page=35) asks whether more than half the order, rounded down, can be necessary. For $`n=2m+1`$ and $`m\ge2`$, a crown graph with an added universal vertex needs $`m`$. [Akgün, Gent, Kitaev and Zantema, Conjecture 7](https://cs.uwaterloo.ca/journals/JIS/VOL22/Kitaev/kitaev11.pdf#page=6) ask whether this is the maximum. This is [Conjecture 2 in the preprint](https://arxiv.org/abs/1808.01215). The odd bound also implies the even bound by adding an isolate.

## Development of the constructions

Think of the current counts of all the letters as a vector. Keeping counts on each edge within two prescribed consecutive differences forces alternation. For a missing edge we make the difference take two values at least two apart. A visit to a specially chosen count vector can give one of these values for many pairs at once.

1. [Count vectors and tours](tour.md) give a cost for each step. In particular the half-order bound holds for graphs with a Hamiltonian cycle.
2. [Two visits per letter](width.md) and [the assignment argument](assignment.md) give two complementary constructions. An inexpensive assignment helps one, while many sources help the other.
3. [Joining cycles](blocks.md) isolates the case of one cycle whose cost exceeds half its length. [The antichain construction](neighborhood.md) supplies the neighborhood adjustment used for shortened visits.
4. [Shortening one visit](half.md) gives the half-order theorem when the assignment cost is at least $`\lceil n/2\rceil`$. [Shortening two](pairs.md) gives the second general bound above.
5. [Triangle matching](triangles.md) and [the final count](rate.md) lower the coefficient from $`5/9`$ to $`41/74`$. Either there are many ways to join three cycles inexpensively, or a matching argument allows several visits to be shortened in the same word.
6. [Pairing the triangles](paired-triangles.md) lets one triangle supply the separator for another and gives the leading coefficient $`21/38`$.
7. [Omitting an independent set](last.md) gets within one copy of the target for three colors. [Matching the color lists](slots.md) removes the extra copy.

A separate [independent-set theorem](independent.md) bounds the number of copies by the size of a neighborhood, plus one and a tour cost on the remaining vertices, when the omitted vertices have pairwise intersecting neighborhoods. They may be comparable in the reachability order.

## The matching and order proofs

Write $`d=\max_X (|X|-|N(X)|)`$ over independent vertex sets. A matching leaving $`p`$ vertices uncovered implies $`d\le p`$, since each matched vertex of $`X`$ has a different partner outside $`X`$.

- [Perfect fractional matchings](fractional.md) give the case $`d=0`$. At odd orders an obstruction to inserting an edge forces a change of the cost matrix.
- [Opening a tour](open.md) lets us omit a set of vertices that can all be made sources. A [tree of alternating paths](tree.md) gives either such a set or an odd tour, proving $`d=1`$. The [two-tree proof](forest.md) handles $`d=2`$.
- At arbitrary surplus, a [condition on the reachability order](splice.md) rules out a shortest cycle of conflicting requests. A different [contraction argument](components.md) works if each component of the bipartite graph between a smallest maximizing set and its neighbors contributes one to the surplus.

The [ceiling proof](ceiling.md) iterates reductions by two, three or four until the order criterion applies or the remaining matching can be absorbed. The [cover-graph theorem](covers.md) uses a second assignment and the absence of triangles. Its hypotheses do not bound the chromatic number or require a matching.

## Reproduction and attribution

The [audit](AUDIT.md) records the original statements, preceding work, authorship, checks and limits. The [verification guide](../../docs/verification.md#kitaevs-half-order-question) gives the Python commands and the SciPy dependency for the cover-graph check.

If you use these results, please credit the authors named in the audit and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof you use](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/kitaev-word-representation), together with the original problem source. Where author context helps, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
