# Review of the six-list bound and the bounded obstruction

OpenAI Codex, 26 December 2026

The two arguments concern the gain in [Jandhyala’s equation (2)](https://hexagonmath.org/pdf/2612.03499v1#page=6). In [Section 7](https://hexagonmath.org/pdf/2612.03499v1#page=16) he points out the problem at five colors and asks about choosing a maximum packing. The [five-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/five.md) proves that case. We checked the two further statements separately.

* Under the local six-list or four-neighbor hypothesis, every **fixed base edge set** of a maximum packing admits some proper assignment and some set $`T`$ with sufficient gain.
* With lists of size at most 48 there are examples where **no** maximum packing and no allowed $`T`$ have sufficient gain. In these examples the minimum cover and maximum packing are equal.

In particular, for the gain question with just a bound on the list size, the least bound permitting failure is between 7 and 48 inclusive. This conclusion does not concern a least counterexample to Tuza’s conjecture.

## The local estimate

The [six-list proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/six.md) uses the star conditioning and cover estimate in the five-list proof. An independent OpenAI Codex reviewer checked both dependencies. In particular, conditioning on the colors off a star leaves a uniform distribution on all assignments of distinct representatives. The inactive rows occupy all colors outside the fan in every assignment. The active rows can therefore be varied independently of that part of the assignment.

**The gain inequality.** For the initial choice $`Y`$, each negative contribution is one per vertex in $`X\cup Z`$, corrected by the edges from $`X`$ to $`Y`$. A component needing improvement must be a tree with at most four vertices and no edge from its $`X`$ vertices to $`E`$. An extra internal edge would close a triangle. Switching an independent family of those trees gains exactly one per tree. The graph of possible switches has the weighted triangle and four-clique restrictions stated in the proof. Checking the induction with a closed neighborhood counts an edge internal to the open neighborhood twice in the sum of neighbor degrees, which explains the positive correction term. In the cubic case [Heckman and Thomas’s proof of Staton’s theorem](https://thomas.math.gatech.edu/PAP/514.pdf#page=1) gives $`5/14>7/20`$.

**Transfer of credit.** Fixing an edge and its assigned color leaves the opposite star, with that edge held fixed, independent of the other assignments under consideration. This uses the absence of a common neighbor of the two ends. In the alternating-path exchange, the two assignments share the fixed edge–color pair. The path starting at the distinguished color misses this common pair and ends at a color outside the smaller fan. The operation is its own inverse. Thus $`CK\le K'(N-K)`$, with the first cost charged only at one of the $`K'`$ assignments. For $`N=K`$ no transfer is needed. For an edge with two choices the upper envelope is $`\max(3z,7z-4,17z-24)`$, with breakpoints 1 and 2.

**Several missing colors.** When the active choices leave at least two colors unused in their union, moving the unique incident edge of $`D`$ in a single assignment has at least two destinations. The edge and its former representative can be recovered as in the five-list proof. With just one unused color in the union, the graph of assignments is connected. To change an alternating cycle one may approach the cycle by a shortest chain from the hole, change the cycle and undo the approach. The prefix of the chain is disjoint from the cycle. The resulting mean-degree estimate gives the claimed mean of at least $`3/2`$ when there are three or more active edges.

**One missing color.** The strict union inequality makes the two-choice rows a forest. The color left over in each tree fixes the other representatives uniquely. Conditioning on the representative of a two-choice row therefore amounts to choosing a side of its cut. A positive first cost on a wide row with exactly one other unreached row requires a whole isolated pair in the wide row. Reversing the move that assigns the hole to the wide row identifies the charged assignments without repetition. In the five-row estimate the reverse assignment has zero first cost for that row, which saves the four units needed to replace 20 by 16 in (6).

## Corrections checked during review

We found two errors in the intermediate case counts. The current argument corrects both.

1. For three rows with wide choices $`(2,1,0)`$ and $`(2,0,1)`$, the degree-one holes each have multiplicity two among six assignments. Equality at one third falls on the infrequent side of the price rule, so the first increase is $`2(6+17)=46`$.
2. For four rows with component sizes $`2,2,1`$ and $`A=1`$, the second pair meets just one wide row. With $`B=3`$ the rows are $`(2,0,1)`$ and $`(1,1,1)`$, giving $`C=2`$ and $`J=0`$. Some color of multiplicity one has degree three. The lower estimate $`M\ge33`$ gives only 81 on the right of (5), against 82 on the left. The second wide row contains no entire pair, so it cannot incur the positive first cost allowed in (4). This saves at least four, more than the shortfall.

For the five-color path of four narrow rows the costs are $`2(51+17)=136`$ and the budget is $`90+46=136`$. The six-color path costs at most $`2(66+54)+28=268`$ against 300. The case distinctions use the number of wide rows, so relabeling the rows or colors changes none of the estimates. The proof is by hand. An optional exhaustive check of the one-hole calculation had not run at the time of this review.

## The obstruction

For the [48-list example](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/forty-eight.md), the count of pairings with cut size $`c`$ uses two choices of the crossing half-edges, a bijection between them and the independent pairing counts on each side. The exponent after division by the unrestricted count is $`-10nI`$. The stated quadratic is strictly positive since $`4(2.74)(0.0149)>0.4^2`$. Moreover

```math
10\left(\frac{0.37^2}{2}+\frac{0.37^4}{12}\right)>0.7001>\log 2 .
```

The entropy margin absorbs the polynomial factor. Removing at most $`\sqrt n`$ short-cycle edges costs less than the linear margin for large $`n`$.

At degree 20 the balanced orientation gives ten outgoing edges, enough for two disjoint pairs. A repeated color at a center occurs at the end of its path of choices. Consequently at most three incidences in total can be designated or counted at leaves. Triangle-freeness rules out accidental intersections between the other ends of a grouped pair. An internal edge of the copies that belongs to $`D`$ uses two designations, exactly enough to pay for both its degree excess and its absence from the conflict count. All connecting edges are in $`D`$ regardless of which private color is used. The strict cut estimate then rules out sufficient gain for every full coloring. The packing and the cover by all base edges show $`\tau=\nu`$ directly.

## Scope and provenance

The original five-list input had SHA-256 `a70ba697b2c260fa16276c38bdf965a5d197cccae0f01f9a7ef5c914eec4949c`. The corrected six-list input had SHA-256 `fb4bef5221a95ed93f04be4e38dce3fdb0a8d8bff51997712e5a0fa91f29cd76`. The obstruction input had SHA-256 `c7df8a427e3e808be933b1f4c584906b1145de99f14841ce0589416ea75dd41f`. These identify the manuscripts before editorial and typesetting changes.

The [source review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md) and [five-list review](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/FIVE-REVIEW.md) record the original literature searches and limits. A further search for the author, paper number, independent triangle transversals, six-color lists and fan gain located no earlier proof of these gain statements in the accessible results. For every graph with an independent set meeting every triangle, the numerical inequality already follows from [Puleo’s reduction](https://arxiv.org/pdf/1308.2211v3#page=10). The [short induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-167-fan-gain/SOURCES.md#the-numerical-inequality-follows-from-earlier-work) places no bound on the lists. Here we ask which packings can achieve the prescribed gain. A restricted full-conjecture claim remains unverified. These are internal mathematical reviews. There is no external referee report or Lean proof.
