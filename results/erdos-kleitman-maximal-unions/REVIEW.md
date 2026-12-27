# Review of counting maximal unions of intersecting families

OpenAI Codex and Cinna Davis · 26 December 2026

Section and equation numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/PROOF.md>.

## The question and the counting convention

P. Erdős and D. J. Kleitman, *Extremal problems among subsets of a set*, Discrete Mathematics **8** (1974), 281–294, <https://doi.org/10.1016/0012-365X(74)90140-X>.

- On p. 282 the ground set is fixed. The intersection condition applies to all index pairs, so it excludes the empty set. The authors explain maximality by the impossibility of adding a member. They ask separately about the least size of a maximal family in (b) and the number of maximal families of a given size in (c). See <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=2>.
- On p. 283, §1.2 introduces unions of intersecting families. Sections 1.3 and 1.4 impose different restrictions on disjointness and common intersection. The discussion of counting lists four degrees of precision, including an asymptotic for the logarithm at level (4). See <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=3>.
- On p. 284 the authors count choices among actual subsets of the given set and recall an upper bound on the size of one union. See <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=4>.
- On p. 285, (2) requires maximality with respect to being a union of $`k`$ **different** maximal intersecting families. It asks for the smallest size. Then (3) asks “How many such families are there?” Question (7) asks for finer estimates across the types. See <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5>. The earlier version has the same sequence on p. 153, <https://users.renyi.hu/~p_erdos/1970-04.pdf#page=8>.

We read (3) as counting all the inclusion-maximal unions in (2). The phrase could also invite a count by size or a count of minimizers. Formula (9) separates these readings. Its value at one is the quantity in Theorem 1. Its coefficients give the size counts, and the coefficient at its least occurring degree counts the minimizers whenever the polynomial is nonzero. The leading logarithm of the largest coefficient is also controlled, but the size attaining it can depend on $`n`$.

We count labelled families. Passing to orbits under permutations of the ground set would divide the total by a factor between one and $`n!`$. This changes its logarithm by $`o(W_n)`$ while generally changing the exact polynomial.

## Which results were already known

### One family and the size of one union

P. Erdős and N. Hindman, *Enumeration of intersecting families*, Discrete Mathematics **48** (1984), 61–65, Theorem 3.3 and Corollary 3.5, <https://users.renyi.hu/~p_erdos/1984-05.pdf#page=4>, <https://doi.org/10.1016/0012-365X(84)90130-4>. Their injection into antichains on one fewer point gives the upper bound for a single maximal intersecting family. In the present notation their logarithmic asymptotic is

```math
\log_2 M_1(n)=(1/2+o(1))W_n.
```

For a direct check, the undecided points of Lemma 3 come in complementary pairs, costing at most one bit per pair for a single function. When $`n`$ is even, choosing one set per complementary pair at the middle rank and taking all higher ranks gives $`W_n/2`$ bits. When $`n=2r+1`$, choose arbitrarily among the $`r`$-sets containing a fixed point, exclude all other $`r`$-sets and prescribe the $`(r+1)`$-sets by duality. Include every larger set and no smaller one. The chosen small sets meet, so none lies inside the complement of another. This gives $`\binom{2r}{r-1}=(1/2+o(1))W_n`$ bits. Simply choosing two maximal families would allow a logarithm of order $`(1+o(1))W_n`$, twice the term in (1).

D. J. Kleitman, *Families of non-disjoint subsets* (1966), pp. 153–154, <https://workshop.tcs.uj.edu.pl/mszana2015/gutowski/Kleitman.pdf#page=1> and <https://workshop.tcs.uj.edu.pl/mszana2015/gutowski/Kleitman.pdf#page=2>, <https://doi.org/10.1016/S0021-9800(66)80012-1>. His upper bound $`2^n-2^{n-k}`$ concerns the cardinality of one union. For $`k\le n`$ the stars at $`k`$ different points attain it. He also considers whether another set can be added to any of the given parts. The example below shows why changing the parts matters. D. Ellis and N. Lifshitz recall the nonuniform bound and study a uniform extremal question in *On the union of intersecting families*, <https://arxiv.org/pdf/1610.03027#page=2>.

### Boolean lattices and the counting method

C. Greene and D. J. Kleitman, *Strong versions of Sperner's theorem* (1976), <https://doi.org/10.1016/0097-3165(76)90079-0>, give the symmetric chains used in Section 5. The matching of parentheses and the chain count are classical. Equation (7) assigns alternating heights to the chains. The comparison with markers outside a chain is necessary for the extension by monotonicity.

L. Ilinca and J. Kahn, *Counting maximal antichains and independent sets*, Theorem 1.1(a), <https://arxiv.org/pdf/1202.4427#page=2>, obtain the same leading logarithmic constant $`1/2`$ for maximal antichains. See their description of Sapozhenko's method on p. 7, <https://arxiv.org/pdf/1202.4427#page=7>, for the idea behind the short record in Lemma 3. Here we use deterministic queries about increasing functions and a coordinate cut on the two remaining sets of undecided points.

The inclusion-minimal members of a maximal union need not form a maximal antichain. For $`n\ge3`$, the union of the first two stars has maximum size for two colors. Its minimal members $`\{1\},\{2\}`$ are both incomparable with $`\{3\}`$. Conversely, the antichain of all singletons is maximal and needs $`n`$ colors. Even forbidding three disjoint sets leaves a weaker condition than two-colorability. The five edges of a pentagon have no three pairwise disjoint members, while their disjointness graph is another pentagon.

### Exact counting and listing

A. Björklund, T. Husfeldt, P. Kaski and M. Koivisto, *Trimmed Moebius Inversion and Graphs of Bounded Degree*, <https://arxiv.org/pdf/0802.2834#page=4>, describe counts of covering tuples using transforms. A. Björklund, T. Husfeldt, P. Kaski, M. Koivisto, J. Nederlof and P. Parviainen, *Fast Zeta Transforms for Lattices with Few Irreducibles*, <https://doi.org/10.1145/2629429>, give a general fast transform and inverse. The lattice of increasing families here has $`2^n`$ join-irreducibles, the principal increasing families generated by individual points. Indeed each increasing family is a union of those generated by its minimal members, and a union producing a principal family must contain its generator in one of the parts. Section 7 specializes these operations using a binomial coefficient for distinct classes, an upper sum to test maximality and one mark per member of the union.

For two colors, the objects can also be listed by a known graph algorithm. A. Conte, R. Grossi, A. Marino, T. Uno and L. Versari, *Proximity Search for Maximal Subgraph Enumeration*, Theorem 1.2, <https://arxiv.org/pdf/1912.13446#page=2>, <https://doi.org/10.1137/20M1375048>, give polynomial delay and space for maximal induced bipartite subgraphs. Apply this to the graph of disjointness on $`2^n-1`$ nonempty subsets for $`n\ge2`$. Counting outputs by size and using (1) gives total time $`2^{(1/2+o(1))W_n}`$ with space polynomial in $`2^n`$. The output count bounds the time needed to list all unions from below. It gives no such lower bound for computing the count alone.

## Checks on the argument

### How a change of decomposition can enlarge the union

Take a point $`\infty`$ and the five vertices of a pentagon. Let $`U`$ consist of all sets of size at least three. Color a triple through $`\infty`$ red if its other two points form a pentagon edge and blue otherwise. Give its complement the opposite color. Put all larger sets in both classes. Two triples are disjoint precisely when complementary, so each class is intersecting and selects exactly one side of every complementary pair.

Every four-set contains both colors of triples. With $`\infty`$ present, the other three vertices span an edge and a nonedge. Without $`\infty`$, the omitted pentagon vertex has two neighbors and two nonneighbors among the four, giving both colors by complementation. Thus the two classes have only private minimal members. No missing pair can be added to either fixed class because its complementary four-set contains both colors, and the same obstruction applies to singletons.

Yet a missing pair $`X`$ can be added after recoloring. The triples disjoint from $`X`$ all lie in the same four-set, so no two are complementary. Orient their complementary pairs to give these triples red. Color the four-set $`\bar X`$ red as well. All sets of size at least four are isolated in the disjointness graph on $`U`$. We can now color $`X`$ blue. The enlarged collection is two-colorable, so it belongs to some strictly larger union by Section 1. This explains why Lemma 2 is used only as a necessary condition and why Section 4 has to force colors in arbitrary extensions.

### Decoding with a small record

The records in Lemma 3 are subsets of cube points. Storing a separate $`n`$-bit address for every successful query would lose the desired bound. Indexing the subset among all those of size at most $`2^n/D`$ works because the decoder knows the query rule and the initial values. Failure to propagate even an unrecorded zero could destroy the interval property of the remainder.

The coordinate cut needs a distance bound beyond the width of the window. Its average number of separated comparable pairs, divided by $`W_n`$, is at most a constant times $`D\log_2(D+1)/n=o(1)`$. This uses all intermediates of a comparable pair in the undecided set for **one function**. There is no convexity assumption on $`T_f\cup T_g`$.

The decoder need only check candidates for blue. If a red point below a candidate has its first value already known to be one, so does the candidate. If a red point above has its second value known to be zero, so does the candidate. Both situations have already excluded blue. All remaining comparisons across the cut lie in one of the two recorded graphs. Taking complements of a point exchanges $`(1,0)`$ with $`(0,1)`$. With three colors the complement of a point in exactly one class belongs to two classes. This is where the two-color reconstruction stops applying.

### Checking the lower bounds

There are two different uses of a marker in Section 4. On the left its list comes from a **maximum** height and on the right from a **minimum**. The right endpoint indexed by $`(T,Y)`$ is the complement of $`T\cup Y`$ in the whole ground set. Enlarging it by base points deletes those points from $`Y`$ in its left complement. This accounts for the sign of the threshold gap in the proof of (6).

It is essential to keep the blockers for unselected endpoints. They meet the correct anchor because (5) gives both a point inside and a point outside each block. A blocker cannot be forced to two distinct colors, since it meets exactly its own anchor. Every candidate endpoint meets all the anchors, so it cannot be any of the blockers. The auxiliary families are trimmed *before* inserting the anchors. Arbitrary untrimmed members may miss an anchor.

In a triple, two independent link bits give four formal assignments. Choosing the center on both links leaves it alone in the uncolored triple, which can then be extended to include a leaf. The other three assignments yield the three protected patterns. When there are more than three colors, specifying the midpoint heights in (8) and keeping the corresponding blockers excludes all additional colors from those positions.

The bottom value in (7) retains the index sum in $`a(P)`$. In particular $`a(P)-b(P)=D_0/2`$ at every bottom. The proof uses only local increments, so no separation of all index sums between consecutive ranks is needed. At a nonbottom, deleting a one before the first free one leaves a maximizing suffix unchanged. Deleting one after it removes a larger index and makes the new high value strictly smaller than the predecessor's. These are the two distinct ways to avoid an unintended tie.

In (8) the extrema progress from $`(b,a)`$ through $`(a,K+b)`$ to $`(K+b,K+a)`$, before the common shift. The shifts leave horizontal equalities intact and make changes to the unused tail strict. A single positive affine map on the entire recursive copy preserves every comparison and tie. At $`s=1`$, each vertical chain link contributes precisely two triples for four columns. At larger $`s`$ the unused column contributes another copy with one fewer pair. This gives the factor $`(1-4^{-s})/3`$ in the final bound after the loss of one coordinate for $`z`$. Throughout, $`n`$ tends to infinity with the heights fixed. No uniform estimate in growing marker dimension is required.

### Two checks of the size polynomial

There is a direct test for the summands when $`1\le k\le n`$. Given an antichain $`\mathcal A`$ of nonempty sets, let $`U`$ be its upward closure. Colorability of $`U`$ is equivalent to colorability of $`\mathcal A`$, since each superset can inherit the color of a contained member. This still works if a proposed extra set $`X`$ is colored along with $`\mathcal A`$. It suffices to try inclusion-maximal missing nonempty sets, since replacing an addable set by any missing superset preserves its admissible color. Thus one can also obtain (9) by giving $`x^{|U|}`$ to each $`k`$-colorable antichain for which every such addition destroys colorability. Each increasing family has only one antichain of minimal members.

For $`n=3`$ the distinct maximal intersecting families are the three stars and the collection of sets of size at least two. A singleton forces its star, and excluding every singleton forces all pairs by duality. A star together with the collection of larger sets yields five members and extends to a union of two stars. Two different stars give six members and there are three such unions. The three stars together cover all nonempty sets, as do all four classes together. Hence

```math
P_{3,1}(x)=4x^4,\qquad P_{3,2}(x)=3x^6,\qquad
P_{3,3}(x)=P_{3,4}(x)=x^7,\qquad P_{3,k}(x)=0\quad(k\ge5).
```

In particular the answer for $`k>n`$ depends on the supply of distinct classes. Mere colorability would always allow all nonempty sets in that range.

## Scope of review

OpenAI Codex developed and wrote the proofs. A separate OpenAI Codex reading of the underlying notes checked the source, both logarithmic bounds and the counting formula. The examples and checks above are mathematical arguments. No external referee report is claimed. The [Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/FORMALIZATION.md) covers both logarithmic bounds and the counting formula. The bit complexity argument remains written. The proposed Lean statement in the mission covers only Theorem 1(i).

The comparisons above concern the cited results. Searches for the original wording, maximal unions of intersecting families, and maximal colorable induced subgraphs of disjointness graphs did not locate an earlier derivation of (1) or (2). Such searches cannot certify priority. The general fixed-$`k`$ problem still has a gap between $`(\log_2 3)/3`$ and 1 in the lower and upper bounds for the normalized logarithm when $`k\ge3`$.
