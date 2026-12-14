# Kelly–Ulam: higher deletion tags from few internal edge patterns

**Status:** proved deck invariant under the stated step hypotheses. This is research toward the named conjecture, not a reconstruction of arbitrary graphs or a claim of priority. Direct written self-audit only; no independent or formal review.

## 1. Exact tagged higher decks

A $j$-deletion record is the exact isomorphism type of $G-S$, with the multiset of **parent** degrees of $S$, for $|S|=j$. Keep multiplicities. In a named-color graph, use color-preserving types and give every omitted vertex its full tag: its old color and its vector of neighbor counts by old color, in the parent. Neither output names individual deletion occurrences.

**Theorem.** Suppose the $(j-1)$-deletion records are known. For each exact type $F$ on $n-j$ vertices, suppose a known list of at most $j$ values contains $e(G[S])$ for every $S$ with $G-S\cong F$. Then the $j$-deletion records are determined. In the colored version, replace $e(G[S])$ by the entire vector of its edge counts by unordered old-color pairs; the same cardinality bound suffices and recovers the old-color full tags. Lists may depend on $F$. The internal edge count (or vector) is itself determined for each recovered tag multiset, but an internal adjacency pattern need not be determined by that vector. If every omitted old color occurs once, the colored vector does specify the entire graph on the omitted set, because each pair of slots then has a different unordered color pair.

In particular, if $G$ has girth greater than $k$, its ordinary deck determines its exact higher degree-tagged decks through $k$, for every $1\le k<n$ satisfying that condition. Every deleted set of $j\le k$ vertices then induces a forest, so the allowed edge counts are $0,\ldots,j-1$. One may use the same theorem for the complement, or prescribe other graph-specific lists. When $k<n$, the ordinary deck recognizes the absence of cycles through $k$ by proper subgraph counting; a colored-deck variant can recognize allowed edge vectors by counting proper colored induced subgraphs. The uncolored forest assertion gives degree tags, not automatically full colored tags, since a forest can have many distinct edge-count vectors.

### All coordinate marginals are observable

There is a base step: summing card edges and dividing by $n-2$ gives the parent edge count, so edge loss gives the degree of a deleted vertex. For named colors, first recover the parent color sizes by vertex-count averaging, then recover parent edge counts by each old-color pair by the same division by $n-2$. A single-card deficit gives the old color and its entire full tag. We assume $n\ge3$.

Fix $F$. Choose $j$ ordered slots for the vertices missing from $F$, fixing an old color for each slot in the colored case; the multiset of slot colors is known from the color deficits. An occurrence contributes once for each assignment of its omitted vertices to the slots respecting their colors. This convention also works if several vertex tags coincide: the occurrences of the vertices, not the distinct tag strings, are assigned. The total weight of any one occurrence is the product of the factorials of its omitted color multiplicities (or $j!$ uncolored).

To obtain the marginal that drops slot $i$, iterate over the known $(j-1)$ records. In each card count all single deletions yielding $F$, requiring that the extra vertex has the old color of slot $i$ when colors are present. For each such deletion put the existing omitted tags into the remaining slots in every permitted order, preserving multiplicities even if tags are equal. Each contribution is exactly a chain $`(S\setminus\{v\},S)`$ and an ordering of $`S\setminus\{v\}`$, with $v$ filling the forgotten slot. No labeled matching between different card occurrences is used. Thus the entire table of ordered tags has every $(j-1)$-coordinate marginal known.

Write $L$ for parent minus card edge counts. Summing full tags over omitted vertices and collecting by unordered color-pair counts each edge between $S$ and $F$ once and each internal $S$-edge twice; $L$ counts both kinds once. Consequently the resulting vector is $L+I$, where $I$ is the internal edge-count vector. This includes same-color edges. The uncolored identity is $\sum_{v\in S}d_G(v)=e(G)-e(F)+e(G[S])$.

### Uniqueness by an exponential zero count

Suppose two tables fit the marginals and allowed lists. Write $\Delta_U$ for their difference at a tuple $U$ of row tags $u_i$. Every marginal sum of $\Delta$ is zero. We show that if $\Delta$ is nonzero, its support includes at least $j+1$ distinct internal edge vectors.

Assign to each unordered color pair $`\{a,b\}`$ a positive weight $w_{ab}=w_{ba}$. Choose the finitely many weights generically so that at any slot $i$, different possible vectors $u_i$ have distinct scalar codes $s_i(u_i)=\sum_b w_{a_i b}u_i(b)$. This is possible because each collision is a proper hyperplane in the independently chosen weights. For an uncolored graph use simply $s_i(u_i)=d_i$. Then the map $U\mapsto (s_i(u_i))_{i=1}^j$ is injective. By the edge-loss identity, $\sum_i s_i(u_i)$ is a function only of $I$, for this fixed $F$.

For real parameters $r_i$, form
```math
 f_r(t)=\sum_U \Delta_U \exp\!\left(t\sum_i s_i(u_i)-\sum_i r_i s_i(u_i)\right).
```
At $t=r_i$ the factor for $u_i$ disappears, so the $`i`$th zero marginal gives $f_r(r_i)=0$. Grouping by rates $\lambda=\sum_i s_i(u_i)$ leaves at most as many distinct rates as allowed internal edge vectors. At least one group is a nonzero coefficient function of $r$: choose a vector $h$ with distinct coordinates and with distinct dot products against the finitely many distinct code vectors in a nonzero group. On the line $r=qh$, its coefficient is a nonzero linear combination of exponentials in $q$ with distinct rates. To see nonvanishing as a function, divide by the exponential of the largest rate with a nonzero coefficient and let $q\to +\infty$. Thus one can choose $q\ne0$ so that this group survives and all $r_i$ are distinct.

A nonzero linear combination of $M$ exponentials with distinct real rates has at most $M-1$ distinct real zeros. For a proof, divide by the smallest-rate exponential, then differentiate and apply Rolle and induction to the remaining $M-1$ rates. With $M\le j$, that is inconsistent with the $j$ distinct zeros above. Thus the tables coincide. This proves uniqueness; a finite linear system over all admissible ordered tuples recovers it without numerical fitting. Divide by the ordering factor to obtain unordered multiset records. The proof works on real differences, with no assumption that nonnegativity resolves ambiguities.

## 2. Exact degree-table ambiguity for an interval

For uncolored degree tags, let the occurring parent degrees be $s_0<\cdots<s_\ell$. Suppose the allowed degree sums fill a specified integer strip $K\le\sum_i d_i\le K+w$, before any further graph-specific constraints. The full ordered zero-marginal kernel on that support has a basis consisting of the signed adjacent-degree boxes whose lower and upper corners both lie in the strip. In polynomial notation those boxes are
```math
 \prod_{i=1}^j (x_i^{s_{p_i+1}}-x_i^{s_{p_i}}),\qquad 0\le p_i<\ell .
```

Indeed, the adjacent differences are a basis in a single coordinate for the vectors with coefficient sum zero; adjoin the unit monomial of the smallest degree to get a basis of the full degree-level vector space. In the tensor product basis, a zero marginal in coordinate $i$ kills exactly the terms using that unit monomial in coordinate $i$. Thus a table with every marginal zero has a unique expansion in the stated boxes. The highest total degree of a nonzero expansion is the largest upper-corner total over boxes with nonzero coefficients: only their upper corners can attain it, and those monomials are distinct. Likewise its lowest total degree is the smallest lower-corner total. This proves the exact strip claim. If unordered tuples are required, impose symmetry on the ordered kernel; discard no actual constraints by working first on the larger ordered space.

For example, if the minimum gap between distinct old degrees is $g>0$, then strips of width less than $jg$ have no ambiguity, even if they include more than $j$ integer values. For a one-level degree set the table is automatically unique. One can also check the exact box condition locally rather than using the minimum-gap bound. This interval argument is separate from the sparse-list argument; the latter does not require consecutive allowed values.

## 3. Sharp local barrier with the more detailed incidence records

For every $j\ge3$, $j+1$ possible internal edge counts can already permit local ambiguity even when the marginal retains the exact intermediate card and the induced graph on the still-omitted tagged vertices. This statement is about collections of **marked deletion occurrences**, not the entire decks of two graphs.

Fix an independent $F$ with at least $3j$ labeled vertices. For each $`x\in\{0,1\}^j`$, add outside vertices numbered cyclically. Include the edge from $i$ to $i+1$ (as an undirected edge) exactly when $x_i=1$. These are distinct simple edges for $j\ge3$. Give vertex $i$ a prescribed nested initial-segment neighborhood in $F$ of size $3i-x_{i-1}$, with fixed numbering $1,\ldots,j$. Its parent degree is $3i+x_i$, and parent minus $F$ edge loss is always $\sum_i3i$. The induced graph on the marked omitted $j$-set has $\sum_i x_i$ edges.

In the marginal that forgets vertex $i$, the intermediate card is exactly $F$ plus $i$ with its prescribed neighborhood. This is independent of $x_i$. The graphs and degree tags on the other omitted vertices are also independent of $x_i$. Pairing $x$ with the tuple obtained by flipping $x_i$ therefore proves equality of every such marginal for the collections of even and odd parity. The full degree tags nevertheless differ, since the pairs $`\{3i,3i+1\}`$ are disjoint and the full tuple determines parity. The cancellation persists after forgetting labels on $F$ and slot labels. This construction does not assert a same-deck pair: other deletion occurrences in the constructed parent graphs have not been matched.

## Attribution and audit

[Bartha and Shuva (2014), Theorem 4.3](https://www.cs.ubbcluj.ro/journal/studia-mathematica/archive/2014-4/04-bartha-shuva-final.pdf) give the two-deletion relative-degree identity; [the preceding note](DEGREE-TAGGED-TWO-DECK.md) uses alternating reflections to recover exact aggregate pair tags and adjacency. [Groenland, Johnston and Scott, *Reconstruction from smaller cards*](https://doi.org/10.1007/s11856-025-2858-3) study what ordinary smaller cards determine, rather than recovering the parent degree tags of omitted sets considered here. The exponential zero-count tool is classical (see for example [Bhaskar and Song, 2014, §2.4](https://arxiv.org/abs/1309.5056)); the tensor difference basis is ordinary linear algebra. Searches also covered degree-associated cards, higher deletion tags and invariant-theoretic reconstruction. No exact antecedent for this tagged sparse-pattern transfer was located in the sources examined; priority remains uncertain.

The direct audit checked repeated card occurrences and tags, same-color edges, possible coincident rates, existence of distinct real roots for a nonzero specialization, the positive-weight symmetry requirement, and the distinction between local parity trades and complete graph decks. Nothing here identifies a full general reconstruction or any genuine counterexample.
