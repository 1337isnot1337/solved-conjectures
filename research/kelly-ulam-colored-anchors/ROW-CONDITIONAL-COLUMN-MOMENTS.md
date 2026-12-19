# Kelly–Ulam: recover sparse column-table laws from row cards alone

**2026-12-15.** Restricted reconstruction theorem, written proof and self-audit only. No general resolution, independent review, or priority claim.

## Row-only criterion

Use a [deletion-extendible aligned skeleton](EXTENDIBLE-SKELETON-INTERFACES.md) with m>=3 variable rows, and its labelled probability laws after deleting each one row. These are orbit-averaged laws on the same model, not labelled parent arrays supplied by the deck. Use invariant coordinate masks as in the [joint weight-table note](JOINT-WEIGHT-ORBIT-PRUNING.md). Write w(x) for the row-by-mask weight table of an array and u(x) for the column-by-mask table. No opposite-side deleted-column marginal is needed.

**If for one realized row table w the corresponding column table has at most floor((m-1)/2) possible values within the parent orbit, then the aligned row packet determines the full array orbit.** The hypothesis is deck-recognizable by a singular moment matrix. In particular, if u is a function of w on the parent orbit, then the aligned row packet determines the graph for m>=3. Other hypotheses of the aligned-skeleton setup, including recovery of the skeleton, still apply; the result does not say that an arbitrary subset of unlabelled cards determines a graph.

## 1. Conditional moments are observable

The total count in each mask is obtained by summing all retained counts in the row packet and dividing by m-1. In any labelled row-deletion law, these totals recover the complete w: the missing row's contribution to any mask is the total minus the contributions visible in the other rows. In particular the probability of any realized w is recoverable and positive.

Fix w and condition on it. Every polynomial in the coordinates of u of total degree d<m has a known conditional expectation. Indeed, each coordinate of u is a sum of entries from the individual rows. Expand a monomial of degree d as a linear combination of products of d entries. Each product involves at most d different rows and can be evaluated in a row-deleted law omitting a row outside that set. The same law reveals w, so multiply by the indicator of w before taking the expectation. Sum the resulting (possibly different) row-deletion statistics and divide by the known mass of w. The argument does not attempt to read u itself from a single card.

## 2. Positivity gives a common support

Take s with 1<=s and 2s<=m-1. Choose an integer linear encoding L that is injective on all feasible column tables and on individual-row contributions. A base larger than the number of rows suffices, since a column-mask count is bounded by that number; each row contributes a 0 or 1 to each such coordinate. Write T=L(u). The deck knows the Hankel matrix H_s with entries

    H_s[i,j] = E[T^(i+j) | w],    0<=i,j<=s.

Its quadratic forms are conditional expectations of polynomial squares. If there are at most s values of T at w, the nonzero polynomial with exactly those values as its simple roots has degree at most s and has square expectation zero. Conversely, if H_s is singular, take a nonzero polynomial from its kernel. Its square expectation vanishes and each conditional atom has positive mass, so all possible T at w are roots of that polynomial. There are at most s. This gives an exact singularity criterion for the support-size bound, not a numerical rank heuristic.

Any same-packet competitor has the same H_s. The same nonzero kernel polynomial forces its conditional T into the **same root set**, because its conditional measure is also positive. It is not necessary to identify the masses or to assume that the unconditional column-table orbit is known. When the parent support has exactly r<=s points, its degree-r product polynomial together with moments through degree r-1 also determines all the conditional masses by the Vandermonde system.

## 3. Sparse trades cannot fit in that support

If two different full orbits give the row packet, subtract their uniform measures and restrict to the chosen w. Their full supports are disjoint, and each projected row-table orbit contains w, so the restricted signed measure is nonzero. It still has all m zero row marginals: surviving row counts and conserved mask totals force the missing row counts in every row-deletion fiber. All its column tables now belong to the common root set, which contains at most s possible encoded values.

Use the [sparse-polynomial argument](SPARSE-POLYNOMIAL-COLUMN-BOUND.md), transposed to the m row blocks with row exponents given by the same L on individual-row contributions. The polynomial is nonzero because the row encodings are injective. Its m vanishing marginals yield m positive roots after a generic positive one-variable specialization. But its exponents are L(u), up to a common shift, and there are at most s<=m terms. This contradicts the sparse positive-root bound. Therefore the orbit is unique.

More generally any univariate polynomial of degree below m, known to be nonnegative on the entire feasible encoded alphabet, can force a common set of roots when the corresponding conditional expectation is zero. In that formulation the only requirement is that at most m feasible encoded values be roots. This allows degree savings for discrete alphabets, for example pairs of consecutive integer roots using the nonnegative factor (T-a)(T-a-1), without asserting sharpness of the moment threshold.

## Unbounded family using only aligned row data

Use the matched B–P–R skeleton from [JOINT-WEIGHT-ORBIT-PRUNING.md](JOINT-WEIGHT-ORBIT-PRUNING.md), with 2q labelled paths and the simultaneous symmetric group action on rows and columns. Use scalar row and column sums (one mask). Choose a variable B–R array whose labelled row sums equal its labelled column sums, with q sums equal to 1 and q equal to 2. For q>=6, one construction uses a directed cycle on the first q labels and both directions of another undirected cycle on the remaining q labels. There are no diagonal variable edges in this example. The array need not be symmetric, and no equality of row and column sums is assumed for an arbitrary competitor.

The parent condition u=w persists throughout its orbit because the label permutation on the two sides is the same. At each realized w, positive conditional variance tests from the row packet alone force a rival's entire encoded column table to have that same constant value. The criterion applies with s=1. The global row and column table orbits both have size binomial(2q,q), exceeding 2q. The effective skeleton group order is (2q)!, above the older row-only support threshold |W| times 2^(2q-1), since (q!) squared exceeds 2^(2q-1) for q>=6. These are comparisons with stated sufficient bounds, not a claim that no other prior criterion proves reconstruction for this family.

## Audit and source limits

- Conditioning w on a deleted row does not prematurely reveal any missing cell; only the per-mask counts of those cells are filled in. Terms of degree d<m are deliberately evaluated on a card retaining all their rows, one term at a time.
- The zero-square argument is applied separately to nonnegative conditional probability laws. Applying it directly to an arbitrary signed measure would be invalid. Signs enter only after the common support has been obtained.
- The sufficient support condition can be checked for one single labelled row table. Its entire conditional slice in a signed difference must be nonzero if the orbits differ, irrespective of the behavior of other slices. The usual asymmetric-anchor reduction transfers the result to ordinary graphs only when its hypotheses hold.
- [Curto and Fialkow](https://hjm.math.uzh.ch/v017n4/0603CURTO.pdf) give the classical truncated moment and Hankel matrix context. [Hajdu and Tijdeman](https://pub.math.leidenuniv.nl/~tijdemanr/DiscTom.pdf) give algebraic switching background, and [Dufresne et al.](https://arxiv.org/html/2604.16567v1) discuss graph reconstruction via invariants. The specific step claimed is recovery of conditional opposite-table moments from aligned row deletions and their use to exclude a full orbit trade. Exact priority for that combination is unverified.
