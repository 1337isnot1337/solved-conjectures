# Randomizing BEC banks removes the clean-column requirement

**Scope:** Zero-slack exact-product packing for a specified attached-island host class and arbitrary capped source. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Matching banks with incomplete footprints

Let H,F have order n and caps a≤b with (a+1)(b+1)≤n+1. Partition the exceptional target into q banks and p later pieces, each of order at most b+1, with no edges between banks and no edges between later pieces. The induced graphs inside every piece and bank are arbitrary. For this theorem let all later pieces have full order b+1. For every bank and every later piece, the edges between them form a matching. No one such matching has more than (1−δ)(b+1) edges, where 0<δ≤1 may depend on b.

As in the [many-hard-row repair](bec-clean-columns-zero-slack.md) assume every later column has at most b/64 earlier neighbors. For piece i let Eᵢ≤λᵢb be its incoming edge count with λᵢ≥1 and set Hᵢ=ceil(8λᵢ), Jᵢ=ceil(32λᵢ). Assume q+p+sum Jᵢ≤a/4, max λᵢ=o(b), Hᵢ≤δb/16 for each i, and δ²b/log n→∞. Then a legal prepack exists. There is no requirement that any later column have zero incoming degree.

## Randomize the bank placements, not the source proof

Take a fixed equitable source partition and choose q distinct full classes Cⱼ of order b+1. Complete each bank to b+1 formal slots by adding unused dummy positions. Independently in the banks, put the labels of Cⱼ in a uniform random permutation of the b+1 slots, and use only the real slots to preassign the bank. This is legal for any outcome, since the class is independent and there are no target edges between banks.

Fix a source label x outside those q classes and a later piece V. Write pⱼ=|N_H(x)∩Cⱼ|/(b+1), so sum pⱼ≤a/(b+1)≤1. For each column the probability of legality is the product of 1−pⱼ over its incident banks: there is at most one edge to each bank, and the bank permutations are independent.

If some pⱼ≥1/2, that bank covers at most (1−δ)(b+1) target columns, so at least δ(b+1) columns are outside its footprint. At each of these the union bound against the other banks gives legality probability at least 1−sum of their p-values≥pⱼ≥1/2. If instead all pⱼ≤1/2, use 1−u≥exp(−2u) for 0≤u≤1/2: every column has legality probability at least exp(−2). In either case the expected number of legal columns is at least δb/8.

To concentrate this number for the fixed x,V, expose in each bank the slots occupied by red neighbors of x as an ordered uniform sample without replacement, independently over banks. There are at most a≤b marked slots in total across the banks. Given the previous exposures, two possibilities for the next slot can be coupled by a transposition of those two slots in all completions of that bank; complete the other banks identically. The resulting marked sets differ in at most two slots, and each slot can affect at most one column of V. So the conditional expectation increments in this exposure are bounded by 2. [Azuma's inequality](https://doi.org/10.2748/tmj/1178243286) gives
~~~math
 \mathbb P(\text{fewer than }\delta b/16\text{ legal columns for }x,V)
 \le \exp(-\delta^2 b/2048).
~~~
The deterministic case with no marked slots needs no tail estimate. A union bound over at most np pairs shows that one bank history gives at least δb/16 legal columns for every eligible source row in every later piece. Fix that history.

## Repair full pieces under this history

Now choose each later piece's distinct source class online, disqualifying classes committed to a bank or previous piece or touched by a prior helper. The previous class-count argument still applies: total board defects over all source classes are at most aλᵢb, so there is an untainted class with at most Hᵢ rows of defect greater than b/2 and at most 4λᵢb total defects. Every hard row can be assigned greedily to a distinct legal column, since it has at least Hᵢ possible columns by the fixed bank history. There are no edges between later pieces, so filling an earlier later piece cannot remove legal entries from this board; it only changes which source labels are already used. All rows in this class are unused by its definition.

Give the at most Jᵢ remaining bad columns (defect greater than b/8) helpers as in the many-hard-row proof: the helpers are legal against the banks, avoid adjacency to current helpers and hard-row images, and have at most one neighbor in the class. The budget for excluded labels and the Hall completion are unchanged. Every helper fills a slot and costs at most one class label. Thus all full pieces are prepackable. Apply this after maximal source augmentation, followed by the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md), when its full core, cut and interface hypotheses hold.

## Exact balanced witness with no clean columns

Take even a=b, n=b²+2b, and p=q=r=floor(b^(1/3)). Let each bank be a clique of order b+1−r, and let each later piece have full order b+1 with internal graph K_(b+1) minus a 2r-regular circulant. Choose the same active subset of floor(3(b+1)/4) bank vertices for all its matchings to the later pieces. In each later piece use two active footprints of that size whose union is the full piece, one for the odd-indexed banks and one for the even-indexed banks. Concretely omit an initial interval of the required size for one footprint and a disjoint final interval for the other. This creates no clean column, and columns in the intersection receive edges from every bank. The matching size is at most (1−δ)(b+1) for δ=1/4. Here λᵢ=r+1 suffices; the budget over p pieces is O(r²)=o(b) and Hᵢ≤δb/16 for large b.

Each active bank vertex attains degree (b−r)+r=b. Attach each later-piece vertex to r distinct core vertices by shifted injections, with no attachments from the banks. Columns in the footprint intersection attain degree (b−2r)+r+r=b; all other caps hold. The regular circulant core of degree the largest even integer at most b−r has the usual small centered norm, high degree and sparse neighborhoods. The interface degree is at most r=o(b), and the normalized upper-cut error remains o(log⁻² n) since the exceptional size is O(b^(4/3)). With an a-regular source both actual caps reach b and the degree product is n+1. The theorem packs every capped source against these targets.

## Audit and open direction

The row concentration uses only the marked positions, not all q(b+1) random placements. The fixed-history obstruction in the previous note has a matching from each bank covering all but one column, outside the footprint and tail regime proved here. This result works without clean columns but does not yet handle direct links between later pieces or nearly spanning single-bank matchings with a vanishing deficit below the concentration scale. No claim of priority is made.
