# Kelly–Ulam: factorial Latin profiles extend spectral deletion depth

19 December 2026, 01:21 UTC. Supporting theorem and written audit. Ordinary Kelly–Ulam remains open.

**Results.** The number U(t) of unlabelled graphs on t vertices obtainable as induced subgraphs of Latin-square graphs satisfies log₂ U(t)=(2+o(1))t log₂ t. In the [superexponential spectral-fiber construction](SUPEREXPONENTIAL-SPECTRAL-FIBERS.md), the common paired spectral decks extend from square-root-logarithmic depth to every depth through
   k = floor(log₂ n / (2 log₂ log₂ n)).
The count 2^((1/2−o(1)) n log₂ n), both near-half connectivity bounds, both diameter-two conclusions, and pairwise distinction of the ordinary decks through k remain valid for every sufficiently large n.

## Upper bound on induced types

Every chosen t-cell set comes with three partitions of its cells, by row, column and symbol. The graph joins a pair of cells if any partition puts them in one block. Forget labels on the cells, and first normalize the row partition to consecutive intervals on [t], sorted by size. Its type is an integer partition, with at most 2^(t−1) possibilities (the number of compositions). Given this representative, the other two partitions can each be any set partition of [t]. There are at most t^t each, by encoding a set partition as the map taking a cell to the least label in its block. It follows that U(t)≤2^t t^(2t). No canonical choice between representations of the resulting graph is required for the upper bound.

## The first-order coefficient really is two

Take an odd integer p=(1+o(1))t/log₂ t, and view the rows, columns and symbols as residues modulo p. Start with the 5p triples
   (i, i+j, 2i+j), for i mod p and j=0,1,2,3,4.
They form a partial Latin square because each two coordinates determine i,j uniquely within this set. Each coordinate value occurs five times in each of the three positions; for the symbol position use that 2 is invertible mod p. This seed is fixed and requires p≥5, 5p≤t, which hold for sufficiently large t.

Append t−5p triples, prohibiting a shared coordinate pair with any earlier triple. Each earlier triple forbids at most 3p choices, leaving at least p³−3tp=(1−o(1))p³ choices at each step. Divide the resulting number of ordered constructions by (t−5p)! to count distinct labelled partial Latin squares. They have at least five entries in every coordinate class. By [Evans's embedding theorem](https://www.jstor.org/stable/i314917), each partial square embeds in a Latin square of any order at least 2p; the graph on its chosen entries is unchanged. See also [the explicit statement of Evans's size bound](https://www.cambridge.org/core/journals/journal-of-the-australian-mathematical-society/article/generalization-of-evans-theorem-embedding-partial-tricycle-systems/F560950DF51F75E9EFF4EC08DA178450).

In the graph of these t entries the maximal cliques of size at least five are exactly the 3p coordinate classes. A clique of size at least five contains three entries sharing some coordinate: otherwise at a fixed entry at most one other shares each of its three coordinates, so there would be at most four. An outsider cannot meet three entries sharing a coordinate, since its two remaining coordinates each meet at most one of those entries. Therefore a clique of size at least five extends to its entire one coordinate class, and such a class is maximal. To encode a partial Latin square from an unlabelled graph representative, assign every one of these 3p cliques its type and its index, using at most (3p)^(3p) assignments. The three classes containing each vertex then encode its triple, so there is no extra t! label factor. Thus
   U(t) ≥ (p³−3tp)^(t−5p) / ((t−5p)! (3p)^(3p)).
Taking logarithms gives a lower bound (2−o(1))t log₂ t: the numerator is (3−o(1))t log₂ t and the factorial costs at most t log₂ t; clique-label costs are O(t). This also realizes the lower bound among Latin-square hosts of any prescribed order at least 2p.

## Improved profile pigeonhole

In the linked spectral proof, retain the same Paley substitution, with q the largest power of 5 at most log₂ n and m=floor(sqrt((n−k−1)/q)); use the new k in both the Latin profile and the marker. The complete profile of induced t-graphs of a Latin-square module now has at most 2^t t^(2t) coordinates at size t. each taking at most binom(m²,t)+1 values. Hence the base-two logarithm of the number of profiles at all sizes through k is at most
   k · 2^(k+2k log₂ k) · (1+k log₂ n).
Write ℓ=log₂ n and L=log₂ ℓ. Since k≤ℓ/(2L), we have
   k+2k log₂ k ≤ ℓ−(ℓ/L)(log₂ L+1/2).
The subtracted term dominates log log n. The displayed profile loss is consequently o(n), and also o(m² log m) because m²=Θ(n/log n). The same Latin-square counting argument preserves the full leading exponent in the number of indistinguishable modules. Jacobi's complementary-minor identity for the common strongly regular algebra again converts induced-profile equality into equality of paired spectral records.

The rest of the construction is unchanged: k remains o(m), so the marker's internally isolated padding distinguishes its role and at most k deletions cannot erase the internal positive degree of a Latin-square vertex. Neighborhood-difference recognition still separates modules since m²−k>6(m−1). The marker retains more than m² vertices even after k deletions. The connectivity and orbit bounds thus apply verbatim with this k. This is a limit on the raw number of induced types, not an upper bound on possible spectral depth or a claim that every coordinate of the profile is independent.

## Attribution and status

Evans's embedding theorem and the counting input of Egorychev–Falikman are classical, as is the Paley connectivity used in the linked proof. [Balogh–Bollobás–Saks–Sós](https://doi.org/10.1016/j.jctb.2008.03.004) give general context on unlabelled hereditary speeds; the three-partition count and seed argument above are explicit. A bounded search for an exact speed calculation for the Latin-square induced class and this quantitative spectral consequence found no exact match; priority unestablished. Audit checked the seed, graph-to-class recovery, ordering factors, profile loss, and marker constraints. No computation or independent review. The ordinary decks remain distinct, and the parent polynomials agree; neither named general conjecture is resolved.
