# Gibbs partial packing and the Hall obstruction

Use the row-by-color k by k board model, completing the edge correspondences. Give legal partial matchings weight λ^(total number of cells). The argument below is related to Bernshteyn arXiv:1708.03843 Lemmas 3.5–3.6 on DP coloring.

For a matching M of an arbitrary board with probability proportional to λ^|M|, let Z(σ) be the probability it avoids permutation σ. Take λ≤1/4, tending to zero. For uniform σ,

    E log Z ≥ −1−O(λ+1/k!).

Indeed complete fixed M to a permutation, giving E Z ≥ 1/e−1/k! by derangements. Under conditioning on avoidance of σ write p(i,j) for matching marginals. Each is ≤λ by deleting that edge. For σ' swapping images i,j,

    (log Z(σ)−log Z(σ'))_+ ≤ 2[p(i,σ(j))+p(j,σ(i))]

by the union bound. The sum of squared positive changes over i<j is ≤8λk by the marginal row sums. Interchanging σ,σ' in expectation doubles the bound for absolute changes. A permutation Poincare inequality gives Var(log Z) ≤16λ. To see this, reveal σ in uniformly random row order. The variance increment at each step is half the mean squared difference of the next conditional means for two independent uniform choices of image. Couple completions by swapping the image of this row with that of a uniform remaining row, possibly itself, and apply Jensen. For each pair, the probability of first encountering the pair when r rows remain is 2(r−1)/(k(k−1)), with coefficient 1/(2r), summing to at most 1/k. Taylor's theorem on the negative half-line gives E Z ≤ exp(E log Z)+Var(log Z)/2, as claimed.

Let k=(1+ε+o(1))d/log d and λ=1/log k. For fixed a<ε/(1+ε) a legal partial packing exists with at least ak occupied positions per vertex on every triangle-free graph of maximum degree d, for d sufficiently large.

Fix v and condition outside N[v]. With v empty, the neighbors choose matchings independently on arbitrary fixed boards. For center σ the ratio of total weight relative to empty center is λ^k ∏ Z_u(σ_u), with σ_u transported by the correspondence. Uniform σ makes each σ_u uniform. By Jensen the ratio for all full permutations combined is at least k! λ^k exp[−(1+o(1))d] = exp[(ε/(1+ε)+o(1)) k log k]. The ratio for fewer than ak cells is at most Σ_{j<ak} binom(k,j)^2 j! ≤ exp[(a+o(1)) k log k]. Thus failure probability is exponentially small under arbitrary exterior conditioning. Since each bad event only concerns its own vertex, use the lopsided local lemma with dependency graph G. This occupancy assertion does not guarantee the same rows at every vertex.

An obstruction to direct Hall extension occurs for ε<2/3 and k divisible by five. Take a star with d neighbors and identity correspondences. Give each neighbor 3k/5 leaves whose partial assignments delete exactly the off-block cells of a 3k/5 versus 2k/5 partition, by edge coloring the removed bipartite graph. The maximum degree stays d. Condition on those leaves and empty center. Each neighbor picks weighted matchings independently on the two complete blocks. In the larger block of side b=3k/5 let U count vacant rows. Counting cell additions and reverse deletions gives λ E U²=E(b−U)≤b. Thus the marginal of each cell is (1−o(1))/b. The expected number of surviving central cells within the larger block is at most b²exp[−(1−o(1))d/b] = k^{2−5/(3(1+ε))+o(1)} = o(k). A full center permutation needs at least k/5 there. By Markov, its probability of existence tends to zero, despite every central row and column having at least 2k/5 choices. The expected number of full permutations can nevertheless be huge due to rare favorable states. This obstructs a conditional proof method only.
