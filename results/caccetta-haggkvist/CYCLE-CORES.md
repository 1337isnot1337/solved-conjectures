# Caccetta–Häggkvist: deficient cycle cores

**Scope:** a structural all-r result for the near-indegree-regular triangle problem. Not a full resolution. Direct written self-audit only; no independent review, formal proof, or priority claim.

## Theorem

Let D be an oriented graph on 3r vertices, each of outdegree r and indegree at least r−1, with r positive. In the induced digraph on vertices of indegree r−1, repeatedly delete vertices with indegree zero until none remain. Suppose every nontrivial strongly connected component of the remaining digraph is a directed cycle and each vertex of the remaining digraph outside such a component receives at most three arcs from it. Then D has a directed triangle. In particular this holds whenever the remaining underlying undirected graph is a pseudoforest (each weak component has at most one undirected cycle). The deficient vertices may induce directed cycles, unlike the earlier acyclicity criterion.

## Reduction to a directed four-cycle

Assume there is no directed triangle. Use the [deficient-vertex equality proof](PROOF.md): there is a probability weight p supported on the deficient set, and for every x the following equality holds, with the in- and out-neighborhoods taken in D:

> 2p(N-minus(x)) + p(N-plus(x)) + p(x) = 1.

Its positive support S cannot be dominated by any vertex's closed out-neighborhood, and D[S] has no source. In particular no vertex of S can be deleted by the repeated source deletion: each has a predecessor from S still present at every step. Choose a source strongly connected component C of D[S]. It is not a singleton, since then its vertex would have no predecessor in S. It is contained in a nontrivial strongly connected component of the surviving deficient digraph. That component is an induced directed cycle, and its only nontrivial strongly connected induced subgraph is the whole cycle. Thus C is that cycle.

Let M be the total weight on C and L its length. Sum the local equalities over C. Since there are no incoming arcs from the rest of S into C, the internal terms contribute exactly 4M. The outgoing terms to S outside C contribute at most 3(1−M) because each outside vertex receives at most three arcs from C. Hence L≤3+M≤4. Triangle-freeness gives L≥4, so L=4 and M=1. Positivity on S forces S=C, a single directed four-cycle. Write its vertices as s0, s1, s2, s3 in directed order, with indices modulo four. The equality at s_i says that twice the weight of its predecessor plus the weights of s_i and its successor is one. Comparing with the total support mass one shows that the predecessor's weight equals the opposite vertex's weight. Over all four equalities this makes every support weight 1/4.

## Ruling out a directed four-cycle support

For x outside S, twice the number of predecessors it has in S plus the number of successors it has in S equals four. It cannot have zero predecessors, since then it would point to all of S, a forbidden domination. Thus there are only two types: Y has one predecessor and two successors in S; X has two predecessors and no successors in S.

Let Y_i be the Y-vertices reached by s_i, with size b_i. A vertex in Y_i cannot point to s_i (digon) or s_(i−1) (triangle through s_i), so it points exactly to s_(i+1) and s_(i+2). Each s_i is deficient and has exactly one predecessor in S; X never points to S. Therefore b_(i−1)+b_(i−2)=r−2 for all i, which also gives b_i=b_(i+2).

Counting arcs from S to its complement yields |Y|+2|X|=4(r−1), and the complement has size |Y|+|X|=3r−4. Thus |X|=r. Each x in X has outdegree r, no out-neighbors in S, and at most r−1 out-neighbors in X itself, so it points to some y in Y_i. In that case, the two predecessors of x in S must be disjoint from the two successors of y in S, or one of them would close x→y to a directed triangle. The predecessor pair is therefore exactly {s_(i−1),s_i}. This determines i uniquely and divides X into classes X_i, each of which can point to Y only in Y_i.

Write c_i for the size of X_i. Since s_i reaches exactly its one successor in S, the b_i vertices of Y_i, and the c_i+c_(i+1) vertices of the indicated X classes, the degree equations are c_i+c_(i+1)=r−1−b_i. Their alternating sum gives b0+b2=b1+b3. Since opposite b-values agree, all four b-values equal (r−2)/2. Now each x in X_i has at most (r−2)/2 out-neighbors in Y_i and none outside X and Y_i, so its outdegree within X is at least (r+2)/2. An oriented graph on r vertices has average outdegree at most (r−1)/2. This is a contradiction.

## A criterion that does not require cycle components

Alternatively, it suffices that in the source-pruned deficient digraph, every induced directed cycle C of length L at least four satisfies this attachment test: for every vertex outside C, twice the number of its arcs to C plus the number of arcs it receives from C is at most L−1. No condition that C be a full strongly connected component is then needed.

Indeed, take a shortest directed cycle in the witness support, which is induced because a chord would shorten it. In the sum of the local equalities on C, the cycle contributes 4M and the remaining terms are at most (L−1)(1−M). For L at least five this sum is at most L−1, a contradiction. For L equal to four, the inequality again forces M=1, and the preceding four-cycle obstruction applies. Thus in a hypothetical counterexample every induced directed cycle in the positive witness support has some outside support vertex whose weighted attachment count is at least its length.

## Audit and sources

The sole imported mathematical input is the weighted consequence of the [Seymour second-neighborhood theorem](https://github.com/openai/math/tree/fd4aeeb2ee4fc729c18d98444fed42fd0529eeeb/preprints/A-proof-of-Seymours-second-neighborhood-conjecture-September-23-2026), as used in the earlier equality proof. [Grzesik–Jaworska–Kuc](https://arxiv.org/abs/2611.22909) treats the general conjecture as open. The proof is over arbitrary r; the four-cycle is the derived structure of a weight-support certificate, not a restriction on the order of D. The direct check covered repeated source deletion, the source-component weight sum, the two forbidden return arcs from each Y class, the index shifts for X predecessor pairs, and the two alternating linear identities. No independent review or priority claim.

[Immutable research proof](https://github.com/1337isnot1337/solved-conjectures/blob/9280d84ef33ffbca9330ae8cc394a2e98cff9985/research/caccetta-haggkvist/deficient-cycle-cores.md), blob `8fd82a2db3380978dca3b3895772654d1326b78c`.
