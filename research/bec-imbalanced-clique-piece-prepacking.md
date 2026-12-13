# BEC prepacking with sparse links between clique pieces and no complement-matching reserve

**Scope:** A prepacking lemma for arbitrary sources, and a conditional extension of the attached-island BEC host theorem. Direct written self-audit only. No independent mathematical review, Lean verification or priority claim. Unrestricted BEC remains open.

## Prepacking lemma

Let H and F have order n and maximum degree at most a and b respectively, where (a+1)(b+1) ≤ n+1. Suppose a target subset I is partitioned into p nonempty pieces of size at most b+1. The graphs induced by individual pieces are arbitrary. Every vertex of I has at most k neighbors in any one other piece. Along a family with b tending to infinity, suppose k ≥ 1, 4p ≤ a, kp² = o(b), and ka ≤ (1−δ)b for a fixed δ in (0,1). Then there is an injective assignment of |I| source vertices onto I that creates no edge conflict inside I. No source-side hypothesis other than the degree bound is needed.

Use the Hajnal–Szemerédi equitable (a+1)-coloring of H and restrict a of the full classes to b+1 vertices each. There are at least a full classes because n ≥ (a+1)(b+1)−1. Among these a disjoint independent sets, choose 2p uniformly. The expected number of edges in their union is at most
~~~math
 \tfrac12 a^2(b+1)\frac{(2p)(2p-1)}{a(a-1)}
 \le 4p^2(b+1).
~~~
Fix a sample attaining the bound. At least p sampled classes each have at most 8p(b+1) edges into the other sampled classes, since the sum of such incidences is at most 8p²(b+1). Reserve p of them, one for each piece, and let A be their union. Each reserved class has at most 8p(b+1) edges to the rest of A.

Set η = δ/4 and fix C = 100. Process the pieces in any order. When filling a piece with current reserved class P, call a placement of a label from P forbidden if it conflicts with an earlier piece assignment. Each row has at most ka forbidden columns: an already used neighbor of a label has at most k target neighbors in this piece. The total number of forbidden entries is at most k(8p(b+1)+CpJ), where J is the number of previously used helper labels. In this count, earlier reserved labels use edges into A, and each earlier helper has at most Cp neighbors in A by construction. There are therefore at most (k/ηb)(8p(b+1)+CpJ) bad columns with more than ηb forbidden rows. Inductively choose a fixed B ≥ 32/η and maintain J ≤ Bkp times the number of completed pieces. Then at most Bkp columns are bad for all large b, since kJ/b ≤ Bk²p²/b = o(k).

For each bad column v, choose an unused helper outside A. Require no red neighbor among any already chosen helpers, no earlier conflict at v, at most one red neighbor in P, and at most Cp neighbors in A. These requirements leave a positive fraction of all source labels eligible:
- The number with at least two neighbors in P is at most a(b+1)/2 ≤ n/2.
- The number with more than Cp neighbors in A is at most a(b+1)/C ≤ n/C.
- Earlier conflicts at v exclude at most akp labels, since v has at most kp earlier target neighbors. All helpers and their neighborhoods exclude at most (a+1)Bkp² labels over the entire construction; both exclusions are o(n) by the assumed bounds and n ≥ a(b+1).
- The reserved set A itself has size p(b+1) ≤ n/4 by 4p ≤ a.

Assign the d bad columns their helper labels. Remove from P every source neighbor of a new helper, losing at most d labels. The remaining pool has size Q ≥ b+1−d and all its labels are nonadjacent to the new helpers. If M is the number of remaining target columns, then M ≤ Q. Each remaining column excludes at most ηb labels. If M ≤ Q−ηb, greedily assign distinct labels. Otherwise restrict the pool to any M labels. On the resulting square allowed board, every row has defect at most ka and every column at most ηb. Their sum is at most (1−3δ/4)b, whereas M > b+1−d−ηb and d = O(kp) = o(b). Hence the defect sum is less than M. Hall applies: a row subset of size up to M−ka has enough neighbors from any single row, and for a larger subset its size exceeds the column defect so it reaches all columns. The helpers and assigned pool labels together form an independent set within the piece. This finishes the induction and the prepacking lemma.

## Attached-island consequence and comparison

Retain the full core, cut discrepancy, size of I and core–island interface assumptions of the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md). Replace its island prepacking assumptions by the piece hypotheses just proved, including 4p ≤ a. First augment the source within cap a as in the transfer. The lemma then provides precisely the legal prepack that the rest of the transfer uses. In particular an oversized original island can be the disjoint union of two cliques without forcing the two chosen source classes to form a matching: the two clique pieces can use separate independent source sets, and need not avoid red edges between them when the target has no edges there. The same method allows sparse target edges between the pieces.

At the island-prepacking level, take k=1, a an even integer asymptotic to b/2, r=floor(b^(1/5)), and p=2r. Take each original island as a disjoint union of cliques of orders b+1−r and floor(b/20)+r. Place a perfect matching across every pair of original islands. Between any two pieces each vertex then has at most one neighbor, and island degree is at most b−1, leaving room for one core edge per island vertex. At n=(a+1)(b+1)−1, the original islands are oversized by t=floor(b/20), with internal complement matching number exactly t+r. The reserve r is of order kr, so it does not satisfy kr=o(r) from the earlier helper argument. The new prepacking works for every capped source in this family. This example checks only the prepacking and interface degree arithmetic; the exact packing conclusion additionally requires a core meeting the transfer hypotheses.

## Audit and next step

Checked the equitable-class count, expected light-class sample bound, aggregate forbidden count, helper cardinality and independence, and asymmetric Hall inequality directly. The decisive input missing from the abstract matching-board obstruction is the decomposition into separate target pieces each of size at most b+1; it avoids placing matching endpoints altogether. This does not handle balanced caps with k=1, since ka ≤ (1−δ)b is used for Hall. The next research step is to replace the worst-case row defect by information about how earlier images realize that defect. No assertion of independence, general coverage or priority is made. The exact host consequence builds on the earlier transfer and its Kim–Liu rotation, not on a new unrestricted argument.
