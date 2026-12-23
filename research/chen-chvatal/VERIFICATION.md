# Verification of the sharp order for metric lines

[Proof](SHARP-ORDER.md) · [Research issue 304](https://github.com/1337isnot1337/solved-conjectures/issues/304) · [Statement audit](MetricLinesAudit.lean) · [Verifier](verify_sharp_order.py)

For each $n\ge 2$ let $m$ be the minimum number of distinct lines in an $n$-point metric space of aspect ratio at most two. The [Lean theorem](MetricLinesSharp.lean) proves that the minimum is attained and that

```math
n^4\le 448^4 m^3,\qquad m^3\le 18^3 n^4.
```

Taking cube roots gives $\Theta(n^{4/3})$. The constants leave considerable slack. There is no hypothesis excluding a universal line, bounding the number of intermediate distances or assuming a previous line-count theorem. These estimates address a restricted extremal question. They leave both the optimal leading constant and the unrestricted Chen–Chvátal conjecture open here.

## Statement audit

The [base module](MetricLinesBase.lean) takes the image of the distinct ordered pairs under the map to their sets of collinear points. A scale $\delta>0$ bounds each positive distance between $\delta$ and $2\delta$. Equality in a triangle of distinct points then forces two sides of length $\delta$ and one of length $2\delta$.

[MetricLines.Audit.checked](MetricLinesAudit.lean) expresses the result a second way. It counts the subtype of all subsets that admit two distinct endpoints and satisfy the pointwise endpoint or betweenness test. It requires every distance to be at most twice every positive distance. The lemmas `aspect_iff` and `count_eq` prove equivalence by taking a shortest positive distance and checking all three triangle equalities, including endpoint membership. Thus reversing a generator, or changing it to any other generator of the same set, contributes no extra line.

The audit found one redundant deletion in the [original argument](https://github.com/Clear1nsight/solved-conjectures/blob/fa3b28d5f2b3faec97709181535d99e4d1d45a7d/research/chen-chvatal/SHARP-ORDER.md). It suffices to require $a\notin D_u$ and bound the intersection with $B(a)$. The proof of [Detects.force](MetricLinesCover.lean) works even when the two generators share the endpoint $a$. This gives the degree bound and the vertex cover from one implication. The [written proof](SHARP-ORDER.md#controlling-repeated-short-generators) now uses that simplification.

## Finite proof of the lower bound

The checked proof replaces the asymptotic contradiction with an integer parameter $r\ge 1$. Assume the space has $\ell\le r^4$ lines. All line equalities are in the original space. Only the sets of eligible endpoints shrink.

1. [Count both orientations](MetricLinesCounting.lean). In a [same-line matching](MetricLinesMatching.lean) of size $s$ counting orientations, each edge has at most two intersecting choices. Two disjoint edges determine a cross line containing at most four oriented edges of this matching in full. Hence $s^2\le 2s+16\ell$ and $s\le 6r^2$. The cross-line argument follows [Chiniforooshan and Chvátal, Theorem 3](https://arxiv.org/pdf/0906.0123#page=6).
2. Remove at most $2r^3$ vertices of middle degree above $r$. [Outside the ends of forks](MetricLinesForks.lean), both short and long pairs on any one line form matchings. Counting all ordered pairs in this remainder bounds its size by $6r^3$.
3. [Use a fork](MetricLinesPruning.lean) at $u$ with other end $w$ to control a long generator $uv$ with $v\ne w$. Every other long generator of its line meets the middle neighbours of the centre or of $w$. Disjointness bounds the oriented count by $2(2r+1)$ per line. One exception per row and the diagonal can be set aside. Removing at most $8r^3$ further points leaves a set $W$ with $|B(u)|\le 3r^2$ for each member.
4. [Remove](MetricLinesWitness.lean) at most $2r^3$ points with more than $r$ long neighbours whose pair is the only long generator of its line in $W$, up to reversal. For each remaining point $u$, choose sets $K,D$ of sizes at most $3r,6r^2$ before testing the other endpoint. For every long neighbour $z$ outside $K$, some $x$ is short to $u$, long to $z$ and satisfies $B(x)\subseteq D$. The sum of $|B(a)\cap D|$ over $a\in W$ is at most $18r^4$. At most $9r^3$ choices exceed $2r$. Including nonshort pairs and $D$ itself, at most $18r^3$ choices fail at each first endpoint.
5. Let $A$ be the remaining vertex set. Apply the test in both directions. By the [degree and cover bounds](MetricLinesCover.lean), each line has at most $2(7r)(4r)=56r^2$ retained ordered generators. Thus $|A|^2\le 36r^3|A|+56r^6$, giving $|A|\le 38r^3$. The [lower estimate](MetricLinesLower.lean) restores the discarded vertices to obtain $n\le 56r^3$. Taking the least $r$ with $\ell\le r^4$ gives $r^4\le 16\ell$ and the claimed lower bound.

## Upper bound for every size

The [construction](MetricLinesSharp.lean) uses the least positive $r$ with $n\le r^3$, so $r^3\le 8n$. Consecutive blocks of at most $r$ points have distance two within each block and one between blocks. Lean verifies the metric axioms and identifies each cross-block line with the union of its two blocks. The last block may be shorter. At most $nr$ ordered pairs lie inside blocks and at most $r^4$ ordered block pairs suffice for the rest. Thus $m\le nr+r^4\le 9nr$, giving the upper estimate. This uses the partition construction of [Chiniforooshan and Chvátal](https://arxiv.org/pdf/0906.0123#page=6).

## Reproduction

From the repository root, use the [pinned Lean toolchain](../../lean/lean-toolchain) and [Mathlib revision](../../lean/lake-manifest.json) with Python 3.10 or newer. The cache command is optional when the dependencies are built.

```sh
cd lean
lake exe cache get Mathlib.Topology.MetricSpace.Defs Mathlib.Algebra.Order.BigOperators.Group.Finset Mathlib.Data.Fintype.Prod Mathlib.Tactic.Linarith Mathlib.Tactic.Ring Mathlib.Tactic.Positivity
lake env python3 -I -B ../research/chen-chvatal/verify_sharp_order.py
```

The [verifier](verify_sharp_order.py) checks the pins and builds all ten modules in a fresh directory with warnings as errors. The local run used Lean 4.35.0 and [Mathlib 56a00585](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). Kernel replay with `leanchecker` passed for all ten. The axiom reports for `lower`, `upper`, `sharp_order`, `Audit.aspect_iff`, `Audit.count_eq` and `Audit.checked` in the `MetricLines` namespace list only `propext`, `Classical.choice` and `Quot.sound`.

For the optional finite checks, run the following commands in this directory.

```sh
python3 -I -B check_sharp_order.py
g++ -std=c++20 -O3 -Wall -Wextra -Werror -pedantic audit_six.cpp -o audit_six
./audit_six
```

The [Python checks](check_sharp_order.py) exercise local implications on 67,734 cases. A [separate enumeration](audit_six.cpp) runs through all $3^{15}$ assignments of short, middle and long labels to the pairs of six points. It gives the middle pairs distinct integer lengths between 100 and 200. The triangle and neighbourhood calculations agreed on 215,233,605 generated lines. The observed minimum was four distinct lines overall, seven when all three labels occur, and seven among spaces without a universal line. These small counts are computational checks only. The Lean proof uses neither program.

OpenAI Codex prepared the proof and these checks for this research contribution. The statement audit, finite experiments and local kernel replay are separate from external mathematical review, which remains pending.
