# Inward branching certificates with cyclic outside repairs

**Scope.** Conditional results for the balanced complete-interface slot model of Chvátal’s toughness conjecture. The proof permits cyclic outside repair movements. It does not solve the unrestricted conjecture, guarantee that a suitable core can be found, or assert priority. No independent review.

Fix a reference quota assignment M, with core C and core-owned anchor slots P. On P assume two quota-preserving (relative to M on P) assignments whose disagreement spans and connects C. Write L for the number of outside labels. For each outside label v choose one M-owned slot and prescribe a move to an eligible parent p(v) different from v. Assume repeated parents lead from every outside label into C; this is an inward branching with roots in C. The forced slots are distinct because their reference owners differ. Require each forced slot to make exactly its one prescribed move across the two assignments, so the other color keeps its reference owner. Every other eligible move on an unreserved slot is allowed, including moves forming outside directed cycles.

For any label family X define:
- a(X): number of unreserved slots owned in X seeing an eligible label outside X.
- f_in(X), f_out(X): forced moves entering and leaving X, respectively.
- e(X): forced slots counted in a(X) whose forced destination nevertheless lies in X.

A pair extending these prescribed moves exists **if and only if**
```text
2 a(X) ≥ f_in(X) + f_out(X) + 2 e(X)      for every X.
```
Its disagreement is connected. The criterion is for the **specified branch and slots**, not for existence of some branch or all possible pairs.

## Proof

On actual labels, expand each unforced gate as its owner-to-gate arc of upper capacity two with gate-to-eligible-head arcs of high capacity (greater than two and the number of forced moves). Exclude self moves. Remove each forced gate and replace it by its prescribed arc of lower and upper capacity one, keeping the slot identity. On any cut whose source-side label family is X, the total entering lower bound is f_in(X). Optimizing placements of the unforced gate vertices makes the outgoing upper bound twice the number of unforced slots counted in a(X), plus f_out(X). To compute the number of unforced crossing slots, subtract both f_out(X) and e(X) from a(X): these exhaust the forced slots counted there. Hence the Hoffman condition that outgoing upper capacity covers entering lower demand is exactly the displayed inequality. Integral feasibility gives an aggregate circulation. Reinsert physical gates on forced moves, then round the fractional half to an integer circulation using floor/ceiling bounds and take the complementary color. At most one move per physical gate occurs in each color. A forced gate therefore disagrees between v and p(v), because the other color leaves its owner unchanged. Those parent edges connect every outside label to C, irrespective of cyclic movements on other gates. Add the two P assignments, preserving quota counts and supplying connectivity inside C.

Conversely aggregate any eligible pair on the unreserved slots. Its forced moves each occur once, its other gates carry at most two moves, and balance on labels follows from the quota equality on P. It is an integral circulation of this network, so the cut conditions are necessary.

## Width consequences and examples

Suppose every proper nonempty family has at least t unreserved slots owned outside it and seeing it. By complement this means a(X)≥t. Whenever there are outside labels, every outside label has a directed path of possible moves into C: a reachable set disjoint from C would have an outgoing gate by the same cut condition. Choose a parent that decreases distance to C and witness its slot. Since f_in(X), f_out(X), e(X) count disjoint forced slots and there are L such slots, the criterion is automatic for L≤t. This reserve condition is on the unreserved system, including cuts that split C. Core-only P slots cost nothing on cuts not splitting C, but can cost reserve on the other cuts.

If the branch has dedicated gates, meaning each such gate sees no other label besides its reference owner and its prescribed parent, then e(X)=0 for every X. More generally if e(X)≤ell for all X, then a sufficient width bound for that branch is L+ell≤2t. In particular dedicated gates give L≤2t, not L≤t. This condition is only sufficient; using the exact cuts can prove feasibility far beyond the width bound.

For a simple example where the ordered one-passage and flexible acyclic rules fail, take the bidirected path c–a–b with anchored singleton c. For each oriented edge give its tail one slot eligible just for its endpoints. Each outside label’s designated return uses the inward path to c. The family has reserve one, dedicated gates and L=2. All four directed path edges can be used in one color, and the other color retains M. On the other hand any rule requiring all outside moves to respect a single order cannot give b both an incoming and an outgoing move. The repairs here really use an outside directed cycle.

To see why a dedicated-gate width bound cannot be increased from reserve alone, take a core singleton c with t slots each eligible to all L outside labels as well as c. Each outside label owns t dedicated slots seeing itself and c. Choose one of these as each forced return. Every proper cut has reserve t, but the cut X={c} needs L≤2t: all the returns come into c, whose t slots can together deliver at most 2t departures. This does not dispute the full conjecture or constitute a new graph counterexample.

## Attribution and audit

Uses classical [Hoffman integral circulation](https://doi.org/10.1090/psapm/010/0114759). This is a slot-capacity certificate, not the same object as spanning Eulerian subdigraphs in [Bang-Jensen–Havet–Yeo](https://arxiv.org/abs/1905.11019), whose connectivity conclusion has other hypotheses. The [earlier ordered-passage criterion](SEPARATOR-CORE-ORDERED-PASSAGE.md) instead required all outside movements to respect a common order. [Draganić et al.](https://doi.org/10.1017/fmp.2026.10039) state the unrestricted conjecture as open; [Shan’s theorem](https://arxiv.org/abs/2611.12519) needs dense almost regular graphs. Neither establishes the anchor or gate hypotheses above.

Run `node check_core_branching.js`. Finite comparison against concrete-move enumeration and the illustrative examples supplement the symbolic proof.

## Arbitrarily oriented forests and a polynomial sufficient test

The same proof does not depend on inward orientation: any set of distinct forced physical slots whose prescribed moves connect the labels after contracting C works with exactly the same cut test. A spanning tree after contraction needs only L such moves, with directions arbitrary. In particular, if it uses at most k nondedicated gates then e(X)≤k on every cut, and L+k≤2t suffices under residual reserve t.

Finding a tree with the smallest number of nondedicated slots is polynomial. Make one ground element for each permitted directed move on an unreserved slot, retaining its slot identity and its undirected endpoints after contracting C. On these elements take the graphic matroid of the resulting undirected multigraph and the partition matroid allowing at most one move per physical slot. A common independent set of size L is exactly a compatible spanning tree. Give a move weight zero if its slot sees only its owner and its chosen head, and one otherwise. Apply weighted matroid intersection to minimize the weight among common independent sets of size L, or report no such set. This recognizes the stated **sufficient** test; it does not optimize the actual maximum leakage e(X) or decide unrestricted connected realizability.

For t=1 use a singleton c and outside labels a,b. Give c two dedicated slots c→a and c→b. Each outsider owns one slot seeing all three labels. Every proper family has residual reserve at least one. There is no dedicated inward branch, but both dedicated outward moves form a compatible tree and L=2 meets the bound. One color can use both forced moves and both outsider-to-c repairs; the other leaves all slots fixed.

The prescribed-tree-to-circulation mechanism has a close antecedent in thin-tree rounding for ATSP, e.g. [Asadpour–Goemans–Mądry–Oveis Gharan–Saberi](https://pages.stern.nyu.edu/~aasadpou/publications/atsp.pdf). The additional term e(X) here is the loss of alternatives specific to a selected shared physical gate. The polynomial weighting step uses classical [Edmonds matroid intersection](https://doi.org/10.1016/S0167-5060(08)70817-3); no claim of priority for these general techniques.

### Under positive residual reserve, the optimal tree weight is explicit

This special case needs no general weighted intersection algorithm. Identify C to a vertex and form the undirected graph of dedicated moves, including an edge for every dedicated gate whose endpoints differ after contraction. Let d be its number of connected components. If every proper family of actual labels has positive residual Hall reserve, the minimum number of nondedicated gates in a compatible spanning tree is **exactly d−1**.

For the lower bound, contract the d dedicated components; connecting them needs at least d−1 intercomponent edges, all nondedicated. For the upper bound, in each dedicated component choose an arbitrary spanning tree, assigning its moves their actual directions. Their gates are automatically distinct because each dedicated gate supplies at most one nontrivial move. In the digraph of possible moves on the d contracted components, every proper nonempty component family has an outgoing arc: the union of its actual labels has positive outgoing reserve. Thus every component reaches the one containing the core. Give every other component one outgoing parent arc that decreases its directed distance to the root component. The parent arcs use distinct gates (their owner components are distinct) and none uses a dedicated gate. Their underlying tree, together with the dedicated component trees, is a compatible spanning tree on the labels after contracting C. This realizes the lower bound.

Consequently, at residual reserve t≥1 the readily checkable inequality **L+d−1≤2t** suffices for a connected realization. This is an upper bound on leakage, not a necessary condition for realizability. Contracted components here refer only to the dedicated-move graph, not to a graph cut in the original Hamiltonicity problem.
