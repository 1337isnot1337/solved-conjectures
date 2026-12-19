# Sublinear ordinary decks for forests of bounded component diameter

December 19, 2026. Kelly–Ulam research (#1643). Written proof and self-audit only. No independent review, formal verification, or priority claim.

**Theorem.** For any integer D≥0 write h=floor(D/2). Every n-vertex forest whose components all have diameter at most D is reconstructed against arbitrary graphs from ordinary kept cards of order at least the smaller of n and
     
    ceil(D+2+C 4^h n^(1−2/(2h+1)) (log(2n))^(1/(2h+1)))  if h≥2,

with one absolute C. For h≤1, O(sqrt(n)) cards in the sense of kept vertices suffice (or the full n-card for small n). Consequently this is uniformly o(n) for D≤sqrt(log n), with no bound on the number or sizes of components. The point of this result is reconstruction of the entire forest, not merely recognizing acyclicity or reading the largest component.

## Class recognition and diameter isolation

Assume k≥D+2, or the full n-card. There are no induced cycles through order D+2 and no induced P_(D+2). Any graph containing a cycle has a shortest induced cycle; if it is longer than D+2 it contains the forbidden path. Hence a mate with the ordinary same deck is also a forest. Paths in trees are induced, so all mate components have diameter at most D.

For contradiction, consider two such forests with matching decks but different multisets of connected component types. Let e≤D be the largest diameter at which their multiplicities differ. In comparing statistics obtained by connected configurations, all higher-diameter components cancel: they occur equally by type. Components of diameter below e contain no P_(e+1). On a component of diameter exactly e, every induced P_(e+1) is a longest path and marks the same center vertex or center edge. This separates the diameter-e difference without needing to sort or match individual cards.

Fix a cutoff b≥1. If all differing types of diameter e have order at most b, choose a largest one F. The count of the connected induced type F directly detects its multiplicity difference. Higher-diameter components cancel, lower-diameter components cannot contain F, larger diameter-e types cancel by maximal size among differences, and all other types of order at most |F| contribute zero. Thus this case is impossible as soon as b≤k.

## Center-oriented types and test counts

Use oriented paths of order e+1 as anchors. For even e the orientation does not mark anything more than the center vertex; for odd e use the ordered central edge. Call the resulting object a centered component type, which for odd e is the ordered pair of rooted halves of that component. In each component, anchors with the same centered type all give the same rooted count coordinates, as in [the center extraction](BOUNDED-DIAMETER-SUBLINEAR-DECK.md). Every centered type has positive multiplicity of realizing paths in its underlying component. A connected component has at most two centered types and an underlying unrooted type is recovered from any of them. Thus the signed difference Δ(A) of realizing anchor counts across centered types A at diameter e is nonzero over each differing underlying type. The sum of s(A), the component order, over distinct nonzero Δ(A) is at most 4n: the two forests have total order 2n and at most two centered types are contributed per component. In the singleton case an oriented single-vertex path is just one sequence.

A coordinate is the count of a rooted connected test containing the single center or a specified endpoint of the oriented center edge. In the latter case the test avoids the other endpoint and hence is entirely in the intended rooted half. The order s(A) is a sum of such coordinate tests of orders at most h+1: in each rooted part every vertex corresponds to its unique path from the root. Sum the rooted endpoint-path counts, adding the two sums for the edge case.

For any list of such coordinate tests on occurrences of an anchor, the sum of products over anchor occurrences is determined by the deck if k is at least the anchor order plus the sum of test orders. Choose an oriented path, then one subset for each rooted test. The union is connected, contains the anchor, and witnesses every predicate used by the tests, including membership in the correct half through exclusion of the other endpoint. Count configurations by exact induced union type. The configurations are invariant under relabeling, and overlaps are allowed. This realizes polynomial functionals of centered component types, weighted by the number of oriented paths that mark them. Components above diameter e cancel in these totals even though an individual e-path there might not mark their center: the statistic for such a component only needs to be isomorphism invariant. Below diameter e there are no anchors.

## Size-adaptive separation on the remaining types

If a differing centered type of order >b exists, choose one, A0, of smallest such order. For every other differing centered type A of order >b, choose a test coordinate X_A separating it from A0. It can be chosen of order at most F_h(s(A)), where F_h is the [size-adaptive rooted bound](SIZE-ADAPTIVE-TREE-DECK.md): the single rooted components, or one of the two ordered rooted halves, differ, have height at most h, and both orders are at most s(A). This choice remains valid even if the full components have different orders. Take

    Z(T)=prod_(i=1)^b (s(T)−i)
         ·prod_(A≠A0, s(A)>b, Δ(A)≠0) (X_A(T)−X_A(A)).

Exactly one differing type contributes nonzero to the signed sum over anchor occurrences. But that sum is deck-visible by the configuration identity whenever

    k ≥ D+1+(h+1)b+sum_(A≠A0, s(A)>b, Δ(A)≠0) F_h(s(A)).

This contradicts equal decks. This test does not assume the two forests have the same number of centers, have the same component orders, or admit one consistent labeling across cards.

For h≥2, the previous result gives F_h(s)≤C0 4^h s^(1−δ)(log(2s))^β with δ=2/(2h−1), β=1/(2h−1). On b<s≤n this is at most C0 4^h s b^(−δ)(log(2n))^β. Sum with the 4n budget, and take b=ceil(n^(1−2/(2h+1))(log(2n))^(1/(2h+1))). Before rounding, b^(1+δ)=n(log(2n))^β, so both the sum of costs and the size-filter term fit the claimed cutoff with an absolute C. For h≤1 use F_h≤2, the bound of at most 4n/(b+1) large differing centered types, and b=ceil(sqrt(n)). The explicit bound is sublinear uniformly for D≤sqrt(log n): as before, the logarithm of the nonadditive term divided by n is at most h log 4 − (2 log n−log log(2n))/(2h+1)+O(1), bounded above by −c sqrt(log n) for an absolute c and all large n. The additive terms are also sublinear.

## Prior art and audit

The longest-path anchor and center decomposition come from [Groenland–Johnston–Scott–Tan, §5.4](https://doi.org/10.1007/s11856-025-2858-3), which treats trees. [Kostochka–West, §6](https://dwest.web.illinois.edu/pubs/krecsurv.pdf) treat small components, where the bound is on component order rather than diameter, and discuss limitations of unrestricted disconnected reconstruction. [Spinoza–West](https://arxiv.org/abs/1609.00284) characterize small decks at maximum degree two, a different restriction. Rooted size-adaptive bounds are from the previous campaign note. Searches combining forests, component diameter, ordinary induced decks and sublinear bounds did not establish this exact result in earlier primary work. Priority is unverified.

Self-audit checked recognition in arbitrary graphs, cancellation of higher-diameter components before interpreting anchor centers, weighting of the two center orientations even for identical halves, the 4n budget on signed support, and connectedness of all unions used in the moment-style identities. No computations or formal checks. Not a general result on forests of unbounded component diameter, nor a general Kelly–Ulam resolution. No main PR pending independent review of a consolidated package.
