# Kriesell's conjecture for uncountable and for rayless graphs

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3420

[PROOF.md](PROOF.md) answers [Questions 4.1 and 4.2 of L. Aurichi, P. Magalhães Júnior and R. Monteiro](https://arxiv.org/pdf/2609.11534v1#page=19). Both answers are yes, under the finite conjecture of Kriesell as in their paper.

* If the conjecture holds for finite graphs, it holds for all rayless graphs. In particular every $`2k`$-edge-connected rayless graph has $`k`$ edge-disjoint spanning trees, without any assumption.
* The version with topological Steiner trees and the version with limits of trees hold for all connected graphs of any cardinality in which any two vertices can be separated by finitely many edges. The first of these uses their theorem for countable graphs.

Status: two independent internal readings found no gap, and both readers confirmed the present text (27 December 2026). It is kept on this branch as a modest extension of the countable theorem and has no catalogue entry. No computation and no Lean formalization.
