# Spanning BEC banks without a source codegree hypothesis

**Scope:** An exact-product host theorem for arbitrary balanced-cap sources, under the given exceptional decomposition and the attached-island cut, core and interface conditions. Direct written self-audit only; no independent mathematical review, formal verification or priority claim. Unrestricted BEC remains open.

## Setup

Use the [spanning-bank model](bec-spanning-banks-low-codegree-source.md), with a=b, m=b+1, q full banks and p full later pieces. Banks are pairwise anticomplete, and each bank has a perfect matching to every later piece. Unlike the preceding argument, impose no source codegree or mean-degree hypothesis. Let integer t satisfy log n≪t≪b, where the first comparison means t/log n tends to infinity and the second means t/b tends to zero. Assume q≤a/12 and set G=floor(a 3^(-q)). For later piece i, let dᵢ be the number of its columns meeting earlier later pieces and λᵢb, λᵢ≥1, a bound on all incoming edges. Reverse degree from earlier pieces at a column is at most b/64. Define
~~~math
 H_i=\left\lceil8a\lambda_i/G\right\rceil,\qquad
 J_i=\left\lceil32a\lambda_i/G\right\rceil.
~~~
Require G tending to infinity, p+sum Jᵢ≤G/8, dᵢ+q+Hᵢ≤t/16, and pq(t+q)/b=o(1). Then the exceptional target admits legal prepacking without spare slots or missed bank footprints.

## Choose bank classes jointly

Take a full disjoint equitable independent source classes of order m. Call row x extreme for class C if it has at least m−t neighbors in C. A row can be extreme for at most one class, since its source degree is at most b and t=o(b). For a fixed candidate later class A, at most floor(m/2) other classes each have two extreme rows of A. Forbid those classes, as well as A itself, as bank classes for A.

Pick q distinct bank classes uniformly from all a classes. For large b, every candidate A has at least a/2−2 permitted classes and hence probability at least 3^(-q) that all banks are permitted: in sequential sampling every conditional allowed fraction is at least (a/2−2−(q−1))/a≥1/3 by q≤a/12. By averaging choose bank classes leaving at least G good later classes. Each good class has at most one extreme row for each selected bank and is itself not a selected bank. Keep exactly G good classes.

## Random permutations with protected extreme rows

For the bank classes choose independent uniform permutations. A nonextreme source row has at least t/16 bank-legal columns in each later piece except with probability exp(−Ω(t)), exactly as in the previous spanning proof. For a nondominant row use the full matching-bank exposure; for a dominant nonextreme row condition on that bank and count other bank hits on its unmarked columns, of which there are at least t. A union bound therefore makes this true simultaneously for all nonextreme nonbank rows and pieces with probability 1−o(1).

For each extreme row x in a good class, choose any fixed nonneighbor label in its unique dominant bank class, before choosing the permutations. Such a label exists because b<m. In a specified later piece the slot matched to the image of this nonneighbor is the proposed column for x. The proposed column is uniform. Within one good class, proposed columns for different extreme rows are independent uniforms, since their dominant banks are distinct. The probability any two collide is at most q(q−1)/(2m).

Condition on the dominant permutation for a single extreme row. The proposed column is then fixed and each other bank matches to it a uniform label. The total number of red neighbors in all other bank classes is at most t−1, so the probability of a competing bank veto is at most t/m. The unconditioned probability the proposed column lies among the dᵢ direct-touched columns is dᵢ/m. Thus for each good class, the chance it fails any of these extreme-row tests in any later piece is at most
~~~math
 \sum_i\frac{q(t+d_i)+q(q-1)/2}{m}=o(1).
~~~
We do not require independence among different classes or pieces. By expectation and Markov's inequality, with probability 1−o(1) at most G/8 classes fail. Fix a bank history with both this property and the uniform nonextreme reserve. Discard its failing classes. Every remaining class has distinct predetermined extreme positions legal against the banks and against any feasible earlier history, since those positions are not directly touched.

## Complete each full piece

Use the same online class choice and helpers as in the [zero-slack proof](bec-clean-columns-zero-slack.md), retaining the G scale. At most G/8 good classes were discarded by the random history, and at most p+sum Jᵢ≤G/8 can be disqualified over the later process by prior class use or by containing an already used helper. For current piece i the total forbidden entries over the original G classes is at most aλᵢb, counting each target edge into the piece. The number of classes with more than Hᵢ rows of defect above b/2 is at most G/4, as is the number with total defects above 4aλᵢb/G. Therefore a remaining class meets both bounds.

First place all its extreme rows at their predetermined columns, whether or not they are needed for the next step. Place the other hard rows greedily: their bank-legal sets have at least t/16 columns, and at most dᵢ+q plus the number of earlier placed hard rows have become unavailable. The assumed dᵢ+q+Hᵢ≤t/16 suffices. Protect all these placed labels. There are at most Jᵢ remaining original bad columns of defect above b/8. Give them unused helpers, each legal against earlier assignments, nonadjacent to the current helpers and protected rows, and with at most one neighbor in the chosen class.

For completeness these choices leave a positive fraction of all n labels available. Used labels number at most (q+p)m+sum Jᵢ≤n/4+o(n) by q≤a/12, p+sum Jᵢ≤G/8 and a m≤n. The chosen class costs at most n/a, which is o(n) since G tends to infinity. The at-most-one-neighbor condition costs at most n/2, earlier conflict at most n/64, and the neighbors of protected rows and current helpers at most a(q+Hᵢ+Jᵢ)=o(n) because Jᵢ≤4Hᵢ and t=o(b). Deleting these helpers' at most one class neighbor apiece pays for itself, and protected rows already fill their slots. The remaining row and column defects are at most b/2 and b/8. Greedy filling or square Hall applies exactly as before; there are b−o(b) labels left before restriction to the equal-size board. This proves the prepack for arbitrary capped source. It can be used after maximal augmentation in the [attached-island transfer](https://github.com/1337isnot1337/solved-conjectures/blob/08adbaf56cba3cd8a2dd39be1e813eb679cfc16e/results/bec-matched-triangle-factors/ATTACHED-DENSE-ISLANDS.md).

## Exact equality with no source restriction

In the [spanning equality family](bec-spanning-banks-low-codegree-source.md#exact-example-with-every-bank-matching-spanning), replace its r and t by r=floor(log(b)/(16 log 3)) and t=floor(b^(1/4)), with q=p=r. Keep every full bank and full piece, all the spanning matchings, direct designated-column links, and the core attachments. Here G is at least of order b^(15/16), λᵢ=r+1, Hᵢ and Jᵢ are O(b^(1/16)log b), and dᵢ≤1. All new budgets hold. The exact degree and centered cut arithmetic of that witness is unchanged. Use any regular source of degree b to realize equality, including one with many source twins; packing holds for every capped source, not just regular examples.

## Audit

The joint choice only prevents two extreme rows of the same later class from sharing a dominant bank; it does not assume source twins are absent. Distinct dominant banks give uniform proposed positions and the near-full red degree inside a dominant bank throttles competing vetoes. Averaging is over classes and needs no independence between their failure events. No priority claim is made; the logarithmic bank count and low direct-touched budgets still restrict the host.
