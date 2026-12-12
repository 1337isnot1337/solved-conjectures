# Below the transition for two fewer inputs

Consider $`r=q+1`$ positions with $`q\ge6`$ and $`k=q-1`$ inputs. We prove the sparse deletion bound corresponding to the [polynomial examples](examples.md). Here the kernel parameter is one. Use
```math
 C=q^2-q-1,\quad F=q^2,\quad L=\log n,\quad
 p_*=(L/n^q)^{q/C},\quad m_*=n^{q+1}p_* .
```
The target cost is
```math
 p_*^{1-k}=n^{q-1-1/C}/L^{q(q-2)/C}.
```
We show the steps starting below $`m_*/L^{4/\eta}`$ already cost strictly smaller order, where $`\eta=1/(100q^4)`$.

Write
```math
 m=n^{q+1-Z/C},\quad Z=F+x,\quad
 T=q+(1-\eta)x,\quad G=1+\eta x ,
```
so $`Z=C+T+G`$ and $`n^{x/C}\ge L^{4/\eta-q/C}`$. Put $`x_1=q+1`$ for $`q\ge7`$ and $`x_1=41/10`$ for $`q=6`$. For $`x\ge x_1`$, use the [sunflower theorem](https://arxiv.org/pdf/2110.11319v2#page=2). With $`u=\lceil(q+1)/2\rceil`$, deletion of a common sunflower with $`\gg n^{1-Z/(Cu)}`$ edges suffices, using single edges if necessary. Indeed
```math
 Z(1-1/u)\ge(q^2+q+1)(q-1)/(q+1)> C+1\quad(q\ge7),
```
and $`Z(1-1/u)\ge1203/40>30=C+1`$ at q equal to six. This gives a fixed power saving in m divided by the removal size.

For $`0\le x\le x_1`$ we prove a common piece of size
```math
 \gg n^{1-T/C}.
 \tag{1}
```
The cost at this scale is $`O(n^{q-1-1/C-\eta x/C})`$. Thus even after multiplication by $`O(L)`$ for all dyadic intervals the desired saving holds.

## Weights and patterns

Use the [conditional point probability construction](https://github.com/1337isnot1337/solved-conjectures/blob/c337a363c3125a9d9aa78808b6692eeec7ad0e0f/research/unavoidable-hypergraphs/embedding.md). For a positive proportion of edges in each partite input it gives weights W on the positions V, nondecreasing and supermodular, with empty value zero, total Z and all increments at most C. To obtain these exact parameters, scale the corrected function in that construction to total Z, then mix with the modular function $`Z|S|/(q+1)`$ with coefficient $`K_q/L`$ for a sufficiently large fixed $`K_q`$. Before the mixing the increments are at most $`C+O(1/L)`$, and $`Z/(q+1)`$ is bounded away from C. The final weights are within $`O(1/L)`$ of the edge's log density ratios in units $`L/C`$.

For a list of nonnegative rates $`b_1,\ldots,b_{q+1}`$ summing to $`C-T`$, set
```math
 P_i=\sum_{j\le i} b_j,\qquad Q_i=\sum_{j>i} b_j .
```
We call an order with positions $`y_j`$ and prefixes $`S_i`$ suitable if
```math
 W(y_j\mid S_i)\le T+P_i+Q_j
 \quad(0\le i\lt j\le q+1),
 \tag{2}
```
where $`W(y\mid S)=W(S+y)-W(S)`$. It gives conditional point probabilities $`O(n^{-(P_j-P_i)/C})`$. In particular (2) holds automatically on intervals of zero total rate.

If the same rate list admits a suitable order on a positive proportion of tuples in each input, (1) follows. Indeed take one order per input retaining a positive proportion, trim prefixes and sample and prune using branching exponents $`b_j/C`$ as in the linked construction. The tree size and the constants can be chosen uniformly since q is fixed, the weights are bounded and the good proportions below are bounded away from zero. The sum of the exponents is $`1-T/C`$.

## The two ranges

Set
```math
 x_0=\frac q{q-2-(q-1)\eta}.
```
At $`x\ge x_0`$ one has $`(q-1)T\ge Z`$. The [two initial fixed positions lemma](two-fixed.md) gives a common list working for all the weights in that range for $`q\ge7`$. Use [the seven-position variant](two-seven.md) at q equal to six.

For $`x\le x_0`$ use the [two choices of tree](two-choices.md) with $`a=q-1-1/(8q)`$. One list works if the largest singleton is at most $`C-a`$. Another works both if it is at least $`C-a`$ and if it is at most $`s=(q-2+\eta)x`$.

If every system has at least half its good tuples of the first type, take the first list. Otherwise one system has at least half of large singleton type. Use the second list if every other system has at least half of small singleton type. In the only remaining case two inputs have positive proportions with a singleton of weight at least s, since $`s\le C-a`$. Choose the indicated position on a constant fraction in each. Each such class uses $`O(n^{1-s/C})`$ vertices by the point probability estimate and the degree sum. Identify these two classes uniformly after padding to equal size, using independent uniform bijections on n points everywhere else. As in [the projection argument](projections.md), the expected number of hits is
```math
 \gg n^{s/C} n^{q+1} (m/n^{q+1})^{q-1}
   =n^{1-T/C}.
```
This proves (1) also in this case.

## A rule for the ordering lemmas

Both proofs use the following observation. Starting with a prefix, at step p assign each remaining position y the score
```math
 \max_{l_0\le l\lt p} (W(y\mid S_l)-T-P_l)
 \tag{3}
```
and take a maximizer. Here $`l_0`$ is the number of initially fixed positions of rate zero. Both lists using this rule have $`b_{q+1}=0`$. A violation at the last position on a positive-rate interval would give that position a positive score at step q and thus a violation at step q. For $`j\le q`$, a violation from a prefix i to position j forces scores above $`Q_j`$ throughout steps $`i+1,\ldots,j`$, provided the rule operates then. It suffices to consider $`i\ge l_0`$ by increasing increments.

Take the longest run of scores above $`Q_j`$ ending at j, say steps $`h+1,\ldots,j`$. If the rule was in force at h, all these scores use indices at least h. Otherwise at step h the same candidate would already have been available with score above $`Q_j`$. This lower bound on the indices also holds when $`h=l_0`$. Therefore, by supermodularity, the sum of these $`d=j-h`$ successive increments is strictly greater than
```math
 d(T+P_h+Q_j)=d(C-P_j+P_h).
 \tag{4}
```
When the rule starts one step late, the proof below accounts explicitly for the possible earlier index in this first run.
