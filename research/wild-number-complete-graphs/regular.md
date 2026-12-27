# A seven-set of weight six in a regular split

**Lemma for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** Suppose a one-factorization of $`K_{16}`$ splits into two teams $`A,B`$ of eight, with each colour entirely inside the teams or entirely across. For **any** $`a\in A`$ there is a seven-set with five points of $`A\setminus\{a\}`$ and two of $`B`$ on which every colour occurs once or twice. Its weight, the number of unordered pairs of same-coloured edges, is six.

Krystian Boruszewski (NOELOO6) already proved [ten wild edges suffice after any prescribed deletion for this split](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/k15/trade.md), even allowing two exceptional colours. The lemma here concerns the distribution of colours on seven points. It rules out the regular split in the [weight argument](parity.md) directly, without assuming a prior winning-deletion theorem. Clear1nsight used OpenAI Codex to develop and formalize this argument.

For example, in the [binary factorization](avoid.md#binary-obstruction) label the points by the four-bit representations of 0 to 15 and colour each edge by the bitwise exclusive OR of its ends. The leading bit splits the teams. The set $`\{1,2,3,4,5,8,10\}`$ avoids 0, uses five points of the first team and has doubled colours $`1,2,6,7,9,11`$. Every other nonzero colour occurs once.

## Finding the seven points

For each $`e\in B`$, write $`p_e`$ for the bijection from $`A`$ to the eight crossing colours read off at $`e`$. For distinct $`e,f\in B`$ put $`P=p_e^{-1}p_f`$, a permutation with no fixed point. Write $`M`$ for the matching on $`A`$ in the colour of $`ef`$. Join each $`x\in A`$ to $`P(x)`$ and $`M(x)`$ in a simple graph.

An independent triple $`I`$ containing $`a`$ suffices. Keep $`A\setminus I`$ and add $`e,f`$. Each internal colour occurs once or twice on the five retained points, since at most three points can be paired outside the five. In the colour of $`ef`$ all three omitted points have partners inside the five, leaving just one internal edge there. Each crossing colour also occurs once or twice. If its edge at $`f`$ meets an omitted point $`x`$, its edge at $`e`$ meets the retained point $`P(x)`$. Thus all fifteen colours appear and exactly six appear twice among the 21 edges.

Suppose no pair of rows admits such a triple. For each pair the non-neighbours of $`a`$ other than $`a`$ form a clique of size at least four. Maximum degree three forces a complete component of size four. Both $`P`$ and $`M`$ preserve this component and its four-point complement. Each part has a vertex of degree three, namely any clique vertex or $`a`$ respectively. Its $`P`$-cycle has length at least three, hence four since $`P`$ has no fixed point. Its $`M`$-partner must be opposite in this cycle, forcing the other two points to be paired too. Consequently $`P^2=M`$ for every pair of rows.

## Counting images in one block

Fix $`e,f`$ and call the two four-cycles of $`P`$ the blocks. For any third row $`g`$ put $`Q=p_e^{-1}p_g`$ and $`R=p_f^{-1}p_g=P^{-1}Q`$. All three permutations consist of two four-cycles. Their squares are pairwise edge-disjoint matchings because the colours of $`ef,eg,fg`$ are distinct.

Fix one block $`U`$. Write $`k`$ for the number of $`x\in U`$ with $`Q(x)\in U`$. The same points have $`R(x)\in U`$.

* If $`k=0`$, both $`Q,R`$ exchange the blocks. On each block the three squares are the three perfect matchings, so the product of two is the third. Thus $`P^{-1}QP^{-1}Q=R^2=P^2Q^2`$. Since $`P^4=1`$, cancellation gives $`QP^{-1}=P^{-1}Q`$. Now $`Q^2`$ commutes with $`P`$ on $`U`$. A permutation commuting with a four-cycle on four points is a power of that cycle, since the image of one point determines all four images. The only fixed-point-free involution among these powers is the square, contradicting disjointness.
* If $`k=1`$, let $`x`$ be the unique internal source. Since $`Q(x)`$ differs from $`x`$ and $`P(x)`$, one of $`Q(x),R(x)`$ equals $`P^2(x)`$. Call the corresponding permutation $`T`$. The cycle of $`x`$ under $`T`$ has just $`x,P^2(x)`$ inside $`U`$. Indeed neither the successor of $`P^2(x)`$ nor the predecessor of $`x`$ can be in $`U`$, by uniqueness of the internal source. The other cycle has two points inside $`U`$, necessarily opposite by the same uniqueness. Its square therefore pairs them, sharing an edge with $`P^2`$.

Thus each of the six other rows contributes at least two ordered pairs $`(x,p_e^{-1}p_g(x))`$ inside $`U`$. Rows $`e,f`$ contribute four each. All these pairs are distinct by proper colouring at $`x`$. This demands at least twenty of the sixteen available pairs, a contradiction.

## Verification

[WildRegular.lean](WildRegular.lean) proves `WildFour.Factorization.regular_six` for any one-factorization of the stated size and split. Its statement gives the weight and the prescribed avoidance. [WildRegularRows](WildRegularRows.lean) constructs the relative permutations, [WildRegularGraph](WildRegularGraph.lean) proves the independent-triple dichotomy and [WildRegularWeight](WildRegularWeight.lean) checks the colour counts. [WildRegularZero](WildRegularZero.lean) and [WildRegularOne](WildRegularOne.lean) exclude the two small values of $`k`$. The lemma uses no finite-search input. The reduction to nine winning deletions in [WildNine.lean](WildNine.lean) still depends on its five stated hypotheses about local configurations.
