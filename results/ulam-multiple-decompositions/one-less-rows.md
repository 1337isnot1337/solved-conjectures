# Finding rows when there are q inputs on q+1 positions

Continue with the [weights and bounds](one-less.md). In each input choose one position y as row and order the other q positions into common columns. For any set S of b columns, with S denoting the corresponding set in each input, we want
```math
 w_i(S+y)+\sum_{\ell\ne i}w_\ell(S)\lt bC+q
 \qquad(0\le b\le q)
 \tag{1}
```
for every i. As in the [matching count](matching.md) this gives $`\gg h`$ common edges. Indeed choose the tolerance small enough compared to all strict margins and use (1) of [the profile estimates](one-less.md) to bound the agreement probabilities. The normalized joint contribution of two witnesses agreeing in those b columns and the row of i is at most
```math
 O\left(n^{-b-1+(w_i(S+y)+\sum_{\ell\ne i}w_\ell(S))/C+q\epsilon}\right)
 = o(1/h),
```
since $`h=n^{1-q/C+o(1)}`$. This includes zero columns, so the second moment and disjoint-row selection apply.

Take a minimum singleton in A as row. Its weight is at most $`F/(q+1)\lt q`$. For positive b, no failure in A is possible, since
```math
 w_A(S+y)-M_A(b)\le F-u\lt q+C-u\le q+D_b.
```
The heaviest position of A is a column. Fix one of weight u, called the first column. The other A columns have singleton weights at most $`v-u`$. By the matching projection bound $`v+X\le C+u`$, so no such column can cause failure in an R at $`b=1`$. The only one-column requirement is to assign a mate z of each row in R to the first column with
```math
 w_i(yz)\lt C+q-u .
 \tag{2}
```

## Obstructions

The zero-column requirement in each R is automatic. For $`3\le b\le q-1`$, mark any set T of $`b+1`$ positions in an R satisfying
```math
 w_i(T)-M_i(b)\ge q+D_b .
 \tag{3}
```
A failure of (1) implies such a mark on $`T=S+y`$. The left side at every mark is strictly above $`F/2`$ by the sunflower bound.

For $`b=2`$ with $`D_2>F/2-q`$ use the very same rule. Otherwise
```math
 v+X\ge2C-F/2+q>C+e
```
since $`e\le F/2`$. By (4) of the profile estimates, $`v=u`$ and just one R, say B, has a positive pair maximum x. Both u and x are at least $`F/2+q-1`$ since each is at most C. In B the two-column inequality already holds as $`F+u\lt2C+q`$. We shall arrange in B that the mate assigned to the first column lies outside a maximizing pair. That pair is unique, since distinct pairs in B have weights summing to at most F. Every pair through the assigned mate then weighs at most $`F-x\lt F/2`$.

For every other R, mark the triples of weight strictly above $`F/2`$ in this case. Their pair maximum is zero. To check sufficiency, if the two columns include the first, the A and B weights sum to at most $`C+F/2`$. If they omit the first, the sum is at most $`F-u+C\le C+F/2`$. Adding $`F/2`$ still gives strictly less than $`2C+q`$. Thus every two-column failure in these systems requires a marked triple.

In all cases each R contains at most **one** marked set. If two existed, start with the smaller and adjoin the other. The first has weight above $`F/2`$. The increase in weight is at least the weight of the second less its maximum on one fewer position, hence also above $`F/2`$, an impossibility.

## The last column count

At $`b=q`$ the right side of (1) is $`qF`$. We need two inputs whose rows have positive terminal increment, meaning that omitting the row leaves weight strictly below F. Call a marked set full if it has weight F. At each size $`b+1`$ with $`3\le b\le q-1`$ there is at most one input with a full mark. Indeed all positions outside a full set have zero terminal increment and hence zero increment over every subset. A maximizing b-set may therefore be taken within the full mark. Its extension to the mark satisfies (3) of [the profile estimates](one-less.md), which allows only one such input.

There are $`q-1`$ systems R and only $`q-3`$ sizes here. At least two R systems consequently have no full mark of size four or larger. We will get positive terminal increments in two such systems. At most one has a full marked triple, by the same maximizing-pair argument. For the modified triple rule this uses $`M_i(2)=0`$ and $`F>D_2`$.

In every R normally choose a row outside its mark, if any. Without a full mark one can choose such a row of positive terminal increment. Indeed a nonfull set gains weight upon adjoining its complement, so some position outside has positive terminal increment. This also applies to the empty set when there is no mark. If one of the two required systems has a full marked triple, choose a row **in** that triple with positive terminal increment. It exists by monotonicity of increments. We will handle the two-column constraint on that triple by permutation.

## Assigning the first column

A marked triple never needs a special choice of mate in (2). Indeed the original marking rule for triples implies
```math
 v+X-x_i\ge 2C+q-F=C+q-1.
```
If $`v+X\le C+e`$ then $`x_i\le e-q+1\le F-u-q+1\lt C+q-u`$. Otherwise the only way any $`x_i>0`$ is possible is the second alternative of (4) of the profile estimates. In the sole system with a positive pair maximum the displayed inequality would require $`u\ge C+q-1`$. In the modified rule the marked systems have zero pair maximum. Hence there is no one-column constraint in any of these marked systems.

In B under the modified rule we need a mate outside the maximizing pair with weight at the row below $`C+q-u\ge q`$. There are at least $`q-2`$ possible mates. The maximizing pair and the edges joining the row to all these mates form a forest. The sum of pair weights on any forest of positions in an R is at most F, by adjoining the positions outwards from one root per component and using zero singleton weights. Here $`x+(q-2)q>F`$ since $`x>F/2`$ and $`q\ge4`$. Thus some mate works.

In any remaining R, if no mate works for the chosen row, all q incident pairs weigh at least q. The forest bound gives $`u=C`$ and all these pairs weigh q. Every nonempty set of size j through the row then weighs exactly $`(j-1)q`$, by extending the incident star in any order. Any j-set omitting the row has weight at most $`(j-1)q`$ by adjoining the row. Thus $`M_i(j)=(j-1)q`$ and there is no marked set in this system. For triples under (3) this also follows from $`D_2>F/2-q>0`$; the modified rule requires either zero pair maximum or the unique maximum above $`F/2`$. At sizes at least four use (2) of the profile estimates. Every position has positive terminal increment because it belongs to an incident pair of weight q. If any pair weighs below q, use its endpoints as row and mate instead.

The only outstanding possibility here is $`u=C`$ and **every** pair of one R has weight q. The [link argument](one-less-links.md) treats this separately.

## Permuting the mates of a full triple

Except for the possible single system with its row in a marked full triple, fix all column orders respecting the preceding choices. In that one system put the two other positions of the triple on a pair S of columns minimizing the sum of pair weights in the other inputs.

Indeed, in each other input the mean weight of a pair of columns is at most two thirds of its maximum triple weight. For a uniformly random order of the q columns, the expected increments along prefixes are nondecreasing by supermodularity and exchangeability, so the expected prefix weights divided by their lengths are nondecreasing. The full marked triple contributes F to the sum of maximum triple weights. By the sunflower bound the minimum sum on a pair in the other systems is thus at most
```math
 \frac23(3C-D_3-F)\le F-4/3\lt C+q-1 .
```
Adding F proves (1) for this last triple. Its column placement is free by the one-column argument. This finishes the choices and gives the required contradiction in the ordinary cases.
