# Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.

## Exact bridge criterion

Let # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
A,B`$ be the two components after deleting a bridge # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
ab`$, with # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
a\in A`$ and # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
b\in B`$. Write # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
A^+,B^+`$ for attaching one new leaf at the respective endpoint. Then
```math
p(G)=p(A^+)+p(B^+)-1.
```
Root at # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
a`$ and regard the side containing the bridge and # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
B`$ as the replaced branch. It has just one incident root edge and contributes # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
p(B^+)-1`$ paths avoiding the root in a minimum decomposition, since exactly one path meets the root leaf. The branch-replacement identity applies. If either side is a singleton, the same identity is immediate since its leaf augmentation has path number one.

It follows that every nonpendant bridge of a smallest counterexample cuts two even-order components. In fact each of the two augmented sides has smaller order than # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
G`$. If either original order is odd, then # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
\lceil(|V(A)|+1)/2\rceil+\lceil(|V(B)|+1)/2\rceil-1\le \lceil |V(G)|/2\rceil`$. If both orders are even, then both sides must be tight at their own Gallai bounds, and neither can have an optimal partition with an endpoint at the bridge attachment. Otherwise at least one leaf augmentation costs zero instead of one, or one of the sides has spare budget. By endpoint parity both bridge attachments have even degree within their own side, and odd degree in # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.

## A single smaller branch already suffices

For one actual branch # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
H_i`$, take the complement union of all other branches as the retained side. If # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i\le\lceil D/2\rceil`$, the replacement identity applies to these **two** sides, regardless of their internal cut structure. It replaces this one branch by # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
d_i`$ leaves at exact additive cost # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
q_i^*`$. Therefore in a minimum-order, minimum-edge counterexample, each nonsingle-edge branch of degree at most # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
\lceil D/2\rceil`$ must have # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
|V(H_i)|\ge \lceil n/2\rceil`$. Otherwise the smaller two-copy test forces # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
c_i\le s_i`$, and replacing just this branch contradicts minimality as above.

In particular, at a cut vertex of a minimum counterexample there are **at most two components of order at least two** after removing the cut vertex. To see this, put # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h=\max\{2,\lceil n/2\rceil-1\}`$. Every nontrivial component except a possible degree-dominant component has at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
h`$ vertices, and there is at most one degree-dominant component. Three such components would use at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
3h`$ vertices if none is dominant, and at least # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
2h+2`$ otherwise. For # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\ge5`$ both exceed # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n-1`$ (check even and odd order separately); for # Exact branch replacement at a cut vertex

This is an exact reduction for the path number in [Erdős #583](README.md), not a proof of Gallai's full bound. It replaces every branch but one by leaves. All other branches contribute only a single number, not their full possible endpoint profiles.

Let $`H_1,\ldots,H_k`$ meet only at $`v`$, with union $`G`$. Let $`d_i=d_{H_i}(v)`$ and $`D=\sum_i d_i`$. For a local decomposition $`\mathcal D_i`$, write $`q_i`$ for its number of paths **avoiding** $`v`$, $`r_i`$ for its number meeting $`v`$, and $`e_i`$ for its number ending there. Then $`d_i=2r_i-e_i`$. Define $`q_i^*=\min_{\mathcal D_i}q_i`$. Choose a retained index $`j`$ with $`d_i\le\lceil D/2\rceil`$ for every $`i\ne j`$; any maximum-degree branch qualifies. Write $`H_j^{+t}`$ for $`H_j`$ with $`t`$ new leaves at $`v`$. The identity is
```math
p(G)=p(H_j^{+(D-d_j)})+\sum_{i\ne j}q_i^*.
```

## Proof

For supplied local decompositions, optimize over splitting internally at $`v`$ and then joining paths from different branches. The exact attainable minimum is
```math
\sum_i q_i+\max\{\lceil D/2\rceil,\ \max_i r_i\}.
```
A global path meeting $`v`$ uses at most two edges there. Moreover its restriction to each branch has at most one nonempty path: a branch cannot be left and re-entered without repeating $`v`$. Thus, when starting from restrictions, the displayed value is a lower bound for the total of that global decomposition.

For attainment, apply the [single-port split formula](README.md#optimal-splits-for-prescribed-branches-of-a-single-articulation) and choose $`\ell`$ with largest $`e_\ell`$. In its notation, $`P=\sum_i(q_i+r_i)`$ and $`E=\sum_i e_i`$. The two terms after subtracting the minimum saving from $`P`$ are $`\sum_i q_i+\lceil D/2\rceil`$ and $`\sum_i q_i+r_\ell`$. For any $`i\ne\ell`$, $`e_i\le e_\ell\le D-d_i`$, so $`r_i=(d_i+e_i)/2\le D/2`$. This proves the attainability claim. Minimizing the displayed expression over all supplied decompositions gives $`p(G)`$ by the lower bound for restrictions and this construction.

For $`i\ne j`$ the bound $`r_i\le d_i\le\lceil D/2\rceil`$ makes those terms irrelevant to the maximum. Minimize $`q_i`$ separately for those branches. The remaining contribution is
```math
\min_{\mathcal D_j}\left(q_j+\max\{\lceil D/2\rceil,r_j\}\right)
=p(H_j^{+(D-d_j)}).
```
For the equality, apply the [one-port probe identity](PENDANT-PROBES.md#capped-budget-at-one-port) and use $`2p(\mathcal D_j)-e_j=d_j+2q_j`$. Similarly, $`q_i^*=p(H_i^{+d_i})-d_i`$, so no special endpoint-constrained solver is needed for this identity. If all branch degrees are at most $`\lceil D/2\rceil`$, the answer simplifies to $`\lceil D/2\rceil+\sum_i q_i^*`$. This stronger condition is about physical incidence degrees, not endpoint counts of one chosen optimal decomposition.

## A two-copy test and a smaller-counterexample reduction

Write $`s_i=|V(H_i)|-1`$ and $`c_i=d_i+2q_i^*`$; the latter is the least number of endpoints outside $`v`$. For a connected rooted $`H`$ of order $`s+1`$ and positive root degree, identify the roots of two copies and attach one more leaf. These three branch degrees are balanced. The resulting graph has order $`2s+2`$ and path number exactly $`c_v(H)+1`$. Thus it violates Gallai if and only if $`c_v(H)>s`$. Even a unit rooted defect is detected, reducing the earlier three-copy size from $`3s+1`$ to $`2s+2`$. For $`s=0`$ there is no rooted defect. The replication idea is due to [Pyber, p. 153](https://doi.org/10.1006/jctb.1996.0012); [ProofAtlas](https://www.proofatlas.ai/collaboration/gallai-path-decomposition-conjecture/) also lists prior one-mark and three-copy routes. This note uses the exact path count of the two-copy-plus-leaf graph.

Now suppose $`G`$ is a counterexample of minimum order $`n`$, breaking ties by minimum number of edges. At a cut vertex, take its actual connected branches, including the cut vertex itself on each side. Select any allowable retained branch $`j`$. If every replaced branch has $`2|V(H_i)|\lt n`$, its two-copy test has smaller order, so $`c_i\le s_i`$. Suppose also at least one replaced branch is not a single edge. The replacement has order $`n'=n-\sum_{i\ne j}(s_i-d_i)\le n`$ and strictly fewer edges, since a nonsingleton actual branch has an edge off the root. By minimality its path number is at most $`\lceil n'/2\rceil`$. Hence
```math
p(G)\le \lceil n'/2\rceil+\sum_{i\ne j}q_i^*
\le \lceil n/2\rceil,
```
because $`2q_i^*\le s_i-d_i`$ and the sum of the $`q_i^*`$ is integral. This excludes that cut configuration. The strict size condition is used only to guarantee the local rooted tests from minimality; known bounds proving $`d_i+2q_i^*\le s_i`$ may replace it branch by branch. Large replaced branches, or cut vertices whose only replaceable branches are single edges, are not excluded.
n\le4`$ three nontrivial components cannot fit in the first place. This restriction allows arbitrarily many singleton components and does not eliminate a two-sided cut.
G`$. These constraints use the full-path-partition problem, not a marked variant.

Related prior cut-vertex arguments in [Botler–Jiménez–Sambinelli](https://doi.org/10.1016/j.disc.2019.01.020) and [Zhang–Liu–Hong, §2.1](https://arxiv.org/html/2611.21673v1) splice endpoint paths in special host classes. The identity here computes the unrestricted path number for any collection meeting at one vertex. It does not settle the two-connected case or claim priority for the elementary splice operations.

[Reproducible exact-cover checker](verify_branch_replacement.py).
