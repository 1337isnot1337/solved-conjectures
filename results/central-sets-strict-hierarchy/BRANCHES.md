# A countable list versus all sequences simultaneously

OpenAI Codex and Cinna Davis, 27 December 2026

## 1. Statement

We construct $`A_3\subseteq\mathbb N`$ with condition 3 but not condition 4 of the companion theorem. For every countable array $`f_j:\mathbb N\to\mathbb Z`$ and every finite family $`T`$ of integer polynomials with zero constant term, there are integers $`b_n\ge2`$ and successive nonempty finite blocks $`H_n`$ with
```math
 \sum_{n\in I} b_n+P\left(\sum_{n\in I}\sum_{t\in H_n}f_{j_n}(t)\right)\in A_3
\tag{1}
```
for all finite nonempty $`I\subseteq\mathbb N`$, all $`1\le j_n\le n`$ and all $`P\in T`$. But there is no simultaneous choice for all finite sets of positive sequences even with just the identity polynomial, as in [De, Hindman and Strauss, Theorem 2.2](https://www.impan.pl/shop/publication/transaction/download/product/88518#page=5).

We use a tree. Every array admits a path. On each path some sequence of positive integers has no nonempty finite sum appearing as a difference of two outputs on the path. The difficulty is that the sequence to avoid depends on the path. We show that simultaneous choices would force an entire J-set into the outputs of a single path.

## 2. Differences to avoid

Enumerate the nonempty finite binary strings by the positive integers, in order of length and then lexicographically. Write $`c(s)`$ for the number of $`s`$. For an infinite binary sequence $`\omega`$ let
```math
 E_\omega=\left\{\sum_{j\in F}4^{c(\omega|j)}:
       \varnothing\ne F\subseteq\mathbb N,\ F\text{ finite}\right\},
```
where $`\omega|j`$ is its prefix of length $`j`$. The following two facts will be used.

* For every power $`L`$ of four the interval $`[1.8L,2.1L]`$ misses every $`E_\omega`$. A sum using powers at most $`L`$ is less than $`4L/3`$, and a larger power is at least $`4L`$.
* For any integer $`m\ge1`$, all sufficiently large positive integers $`d`$ have this property. Among the $`2^m`$ binary strings of length $`m`$, at most one extends to an $`\omega`$ with $`d\in E_\omega`$. Indeed the largest occupied position in the base-four expansion of $`d`$ has to be $`c(s)`$ for a prefix $`s`$ of $`\omega`$. For large $`d`$ this string has length at least $`m`$.

## 3. The tree

List all polynomials in $`\mathbb Z[X]`$ with zero constant term as $`P_1,P_2,\ldots`$. The root has depth zero. A node $`v`$ at depth $`n\ge1`$ carries a row $`(y_{n,1},\ldots,y_{n,n})`$ of integers and a positive shift $`b_n`$. The notation for the rows and shifts always refers to the unique path from the root to $`v`$.

Let $`S(v)`$ consist of zero and all numbers
```math
 \sum_{i\in I} b_i+P_a\left(\sum_{i\in I}y_{i,j_i}\right),\qquad
 \varnothing\ne I\subseteq\{1,\ldots,n\},\quad
 1\le j_i\le i,\quad 1\le a\le\min I.
\tag{2}
```
At the root $`o`$ put $`S(o)=\{0\}`$. In particular
```math
 |S(v)|\le C_n:=1+n(n+1)!
```
since each row is omitted or has one of $`i`$ choices, and there are at most $`n`$ polynomial indices. Truncating (2) to an initial segment gives an allowed expression there, or zero if the remaining subset is empty. This uses $`P_a(0)=0`$.

We assign a finite binary string $`s(v)`$, initially empty, extending the parent's string strictly, so that
```math
 \text{every positive difference in }S(v)\text{ avoids }E_\omega
 \quad\text{for every infinite extension }\omega\text{ of }s(v).
\tag{3}
```
At each node $`v`$ we also choose a power $`Q(v)`$ of four exceeding $`\max S(v)`$, increasing strictly along a path. Every entry and shift at every proper descendant of $`v`$ will be divisible by $`Q(v)`$.

**Extending a node.** Suppose $`v`$ is at depth $`n-1`$. Choose $`m>|s(v)|`$ with $`2^{m-|s(v)|}>C_n^2`$. By the second fact of Section 2 take $`Q(v)`$ so large that every $`d\ge Q(v)-\max S(v)`$ has the property in that fact at length $`m`$. Enlarge $`Q(v)`$ if needed to meet its other requirements.

Provide one child $`w`$ for every row $`y\in Q(v)\mathbb Z^n`$. Consider all prospective outputs (2) using row $`n`$, with the common shift $`b_n`$ omitted. Each is congruent modulo $`Q(v)`$ to its truncation in $`S(v)`$, because integer polynomials preserve congruences. The distance between two such outputs is either the absolute difference between their truncations or at least $`Q(v)-\max S(v)`$. Indeed the signed difference is the old signed difference plus an integer multiple of $`Q(v)`$.

For each of the at most $`C_n^2`$ large distances exclude every length-$`m`$ string that can extend to an $`\omega`$ for which that distance belongs to $`E_\omega`$. At most one string is excluded per distance. Choose any remaining length-$`m`$ extension of $`s(v)`$ for $`s(w)`$. The smaller positive distances are already safe by (3).

Now choose a power $`L(w)`$ of four at least $`Q(v)`$, and set $`b_n=2L(w)`$. Take $`L(w)`$ greater than ten times the absolute value of every prospective output with the new shift omitted, and greater than ten times all earlier outputs anywhere in the tree. The new outputs then lie in
```math
 [1.9L(w),2.1L(w)].
```
Their distances from the old members of $`S(v)`$ lie in $`[1.8L(w),2.1L(w)]`$, so (3) holds by the first fact of Section 2. All outputs other than zero are positive. The shifts respect the divisibilities, since the moduli are increasing powers of four.

These choices can be made one node at a time. Order finite strings of integer rows first by the sum over rows of one plus the sum of their absolute entries, breaking finite ties arbitrarily. Every parent comes earlier. Skip strings with inadmissible rows. Choose the modulus for a node as soon as its own outputs and binary string are known. Thus only finitely many earlier outputs constrain each new scale, even though each node has infinitely many children. Require the scales to increase strictly in this order.

Put $`A_3=\bigcup_v(S(v)\setminus\{0\})`$. Each element lies in exactly one of the disjoint node intervals, namely that of its last row. The gaps between successive intervals tend to infinity.

## 4. Accommodating a countable list

For an array as in (1), at depth $`n-1`$ choose a nonempty finite interval $`H_n`$ after all those already used such that the sums of each of the first $`n`$ columns are divisible by $`Q(v)`$. Two equal prefix sums in the finite group $`(\mathbb Z/Q(v)\mathbb Z)^n`$ give this interval. Follow the child with these sums as its row.

On the infinite path so obtained, (2) gives (1) with $`P_a`$ whenever $`a\le\min I`$. To allow any fixed finite family $`T`$, discard enough initial rows that every remaining row number is at least the index of every polynomial in $`T`$. Renumber the remaining rows from one. A choice $`j_n\le n`$ after renumbering was allowed before, and (1) follows.

## 5. Why a simultaneous choice is impossible

Suppose (2) of the companion theorem holds in $`A_3`$ for all positive sequences and the identity polynomial, with shifts allowed in $`\mathbb Z`$. For each nonempty finite set $`G`$ of positive sequences and $`f\in G`$ write
```math
 x(G,f)=b(G)+\sum_{t\in H(G)} f(t).
```
Let $`D`$ be the set of all these single values. They are in $`A_3`$. For every sequence of positive integers $`d_t`$, two elements of $`D`$ differ by a nonempty finite sum of the $`d_t`$. Indeed take $`G`$ consisting of $`t\mapsto 1`$ and $`t\mapsto 1+d_t`$. In particular $`D`$ is infinite. It is even a J-set with positive shifts. Given a finite list of positive sequences $`f`$, take $`G`$ to consist of the constant one and all the sequences $`f+1`$. Then $`b(G)+|H(G)|`$ is positive by the constant column, and this common shift added to each sum of $`f`$ over $`H(G)`$ gives an element of $`D`$.

We use a second consequence of the simultaneous choice. For every finite $`F\subseteq D`$, every positive modulus $`q`$ and every $`B>0`$ there is $`z>B`$ with
```math
 q\mid z,\qquad z+(\{0\}\cup F)\subseteq A_3 .
\tag{4}
```
Fix one representation of each member of $`F`$. Take a strictly increasing chain of $`q`$ finite sets of sequences, each strictly containing all the representing sets. Include in each two constant sequences with positive values differing by more than $`B`$. Take the larger constant in each set. Its single value exceeds $`B`$ since the smaller one also gives a positive output. Two of the $`q+1`$ partial sums of these single values, starting at zero, coincide modulo $`q`$. Their difference $`z`$ is a sum along a nonempty subchain. Prepending any one of the representing sets gives the other inclusions in (4).

Enumerate $`D`$ and let $`F_l`$ consist of its first $`l`$ elements. Apply (4) with $`q=l!`$ and with $`B`$ so large that $`z_l+(\{0\}\cup F_l)`$ lies in one node interval. Such a threshold exists because the gaps tend to infinity and $`\max F_l`$ is fixed at this step. Denote the node by $`w_l`$. Its depth tends to infinity by the bound $`C_n`$.

**Fixing a path.** We claim that from any infinite subsequence along which the nodes $`w_l`$ have a fixed ancestor at depth $`r-1`$, we can take an infinite subsequence with a fixed ancestor at depth $`r`$. Here the root is common to all, and we discard finitely many terms of depth less than $`r`$. Otherwise each depth-$`r`$ ancestor occurs only finitely often. We can then pass to a subsequence along which the depth-$`r`$ ancestors $`v_l`$ are pairwise distinct. Their scales tend to infinity, and so do their moduli $`Q(v_l)`$ because each has an output at least $`1.9L(v_l)`$.

Every output at $`w_l`$ reduces modulo $`Q(v_l)`$ to a member of $`S(v_l)`$, by truncation of (2) and the divisibility of all later rows and shifts. Hence at most $`C_r`$ residues occur. But when $`l\ge C_r`$ and $`Q(v_l)>\max F_{C_r}`$, the translated set $`z_l+(\{0\}\cup F_{C_r})`$ gives $`C_r+1`$ distinct residues. This proves the claim.

Iterating gives an infinite path $`v_1,v_2,\ldots`$ such that for each $`r`$ infinitely many $`w_l`$ have ancestor $`v_r`$. The binary strings $`s(v_r)`$ determine one infinite sequence $`\omega`$.

For $`x\in D`$ choose $`r`$ with $`Q(v_r)>x`$. Take $`l`$ so large among the indices with this ancestor that $`x\in F_l`$ and $`Q(v_r)\mid l!`$. Then $`z_l+x`$ reduces to $`x`$ modulo $`Q(v_r)`$. By truncation this residue is represented in $`S(v_r)`$, all of whose members are in $`[0,Q(v_r))`$. Thus $`x\in S(v_r)`$.

We have put $`D`$ inside the union of the nested $`S(v_r)`$ on a single path. By (3) its positive differences avoid $`E_\omega`$. This contradicts the first property of $`D`$ applied to $`d_t=4^{c(\omega|t)}`$. This proves the last separation. $`\square`$
