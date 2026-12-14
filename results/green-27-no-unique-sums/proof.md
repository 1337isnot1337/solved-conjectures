# A lower bound for sets without unique sums

Let $`p`$ be an odd prime. In $`\mathbb F_p`$ call a nonempty set **admissible** if every unordered pair in it has a different unordered pair with the same sum. A pair may use the same element twice. Write $`m(p)`$ for the minimum cardinality of an admissible set. [Green's Problem 27](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) asks for its order of growth.

**Theorem.** An inclusion-minimal admissible set of size $`n`$ satisfies

```math
\log p \ll \sqrt n\,(\log\log n)^4
```

for all sufficiently large $`n`$. In particular, for all sufficiently large primes,

```math
m(p) \gg \frac{(\log p)^2}{(\log\log\log p)^8}.
```

All implicit constants are absolute. This is a partial result. The known upper bound has order $`(\log p)^2`$.

**Idea.** Put names on a small number of elements, then express every element by adding and subtracting named ones. The determinant bound charges more for the names whose coefficients grow large. We reserve a small list for expensive operations. The main saving comes from sampling different positions of the relation depending on where its outputs lie. This gives rapid growth of groups of elements, even with some outputs concentrated on a small exceptional set. We leave one free coordinate per group until after the exceptional part is reduced. The crucial restriction is that each element still uses at most one such coordinate, with sign.

## 1. Three costs for coordinates

The starting points are [Xinjie He's argument](https://github.com/xinjiegit/ben_27_formalization) and [Hou and Yang, Sections 2–5](https://arxiv.org/abs/2610.09349). They obtain the lower bound of order $`(\log p/\log\log p)^2`$ by compressing the relations between pairs. We use their rank and rectangle arguments, shared sampling and short forests. We give details to specify the stronger estimates needed here.

Translate an inclusion-minimal admissible set $`A`$ so that $`0\in A`$. Index its elements by their values. On each family of unordered pairs with a given sum, choose a cyclic permutation. Taken together these give a bijection $`\mu`$ of all pairs. It preserves sums, has no fixed point and has disjoint input and output supports at each pair. A **row** means an equality $`a+b=c+d`$ given by $`\mu`$.

Over the rationals, the equations $`z_a+z_b=z_c+z_d`$ have only constant solutions. Indeed the set where a solution is maximal is itself admissible. With $`z_0=0`$ the only solution is zero. Modulo $`p`$ there is the nonzero solution $`z_a=a`$. In particular, taking an independent square system and using the row norm bound $`4`$ gives $`p\le 4^n`$.

### A rectangle fact

For disjoint nonempty $`B,D\subset A`$ with $`|B|+|D|\lt\log_2 p`$, some pair across $`B,D`$ has its image outside that rectangle. Here a rectangle comprises all pairs with one member in each set.

Indeed, otherwise choose a nonempty invariant subrectangle minimizing the sum $`s`$ of its side sizes. In its rational system, the maximizers on each side form an invariant subrectangle. Thus solutions are constant on each side, and the rank is $`s-2`$. Modulo $`p`$ the labels give a third independent solution, since at least one side is nonsingleton. Delete one column on each side and take $`s-2`$ independent rows. Their determinant is nonzero because the deleted positions pin the two constants. It is divisible by $`p`$, yet its absolute value is at most $`2^{s-2}`$ by Hadamard's inequality. This proves the fact.

### A determinant test

We will mark actual labels as coordinates, allowing separate copies if a label is marked twice. Divide the marks into lists $`S,T,W`$. Suppose every label $`a`$ is given as an integer linear form $`f_a`$ in the marks, correct in $`\mathbb F_p`$. Suppose the sums of absolute coefficients in the three lists are bounded by $`H_S,H_T,H_W\ge1`$ respectively. Then

```math
\log p \le \sum_{V\in\{S,T,W\}}|V|\log(6 H_V).
```

To see this, substitute the forms in every row, impose $`f_0=0`$ and, for each mark of label $`a`$, equate that mark to $`f_a`$. Over the rationals all forms must evaluate to zero, hence so must all marks. Modulo $`p`$ there is a nonzero solution. A full-size nonzero minor is divisible by $`p`$. Divide the columns of each list by the corresponding height. Every row then has Euclidean norm at most $`6`$, including the equations defining marks. Hadamard gives the bound. This test allows forms obtained by any valid additions and subtractions, even when the marked labels occur in other formulas.

### Budgets and plan

Set
```math
L=\log n,\qquad r=\frac{\sqrt n}{L^6},\qquad U=\frac{n}{L^6},\qquad G=\sqrt n L^6 .
```
In particular $`U=\sqrt n\,r`$, $`G=n/r`$ and $`UG=n^{3/2}`$. Assume $`n`$ sufficiently large and $`\log p\ge\sqrt n`$, since otherwise the theorem is immediate. We aim for
```math
\begin{array}{ll}
 |S|\ll r\log L, &\log(2H_S)\ll L^6,
 \\ |T|\ll\sqrt U, &\log(2H_T)\ll L,
 \\ |W|\ll\sqrt n\,(\log L)^2, &\log(2H_W)\ll(\log L)^2 .
 \end{array}
```
The height for a list is the sum of absolute coefficients in that list, maximized over the formulas being used and taken at least one.

1. Using $`S`$, combine labels into blocks and remove heavy concentrations among the equations. At most $`2U`$ small blocks will be exceptional.
2. Using $`W`$, assemble the regular blocks into $`O(G)`$ groups in $`O(\log L)`$ rounds. Each group still has one free representative. Another $`O(U)`$ blocks may pass to the exceptions.
3. Using $`T`$ and $`W`$, express all exceptional labels, keeping at most one signed group representative per formula. Use a final $`O(\log L)`$ rounds on those groups.

Until we apply the determinant test, all identities on labels are in $`\mathbb F_p`$ with integer coefficients. Whenever we mark a label, we can use a fresh copy without expanding any earlier expression for it. All occurrences of a free representative refer to an actual label.

## 2. Blocks and concentration

Each block has an actual representative $`x_i`$ in it. Every member is $`x_i`$ plus an **offset** using only $`S`$. Initially all blocks are singletons. A block that reaches size $`(\log_2 p)/3`$ or more is set aside as a root. It can absorb other blocks but no two such roots are joined. Over the entire procedure there are at most $`3n/\log_2 p=O(\sqrt n)`$ such disjoint large blocks when this step finishes. Their representatives will be marked in $`W`$.

A **unit edge** between two representatives expresses their difference using only marks. In this section only $`S`$ is used. Whenever unit edges touch $`t`$ active blocks we can eliminate at least $`t/2`$ active blocks in one step. Take a maximal matching among active vertices, keep one endpoint of each matched edge, and attach each remaining touched unmatched vertex to a matched endpoint or a root. The kept endpoints and roots give the new representatives. Every path used has length at most two, so edge heights bounded by a constant times the old height give the same type of bound for the new offsets.

Suppose $`m>2U`$ active blocks remain, all below the size threshold. For every pair of distinct active blocks $`i,j`$ choose a row across them leaving the rectangle. Written in representatives it has the form
```math
x_i+x_j=x_u+x_v+f,
 \qquad \{u,v\}\ne\{i,j\}.
 \tag{1}
```
The outputs $`u,v`$ may coincide or be roots. The error $`f`$ is a sum of at most four signed offsets. We arrange that **each unordered pair of output blocks occurs at most twice**. Where several input pairs have the same output pair, cycle those input pairs and subtract the equation of the next from each equation. This replaces the output by the next input and at most doubles the error bound. The new outputs are all distinct from one another and the unchanged outputs are all distinct from one another. The new equations still have (1), including its inequality.

For any equation with a common input and output block, cancel it to get a unit edge involving the other input. The edge is nontrivial by (1). Add all such edges and call a block covered if touched by an edge. While fewer than $`U`$ active blocks are covered, do the following whenever possible.

* Find an uncovered active $`i`$ and an output block $`u`$ occurring for at least $`m/r`$ different uncovered partners $`j`$ of $`i`$. Mark $`x_i`$ and $`x_u`$ in $`S`$. For each such partner add the unit edge from $`j`$ to the other output $`v`$. Neither output could equal an input, since both inputs were uncovered. These marks are extra copies and do not by themselves change the blocks.

If at least $`U`$ active blocks have been covered, contract using the short paths above and repeat. For $`t`$ active blocks covered the number of marks is at most $`2tr/m`$, since each operation covers at least $`m/r`$ new partners. The active count drops by at least $`t/2`$. Summing $`t/m`$ over the contractions costs $`O(1+\log(n/U))`$ by comparison with the harmonic sum down to $`2U`$ and allowing the last drop separately. The final noncontracting round costs at most $`2r`$ marks. Each new edge uses $`O(1)`$ old offsets and marks. With $`O(n/U)=O(L^6)`$ contractions we have spent $`O(r\log L)`$ marks and the logarithm of the height is $`O(L^6)`$.

If $`m\le2U`$, send all the active blocks to Section 5 as exceptions. Otherwise send the fewer than $`U`$ covered blocks there. The remaining at least $`m/2`$ active blocks are **regular**. Fix the last equations (1) between them throughout Sections 3 and 4. For each regular $`i`$, any given output block occurs in fewer than $`m/r`$ of these equations with input $`i`$. We count equations containing the block, even if both outputs are equal. This follows from the stopping rule. The bound of two on output-pair multiplicity still applies.

## 3. The sampling estimates

A group will consist of regular block indices. Its weight is their number, regardless of block sizes. Until we discard an index the equation for it is
```math
x_i=\epsilon_i y_B+h_i,\qquad \epsilon_i\in\{-1,1\},
 \tag{2}
```
where $`B`$ is its group, $`y_B`$ is some $`x_j`$ in the group, and $`h_i`$ uses $`S,W`$. Initially the groups are singletons with zero errors.

At the beginning of a round we have groups of weights from $`b`$ to $`3b`$ and at least $`m/4`$ remaining regular indices. Start with $`b=1`$. A block outside this system, including a large block or an index discarded in a previous round, is called external. There are $`O(U)`$ external blocks. We justify these size assumptions below. We call an index in the current groups internal.

### Counting colors in a sample

Consider a bipartite multigraph with $`e`$ edges, each having a color. Take independent samples of the two vertex sets with probabilities $`P,Q`$, testing each vertex independently even when the sets are two copies of the same objects. Count edges with both endpoints selected, with multiplicity. Write $`Y`$ for the count, $`Y_c`$ for the count of color $`c`$ and $`M=PQe`$. If the maximum degrees are $`D_1,D_2`$ and the maximum parallel multiplicity is $`d`$, then
```math
\frac{\mathop{\mathrm{Var}}Y}{M^2}
 \le \frac dM+\frac{D_1}{Pe}+\frac{D_2}{Qe}.
 \tag{3}
```
If within any one color the corresponding bounds are $`D'_1,D'_2,d'`$ and there are at most $`F`$ edges of a color, then
```math
\mathbb E\sum_c Y_c^2
 \le M(d'+QD'_1+PD'_2+PQF).
 \tag{4}
```
Indeed, conditional on a given edge being sampled, count parallel edges, edges sharing one endpoint and disjoint edges. In (3) disjoint edges have zero covariance. If the right side of (3) is at most $`1/16`$, Chebyshev, Markov and Cauchy–Schwarz show that with probability at least $`1/2`$ the number of colors reached is at least
```math
\frac{M}{16(d'+QD'_1+PD'_2+PQF)} .
 \tag{5}
```
Use $`Y\ge M/2`$ and at most four times the expectation bound in (4).

### Four types of indices

For each internal $`i`$ consider all its equations (1) with another internal partner $`j`$. There are at least $`m/5`$ such partners for large $`n`$. Retain at least $`m/20`$ partners of one of the following types, choosing a single type for $`i`$.

1. Both outputs are internal.
2. Both outputs are external.
3. One output is internal and one external. The internal output occurs at most $`4\sqrt m`$ times among the mixed equations for $`i`$.
4. One output is internal and one external. The internal output occurs more than $`4\sqrt m`$ times among the mixed equations for $`i`$.

Here a mixed equation has one output of each kind. In type 4 there are at most $`\sqrt m/4`$ possible internal outputs. For fixed $`i`$ any particular external output therefore occurs at most $`\sqrt m`$ times among its type 4 equations, by the multiplicity bound of two.

Use a sufficiently large fixed constant $`C`$. Every sampled vertex means marking its actual representative in $`W`$. Selecting a group marks just its representative, making all its members available by (2). Probabilities below are less than one for large $`n`$ because $`m\ge2U`$, $`r=o(\sqrt U)`$ and we will only sample with $`b\le r`$.

### A step using type 4

Let $`I`$ be any set of $`t\ge1`$ internal indices of type 4. Use all retained equations with $`i\in I`$, writing $`u`$ for the internal and $`v`$ for the external output. Sample $`j`$ individually with probability $`P=C\sqrt U/m`$ and $`v`$ individually with probability $`Q=C/\sqrt U`$. An equation with both selected gives a relation between $`x_i`$ and $`x_u`$ by (1), using just two new marks and the original error $`f`$. It is an edge from $`i`$ to $`u`$ with error of this bounded size. The expected number of marks for one step is $`O(\sqrt U)`$.

Take $`(j,v)`$ as the bipartite edges, colored by the **individual** index $`u`$. Here $`e\ge tm/20`$ and
```math
D_1\le t,\quad D_2\le t\sqrt m,\quad d\le t,\qquad
 D'_1\le t,\quad D'_2\le4,\quad d'\le4,\quad F\le tm/r .
```
In the bound of four an unordered input pair can appear in both orders, and the given pair of outputs comes from at most two unordered inputs. Also $`j`$ determines the equation for fixed $`i`$. The last bound uses the endpoint cutoff from Section 2.

Now $`M\ge C^2t/20`$ and (3) is $`O(1/C)`$. For $`t\le r`$ the denominator in (5) is $`O(1+C^2t/r)`$, since $`Qt=o(1)`$ for fixed $`C`$. Thus with probability at least $`1/2`$ we reach at least
```math
c\min\{C^2 t,r\}
 \tag{6}
```
distinct indices for an absolute $`c>0`$. All choices of $`I`$ may depend on past samples if the step uses fresh samples.

### Steps using the first three types

We claim that from any $`\lceil b/8\rceil`$ internal indices of a common type 1, 2 or 3 we can reach at least
```math
c\min\{C^2 b,r/b\}
 \tag{7}
```
distinct **groups** with probability at least $`1/2`$, decreasing the absolute constant $`c`$ if needed. The new edges express an index in the chosen set as plus or minus an index of a reached group, up to marks and old errors. The expected number of marks is $`O(\sqrt n)`$ per sample. For each type the same samples can be used for all choices of the starting set.

**Type 1.** Use just one starting index $`i`$. For each of its retained equations designate one output $`v`$, leaving $`u`$ as the other output. Make the designations so that each block occurs as $`v`$ at most $`4\sqrt m`$ times. Indeed there are at most $`\sqrt m/2`$ blocks occurring in more than $`4\sqrt m`$ output pairs for this $`i`$. Designate a less frequent endpoint whenever possible. Among pairs with both endpoints frequent, each endpoint occurs at most $`2(\sqrt m/2)`$ times by the bound of two, including loops.

Sample the individual partner $`j`$ with probability $`P=C/\sqrt m`$ and the group of $`v`$ with probability $`Q=Cb/\sqrt m`$. This costs $`O(\sqrt m)`$ in expectation since there are at most $`m/b`$ groups. Color by the group of $`u`$. We have $`e\ge m/20`$ and
```math
D_1=d=D'_1=d'=1,\quad D_2\le12b\sqrt m,\quad
 D'_2\le18b^2,\quad F\le3bm/r .
```
For the within-color bound on the second side, specifying both output groups leaves at most $`(3b)^2`$ ordered choices of block indices and multiplicity at most two per pair. The bound on $`F`$ uses the endpoint cutoff. The new relation follows by using the marked representative of the group of $`v`$ in (2). With $`M\ge C^2b/20`$, (3) is $`O(1/C)`$ and the denominator in (5) is $`O(1+C^2 b^2/r)`$. This proves (7).

**Types 2 and 3.** Use the entire starting set. Sample both output indices, individually and on separate sides. For type 2 use $`P=Q=C/r`$ in a fixed ordering of the two outputs. For type 3 use $`P=C/\sqrt m`$ for the internal output and $`Q=C/r`$ for the external one. In either case the cost in expectation is $`O(\sqrt m+U/r)=O(\sqrt n)`$. The color is the group of $`j`$, and the resulting relation comes from the sum of the two inputs.

Here $`e\ge bm/160`$ and $`d\le4`$ by (1) and the two possible input orders. On an external side the degree is at most $`bm/r`$ by the endpoint cutoff. On an internal side it is at most $`4b\sqrt m`$ by the type 3 condition. Thus $`M\ge C^2 b/160`$ and (3) is $`O(1/C)`$. Each color accounts for at most $`3b^2`$ equations, so we may use $`D'_1,D'_2,F\le3b^2`$ and $`d'\le4`$. The denominator in (5) is again $`O(1+C^2 b^2/r)`$. This proves the claim.

All constants in (6) and (7) can be taken uniform for all large fixed $`C`$ and sufficiently large $`n`$ depending on $`C`$. In particular the savings for large $`b`$ in (7) use the within-color multiplicity estimates.

## 4. Growing the regular groups

Take $`c`$ as in (6) and (7), with $`0\lt c\le1`$. Fix $`C`$ so large that $`c C^2\ge 10^4`$. Choose a sufficiently small absolute $`\delta>0`$. Stop as soon as $`b\ge\delta r`$. Otherwise set
```math
k=\left\lceil 2\min\{b,r/b\}^{1/3}\right\rceil,\qquad R=12kb .
```
We can and do require $`R\le c r/10`$ and $`c\min\{C^2 b,r/b\}\ge4k`$. Indeed $`k\le3\min\{b,r/b\}^{1/3}`$ and $`kb/r\le3\delta^{2/3}`$. Also $`r/b\ge1/\delta`$.

**One trial.** Draw a common sequence of $`\lceil100L\rceil`$ fresh type 4 samples, then independent samples for each of types 1, 2 and 3. The expected cost is $`O(L\sqrt U+\sqrt n)=O(\sqrt n)`$. We show that each fixed group $`B`$ reaches at least $`k`$ **other** groups with probability at least $`1/4`$.

Begin with all the individual indices in $`B`$ reached. During the type 4 steps keep every reached index. Stop the exploration if at least $`R`$ indices have been reached, or if at least $`\lceil b/8\rceil`$ of one of the first three types have been reached. Otherwise at least half the reached indices are of type 4, since there are at least $`b`$ reached indices. Use those indices as $`I`$ in the next step. By (6), with conditional probability at least $`1/2`$ we at least double the total number reached. In fact $`t\le R\le cr/10`$, so (6) gives at least $`4t`$. No splitting or change of the current groups is involved.

The probability of stopping within the allotted steps is at least $`1/2`$ for large $`n`$. For example, the expected time to stop is at most $`2\lceil\log_2 n\rceil+2`$, since each further doubling or stop takes at most two steps in expectation. At the first stopping condition there are at least $`R/(3b)=4k`$ groups represented. At the second one use (7) on the reached indices of the indicated type. Conditional on the exploration this gives at least $`4k`$ groups with probability at least $`1/2`$.

Every reached index used here has a path from some index of $`B`$ with $`O(L)`$ edges using the original errors and individual marks, followed by at most one edge from (7). Only this last edge can use a sampled group. Thus (2) gives a signed relation between $`y_B`$ and each destination representative with error height at most a factor $`O(L)`$ times the previous bound in each list. To see the additive cost along a path, substitute the edges in order. Each intermediate unknown occurs with coefficient $`1`$ or $`-1`$ and the accumulated error is a signed sum of the edge errors. The exploration can be done separately for each group using the common samples. We only need its marginal success probability.

**One round.** Take $`\lceil100\log L\rceil`$ independent trials. Form an undirected graph of the signed relations obtained between different groups. The expected total weight of vertices of degree less than $`k`$ is at most $`n/L^{20}`$ since the failure probability per vertex is at most $`(3/4)^{100\log L}`$. By Markov's inequality we can arrange low-degree weight at most $`4n/L^{20}`$ and mark cost $`O(\sqrt n\log L)`$ simultaneously.

Choose a maximal family of vertex-disjoint stars each having $`k`$ leaves. Every remaining vertex of degree at least $`k`$ has a neighbor in a selected star, by maximality. Attach each such vertex to one such star. Send any unassigned vertices to Section 5 as their original regular blocks. We can ignore their group expressions. Marks made during the trials remain valid even if taken from discarded blocks.

Each enlarged star has weight at least $`kb`$ and diameter at most four along the chosen edges. Split its individual indices into groups of weights between $`kb`$ and $`3kb`$ by taking successive batches of $`kb`$ and appending a last short batch to the preceding one. Take a representative from each new group. Paths within the star give (2) with heights increased by a factor $`O(L)`$, even if they use indices in another batch.

Set $`b`$ to $`kb`$ and repeat. For $`b\le\sqrt r`$ the new $`b`$ is at least $`2 b^{4/3}`$. For $`b>\sqrt r`$ the ratio $`r/b`$ drops at least as fast as replacing it by half its two-thirds power. Thus there are $`O(\log L)`$ rounds. At most $`O(n\log L/L^{20})=o(U)`$ indices are discarded, which justifies the assumptions on group coverage and external counts in Section 3, also for every initial segment of rounds.

We have used $`O(\sqrt n(\log L)^2)`$ marks of $`W`$. The logarithmic height cost is $`O((\log L)^2)`$ per list. This leaves at most $`n/(\delta r)=O(G)`$ **free** group representatives. At this point we do not mark those representatives.

## 5. Exceptions with a free coordinate

There are at most $`K_0=4U`$ exceptional blocks, each with an actual representative and original offsets in $`S`$. Let $`y_1,\ldots,y_g`$ be the free group representatives from Section 4, $`g=O(G)`$. Any label outside the exceptional blocks now has the form
```math
z=\xi+h,\qquad
 \xi\in\{0,\pm y_1,\ldots,\pm y_g\},
 \tag{8}
```
where $`h`$ is a form in the marks. This includes large blocks by marking their representatives in $`W`$. If Section 2 went directly here, $`g=0`$.

Our goal in this section is (8) for **all** labels. It is essential to have at most one signed free coordinate per expression. The exception procedure runs in phases. Within a phase:

* Labels with (8) at the start are **old**. Freeze their expressions. We may trade a signed free coordinate for a new mark of that same representative when needed.
* All other labels are in ordinary blocks, active or parked. They have offsets using only $`S,T`$ around an actual representative. Call such offsets pure. A newly expressed block can be parked for the rest of the phase. Its representative has a formula (8), but as an output of a later row in this phase it is treated as an ordinary representative. In particular we may mark it without expanding its formula.
* When an active block reaches the size threshold of Section 2, mark its representative in $`W`$ and park it. Throughout this section the blocks so parked are disjoint, costing $`O(\sqrt n)`$ marks by the size threshold. Attachments to parked blocks change only the attached offsets, keeping the parked representative.

At the end of a phase the parked blocks become old using their stored formulas, and the remaining active blocks carry over. Thus growth of heights in $`W`$ will be charged once per phase, even if there are many contractions in one phase.

### 5.1. Ordinary contractions

We first give a procedure for equations involving only ordinary blocks. Suppose there are $`m`$ active blocks and at most $`K`$ ordinary blocks with $`m\le K`$. For this procedure alone we also allow some fully fixed labels whose expressions in marks are counted as pure. This version will be used in Section 6.

For each unordered pair of active blocks choose a departing row as in Section 2. Express the inputs by their representatives and move all pure terms into the error. An ordinary output contributes its representative, and a fixed label goes into the error. If at least half the rows have only ordinary or fixed outputs, a positive proportion of active vertices can be covered by unit edges at a cost of $`O(K/\sqrt m)`$ new pure marks. Here and below positive proportions are absolute and we take $`m`$ sufficiently large.

Indeed, at least $`m/8`$ active indices $`i`$ have at least $`m/8`$ partners $`j`$ of this kind, by summing degrees. Cancel any common ordinary output and input to give a unit edge from the other input. For a fixed output use the zero root. The unit edges are nontrivial by departure. If these already cover $`m/32`$ active vertices, use them. Otherwise each of at least $`m/8-m/32`$ uncovered indices $`i`$ still has $`m/16`$ partners after removing covered vertices and canceled rows. Neither ordinary output of a retained row equals either input.

Take two independent samples of all ordinary representatives with probability $`1/\sqrt m`$, marking them as pure. If $`m/32`$ of the retained rows for a given $`i`$ have at most one ordinary output, sampling any of their partners in the first sample gives a unit edge incident to $`i`$, with probability bounded below.

Otherwise group at least $`m/32`$ rows by the unordered pair of ordinary outputs. Within each group subtraction of two equations gives a unit edge between the two partners. If these cover at least $`m/64`$ active vertices we may just use them. Otherwise we have at least $`m/64`$ distinct output pairs. Use one row per pair. As in type 1 in Section 3, designate one output in each pair so that each representative is designated at most $`4\sqrt m`$ times. The probability of sampling both a partner and its designated output, on separate sides, is bounded below. Indeed in (3) we have $`e\ge m/64`$, $`D_1=d=1`$, $`D_2\le4\sqrt m`$ and both probabilities $`1/\sqrt m`$. A bounded relative variance implies positive hit probability by $`\Pr(Y>0)\ge(\mathbb E Y)^2/\mathbb E Y^2`$. A hit gives a unit edge from $`i`$ to the remaining output, also valid for double outputs.

Unless we have already covered a positive proportion deterministically, linearity of expectation gives expected coverage at least $`c_0m`$ for an absolute $`c_0>0`$. The expected mark cost is $`2K/\sqrt m`$. Since coverage is at most $`m`$, discarding samples costing more than $`8K/(c_0\sqrt m)`$ loses at most $`c_0m/4`$ in expected coverage. Use a good sample and contract by the short forest of Section 2, with parked blocks as roots. This decreases $`m`$ by a fixed proportion. The pure height grows by at most a constant factor, since each edge uses a bounded number of old pure terms and marks.

In the exception procedure the new pure marks in this step are in $`T`$. No fixed labels are needed here since all labels are either old or ordinary.

### 5.2. Parking with old outputs

If at least half the rows have an old output, call these the mixed rows. In this case all new marks will be in $`W`$. Each parked representative will use at most one signed free coordinate. Its error will use a bounded number of old error forms, pure terms and new marks. The ordinary offsets stay pure.

Use the same degree and cancellation reductions as in Section 5.1. A cancellation now expresses the other input in terms of one old label and pure offsets, so it can be parked. Unless this covers $`m/32`$ active vertices, at least $`m/8-m/32`$ indices $`i`$ have at least $`m/16`$ retained partners $`j`$ with no ordinary output equal to either input.

Take parameters
```math
m^{-1/3}\le q\le1,\qquad a=\frac1{\sqrt{mq}},\qquad
 D=\frac1{a q}=\sqrt{\frac m q}=ma .
 \tag{9}
```
Make two independent samples of all ordinary representatives with probability $`a`$. Independently sample the $`g`$ free coordinates with probability $`q`$. Mark each sample in $`W`$. For bookkeeping assign every old label its **color** from (8), including its sign and allowing color zero. A sampled coordinate makes both signs available, and zero is always available. One may use independent probability-$`q`$ tests for each signed color and mark the underlying coordinate on either success. We use this latter convention, with a dummy test for zero. Thus the expected cost is at most $`2Ka+2gq`$.

Fix an indicated $`i`$.

**Two old outputs.** Suppose at least $`m/32`$ partners have two old outputs. Order the two colors in each row in any fixed way. Call a first or second color frequent in its position if it occurs more than $`mq`$ times there. If at least $`m/128`$ partners have an infrequent color in a common position, apply (3) to their partner and this color with probabilities $`a,q`$. We have $`D_1=d=1`$, $`D_2\le mq`$ and $`e\gg m`$. The relative variance is bounded since $`maq=\sqrt{mq}\ge1`$. A hit gives an expression for $`x_i`$ from the sampled partner and the two old labels with at most one remaining signed coordinate.

Otherwise there are at least $`m/64`$ partners with both colors frequent. Group these by their ordered pair of colors, giving at most $`q^{-2}`$ groups. In each group mark one partner as a pivot in $`W`$ and subtract its equation from the others. This cancels $`x_i`$ and both signed coordinates and covers all the partners. The pivot itself is available. This deterministic alternative costs at most $`q^{-2}\le ma\le Ka`$, by $`mq^3\ge1`$. It is used for a single $`i`$ and already covers a positive proportion.

**One old output.** In the other case at least $`m/32`$ partners have one old output and one ordinary output $`v_j`$. Group by $`v_j`$. If at least $`m/64`$ partners belong to groups of size at most $`D`$, test these $`j`$ and $`v_j`$ in the two ordinary samples. In (3) the parameters are $`P=Q=a`$, $`D_1=d=1`$, $`D_2\le D=ma`$, $`e\gg m`$. We have $`ma^2=1/q\ge1`$, so a hit again has probability bounded below. It expresses $`x_i`$ using one old label.

Otherwise at least $`m/64`$ partners belong to groups of size $`s>D`$. Within one such group the equations have the form
```math
x_i+x_j=x_v+\xi_j+h_j,
```
where $`\xi_j`$ is a signed coordinate or zero, and $`h_j`$ consists of one old error and pure terms. We want to cover a positive fraction of the partners in expectation by subtracting within the group.

* If at least half the partners are in color classes of size at least $`1/a`$, each such class has probability at least $`1-\exp(-1)`$ of having a sampled pivot partner. Subtract its equation from the others in its class. The signed coordinate cancels, so all partners of that class can be parked on this event.
* Otherwise take the at least $`s/2`$ partners in smaller color classes. Test the partner with probability $`a`$ and its color with probability $`q`$. Here $`e\ge s/2`$, $`D_1=d=1`$ and $`D_2\le1/a`$. Since $`s a q\ge1`$, (3) again gives bounded relative variance. A hit supplies a sampled partner $`j_0`$ with available color $`\xi_{j_0}`$. Now use
```math
x_j=x_{j_0}+\xi_j-\xi_{j_0}+h_j-h_{j_0}
```
for every partner in the group. Only $`\xi_j`$ may still be free.

In either case the pivot can use its own mark. Summing the expectations over these disjoint groups for this one $`i`$ gives expected coverage $`\gg m`$.

If we have no alternative giving positive-proportion coverage for one $`i`$, each indicated $`i`$ has a positive absolute probability of being covered itself. As in Section 5.1 the common samples can therefore achieve a fixed proportional decrease with $`O(Ka+gq)`$ new marks. Park the covered blocks with one chosen formula apiece, even when other formulas were available. The argument only ever uses a sampled ordinary representative through its actual mark. Thus no parked formula is substituted into another in the same phase.

### 5.3. Scheduling the costs

Use
```math
K_{h+1}=\frac{K_h^{3/2}}{2\sqrt{K_0}} .
```
Begin phase $`h`$ with at most $`K_h`$ active blocks and none parked. Use $`K=K_h`$ as the bound for all ordinary blocks and run rounds until $`m\le K_{h+1}`$. At any time when $`m\le\sqrt n`$ we finish this section by marking the remaining active representatives in $`W`$. Ordinary counts never increase. Active counts decrease by a fixed proportion in every round. Thus there are $`O(L)`$ rounds in total. Since $`K_0/K_{h+1}=2(K_0/K_h)^{3/2}`$, there are $`O(\log L)`$ phases, including a possible last partial one.

In Section 5.2 take
```math
q=\max\left\{m^{-1/3},\left(\frac{K^2}{G^2m}\right)^{1/3}\right\}.
```
Indeed $`K^2/(G^2m)\le 2\sqrt{KK_0}/G^2=o(1)`$ because $`m>K_{h+1}`$ during each round. Thus (9) holds and
```math
Ka+gq\ll (GK^2/m)^{1/3}+Gm^{-1/3}.
```
Summing the first term over one phase costs at most a constant times
```math
\left(\frac{G K_h^2}{K_{h+1}}\right)^{1/3}
 = (2G K_0)^{1/3}(K_h/K_0)^{1/6},
```
using the geometric decrease of $`m`$. The sum over phases is $`O(\sqrt n)`$ since $`K_{h+1}\le K_h/2`$ and $`G K_0=4n^{3/2}`$. The second term over **all** rounds costs $`O(G n^{-1/6})=o(\sqrt n)`$ by the same decrease and the cutoff $`\sqrt n`$. The marks in $`T`$ from Section 5.1 cost
```math
O\left(\sum_h K_h/\sqrt{K_{h+1}}\right)
 = O\left(K_0^{1/4}\sum_h K_h^{1/4}\right)
 = O(\sqrt U).
```

The pure heights for $`S,T`$ grow by at most a constant factor per round. The old heights in each list grow at phase boundaries by at most a constant times the maximum of the initial old height for that phase and the largest pure height in the phase. Indeed a parked block uses at most two old label errors, new marks and a bounded number of pure terms, including its final offsets. For $`W`$ there are no pure terms. This costs $`O(L)`$ extra in the logarithms for $`S,T`$ and $`O(\log L)`$ for $`W`$. We have now proved (8) for all labels.

## 6. Finishing the groups

Fix the labels with no free coordinate in (8) by using their formulas. For each $`y_j`$, split the other labels by the sign of that coordinate. This gives at most $`2g=O(G)`$ blocks, each with ordinary differences given by forms in marks, since the same signed coordinate cancels. Choose an actual representative in each block by taking any one member. From here on all marked forms count as pure, including those in $`W`$.

Whenever a block reaches the size threshold, mark its representative in $`W`$ and fix all its members. The blocks so fixed in this section are disjoint and cost $`O(\sqrt n)`$ marks. As long as there are $`m>\sqrt n`$ active blocks, apply Section 5.1 with $`K=m`$ and the additional marks in $`W`$. All outputs are now ordinary or fixed. This takes $`O(\log L)`$ rounds because $`G/\sqrt n=L^6`$. The mark cost is $`O(\sqrt G)`$ by geometric decrease and the heights grow by at most a constant factor per round. Mark the final at most $`\sqrt n`$ representatives in $`W`$.

Every label now has a form in marks only. The budgets in Section 1 hold. Applying the determinant test gives
```math
\begin{aligned}
 \log p
 &\ll (r\log L)L^6+\sqrt U\,L+\sqrt n(\log L)^4
 \\ &\ll \sqrt n(\log\log n)^4 .
 \end{aligned}
```
For $`n=m(p)`$ we have $`n\to\infty`$ by $`p\le4^n`$. If $`n\ge(\log p)^2`$ there is nothing to show. Otherwise $`\log n\le2\log\log p`$, so substitution into this inequality proves the claimed lower bound.

[Sources and audit](audit.md) · [Finite checks](check.py) · [Further counts](sampling_check.py) · [Project issue](https://github.com/1337isnot1337/solved-conjectures/issues/1593)
