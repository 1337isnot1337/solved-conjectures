# A lower bound for sets without unique sums

Let $`p`$ be an odd prime. In $`\mathbb F_p`$ call a nonempty set **admissible** if every unordered pair in it has a different unordered pair with the same sum. A pair may use the same element twice. Write $`m(p)`$ for the minimum cardinality of an admissible set. [Green's Problem 27](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=16) asks for its order of growth.

**Theorem.** An inclusion-minimal admissible set of size $`n`$ satisfies

```math
\log p \ll \sqrt{n\log n}\,(\log\log n)^3
```

for all sufficiently large $`n`$. In particular, for all sufficiently large primes,

```math
m(p) \gg \frac{(\log p)^2}{(\log\log p)(\log\log\log p)^6}.
```

All implicit constants are absolute. This is a partial result. The known upper bound has order $`(\log p)^2`$.

## 1. Two costs for coordinates

The starting points are [Xinjie He's argument](https://github.com/xinjiegit/ben_27_formalization) and [Hou and Yang, Sections 2–5](https://arxiv.org/abs/2610.09349). They obtain the lower bound of order $`(\log p/\log\log p)^2`$ by compressing the relations between pairs. We use their rank and rectangle arguments, shared sampling and short forests. We give details to specify the stronger estimates needed here.

Translate an inclusion-minimal admissible set $`A`$ so that $`0\in A`$. Index its elements by their values. On each family of unordered pairs with a given sum, choose a cyclic permutation. Taken together these give a bijection $`\mu`$ of all pairs. It preserves sums, has no fixed point and has disjoint input and output supports at each pair. A **row** means an equality $`a+b=c+d`$ given by $`\mu`$.

Over the rationals, the equations $`z_a+z_b=z_c+z_d`$ have only constant solutions. Indeed the set where a solution is maximal is itself admissible. With $`z_0=0`$ the only solution is zero. Modulo $`p`$ there is the nonzero solution $`z_a=a`$. In particular, taking an independent square system and using the row norm bound $`4`$ gives $`p\le 4^n`$.

### A rectangle fact

For disjoint nonempty $`B,D\subset A`$ with $`|B|+|D|\lt\log_2 p`$, some pair across $`B,D`$ has its image outside that rectangle. Here a rectangle comprises all pairs with one member in each set.

Indeed, otherwise choose a nonempty invariant subrectangle minimizing the sum $`s`$ of its side sizes. In its rational system, the maximizers on each side form an invariant subrectangle. Thus solutions are constant on each side, and the rank is $`s-2`$. Modulo $`p`$ the labels give a third independent solution, since at least one side is nonsingleton. Delete one column on each side and take $`s-2`$ independent rows. Their determinant is nonzero because the deleted positions pin the two constants. It is divisible by $`p`$, yet its absolute value is at most $`2^{s-2}`$ by Hadamard's inequality. This proves the fact.

### A determinant test

We will mark actual labels as coordinates, allowing separate copies if a label is marked twice. Call two lists of marks $`S,W`$. Suppose every label $`a`$ is given as an integer linear form $`f_a`$ in the marks, correct in $`\mathbb F_p`$. Suppose the sums of absolute coefficients in the two lists are bounded by $`H_S,H_W\ge1`$ respectively. Then

```math
\log p \le |S|\log(6 H_S)+|W|\log(6 H_W).
```

To see this, substitute the forms in every row, impose $`f_0=0`$ and, for each mark of label $`a`$, equate that mark to $`f_a`$. Over the rationals all forms must evaluate to zero, hence so must all marks. Modulo $`p`$ there is a nonzero solution. A full-size nonzero minor is divisible by $`p`$. Divide the columns of each list by the corresponding height. Every row then has Euclidean norm at most $`6`$, including the equations defining marks. Hadamard gives the bound. This test allows forms obtained by any valid additions and subtractions, even when the marked labels occur in other formulas.

### Budgets

Set

```math
L=\log n,\qquad r=\sqrt{n/L},\qquad U=r^2.
```

We assume $`n`$ sufficiently large and $`\log p\ge \sqrt{nL}`$, since the other case is immediate. We will obtain

```math
\begin{array}{ll}
|S|\ll r\log L, & \log(2H_S)\ll L,
\\ |W|\ll (n/r)(\log L)^2, & \log(2H_W)\ll\log L.
\end{array}
```

The second list can be larger because its coefficients stay small. The proof has three steps.

1. Remove high concentrations using marks in $`S`$. The remaining blocks split into a regular part and at most $`2U`$ exceptions.
2. Sample original labels into $`W`$ and join many regular blocks at a time. This uses only $`O(\log L)`$ successive rounds of substitutions. We allow another $`O(U)`$ exceptions.
3. Deal with the exceptions using $`S`$. Within each of $`O(\log L)`$ phases we retain representatives for the blocks just expressed. This keeps the cost in the $`W`$ columns small even over $`O(L)`$ rounds.

Until the last determinant test, all identities about labels are in $`\mathbb F_p`$. All coefficients we construct are integers.

## 2. Blocks and unit edges

An active block has an actual representative $`x`$ belonging to that block. Its labels have the form $`x+g`$, where $`g`$ involves only marks of $`S`$, with zero offset for the representative. A block can be removed from activity by marking its representative in $`S`$. Its members then use only $`S`$ and will be called fixed. Start with all singleton blocks.

Whenever an active block has size at least $`(\log_2 p)/3`$, fix it in this way. The blocks so removed are disjoint, so the total charge for this rule over the whole proof is $`O(n/\log p)=O(r)`$. For every two remaining active blocks $`i,j`$, choose one row whose input is across them and whose output leaves the rectangle. The rectangle fact ensures this is possible. Within a round make a single choice per unordered block pair. In particular the unordered pairs of **actual output labels** are distinct, by bijectivity of $`\mu`$.

We use a **unit edge** for an identity between two representatives saying that their difference is a form in $`S`$. A fixed root has representative zero. In the last step we also use inactive roots with their own representatives. If unit edges touch $`t`$ active vertices, they allow at least $`t/2`$ active vertices to be eliminated in a single round. Indeed take a maximal matching on the active vertices, keep one endpoint of each matched pair and attach every remaining touched unmatched vertex to a matched endpoint or a root. Unmatched vertices have no edges to each other. Matched endpoints are at distance at most one from the kept endpoint. Thus every vertex uses a path of length at most two. A block joined to a root ceases to be active. Otherwise take the union of blocks with the kept representative. Every offset remains supported on $`S`$. If the previous offsets and fixed-label forms have coefficient sum at most $`H\ge1`$ and each edge has cost $`O(H)`$, the new bound is $`O(H)`$.

## 3. Removing concentrations

Suppose there are $`m\gt2U`$ active blocks after fixing the large ones. Choose rows as above and start a graph of unit edges. If an output touches one of its input blocks, cancellation gives a unit edge from the **other** input block to the block of the remaining output or to the fixed root. The edge is nontrivial because the row leaves the rectangle. Include every such edge.

Call an active block covered if touched by an edge. While fewer than $`U`$ are covered, perform the following operation if possible.

* Find an active block $`i`$ and an actual output label $`c`$ such that for at least $`m/r`$ distinct currently uncovered partners $`j`$, the chosen row for $`i,j`$ has output $`\{c,d\}`$ with $`d`$ outside $`j`$.
* Mark $`x_i`$ and $`c`$ in $`S`$. Add the unit edges from all these $`j`$ to the blocks of $`d`$ or to the root if $`d`$ is fixed. Indeed $`x_i+g_a+x_j+g_b=c+d`$ gives $`x_j-d=c-x_i-g_a-g_b`$. The marks are extra copies of actual labels. They need not change the partition.

If at least $`U`$ blocks are covered, contract with the short forest from Section 2 and repeat with the new blocks. If there are $`t`$ covered vertices, the cost in marks for the round is at most $`2tr/m`$ since each operation covers at least $`m/r`$ new vertices. The active count drops by at least $`t/2`$. There are $`O(n/U)=O(L)`$ such rounds. The sum of $`t/m`$ is $`O(1+\log(n/U))`$ by charging each drop against the harmonic sum down to $`2U`$ and allowing the last drop separately. If a round ends without contracting, its mark cost is at most $`2r`$. All edge costs are at most a constant times the previous height. Including the large-block rule, we have spent $`O(r\log L)`$ marks and the height in $`S`$ is $`\exp(O(L))`$.

If we reach $`m\le2U`$, send all active blocks to Section 5. Otherwise the final round stopped with fewer than $`U`$ covered vertices. Send those covered vertices to Section 5. Call the remaining $`s\ge m/2`$ blocks regular. They have the following property.

**Endpoint bound.** For each regular $`i`$ and each actual label $`c`$, fewer than $`m/r`$ regular partners $`j`$ have $`c`$ in their chosen output.

Indeed for two uncovered inputs neither output can touch either input block, since otherwise one input would be covered by cancellation. The stopping rule therefore applies to every occurrence of $`c`$ in such a row. The parameter $`m`$ and these chosen rows are now held fixed throughout Section 4.

## 4. Sampling both outputs

The goal is to express the representatives of almost all regular blocks using few marks in $`W`$. In this section a group is a set of regular block indices. Its weight is the number of these indices, regardless of their original block sizes. Keep a representative $`y_B`$ for each group $`B`$ so that every original representative it contains has the form

```math
x_i=\epsilon_i y_B+h_i,\qquad \epsilon_i\in\{-1,1\},
```

where $`h_i`$ uses marks of $`S,W`$. Initially the groups are singletons and $`h_i=0`$. Rows always use the original regular blocks, so no new rectangle assertion is needed for these groups.

At the beginning of a round suppose the group weights are between $`b`$ and $`3b`$ and at least $`s/2`$ regular indices remain. Start with $`b=1`$. Stop as soon as $`b\ge r/16`$. Fix a sufficiently large absolute constant $`C`$ and put $`q=C/r\lt1`$.

In one trial take two independent random subsets of the **original labels** of $`A`$, selecting each label in each with probability $`q`$ independently. Mark the two subsets in $`W`$. Order the outputs of each chosen row in any fixed manner. For $`i,j`$ in different groups draw an edge between their groups if the first output was in the first sample and the second in the second sample. This includes equal outputs. Because the input offsets are known, such an edge expresses one group representative as plus or minus the other, with an error form supported on marks.

### A second moment with destination groups

Fix a group $`B`$. Use all the chosen rows from $`i\in B`$ to a remaining $`j`$ outside $`B`$. Their ordered outputs form a simple bipartite graph on two copies of $`A`$. This uses the distinctness of the actual unordered outputs. Its number of edges $`e`$ and maximum degree $`D`$ satisfy

```math
e\ge bm/8,\qquad D\le3bm/r.
```

Indeed there are at least $`m/4`$ remaining indices, $`3b=o(m)`$, and the endpoint bound applies separately to each $`i`$ in $`B`$. Color each edge by the group of $`j`$. A color has at most $`9b^2`$ edges.

Let $`Y`$ count sampled edges, $`Y_J`$ those of color $`J`$, and $`M=\mathbb E Y=q^2 e`$. Each edge shares an endpoint with at most $`2D`$ others, and disjoint edges have independent indicators. Consequently

```math
\frac{\mathop{\mathrm{Var}}Y}{M^2}\le\frac{1}{M}+\frac{2D}{q e}
\le \frac{8r^2}{C^2 b m}+\frac{48}{C}.
```

Similarly, within each color we may bound the joint probability for any two distinct edges by $`q^3`$, giving

```math
\mathbb E\sum_J Y_J^2\le M(1+9b^2q).
```

By Chebyshev and Markov, with probability at least $`1/2`$ we have $`Y\ge M/2`$ and $`\sum_J Y_J^2\le4M(1+9b^2q)`$, on choosing $`C`$ large enough. By Cauchy–Schwarz the number of distinct neighbors is then at least

```math
\frac{M}{16(1+9b^2q)}
\ge \frac{C^2 b m}{128r^2(1+9Cb^2/r)}
\ge \frac{C}{1280}\min\{b,r/b\}.
```

Here $`m\ge r^2`$, $`C\ge1`$ and $`1+9u\le10\max\{1,u\}`$. Choose $`C`$ to make the last coefficient at least $`16`$.

### Growing the groups

Take $`T=\lceil 10\log_2 L\rceil`$ independent trials and use their union of edges. Put

```math
k=\left\lceil 2\sqrt{\min\{b,r/b\}}\right\rceil.
```

A group has fewer than $`k`$ neighbors with probability at most $`2^{-T}`$. The expected total weight of such groups is at most $`n/L^{10}`$, and the expected number of new marks is at most $`2Tnq`$. By Markov there is a choice with low-degree weight at most $`4n/L^{10}`$ and mark cost at most $`8Tnq`$.

Choose a maximal collection of disjoint stars, each with $`k`$ leaves. Any unselected vertex of degree at least $`k`$ has a neighbor in a selected star, by maximality. Assign each such vertex to one such star. Pass the unassigned vertices to Section 5, reverting to their original regular blocks. Each enlarged star has radius at most two and weight at least $`kb`$. Split it into groups of weight between $`kb`$ and $`3kb`$. To do this take individual regular indices in any order in batches of $`kb`$ and combine a last short remainder with the preceding batch. Here $`b,k`$ are integers. Every new group uses a representative from one of its own indices. Any two of its indices belonged to old groups at distance at most four in the enlarged star, and the paths may use other groups. Their identities are available even if the star is split.

Set $`b`$ to $`kb`$ and repeat. If $`b\le\sqrt r`$ it increases at least to $`2b^{3/2}`$. Once $`b\gt\sqrt r`$, the ratio $`r/b`$ decreases at least as fast as replacing it by half its square root. Thus the number of rounds is $`O(\log L)`$. The total weight passed to Section 5 is $`O(n\log L/L^{10})=o(U)`$, justifying inductively the assumption that at least $`s/2`$ indices remain. In each round two input offsets, two sampled labels, a path of length at most four and a change to a group representative multiply each height bound by at most an absolute constant, taking both bounds initially at least one. In particular the height in $`W`$ is $`L^{O(1)}`$.

Mark one representative per final group in $`W`$. The final charge is $`O(n/r)`$, and the total in this step is $`O((n/r)(\log L)^2)`$. All labels of retained regular blocks now have the required forms. Every block set aside still has its original pure offset in $`S`$, since we can ignore all subsequent group identities for its inputs. Any marks made in the meantime remain actual labels, including those from blocks set aside.

## 5. The exceptions

There are now at most $`K_0=4U`$ active blocks with offsets supported on $`S`$, in addition to fixed labels and labels already expressed in Section 4. We will use $`O(\sqrt{K_0})`$ further marks of $`S`$ besides the large-block rule. The important point is to let coefficients in $`W`$ grow only once per phase.

At the beginning of a phase call the already expressed nonfixed labels **old**. Keep this class unchanged during the phase. When an active block is expressed using old labels we may set it aside for the rest of this phase, retaining its actual representative and pure offsets in $`S`$. Call these blocks parked. The representative of a parked block will use at most two signed old labels plus a form in $`S`$. We may attach more blocks to it via unit edges, keeping that representative. A parked block is neither active nor old. At a phase boundary all parked labels become old by substitution. Only active blocks carry over as unresolved.

Here is the reduction used during one phase.

**Round lemma.** Suppose there are $`m`$ active blocks, all below the size threshold, and the total number of active and parked blocks is at most $`K`$. For $`m`$ above an absolute constant we can remove a fixed positive proportion of the active blocks using $`O(K/\sqrt m)`$ new marks in $`S`$. The new pure offsets, fixed-label forms and pure parts of parked formulas have cost at most a constant times the old bound. No new parked formula needs more than two signed old labels.

**Proof.** Choose departing rows for all active pairs. In each, write the two active representatives on the left. On the right each nonfixed output gives either an old label or an ordinary representative (active or parked), with all remaining terms supported on $`S`$. The latter terms have cost $`O(H)`$ if the initial bound on pure terms is $`H\ge1`$. Call the row mixed if it has an old label on the right, and pure otherwise.

We give rules for covering active vertices. For pure rows use unit edges, allowing parked representatives as roots. For mixed rows cover a vertex by expressing its representative in at most two signed old labels plus a pure form. We will use only one kind of row in a given round.

Choose the more numerous kind. At least $`m/8`$ active indices $`i`$ each have at least $`m/8`$ partners $`j`$ of this kind, for sufficiently large $`m`$, by summing degrees. If an ordinary target cancels $`x_i`$ or $`x_j`$, it covers the other input immediately. In the pure case the unit edge is nontrivial by departure. If at least $`m/32`$ active vertices are covered already, we are done. Otherwise fix one of the indicated indices $`i`$ which is still uncovered. Even after discarding cancellations and already covered partners there remain at least $`m/16`$ distinct partners. No ordinary target in these rows equals either input.

Take two independent samples of the at most $`K`$ ordinary representatives, each with independent probability $`1/\sqrt m`$. Mark sampled representatives in $`S`$ as actual labels. We use the following observation in both cases.

* For at least $`c m`$ choices of distinct $`j`$ suppose we have designated an ordinary representative $`v_j`$ of multiplicity at most $`C_1\sqrt m`$. The probability of hitting some $`j`$ in the first sample and its $`v_j`$ in the second is bounded below in terms of $`c,C_1`$. Indeed the count has mean at least $`c`$, and second moment at most $`1+1+C_1`$. The diagonal terms cost at most $`1`$, independent pairs at most $`1`$, and at most $`m C_1\sqrt m`$ ordered pairs share the second entry and cost $`m^{-3/2}`$ each. Apply Cauchy–Schwarz.

**Pure case.** If at least $`m/32`$ of the retained rows have at most one ordinary target, sampling any of the corresponding $`j`$ gives a unit edge incident to $`i`$. This event has probability bounded below. Otherwise at least $`m/32`$ rows have two ordinary targets. Group them by their unordered pair of target representatives, with repetitions permitted in a pair. Within each group subtract the row for one partner from the others, giving a star of unit edges between partners. If these already cover at least $`m/64`$ vertices we can just use those edges. Otherwise there are at least $`m/64`$ distinct target pairs. Select one row per pair.

In each selected pair designate an endpoint of multiplicity at most $`4\sqrt m`$ across all designations. For clarity, in the graph of the distinct pairs there are fewer than $`\sqrt m`$ endpoints with incidence count above $`2\sqrt m`$ (count loops once). Designate a low-incidence endpoint whenever possible. Among pairs with both endpoints high, each endpoint is in at most $`\sqrt m+1`$ such pairs by distinctness, so arbitrary choices there suffice. The observation applies. Sampling $`j`$ and its designated endpoint gives a unit edge from $`i`$ to the other endpoint, including when the pair is a repeated pair.

**Mixed case.** If at least $`m/32`$ rows have no ordinary target, sampling one of their $`j`$ gives a formula for $`x_i`$ using at most two old labels. Otherwise at least $`m/32`$ rows have one ordinary target $`v_j`$ and one old label. Group by $`v_j`$. If at least $`m/64`$ partners are in groups of size at most $`\sqrt m`$, use the observation to sample $`j`$ and $`v_j`$ and get a formula for $`x_i`$ using one old label. If not, at least $`m/64`$ partners belong to groups of size above $`\sqrt m`$. For this fixed $`i`$, each such group has probability at least $`1-\exp(-1)`$ of having a sampled partner $`j_0`$. Subtraction of its row from every other row in that group expresses all those partners using $`x_{j_0}`$ as a mark, a difference of two old labels and pure terms. The sampled partner is itself available. Thus the expected number covered is already a positive proportion of $`m`$ in this case.

If none of the cases covering a positive proportion directly or in expectation occurs, each of at least $`m/8-m/32`$ indices $`i`$ has a fixed positive probability of coverage by the common samples. Linearity of expectation again gives an expected count at least $`c_0m`$ for some absolute $`c_0\gt0`$. The total count is at most $`m`$ and the expected number of marks at most $`2K/\sqrt m`$. By discarding outcomes costing more than $`8K/(c_0\sqrt m)`$ marks we lose at most $`c_0m/4`$ in expected coverage, so a choice achieves both bounds.

In a pure round use the short forest of Section 2. If an edge attaches to a parked root use that root's existing formula, changing only the attached offsets. In a mixed round park all covered vertices separately. In either case we used only bounded additions and subtractions of pure terms or actual new marks. In particular sampling a parked representative does not expand its formula into other labels. This proves the lemma.

### Scheduling the phases

Define $`K_{h+1}=K_h^{3/2}/(2\sqrt{K_0})`$. Start phase $`h`$ with at most $`K_h`$ active blocks and no parked blocks. While more than $`K_{h+1}`$ active blocks remain, apply the round lemma with $`K=K_h`$, fixing newly large active blocks as in Section 2. The total number of active and parked blocks never increases. If the active count reaches the absolute cutoff for the lemma, finish by marking all remaining active representatives in $`S`$.

Within a phase the active counts decrease geometrically. The mark cost of the round lemma summed over the phase is bounded by

```math
O(K_h/\sqrt{K_{h+1}})=O(K_0^{1/4} K_h^{1/4}).
```

The sum over all phases is $`O(\sqrt{K_0})`$ since $`K_{h+1}\le K_h/2`$. Also $`K_0/K_{h+1}=2(K_0/K_h)^{3/2}`$, so the number of phases is $`O(\log L)`$, including the last partial one. The total number of rounds is $`O(L)`$ by geometric decrease across the full process.

The height of pure parts increases by at most a constant factor per round. At each phase boundary substitution of at most two old labels costs at most twice the previous old-label height plus the current pure bound in the $`S`$ columns. It costs at most twice the old height in $`W`$, since no pure offset involves $`W`$. The promised height estimates follow. This also covers a phase ending by fixing the last active blocks.

## 6. Conclusion

Apply the determinant test with the two budgets. We get

```math
\log p \ll rL\log L+(n/r)(\log L)^3
\ll\sqrt{n\log n}\,(\log\log n)^3.
```

For the minimum, $`n=m(p)`$ tends to infinity by $`p\le4^n`$. If $`n\ge(\log p)^2`$ the stated lower bound is immediate. Otherwise $`\log n\le2\log\log p`$ and substituting this in the bound just proved gives the result.
