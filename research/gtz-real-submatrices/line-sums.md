# Gluing weighted GTZ selections across a line

**Partial result for [#1555](https://github.com/1337isnot1337/solved-conjectures/issues/1555).** The real GTZ bound is preserved under a sum along one common direction, in all ranks. Equality forces the two augmented pieces to attain equality at the same scale. In particular every smallest counterexample is 3-connected. This leaves the unrestricted conjecture open. Written argument with author checks, without independent review or Lean verification.

## Statement and context

Use the [weighted formulation and equivalence](README.md#the-weighted-question) of [Goreinov, Tyrtyshnikov and Zamarashkin (1997), equation (2.6)](https://doi.org/10.1016/S0024-3795(96)00301-1). A finite list of real columns $`g_i`$ spans a space $`U`$. Let $`t_i\gt 0`$ sum to one. Seek a basis $`I`$ from the list for which

```math
\Delta(I)=\sum_{i\in I} g_i g_i^T-\sum_i t_i g_i g_i^T\succeq 0.
```

A strict selection has a positive definite gap on the span. A tie means some selection succeeds and none succeeds strictly. One may view each gap as a quadratic form on linear functionals on the span, so all assertions are unchanged by an invertible linear map. Say a list has the **universal property** if the bound holds for all positive weights of sum one and all nonzero rescalings of the individual columns.

For the original question the columns here are transposed rows of an $`n\times r`$ isometry, the weights are uniform, and a successful basis gives least singular value at least $`1/\sqrt n`$. See [RA-18](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/randomized-and-low-rank-approximation/RA-18) for the real and complex questions. The weighted two-column bound is due to prior work, in particular [Sun, Theorem 1.1](https://arxiv.org/abs/2611.34506). We use it for the applications, not in the gluing argument.

[Nesterenko, Proposition 4.1 and Theorems 3.1 and 4.1](https://arxiv.org/abs/2511.02387) proves certificates for a tree and separating forest and the extremal weighting result for series–parallel graphs. Here the two certificates come directly from the selection property for each augmented list. No graph representation or series–parallel hypothesis is required. The pieces can themselves have arbitrarily many distinct directions in a plane.

## Line intersection theorem

Partition the list into nonempty groups $`X,Y`$, of masses $`a,b`$ respectively, whose spans satisfy

```math
U_X\cap U_Y=\mathbb R d,\qquad d\ne0,\qquad a+b=1.
```

For a parameter $`s\gt0`$, append $`\sqrt{s}\,d`$ to each group. Give this extra column weight $`b`$ in the first group and $`a`$ in the second, keeping all original weights.

**Theorem.** If the weighted selection exists in each augmented list at every positive $`s`$, it exists in the original list. In particular two augmented lists with the universal property give a combined list with the universal property.

**Proof.** Write $`E=dd^T`$ and $`\Delta_X(P)`$ for the gap in the first group with selected original indices $`P`$, using just its original weights of sum $`a`$. The extra column is excluded or included. This gives the following two possibilities.

```math
\begin{aligned}
F_X(s)&:\quad |P|=\dim U_X,\qquad \Delta_X(P)\succeq b s E,
\\ D_X(s)&:\quad |P|=\dim U_X-1,\qquad \Delta_X(P)\succeq -a s E .
\end{aligned}
```

The corresponding $`Y`$ inequalities interchange $`a,b`$. Each condition is closed on the positive half-line because there are finitely many choices. The second is impossible near zero. Otherwise passage to a fixed choice along a sequence tending to zero would give domination of a positive definite form on $`U_X`$ by a sum of too few rank-one forms. The first is impossible for sufficiently large $`s`$, by testing a functional taking value one on $`d`$.

Thus there is a largest $`s_*`$ with $`F_X(s_*)`$. At that point $`D_X(s_*)`$ holds too, by approach from above. Use a successful choice for $`Y`$ at this scale. Pair $`F_Y`$ with $`D_X`$ or $`D_Y`$ with $`F_X`$. In either case the two terms in $`s_* E`$ cancel. The combined selection dominates the positive definite weighted form and uses exactly

```math
\dim U_X+\dim U_Y-1=\dim(U_X+U_Y)
```

columns, hence is a basis. The same proof applies after arbitrary individual nonzero rescalings. ∎

This is the represented matroid 2-sum construction when the common extra element is neither a loop nor a coloop on either side and is deleted after identifying the two copies.

## Equality requires a common scale

**Theorem.** Suppose both augmented lists have the universal property. For fixed input columns and weights giving a tie in the combined list, there is a single $`s\gt0`$ at which both augmented lists are ties.

**Proof.** Call a mode $`F_X,D_X,F_Y,D_Y`$ strict when its gap after subtracting the displayed right side is positive definite on its own span. Each strict mode is open in the parameter. Let $`\mathcal F`$ consist of the scales with at least one strict full mode and $`\mathcal D`$ those with at least one strict deficient mode.

Both sets are nonempty. For $`X`$, give its extra column a weight $`b'`$ with $`0\lt b'\lt b`$ and multiply all original weights there by $`(1-b')/a\gt1`$. At sufficiently small scale only the full mode is possible. Its selected original sum strictly dominates the original weighted form of mass $`a`$, so the original full mode is strict at sufficiently small scale. At sufficiently large scale only the deficient mode is possible for the modified weights. Returning the original weights gives strict positivity in this mode after increasing the scale by the factor $`(1-b')/a`$, which matches the coefficient of $`E`$ and leaves a positive definite surplus.

If the two open sets intersect, consider the strict modes at a point of intersection. Opposite modes on different sides immediately give a strict global selection, since a functional vanishing on both spans vanishes everywhere. Suppose instead both strict modes are on $`X`$. For $`\lambda\gt1`$ sufficiently close to one, change the original weights in both groups to $`\lambda t_i`$. Use extra weights $`\lambda b`$ on $`X`$ and $`1-\lambda b`$ on $`Y`$. The two strict inequalities on $`X`$ persist by continuity. We use only these inequalities there, so no selection theorem is needed for weights of total mass $`\lambda`$. The augmented weights on $`Y`$ sum to one, so a selection exists. The two extra weights are complementary, hence opposite modes again cancel exactly. This gives global domination of $`\lambda`$ times the original form, a contradiction. The case of two strict modes on $`Y`$ is symmetric.

Consequently $`\mathcal F,\mathcal D`$ are disjoint nonempty open sets. Their union cannot be the connected positive half-line. At any omitted point neither augmented list has a strict choice, and both have successful choices. ∎

There is a converse when all bases of the two augmented lists have positive semidefinite singular gap at this common scale. Every global basis then has positive semidefinite singular gap. Indeed its sizes on the two sides force a full basis on one and, after adjoining the extra column, a basis on the other. Their gaps add. To see singularity, choose a nonzero null functional on each local span. If one vanishes on $`d`$, pair it with the zero functional on the other span. Otherwise rescale them to agree on $`d`$. In both cases they define a nonzero global null functional.

## Consequences

1. **Minimum counterexamples.** Minimize the number of columns over all ranks and all weighted failures. Zero columns can be deleted, normalizing the remaining weights. A direct sum can be solved separately by normalizing the weights on each summand and taking the union. In a partition with at least two columns on each side and a one-dimensional intersection, both augmented systems have fewer columns. The first theorem applies. Thus the underlying matroid must be 3-connected. This applies after minimizing over all sizes in the weighted formulation.

2. **Substituting groups.** Start with a list having the universal property. Replace a nonzero column $`g`$ in the span of the others by a group spanning $`\mathbb Rg\oplus W`$, where $`W`$ consists of new private coordinates. If the group with $`g`$ appended has the universal property, so does the new list. This follows by taking $`d=g`$. In particular each such replacement using one private coordinate works over the reals, with no limit on the number of alternatives or their coefficients. Iterating these replacements starting from two parallel nonzero columns cannot produce a counterexample. The real scalar versions of [Holden's three-phase complex construction](https://github.com/ajt60gaibb/OpenProblemsInNLA/issues/238) with each group spanning its plane fall in this class. A lift with a two-dimensional shared interface is outside this argument.

3. **Columns supported on a forest.** Suppose that in some coordinates each column is supported on one vertex or on the endpoints of an edge of a forest. The list has the universal property. Discard zeros and induct on the number of vertices. A single edge uses the real rank-at-most-two result, and disconnected components are direct sums. In a tree with at least three vertices, group together the columns involving a chosen leaf and put the rest in the other group. Empty sides are immediate by reduction to fewer coordinates or rank at most two. The spans either have zero intersection or meet on the line of the leaf's neighbor. In the latter case adding that coordinate column preserves the smaller forest on the remaining side. Apply induction and the first theorem.

4. **Dual pieces are allowed.** The universal property passes to a matrix $`H`$ whose rows form a basis of the kernel of the given matrix $`G`$. For fixed positive weights summing to one with at least two columns take $`T=\mathop{\mathrm{diag}}(t_i)`$. In basis coordinates $`C=G_I^{-1}G_J`$ and $`H_J^{-1}H_I=-C^T`$ for the complementary basis. The usual weighted duality follows from

```math
\mathrm{Id}-T_I\succeq C T_J C^T
\quad\Longleftrightarrow\quad
T_J^{-1}\succeq C^T(\mathrm{Id}-T_I)^{-1}C .
```

The latter is the selection test on $`J`$ for $`H`$ with column $`i`$ divided by $`\sqrt{t_i(1-t_i)}`$. Strictness is preserved by the same Schur complement. Scaling the columns of $`G`$ by arbitrary factors scales the kernel representation inversely, giving universality in both directions. Thus one may use pieces of rank or corank at most two, their direct sums, their sums along lines and their duals, in any finite order.

## A recursive equality test for this class

In the class of item 4, every tie has positive semidefinite singular gap at **every** basis. This also provides an equality test by successively splitting along the chosen lines and asking for simultaneous local ties as above. Here are details of the base cases.

A direct sum of two nonzero spans admits a strict choice by normalizing weights separately. In positive rank a zero column precludes a tie by the same argument. In rank one a tie forces all squared lengths equal to the maximum. By duality this treats corank one. Full rank with every column selected and at least two columns gives a strict choice.

For rank two, let $`A=\sum t_i g_i g_i^T`$. Among parallel columns only those of largest length need be kept. In a tie all parallel copies must have equal length. Otherwise transferring their contributions to the longest by the squared length ratios represents $`A`$ with total weight less than one, and normalization followed by the rank-two theorem gives a strict choice. Merge equal copies, with signs irrelevant.

With distinct directions, consider any nonnegative representation $`A=\sum p_i g_i g_i^T`$. All such representations must have total mass one. Smaller mass would again give strictness. Larger mass would allow a small perturbation from the strictly positive original representation in the opposite direction, giving smaller mass. A representation on only two directions is impossible, since selecting both then gives a strict gap.

Any three distinct planar directions have linearly independent outer products, as seen by sending two of the directions to the coordinate axes. Consider the polytope of all the representations of $`A`$. Its vertices have exactly three positive entries by independence and the two-direction exclusion. If there are more than three directions, the strictly positive representation and the existence of a dependence give a polytope of positive dimension. Take an edge and a relative interior point on it. If its support has size $`m`$, the dimension of the smallest face containing that point is $`m-3`$, since on this support only the three independent linear equations remain and all entries there are positive. Hence $`m=4`$ and the two endpoints have supports of size three differing in one index.

For a representation on three directions with weights $`p_i`$, let $`V`$ have columns $`\sqrt{p_i} A^{-1/2}g_i`$ on this support. Then $`VV^T=\mathrm{Id}`$ and $`V^TV=\mathrm{Id}-hh^T`$ for a unit kernel vector $`h`$. The corresponding kernel vector of the unweighted three-column matrix has entries $`\sqrt{p_i}h_i`$. Thus the scaled dual row from item 4 has squared entries $`h_i^2/(1-p_i)`$. As a strict choice is impossible, the rank-one tie criterion forces these entries to be equal. Their common value is $`1/2`$ because $`\sum h_i^2=1`$ and $`\sum(1-p_i)=2`$. Every basis on this support is therefore a tie, and taking diagonals in the projection formula gives

```math
p_i g_i^T A^{-1}g_i=1-h_i^2=\frac{1+p_i}{2},
\qquad
p_i=\frac{1}{2g_i^TA^{-1}g_i-1}.
```

At the two endpoints the common indices must have the same weights by this formula. Subtraction would identify two different directions, a contradiction. This proves the planar assertion, including after restoring the equal parallel copies. Duality treats corank two. The common-scale theorem and its converse complete the induction.

The equality argument is consistent with the two-column classification in [Sun, Theorem 4.1 and the discussion following it](https://arxiv.org/abs/2611.34506), which credits Nesterenko for the unweighted criterion. The new use here is to propagate the test through arbitrary sums along a line.

## Scope of checking

The [exact examples](check_line_sums.py) test both choices of complementary modes, strictness, equality on all bases and weighted duality with rational arithmetic. These examples are separate from the proof.

The [issue](https://github.com/1337isnot1337/solved-conjectures/issues/1555) records the original formulation and the bounded search. I also checked the graph certificates above, [Evko's weighted project](https://github.com/GrigoryEvko/gtz), the real structured cases in Holden's submission, and searches for GTZ with 2-sums, gluing and series–parallel graphs. This does not establish priority. Neither a proof nor a counterexample for the general real question follows from the reduction.
