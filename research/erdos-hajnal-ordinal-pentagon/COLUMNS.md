# At the successor of the first limit power

[Erdős, 1975, p. 183](https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1) and [1982, p. 135](https://users.renyi.hu/~p_erdos/1982-24.pdf#page=5) ask whether a graph on $`\alpha=\omega_1^{\omega+1}`$ with no ordinary five-cycle has an independent set of inherited type $\alpha$. The question in [#984](https://github.com/1337isnot1337/solved-conjectures/issues/984) is open. This note gives an extraction lemma and a necessary condition on all large subsets of a single induced counterexample.

Write $`\kappa=\omega_1`$ and keep the original columns $`C_\beta`$ of type $`\kappa^\omega`$, even when passing to an induced subgraph. For a positive integer $d$ put

```math
\mathcal I_d=\{A\subseteq\alpha:
  \mathop{\mathrm{otp}}(A\cap C_\beta)\lt\kappa^d
  \text{ in every sufficiently late column }\beta\}.
```

Each ideal is closed under countable unions. For the finite-power fact used here, a countable coloring of $\kappa$ has a full-size color class. Inductively split $`\kappa^{d+1}`$ into $\kappa$ consecutive blocks of type $`\kappa^d`$. Some one color reaches the block type on uncountably many blocks. The countably many threshold columns also have a common bound.

Call $A$ full if it has type $\alpha$. By the [column description](REDUCTIONS.md#the-rank-description), the nonfull sets form precisely the increasing union of the $`\mathcal I_d`$. This union is only a finite-union ideal. All neighborhood symbols below denote unions of **open** neighborhoods, so a vertex may belong to the neighborhood of a set containing it.

## A uniform finite-rank extraction

**Lemma.** In any five-cycle-free graph on $\alpha$, every $`A\notin\mathcal I_{2d}`$ contains an independent $`B\notin\mathcal I_d`$. All ranks are measured in the original columns.

A closed radius-two ball is six-colorable by the [local argument](REDUCTIONS.md#radius-two-balls). If any such ball meets $A$ in a set outside $`\mathcal I_d`$, one color class suffices. Otherwise

```math
A\cap B_2(v)\in\mathcal I_d\qquad\text{for every }v.
```

Consider the columns where $A$ has type at least $`\kappa^{2d}`$. If uncountably many have a witness $v$ with $`N(v)\cap A\cap C_\beta`$ of type at least $`\kappa^d`$, use these columns. At each of $\kappa$ stages choose a new one beyond all threshold columns for the earlier witnesses' balls. Delete those earlier balls from the new neighborhood slice. This deletes fewer than $`\kappa^d`$ in order type by countable indivisibility, so we can retain an independent set of that type by the finite coloring of the new neighborhood. There are no edges to earlier choices, which lay in the earlier witnesses' neighborhoods.

Otherwise, in uncountably many of the indicated columns every neighborhood meets $A$ in type below $`\kappa^d`$. In each such column split the first $`\kappa^{2d}`$ points of $A$ into $`\kappa^d`$ successive blocks of type $`\kappa^d`$. Enumerate the blocks in all these columns together in type $\kappa$. Choose one point per block avoiding the neighborhoods of all earlier points. At every step only countably many sets of smaller type have been excluded. In the inherited order the selections still have type $`\kappa^d`$ in each of the chosen columns. This proves the lemma.

## A single threshold for all subsets

**Theorem.** If there is a counterexample, then there are a full induced subgraph $H$ of that counterexample and a positive integer $D$ such that

```math
 A\subseteq V(H),\quad A\notin\mathcal I_D
 \quad\Longrightarrow\quad
 V(H)\setminus N_H(A)\text{ is nonfull}.
```

Equivalently, every full $Y$ in $H$ has $`V(H)\setminus N_H(Y)\in\mathcal I_D`$. In particular, for the same $D$,

```math
 A\notin\mathcal I_D
 \quad\Longrightarrow\quad
 V(H)\setminus N_H(N_H(A))\in\mathcal I_D.
```

Here and below $A$ is a subset of $`V(H)`$. Any two such sets outside $`\mathcal I_D`$ therefore have a two-edge walk between them. When the sets are disjoint this is a path. No thinning of either set at the cost of preserving only cardinality is involved.

To prove the first assertion, suppose it fails for every full induced subgraph and every threshold. Starting with the counterexample, at step $d=1,2,\ldots$ take a set $`A_d\notin\mathcal I_{2d}`$ in the current full subgraph such that its nonneighbors there form a full set. By the lemma choose an independent $`B_d\subseteq A_d`$ outside $`\mathcal I_d`$. Use the nonneighbors of $`A_d`$ as the next induced subgraph. The sets $`B_d`$ are pairwise anticomplete and their union is outside every finite-rank ideal. This gives a full independent set.

For the equivalence, apply the symmetry of having no edge between the two sets. The second-neighborhood statement follows since $`N_H(A)`$ is full. This argument gives one $D$ for the **two** steps. It does not give a uniform bound on the finite rank of $`V(H)\setminus N_H(A)`$ in the first step.

## What a single high vertex must see

Use also [the uniform cut on individual neighborhoods](ABSOLUTE-RANK.md#a-uniform-cut-on-individual-neighborhoods), taking the starting full graph beyond its cut. Each vertex's total neighborhood there has type below $`\kappa^\omega`$. Keep $H,D$ from the theorem.

**Proposition.** Fix a positive integer $k$ and $`A\subseteq V(H)`$ outside $`\mathcal I_{D+k}`$. Outside a nonfull exceptional set, every vertex has at least $`\kappa^k`$ in order type of neighbors in $A$ **in a single original column**. The column may depend on the vertex. The exceptional set may depend on $A$ and $k$.

First thin $A$ while keeping it outside $`\mathcal I_{D+k}`$ so that some fixed positive integer $r$ bounds all its neighborhood types strictly by $`\kappa^r`$. This uses countable closure of the ideal. Suppose the exceptional vertices form a full set $Y$. Disjointness of $A$ and $Y$ is unnecessary.

In each column where the thinned $A$ reaches $`\kappa^{D+k}`$, divide that many points into $`\kappa^D`$ successive blocks of type $`\kappa^k`$. In $Y$ take all full successive blocks of type $`\kappa^r`$ in the inherited ordering. Their indices have type $\alpha$, since $`\kappa^r\cdot\alpha=\alpha`$ and left multiplication by a positive ordinal is strictly increasing in the right argument. Enumerate both families together in type $\kappa$. Choose one point from each block, avoiding earlier choices and all earlier neighbors in the opposite family. At steps for $A$ use the definition of $Y$. At steps for $Y$ use the uniform bound $r$. Each step succeeds by countable indivisibility. This gives anticomplete sets, one outside $`\mathcal I_D`$ and the other full, contrary to the theorem.

## Independent sets meeting every full set in limit-power type

Increase $k$ if necessary so that the [uniform eventual bound](ABSOLUTE-RANK.md#countable-upward-neighborhoods) holds with exponent $k$. Thus every vertex has fewer than $`\kappa^k`$ neighbors in order type in each sufficiently late original column. The threshold column can vary with the vertex.

In uncountably many original columns choose sets $`P_i`$ of type $`\kappa^{D+k}`$, each in a different column, each inside the neighborhood of a point $`w_i`$ of $H$. Such a family always exists. Otherwise, in late enough columns all neighborhoods meet $H$ in type below $`\kappa^{D+k}`$. Split the full set in those columns into blocks of that type **within each column**, discarding final remainders. The index set is full by the column description, since columns reaching $`\kappa^{D+k+n}`$ supply at least $`\kappa^n`$ indices for every $n$. Greedily taking a point per block as in the lemma would give a full independent set.

Set

```math
U_i=\{y\in V(H)\setminus\{w_i\}:
 \mathop{\mathrm{otp}}(N_H(y)\cap P_i)\ge\kappa^k\}.
```

Each $`U_i`$ is independent. If $y,z$ in it were adjacent, choose distinct neighbors $p,q$ of $y,z$ respectively from $`P_i`$, both outside $`\{y,z\}`$. Then $`w_i,p,y,z,q,w_i`$ is a five-cycle. Each $`U_i`$ is contained in $`B_2(w_i)`$, so it belongs to some finite-rank ideal. Thin the family to a common finite bound $m$, retaining $\kappa$ many indices. Every vertex belongs to only countably many $`U_i`$ by the choice of $k$. The centers may also be taken to form a nonfull set. Indeed take an uncountable subfamily with a constant center if there is one, and otherwise keep one index for each of the first $\kappa$ distinct centers in the inherited order.

For **every** uncountable set $S$ of retained indices,

```math
V(H)\setminus\bigcup_{i\in S}U_i
\quad\text{is nonfull}.
```

Apply the proposition to the union of the corresponding $`P_i`$. Each column contains at most one of these sets. Discarding the centers adds at most a nonfull set to the exception.

**Consequence.** For every full $`Y\subseteq V(H)`$,

```math
\mathop{\mathrm{otp}}(U_i\cap Y)\ge\kappa^\omega
\qquad\text{for all but countably many }i.
```

Otherwise there are an uncountable set $S$ of indices and a fixed finite positive $t$ such that $`U_i\cap Y`$ has type below $`\kappa^t`$ for all $`i\in S`$. Divide $Y$ into successive blocks of type $`\kappa^t`$, with a full index set. Recursively for $\kappa$ steps choose first a fresh index from $S$ whose independent set contains none of the points already selected, then one point of the next required block outside the independent sets selected so far. Here the block requirements are enumerated in type $\kappa$. The first choice uses countable membership and the second uses countable indivisibility. This produces an uncountable subfamily missing a full set, a contradiction.

Thus these independent sets have a common eventual finite bound on the types in individual columns, yet meet **every** full thinning in limit-power type with only countably many exceptions depending on the thinning. For any fixed $i$ the limit-power type can be confined to a bounded interval of columns. The conclusion does not supply a single $i$ working for all thinnings.

## Uniformity within a column

Here is a further consequence in which the input sets need not be neighborhoods. For any fixed full set $Y$, for all sufficiently late $\beta$ and for **every** $`P\subseteq V(H)\cap C_\beta`$ of type at least $`\kappa^{D+k}`$,

```math
\mathop{\mathrm{otp}}\bigl(
  \{y\in Y:\mathop{\mathrm{otp}}(N_H(y)\cap P)\ge\kappa^k\}
  \bigr)\ge\kappa^\omega.
```

Otherwise choose one failing $P$ per bad column. Take the displayed sets for these choices with $Y$ replaced by the whole vertex set. Each vertex belongs to only countably many of them by the uniform eventual bound. The covering argument and the recursion above used only point-countability, the separate columns and the proposition. They apply unchanged and contradict failure in uncountably many columns.

In particular, if the original columns have first been thinned as in the [countable column incidence reduction](ABSOLUTE-RANK.md#countable-upward-neighborhoods), one may also use the ordinary neighborhood in this assertion, with input type $`\kappa^D`$. To see this, apply the theorem on that thinned graph with ranks measured in the original columns. Each vertex meets only countably many columns. For one failing $P$ per bad column use $`N_H(P)`$ directly. The union over any uncountable subfamily covers all but a nonfull set by the theorem itself, and the recursion again applies.

These statements do not interchange the choice of $Y$ and the tail of columns. A different threshold for each full $Y$ is the remaining difficulty. The argument is a partial reduction with author self-check only, without independent review or Lean verification.
