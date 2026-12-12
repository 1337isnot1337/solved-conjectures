# Neighborhood ranks in the ordinal pentagon problem

**Unreviewed partial reduction, 12 December 2026.** [Issue 984](https://github.com/1337isnot1337/solved-conjectures/issues/984) remains open. No Lean verification.

Let $`\kappa=\omega_1`$, let $`\alpha=\kappa^{\omega+1}`$, and let
$`G`$ be a counterexample to [Erdős and Hajnal's question](https://users.renyi.hu/~p_erdos/1975-33.pdf#page=1).
Thus $`G`$ is a simple graph on $`\alpha`$ with no ordinary five-cycle
and no independent set of type $`\alpha`$. This note gives a necessary
form of a counterexample. The original question remains open.

## A uniform cut on individual neighborhoods

**Proposition.** Some final segment $`T`$ of $`\alpha`$ satisfies

```math
\forall v\in V(G),\qquad
\mathop{\mathrm{otp}}(N(v)\cap T)\lt\kappa^\omega .
```

The same cut works for all vertices, even ones outside $`T`$.
The exponent bounding an individual neighborhood can depend on
the vertex. Here $`N(v)`$ is the open neighborhood.

Suppose no such cut works. Write $`C_\xi`$ for the consecutive
columns of type $`\kappa^\omega`$, indexed by $`\xi<\kappa`$.
Starting at any column, we can find a vertex with a neighborhood
of type at least $`\kappa^\omega`$ in the remaining columns. Its
first $`\kappa^\omega`$ neighbors there lie in a bounded interval
of columns. Indeed, a countable cofinal sequence in those first
neighbors uses boundedly many column indices by regularity.

By recursion of length $`\kappa`$, take consecutive, disjoint,
bounded intervals of columns with witnesses $`v_i`$ and
$`X_i\subseteq N(v_i)`$ in the corresponding intervals, each of
type $`\kappa^\omega`$. At a limit step the earlier intervals still
occupy a bounded set of columns. In the inherited order on the
union of the $`X_i`$, these sets are now columns of exact type
$`\kappa^\omega`$. The union has type $`\alpha`$.

The [radius-two argument](REDUCTIONS.md#radius-two-balls) makes
each closed ball $`B_2(v_i)`$ six-colorable. Its intersection with
the union therefore has type below $`\alpha`$, since this ordinal
is indivisible under finite partitions. In particular, by the
[rank description](REDUCTIONS.md#the-rank-description),
for each $`i`$ some finite $`m_i`$ satisfies

```math
\mathop{\mathrm{otp}}(B_2(v_i)\cap X_j)\lt\kappa^{m_i}
\qquad\text{for all sufficiently large }j.
```

Thin to uncountably many $`i`$ with a common bound $`m`$.
Recursively retain an increasing sequence of length $`\kappa`$
so that each new index is past the cutoffs of all earlier
retained indices. In each new $`X_j`$ delete the balls of the
earlier retained witnesses. The deleted set has type below
$`\kappa^m`$ by countable indivisibility of finite powers,
as in [the full-slice argument](REDUCTIONS.md#when-a-vertex-sees-a-full-slice-in-many-columns).
The remainder still has type $`\kappa^\omega`$ and lies in
a three-colorable neighborhood, so retains an independent set
of that type. No edge can join these choices in different
intervals, since every neighbor of a point of $`X_i`$ belongs
to $`B_2(v_i)`$. This gives a full independent set, proving
the proposition.

## Countable upward neighborhoods

**Theorem.** If a counterexample exists, there is an induced
counterexample with cofinally many columns of type
$`\kappa^{n+1}`$ for every natural number $`n`$. Call the union of
columns of this type level $`n`$. Every vertex has neighbors in
only countably many columns and has only countably many neighbors
at all strictly higher levels combined.

The last two assertions allow uncountably many neighbors at a
lower level in a single column. They impose different restrictions.

First we show a second uniform bound, of a different kind.
In the original columns there is a fixed positive integer $`d`$
such that for every $`v`$ there is $`\delta_v<\kappa`$ with

```math
\mathop{\mathrm{otp}}(N(v)\cap C_\beta)\lt\kappa^d
\qquad(\delta_v\le\beta<\kappa).
```

If this fails, construct countably many vertices $`v_i`$, each
with a neighborhood of type at least $`\kappa^{m_i}`$ in unboundedly
many columns. We can take $`m_i\ge i+1`$ larger than all the
eventual finite column bounds on $`B_2(v_j)`$ for $`j<i`$.
Those bounds exist by the same ball and rank arguments. In
the indicated columns sufficiently far out, removing all earlier
balls leaves type at least $`\kappa^{m_i}`$ in the neighborhood.
Of three independent color classes there, one reaches this
type in unboundedly many columns. The union of the chosen
classes for all $`i`$ is independent and has no eventual finite
column bound. This contradicts the rank description.

Pass to whole columns in the tail from the proposition. For each
vertex $`v`$ take a positive integer $`r(v)`$ with
$`\mathop{\mathrm{otp}}(N(v)\cap T)\lt\kappa^{r(v)}`$.
We may arrange countably many disjoint families of columns
$`J_n`$, each of size $`\kappa`$, such that in each column in
$`J_n`$ we have a set of type
$`\kappa^{h_n+n+1}`$ on which $`r(v)`$ has a common value $`R_n`$.
We require $`h_n\ge d`$ and $`h_n>R_i`$ for all $`i<n`$.
To do this, first partition the column indices into countably many
sets of size $`\kappa`$. At step $`n`$ take the indicated finite
$`h_n`$, use countable indivisibility on an initial part of
length $`\kappa^{h_n+n+1}`$ in every column of the corresponding
set, then thin by regularity to a common value $`R_n`$.

Split each retained set into successive blocks of type
$`\kappa^{h_n}`$, with the block indices of type
$`\kappa^{n+1}`$. There are $`\kappa`$ blocks altogether.
Enumerate all vertices and all blocks separately in type
$`\kappa`$. In block number $`\xi`$ choose one point avoiding
the neighborhoods of all vertices numbered below $`\xi`$ whose
neighborhood in the block has type below $`\kappa^{h_n}`$.
Countable indivisibility ensures that a point remains. For a
fixed vertex $`v`$ the numbering exempts at most countably many
blocks. Beyond column $`\delta_v`$ all other chosen points avoid
it, proving the column count. For a chosen
vertex at level $`i`$, all blocks at levels $`n>i`$ have type
strictly above its entire neighborhood in $`T`$, so the upward count holds.

The chosen points have type $`\alpha`$ by the rank description,
since every finite rank occurs in unboundedly many columns.
