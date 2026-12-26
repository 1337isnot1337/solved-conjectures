# Fractional coherent-path packing and tight-component fragmentation

**Reviewed partial research, December 1, 2026.**
This note uses the exact physical orientation fiber of
[PC1–15](COHERENT-PATH-FIBER-CUTS.md). It gives one fractional
optimization over an entire candidate path family, a laminar optimal
dual, and an integral return whose loss is charged to newly separated
tight components. No bound on that fragmentation, or on original
graph order, is proved here.

## 1. One fractional compression for the whole family

Use PC's loopless physical free multigraph $`H`$, prescribed original
outdegrees $`d`$, allowed outgoing endpoints $`\widehat L_e`$, and
actual orientation $`D_0`$. These may be the full original fiber or
the exact closest-state face with a specified transfer core frozen.
All recorded exterior incidences remain fixed. Let $`T`$ consist of
the edges with two allowed endpoints, and put

```math
b(Y)=\mathop{\mathrm{out}}_{D_0,T}(Y).
```

Take a fixed finite family $`\mathcal P`$ of edge-disjoint, nonempty
simple physical paths. Shared vertices are allowed. Retain only paths
whose coherent allowed initial-endpoint set $`\Lambda_P`$ is nonempty.
Any separately prescribed direction is included in this set. Write
$`I_P`$ for the interior vertices and use PC11's nonnegative penalty

```math
\gamma_P(Y)=|I_P\cap Y|+\mathbf1[\Lambda_P\subseteq Y]
 -\sum_{e\in E(P)}\mathbf1[\widehat L_e\subseteq Y]\ge0. \tag{FC1}
```

For $`x\in[0,1]^{\mathcal P}`$, give each original edge of $`P`$
capacity $`1-x_P`$, add its labeled endpoint edge with capacity
$`x_P`$ and allowed tails $`\Lambda_P`$, and leave other edge
capacities at one. Retain every original vertex. The new demand is
$`d_x=d-\sum_Px_P\mathbf1_{I_P}`$. If $`q_x(Y)`$ is the total
capacity of edges whose entire allowed-tail set is in $`Y`$, then

```math
f_x(Y):=d_x(Y)-q_x(Y)=b(Y)-\sum_Px_P\gamma_P(Y). \tag{FC2}
```

The demands sum to the total edge capacity. The real-capacity version
of PC's edge-to-allowed-endpoint assignment network therefore proves

```math
\mathcal X=\{x\in[0,1]^{\mathcal P}:f_x(Y)\ge0
                 \text{ for every }Y\subseteq V(H)\}. \tag{FC3}
```

Precisely, $`x\in\mathcal X`$ if and only if those capacities can be
distributed among their allowed outgoing endpoints with totals $`d_x`$.
Singleton inequalities ensure nonnegative demands. This assertion is
about a fractional assignment, not an original orientation. At an
indicator vector $`x=\mathbf1_{\mathcal S}`$, PC's integral network
gives an actual original orientation with all paths of $`\mathcal S`$
coherent, at the original selected set and, when imposed, the original
closest distance and frozen core. Nonnegativity in FC1 also shows
that $`\mathcal X`$ is downward closed and contains zero.

Each $`f_x`$ is submodular: it is a modular demand minus a nonnegative
sum of the supermodular functions $`\mathbf1[L\subseteq Y]`$.
This statement holds simultaneously for all fractional choices.

## 2. Tight components and an exact crossing calculation

For feasible $`x`$, let $`\mathcal Z_x=\{Y:f_x(Y)=0\}`$.
It contains the empty and full sets and is closed under union and
intersection. Choose any feasible endpoint allocation. For every
two-endpoint edge, put a directed arc from each endpoint to the other
with capacity equal to the amount allocated to its tail. Singleton
allowed-tail edges contribute no arc. Direct summation gives

```math
f_x(Y)=\text{total capacity of these arcs leaving }Y. \tag{FC4}
```

Thus $`\mathcal Z_x`$ is exactly the outgoing-closed-set lattice of
the positive-capacity directed graph. Its strongly connected components
are determined by $`f_x`$, independently of the chosen allocation:
$`u`$ reaches $`v`$ if and only if every member of $`\mathcal Z_x`$
containing $`u`$ contains $`v`$. Write $`m(x)`$ for their number.
Every maximal inclusion chain of tight sets has $`m(x)`$ steps,
adding one strongly connected component at each step. Put $`m_0=m(0)`$.

Every old tight set remains tight. Indeed $`b(Y)=0`$ and FC1–3 imply
$`x_P\gamma_P(Y)=0`$ for each path. Consequently the new components
refine the old ones, and $`m(x)\ge m_0`$. **FC5**

For two shores $`A,B`$, put $`I=A\cap B`$, $`U=A\cup B`$, and
write $`\Delta h=h(A)+h(B)-h(I)-h(U)`$. Let $`n_P`$ count the
two-choice original edges of $`P`$ between $`A\setminus B`$ and
$`B\setminus A`$. Let $`a_P`$ be one if $`\Lambda_P`$ has two
endpoints lying in those opposite exclusive shores, and zero otherwise.
Let $`n_*`$ count such original two-choice edges outside all paths.
The two-element indicator calculation gives

```math
\Delta b=n_*+\sum_Pn_P,\qquad
\Delta\gamma_P=n_P-a_P,
\qquad
\Delta f_x=n_*+\sum_P\bigl((1-x_P)n_P+x_Pa_P\bigr). \tag{FC6}
```

All terms in the last expression are nonnegative. If $`A,B`$ are
tight, submodularity and feasibility make $`I,U`$ tight and
$`\Delta f_x=0`$. In particular

```math
\begin{array}{c|c}
x_P=0&\Delta\gamma_P=-a_P\le0
\\ 0\lt x_P<1&\Delta\gamma_P=0
\\ x_P=1&\Delta\gamma_P=n_P\ge0.
\end{array} \tag{FC7}
```

The middle line is a modularity assertion on the entire tight-set
lattice, not merely on one selected pair of failed cuts.

## 3. Fractional paths are charged to new tight components

Let $`x`$ be a vertex of the finite polytope $`\mathcal X`$, and
let $`J=\{P:0<x_P<1\}`$. Then

```math
\boxed{|J|\le m(x)-m_0.} \tag{FC8}
```

Here is the full rank argument. On $`\mathcal Z_x`$, form the row
vector $`v(Y)=(\gamma_P(Y))_{P\in J}`$. FC7 makes this a modular
vector-valued function, and $`v(\varnothing)=v(V)=0`$. Every old
tight set has $`v(Y)=0`$ by FC5.

Choose a maximal old tight-set chain
$`\varnothing=B_0\subset B_1\subset\cdots\subset B_{m_0}=V`$.
Extend it to a maximal new chain
$`\varnothing=C_0\subset C_1\subset\cdots\subset C_m=V`$,
where $`m=m(x)`$. Put $`u_i=v(C_i)-v(C_{i-1})`$.
These increments span every row $`v(Y)`$. Indeed modularity gives

```math
v(Y\cap C_i)-v(Y\cap C_{i-1})
 =v((Y\cap C_i)\cup C_{i-1})-v(C_{i-1}).
```

The set on the right lies between consecutive chain members and is
tight, so the right side is either zero or $`u_i`$. Summing proves
the spanning assertion. In each of the $`m_0`$ chain intervals between
successive $`B_j`$, the increments sum to zero. These intervals are
nonempty and disjoint. Their relations imply that the tight-row rank
is at most $`m-m_0`$.

That rank is at least $`|J|`$ at a vertex of $`\mathcal X`$.
Otherwise a nonzero perturbation supported on $`J`$ annihilates every
tight row. A sufficiently small perturbation in either sign retains
the strict coordinate bounds and all nontight inequalities, of which
there are only finitely many. This contradicts extremality and proves
FC8.

For positive path weights $`w_P`$, maximize $`\sum_Pw_Px_P`$ over
$`\mathcal X`$ and choose an optimal vertex $`x`$. Write its value
as $`\mathrm{OPT}`$, and let $`w_{\max}=\max_Pw_P`$. Dropping all
fractional paths leaves the feasible integral family
$`\mathcal S=\{P:x_P=1\}`$ and gives the actual return

```math
\sum_{P\in\mathcal S}w_P
 \ge \mathrm{OPT}-w_{\max}\bigl(m(x)-m_0\bigr). \tag{FC9}
```

If $`m(x)=m_0`$, this optimum is integral. More generally, a positive
right side guarantees a nonempty simultaneous coherent family in the
specified original fiber. The quantity $`m(x)-m_0`$ is exactly the
number of additional tight components, not an independently bounded
original-graph parameter.

## 4. A laminar optimal dual with the necessary saturated-path charges

Finite linear-programming duality expresses the same optimum as

```math
\min\left\{\sum_Y b(Y)y_Y+\sum_Pz_P:
 y_Y,z_P\ge0,\quad
 \sum_Y\gamma_P(Y)y_Y+z_P\ge w_P\quad(P\in\mathcal P)\right\}.
\tag{FC10}
```

The variables $`z_P`$ are the charges for $`x_P\le1`$; they cannot
be omitted in uncrossing. There is an optimal dual whose positive
cut support is laminar, with at most $`2m(x)-2`$ shores when
$`m(x)\ge2`$, and none when $`m(x)=1`$. **FC11**

Fix the preceding optimal primal $`x`$. By complementary slackness,
every positively weighted dual shore is tight and $`z_P=0`$ when
$`x_P<1`$. Suppose two such shores $`A,B`$ overlap without containment.
Subtract $`\varepsilon=\min(y_A,y_B)`$ from both weights and add it
to $`I,U`$. For paths with $`x_P=0`$, FC7 says their dual coverage
increases; for fractional paths it stays equal. For $`x_P=1`$, add
$`\varepsilon\Delta\gamma_P\ge0`$ to $`z_P`$, exactly replacing
any lost coverage. The objective changes by

```math
-\varepsilon\Delta b
 +\varepsilon\sum_{P:x_P=1}\Delta\gamma_P=0, \tag{FC12}
```

because $`\Delta f_x=0`$ and the fractional contributions vanish.
Thus this is an optimal feasible uncrossing, including all path charges.

To obtain a laminar optimum without a termination assumption, choose
an optimal dual minimizing $`\sum_Yy_Y`$, then maximizing
$`\sum_Y|Y|^2y_Y`$ on that minimum-mass set. Such a choice exists:
the minimum of the first linear objective is attained in the nonempty
optimal polyhedron; fixing its finite value bounds all $`y_Y`$, and
the original nonnegative objective bounds all $`z_P`$. Neither the
empty nor full shore has positive weight, since its cost and coverage
are zero. If $`U=V`$, the uncrossing permits deleting its useless new
weight and strictly lowers total cut mass. Otherwise it preserves
that mass and strictly increases the second objective by
$`2\varepsilon|A\setminus B||B\setminus A|`$. Both contradict the
chosen optimum. Its support is therefore laminar. Every support shore
is a union of the $`m(x)`$ tight components; the usual laminar forest
count on these nonempty blocks gives the stated $`2m(x)-2`$ bound.

## 5. Exact scope for the original finite-core problem

FC8–12 couple all candidate paths through one optimization, instead of
assigning an unrelated obstruction to each path. FC9's retained paths
expand through PC2/10/14 to an actual original orientation. Original
outdegrees, owner bits, the complete negative family and its extrema
remain unchanged; in the closest-face version, so do physical distance
to $`D_1`$ and the specified transfer core.

This does not make every fractional assignment a mixture of admissible
simultaneous coherent families. The integral return uses only its
coordinates equal to one and PC's integral theorem. It also does not
make an undirected path directed in the other state, establish endpoint
comparability, or produce a shorter detour. Those PT/PC hypotheses
must still hold before a retained path yields a contradiction.

The new remaining quantitative question is whether the actual original
source controls the tight-component fragmentation relative to
$`\mathrm{OPT}`$ and the attachment-path supply. No such control is
asserted. The laminar dual is a compressed obstruction certificate;
it is not an unconditional reduction of the original graph.

## Written-proof review

The author read the complete committed PC1–15 proof, retained its
PT/PS original-source interface, and read the entire new saved proof.
The coordinating and independent five-flow reviewers each read and
passed all FC1–12 at
`03336133f63bad12cd9f72aa4ef4ea9e2499d5434b9ae895564372e9f79d6a7a`.
The five-flow review reopened the entire PC proof and retained its
complete PT/PS dependency audits. Both reviews checked the fractional
network, exact tight-set lattice, chain-rank argument, extremal
perturbation and saturated-path dual charges. The subsequent durable
conversion changes only the lead, relative dependency link and this
review record. The author and five-flow reviewer read every conversion
delta and the entire index diff, and reconstructed the exact passed
draft hash to verify that all mathematical bytes were unchanged.
Scoped Markdown, repair-idempotence, dependency-link and Pandoc checks
passed, as did the full 3,605-file Markdown check.
No numerical theorem verification, formal verification or original
graph-order bound is claimed.
