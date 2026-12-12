# A matching normal form for a weak boundary orientation

Every member of the retained unit-defect class has a constructive
orientation with exactly one positive and one negative outdegree error,
located in two specified monochromatic components. The construction
uses a matching of physical edges between monochromatic trees. Its
maximum size is determined exactly by the presence of excess
components in the two colours.

This uses the [actual weak boundary class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness)
on the conditional seven-owner source $`\Gamma`$. It does not bound
component orders, force a better choice of the near-bisection, or remove
the [upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates).
All exterior incidences below remain actual edges of $`\Gamma`$.

## 1. Three exact monochromatic component types

Fix $`A\in\mathcal U`$ and write $`S=A`$ and
$`U=V(\Gamma)\setminus A`$ for the selected and unselected colours.
For a connected monochromatic component $`D`$, let $`q(D)`$ count
$`M\cap D`$ when selected and $`N\cap D`$ when unselected. Put

```math
 \delta(D)=e(D)-|D|+q(D).
```

The [two monochromatic excess inequalities](UNIT-DEFECT-BOUNDARY-BISECTION.md#4-monochromatic-excess-and-the-remaining-question)
give $`\delta(D)\le1`$, while connectivity gives
$`\delta(D)\ge-1`$. The three possibilities are exactly

```math
\begin{array}{c|l}
 \delta(D)&\text{component type}
 \\ \hline
 -1&\text{a tree with no counted owner}
 \\ 0&\text{a tree with one counted owner, or a unicyclic component with none}
 \\ 1&\text{a tree with two counted owners, a unicyclic component with one,}
 \\ &\text{or a bicyclic component with none.}
\end{array}\tag{MC1}
```

“No counted owner” does not mean no charged owner. An unselected
component of the first type may contain $`M`$ vertices, and a selected
one may contain $`N`$ vertices. Call the $`\delta=-1`$ components
*deficit trees* and the $`\delta=1`$ components *excess components*.

There is at most one excess component of each colour: the union of two
would have excess two and violate the corresponding inequality. Let
$`a,b\in\{0,1\}`$ count excess components in $`U,S`$, respectively,
and let $`t_U,t_S`$ count their deficit trees.

## 2. Orient each component with an explicit error

For now orient every bichromatic edge from $`S`$ to $`U`$.
An unselected vertex needs internal outdegree $`1-\mathbf1_N`$.
A selected vertex needs internal indegree $`1-\mathbf1_M`$, since
its total target indegree is that value.

A deficit tree satisfies these demands except at one freely chosen
root: orient toward the root on $`U`$, or away from it on $`S`$.
The root has internal outdegree, respectively indegree, zero instead
of one. A $`\delta=0`$ tree is rooted at its unique counted owner
and satisfies every demand. In a $`\delta=0`$ unicyclic component,
orient the cycle cyclically and direct attached trees toward it on
$`U`$, or away from it on $`S`$. These demands also hold exactly.

If the $`U`$ excess component $`D`$ exists, then
$`\rho_A(D)=-1`$, so the [minimum negative shore](UNIT-DEFECT-BOUNDARY-BISECTION.md#2-extremal-negative-shores-and-their-boundary-colours)
$`R`$ is contained in $`D`$. Choose $`p\in R`$. The internal
outdegree demand $`1-\mathbf1_N+\mathbf1_p`$ has total $`e(D)`$.
For every $`X\subseteq D`$, its capacity residual is

```math
 \rho_A(X)+\mathbf1_{p\in X}\ge0,
```

since any negative $`X`$ contains $`R`$ and hence $`p`$.
The integral capacity criterion UB2 supplies this internal orientation.
The vertex demands are nonnegative and their total is exact.

If the $`S`$ excess component $`E`$ exists, then
$`\rho_A(V\setminus E)=-1`$, so the common exterior $`C`$ of
all negative shores is contained in $`E`$. Choose $`q\in C`$.
The internal indegree demand $`1-\mathbf1_M+\mathbf1_q`$ has
total $`e(E)`$. Its residual on $`X\subseteq E`$ is

```math
 |X|-|X\cap M|-e(X)+\mathbf1_{q\in X}
 =\rho_A(V\setminus X)+\mathbf1_{q\in X}\ge0. \tag{MC2}
```

If $`V\setminus X`$ is negative, it avoids $`C`$, so $`q\in X`$.
Again the capacity criterion gives the orientation.

The full orientation $`D_0`$ therefore satisfies

```math
 d_{D_0}-d_A
 =\sum_{\text{selected deficit roots }v}\mathbf1_v
  -\sum_{\text{unselected deficit roots }v}\mathbf1_v
  +a\mathbf1_p-b\mathbf1_q. \tag{MC3}
```

Omit the $`p,q`$ terms when their components do not exist. All edges
are physical, and deficit-tree roots remain freely choosable. Summing
MC3 over the vertices proves

```math
 t_U-a=t_S-b. \tag{MC4}
```

The same identity follows directly from the original degrees and
$`|A|=(n-1)/2`$.

## 3. A physical matching cancels pairs of root errors

Let $`B`$ be the bipartite multigraph with the $`U`$ and $`S`$
deficit trees as its two vertex classes. Each edge is one actual
$`\Gamma`$ edge joining the corresponding trees. Parallel edges
remember distinct physical incidences. No artificial adjacency is
added. All other monochromatic components and their exterior edges
remain in $`\Gamma`$; they are not edges of $`B`$.

For a matching in $`B`$, root each matched tree at the selected physical
endpoint, orient it as above, and reverse the chosen bichromatic edge
to point from $`U`$ to $`S`$. This cancels both root errors in MC3.
Every unmatched deficit tree retains one root error.

In particular, if $`a=b=0`$ and $`B`$ has a perfect matching, the
resulting orientation realizes $`d_A`$ and hence the missing boundary
$`\beta_M`$. This is impossible. We next determine the matching size
in all cases.

## 4. Closed shores give the exact Hall deficiency

Take any collection $`X`$ of selected deficit trees. Let $`Y`$ be
**all** adjacent unselected monochromatic components, not only deficit
trees, and let $`L`$ be the union of their vertices with those of
$`X`$. There is no outgoing edge from $`L`$ under $`D_0`$: every
selected-tree neighbor is included, each unselected exterior edge
points inward, and monochromatic components are included whole. Thus
MC3 gives

```math
 \rho_A(L)=-|X|+|N_B(X)|
 -\mathbf1_{\text{the unselected excess component lies in }Y}.
 \tag{MC5}
```

The selected excess component is not among $`X`$. The identity also
covers empty or exhaustive unions.

Suppose $`a=1`$ and $`|X|>|N_B(X)|`$. If the unselected excess
component is in $`Y`$, then MC5 gives $`\rho_A(L)\le-2`$.
Otherwise it is disjoint from $`L`$, and MC5 plus weak feasibility
makes $`L`$ negative. It would be disjoint from another negative
shore, the unselected excess component. Both alternatives contradict
UB3 or the negative-shore intersection property. Therefore Hall's
condition holds for the entire selected side of $`B`$, and some
matching saturates that side.

For the dual statement, take a collection $`Z`$ of unselected deficit
trees and form $`L'`$ by adding all their selected monochromatic
neighbors. This union has no incoming $`D_0`$ edge. Applying MC3 to
its complement gives

```math
 \rho_A(V\setminus L')=-|Z|+|N_B(Z)|
 -\mathbf1_{\text{the selected excess component is adjacent to }Z}.
 \tag{MC6}
```

If $`b=1`$ and $`|Z|>|N_B(Z)|`$, adjacency gives residual at most
$`-2`$. Without adjacency, the selected excess component $`E`$ is
disjoint from $`L'`$. Both $`V\setminus L'`$ and $`V\setminus E`$
would then be negative and have union $`V`$, again impossible. Hence
when $`b=1`$, some matching saturates the entire unselected side.

If $`a=b=0`$, MC5 gives $`|X|-|N_B(X)|\le1`$ for every $`X`$.
By Hall's deficiency formula and MC4, there is a matching of size at
least $`t_S-1`$. A perfect matching is excluded by Section 3. Therefore

```math
 t_U=t_S\ge1,\qquad \nu(B)=t_S-1. \tag{MC7}
```

Together with MC4, the exact four cases are

```math
\begin{array}{c|c|c}
 (a,b)&\text{tree counts}&\nu(B)
 \\ \hline
 (1,1)&t_U=t_S&t_S
 \\ (1,0)&t_U=t_S+1&t_S
 \\ (0,1)&t_S=t_U+1&t_U
 \\ (0,0)&t_U=t_S\ge1&t_S-1.
\end{array}\tag{MC8}
```

The first three cases saturate the smaller side. No simultaneous
matching of additional externally prescribed pairs is asserted.

## 5. Exactly two component defects remain

Use a maximum matching from MC8 in the construction of Section 3.
Its only differences from $`d_A`$ are one $`+1`$ and one $`-1`$,
in the following distinct components:

```math
\begin{array}{c|c|c}
 (a,b)&+1\text{ component}&-1\text{ component}
 \\ \hline
 (1,1)&U\text{ excess}&S\text{ excess}
 \\ (1,0)&U\text{ excess}&\text{unmatched }U\text{ deficit tree}
 \\ (0,1)&\text{unmatched }S\text{ deficit tree}&S\text{ excess}
 \\ (0,0)&\text{unmatched }S\text{ deficit tree}
          &\text{unmatched }U\text{ deficit tree}.
\end{array}\tag{MC9}
```

Every other monochromatic component satisfies its exact demands. If
$`p_0,q_0`$ are the two exceptional vertices, the resulting physical
orientation $`D`$ satisfies

```math
 \mathop{\mathrm{out}}_D(X)
 =\rho_A(X)+\mathbf1_{p_0\in X}-\mathbf1_{q_0\in X}.
```

Every old negative shore contains $`p_0`$, omits $`q_0`$, and has
no outgoing edge. Conversely every such closed shore is negative.

This matching construction works for every member of $`\mathcal U`$,
not only one chosen six-entry witness. The two exceptional components,
the neutral components, and their physical exteriors may all have
unbounded order or boundary. A change of $`A`$ or a component compression
still requires a new proof preserving the missing boundary and the
minimized source class. No improving choice or finite-core bound follows.

A [global balanced exchange](TWO-EXCESS-MIDDLE-EXCHANGE.md) gives one
further restriction: at a minimum of the number of monochromatic edges
over the full weak class, two excess components force a nonempty middle
between the extremal negative shores. Its size remains unbounded.

A [cubic exchange out of an excess core](EXCESS-CORE-CUBIC-EXCHANGE.md)
uses a different potential on the full weak class. Whenever the
specified physical cubic patch exists, the move filters the entire
negative family, shrinks the middle and strictly decreases that
potential. Its minimum excludes these patches; their existence and
a bound on the remaining middle are not forced.

## Written-proof review

The coordinating and independent Mahler reviewers read and passed the
complete actual MC1–MC9 proof, reopening the saved UB definitions and
identities. They checked the counted-owner distinction, excess-component
capacity constraints, physical root-error cancellation, both closed-shore
Hall identities, all four matching sizes and the two signed defects.
Both reviewers then read and passed the complete saved proof and both
navigation changes at the reviewed hashes. Scoped Markdown, local
dependency targets, control bytes, EOF and whitespace checks passed.
The final change records only those completed reviews. No numerical test,
formal verification or unconditional conjecture resolution is claimed.
