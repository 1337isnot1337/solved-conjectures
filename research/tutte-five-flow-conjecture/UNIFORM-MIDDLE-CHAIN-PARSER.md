# One middle-chain parser removes balanced path and cycle atoms

**Partial research (2026-11-30).** A uniform parser processes all middle
degree-two chains and whole balanced path or cycle atoms. Its frontier
is bounded independently of the number of balanced atoms. The resulting
original-minimum bound is

```math
|V(G)|\lt z+18zF(z),\qquad z=|R|+|C|+2b+2o,
```

where $`b`$ counts middle internal-degree-three vertices and $`o`$ counts
odd middle tree atoms. The explicit function $`F`$ is given below.
**The forced-shore sizes and the counts $`b,o`$ remain unbounded.**
This strengthens the [bridge-path bound](MIDDLE-BRIDGE-PATH-COMPRESSION.md)
by removing balanced-atom count and all middle degree-two lengths from
its parameters. It does not resolve the five-flow conjecture.

## 1. Retain branching vertices, forced regions and odd-tree leaves

Use $`G,A,\mathcal B(A),R,C,J`$ and the corrected allocation from the
[bridge-path proof](MIDDLE-BRIDGE-PATH-COMPRESSION.md#1-positive-allocation-reachability-identifies-the-middle-atoms).
Put $`H=G-E(J)`$. Its middle components are the strongly connected
components of the positive-allocation digraph; $`R,C`$ are the other
two components. Every middle bridge has allocations one and two, and
every middle tree atom is a path. Its internal colours alternate and,
unless it has two vertices, each end leaf matches its neighbor. A
two-vertex tree is an original paired atom.

Let $`r=|R|+|C|`$, let $`b`$ count middle vertices of degree three in
$`H`$, and let $`o`$ count odd-order middle tree atoms. The latter
have order at least three.

An even tree atom has equal selected and unselected counts. The
[atom charge equation](PAIRED-PATCH-RESPONSE-BOUND.md#1-the-atom-quotient-and-its-charge-equation)
therefore gives equal numbers $`d,d`$ of entering and leaving interface
incidences. If its order is $`n`$, the cubic tree identity gives
$`n+2=2d`$, hence $`n=2d-2`$.

A middle atom with no internal-degree-three vertex is a path or a pure
cycle. Every vertex of a pure cycle has one interface incidence, so
$`k_U-k_S=n_U-n_S`$ in the charge equation. It forces $`n_U=n_S`$.
Thus the cycle has $`d`$ inputs, $`d`$ outputs and $`2d`$ vertices.
Neither alternating colours nor internal allocations one and two are
assumed for such a cycle.

Retain a vertex set $`Z`$ consisting of all of $`R,C`$, all middle
internal-degree-three vertices, every leaf of a cyclic middle atom,
and both leaves of each odd tree atom. Do not retain vertices solely
because they belong to an even tree or pure-cycle atom; those whole
atoms will be balanced letters below.

Every leaf of a cyclic atom lies on a pendant path off its two-core.
Its attachment vertex has degree three in $`H`$ and supports at most
one such path. There are therefore at most $`b`$ such leaves, giving

```math
|Z|\le z:=r+2b+2o. \tag{UC1}
```

The remaining pieces are whole even tree atoms, whole pure-cycle atoms,
and paths of internal-degree-two vertices with both $`H`$-boundary
incidences at $`Z`$. All other leaves and degree-three vertices have
been retained; a residual degree-two cycle would have been an entire
pure-cycle atom. A path may have the same exterior owner at both ends.
If $`N_c`$ counts these nonempty paths, each uses two distinct boundary
incidences, so

```math
2N_c\le3|Z|. \tag{UC2}
```

A direct $`H`$-edge between retained vertices belongs to the fixed
exterior. Even atoms and pure cycles are not counted in $`N_c`$.

## 2. Every degree-two chain has colour excursion at most three

Order one remaining path $`v_1,\ldots,v_\ell`$ between its retained
endpoints. Let $`y_i`$ be the allocation at $`v_i`$ on its edge toward
$`v_{i+1}`$, including the final edge to $`Z`$. Let $`y_0`$ be the
allocation at the first exterior endpoint on its edge to $`v_1`$.
All these values lie in $`\{0,1,2,3\}`$.

Each $`v_i`$ has one interface incidence and is not a pole. Its two
$`H`$ allocations sum to two if selected, and four if unselected,
because its interface allocation is respectively zero or three. Its
preceding edge contributes $`3-y_{i-1}`$. Therefore

```math
y_i-y_{i-1}=
\begin{cases}
-1,&v_i\text{ selected},
\\[2pt]+1,&v_i\text{ unselected}.
\end{cases} \tag{UC3}
```

The unselected-minus-selected count of every prefix is $`y_i-y_0`$,
of absolute value at most three. This includes nonbridge edges in cyclic
middle cores; no alternating-colour assumption is used.

Orient the path from its first exterior endpoint to its second, and
keep interface edges oriented from unselected to selected. A selected
chain vertex has two inputs and one output; an unselected vertex has
one input and two outputs. These are response orientations, not a claim
that old current representatives are positive in those directions.

## 3. One global frontier includes every finished output

Order middle atoms by increasing negative-profile rank. Every interface
arc strictly increases rank. Within an atom having retained vertices,
process its remaining paths one at a time in their chosen orders.
There is no interface edge within an atom, so every such input comes
from an earlier atom or from $`Z`$ and is available. Each path's first
$`H`$ edge is an exterior input; its last is an exterior output.

Process each whole even tree or pure-cycle atom in one balanced letter.
All its $`d`$ incoming interface wires are available from earlier atoms
or $`Z`$. It consumes $`d`$ inputs and produces $`d`$ outputs. Its
order is at most twice the live count before it is processed. Thus the
entire atom is a bounded-size letter; arbitrary internal accumulation
is not silently ignored.

Write $`B_{\rm in},B_{\rm out}`$ for the oriented boundary sizes
between $`U=V(G)\setminus Z`$ and $`Z`$. Initially there are
$`B_{\rm in}`$ live inputs. An output reaching $`Z`$ remains in a
slot marked finished. A selected chain-vertex letter decreases the slot
count by one, an unselected letter increases it by one, and a balanced
atom letter leaves it unchanged.

Every completed chain contributes at most three to this count, as does
the prefix of the current chain. Consequently the global live count is
at most

```math
B_{\rm in}+3N_c\le\frac{15}{2}|Z|\le9z. \tag{UC4}
```

Finished outputs are included throughout. Also
$`B_{\rm in}+B_{\rm out}\le3|Z|\le3z`$.
Fix $`W=9z`$ slots. Each balanced atom has $`d\le W`$ and order at
most $`2W`$. This bound is proved before invoking a finite alphabet;
the number and total order of balanced atoms were not assumed bounded.

## 4. A mixed-letter parser retains the entire flow response

Permanently label the exterior input incidences by their fixed owners,
retaining coincidences, and label every finished output. Use the
$`W`$-slot pool with empty slots allowed. There are three letter types:

- a selected chain vertex consumes two active slots and creates one;
- an unselected chain vertex consumes one active slot and creates two;
- a whole even path or pure cycle consumes and creates $`d\le W`$
  slots and has at most $`2W`$ vertices.

A letter specifies the consumed slots, the graph and port placements
of its fresh vertices, the output slots, and any finished-output labels.
For a balanced letter the possible graphs, placements and orientations
form a finite set depending on $`W`$. The letter contains the entire
path or cycle, not a selected flow state. Every letter introduces at
least one and at most $`2W`$ vertices.

Every gate uses its complete nowhere-zero $`\mathbf F_5`$ boundary
support. Single-vertex gates impose $`a+b=c`$ or $`a=b+c`$, with all
currents nonzero. A balanced gate retains exactly those nonzero boundary
assignments for which nonzero internal values satisfy conservation at
every fresh vertex. This is an effective finite relation on a graph
of at most $`2W`$ vertices. It retains every magnitude and sign sector,
but not extension counts.

The state consists of four items.

1. **Slot statuses:** empty, active, or one of the distinct finished-output
   labels. There are at most $`(3z+2)^{9z}`$ assignments.

2. **Owner partition:** retain the partition of permanent input labels
   and occupied slots; empty slots have no owner. At most $`12z`$
   labels are present. A bound by assignments to $`12z`$ owner names
   and an empty marker gives at most $`(12z+1)^{12z}`$ possibilities.
   No unbounded vertex name is kept.

3. **Complete Boolean support:** retain the relation between nonzero
   input currents and all occupied slot currents. Padding unused
   coordinates by one gives a universe of size at most $`4^{12z}`$,
   hence at most $`2^{4^{12z}}`$ relations.

4. **Exact low-cut profile:** for each consistent owner-bit assignment
   and the two forgotten-side nonemptiness flags, retain the minimum
   crossing count of processed edges, capped at two. Unattainable and
   at-least-two entries may share the sentinel two, which never witnesses
   a cut of size zero or one. There are at most $`3^{4\cdot2^{12z}}`$
   profiles.

A single-vertex letter adds its consumed input edges. A balanced letter
adds its internal edges and consumed inputs. Given bits on its fresh
vertices, the added crossing cost is exactly

```math
\sum_{\rm inputs}[\text{old owner differs from fresh endpoint}]
+\sum_{\rm internal\ edges}[\text{fresh endpoints differ}]. \tag{UC5}
```

Pending outputs are not counted yet. Give outputs their fresh owners,
forget vertices losing every boundary label, update both flags, minimize
over forgotten sides, and cap at two. All new costs are nonnegative.
The [exact zero/one-cut update](PAIRED-PATCH-RESPONSE-BOUND.md#3-a-finite-parser-retaining-the-full-response-and-low-cuts)
therefore works for every letter size. Permanent input owners and finished
outputs remain present. The flags retain disconnected completed pieces
and both shore nonemptinesses.

A uniform state bound is

```math
F(z)=(12z+1)^{12z}(3z+2)^{9z}
\,2^{4^{12z}}\,3^{4\cdot2^{12z}}. \tag{UC6}
```

The finite alphabet and state determine every transition. The originating
atom or chain is not retained: suffix validity, full support and low cuts
do not require it, and the smaller graph need not retain the old atom
structure.

## 5. Original minimality bounds the word and its graph

Let $`L`$ be the number of letters. If $`L\ge F(z)`$, two of its
$`L+1`$ prefix states agree. Delete the nonempty intervening subword and
execute the unchanged suffix. Equal statuses, owner partitions and
finished labels make every operation valid; surviving letters introduce
fresh vertices. The final interface, complete support and low-cut
profile are unchanged.

Glue to the same exterior $`G[Z]`$, with the original boundary edge
orientations. Full support preserves nowhere-zero five-flow existence.
The low-cut profile and forgotten-side flags transfer every alleged
nontrivial cut of size zero or one to the original graph, exactly as in
the [saved replacement argument](PAIRED-PATCH-RESPONSE-BOUND.md#4-repeated-prefixes-give-an-admissible-smaller-graph).
The exterior contains the distinct poles $`p,q`$. All new vertices are
cubic, and retained vertices keep their original boundary incidences.
The result would be a strictly smaller connected bridgeless nonflow
graph, contradicting the original minimum. Simplicity, girth, cyclic
connectivity, original colours and SCCs need not be preserved.

Thus $`L<F(z)`$. Each letter has at most $`2W=18z`$ vertices, giving

```math
|V(G)|\lt z+18zF(z),\qquad z=|R|+|C|+2b+2o. \tag{UC7}
```

If no vertices need processing, $`|V(G)|\le z`$ gives the bound
immediately. Here $`z\ge2`$ because the poles remain outside.

Balanced even-tree and pure-cycle atom counts, and all middle degree-two
lengths, have disappeared from the parameters. The remaining global
target is to bound the forced shores, the middle branching count $`b`$
and the odd tree-atom count $`o`$. None is bounded by this argument.

## Written-proof review

On November 30, 2026, the coordinating and independent three-flow
researchers read and passed the complete actual UC1–UC7 draft. They
checked the retained vertices, degree-two recurrence, global frontier
including finished outputs, balanced-letter size before the finite
alphabet, mixed gates, owner and cut state, and original-minimum splice.
Both reviewers also passed the complete saved proof and navigation on
November 30, 2026. No graph census, numerical experiment or formal
verification is claimed.
