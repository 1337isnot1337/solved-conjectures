# Mazák–Zrubák conjecture on complete graphs minus an edge

## Scope

The Lean development proves the Theorem of [the written proof](PROOF.md) in full:
for every even $`d\ge 6`$, the complete graph $`K_{d+1}`$ with any one edge
removed has circular chromatic index $`d+1`$. No step is assumed.

This is Conjecture 2 of Ján Mazák and Filip Zrubák,
*Circular chromatic index of small graphs*,
[arXiv:2603.08822v1](https://arxiv.org/abs/2603.08822v1), 9 March 2026.
The written proof is by the GitHub user aadrianvv. Steps 1–5 were formalized from
[`PROOF.md` at research `be913b1896316b5b0f08658b1b531cb0b260652e`](https://github.com/1337isnot1337/solved-conjectures/blob/be913b1896316b5b0f08658b1b531cb0b260652e/results/circular-index-complete-minus-edge/PROOF.md),
SHA-256 `617f5250c6d0f453fd3d3e605bba2d88ffce870e4e68d197d819f667177388e6`.
The source's literature search was bounded to 21 November 2026. This
formalization does not establish a broader priority claim. Guichard's theorem
is credited in that source through Zhu's survey; Guichard's original paper was
not directly read. The direction used here is proved in Lean, not assumed.

The final module is
[`CircularCompleteMinusEdgeIndex.lean`](../../lean/Conjectures/CircularCompleteMinusEdgeIndex.lean).
It imports the 41 modules `CircularCompleteMinusEdge*` that prove Steps 1–5.

## Main theorems

The first theorem is the statement of the
[Prove2Me mission](../../integrations/prove2me/missions/circular-index-complete-minus-edge/goal.lean),
with [its definitions](../../integrations/prove2me/Definitions/Def_Prove2MeCircularMinusEdge.lean)
restated in the namespace `CircularCompleteMinusEdgeIndex`.

**Lean excerpt**

```lean
theorem index_after_one_deletion (d : ℕ) (hd : 6 ≤ d) (he : Even d) (u v : Fin (d+1))
    (hne : u ≠ v) : circleIndex (deleted (d+1) {s(u,v)}) = (d : ℝ)+1
```

The second is the same equality for every finite vertex type with $`d+1`$ elements,
with the repository's own definitions of the index and of the graph.

**Lean excerpt**

```lean
theorem circularChromaticIndex_graph {V : Type*} [Fintype V] (d : ℕ) (hd : 6 ≤ d) (he : Even d)
    (hV : Fintype.card V = d+1) (u v : V) (huv : u ≠ v) :
    CircularIndex.circularChromaticIndex (graph u v) = (d : ℝ)+1
```

## What the definitions model

- `Colorable G r` says that $`r\ge 1`$ and that there is a function from the edge set
  of `G` to the real interval $`[0,r)`$ such that any two distinct edges with a common
  vertex have colours whose difference has absolute value at least $`1`$ and at most
  $`r-1`$. `CircularIndex.RealCircularEdgeColoring G r` is the same data as a structure;
  `colorable_iff` proves the equivalence. Its proof is taken from
  `CirculantBridge.colorable_iff` in
  [the circulant mission proof](../../integrations/mission-proofs/live/circular-index-upper-half-circulants.lean).
- `circleIndex G` and `CircularIndex.circularChromaticIndex G` are the infimum of the
  set of all such real radii. `circleIndex_eq` proves that they are equal.
- `deleted (d+1) {s(u,v)}` is the graph on `Fin (d+1)` in which distinct vertices are
  adjacent unless they are $`u`$ and $`v`$. `graph u v` is
  `(⊤ : SimpleGraph V).deleteEdges {s(u, v)}`.

## Proof correspondence

Throughout $`h=d/2+1\ge 4`$, so the graph has $`2h-1=d+1`$ vertices.

| Part of the proof | Modules | Checked mathematical content |
| --- | --- | --- |
| Step 1 | `Acyclic` | Floors a real circular coloring; an explicit real potential proves the cyclic-color relation well-founded. This is the needed direction of Guichard's theorem. |
| Step 2 | `Matchings`, `Classes`, `Rotation`, `Sources` | Cardinalities of the color classes, the unique deficient class rotated to color zero, the missing vertices, and the unique source and sink. |
| Step 3 | `Transversals`, `Levels`, `Path`, `Order` | A spanning path of the color relation and the resulting linear order of the edge set. |
| Upper bound | `Graph` | Edge count and degrees of the graph, and an explicit coloring of radius $`d+1`$. |
| Step 4 | `StepFour` and the modules it imports that are not listed above | Run counts, gap lengths and the distinguished vertex $`b`$. |
| Step 5, Lemma 5 | `ActualTable` and the modules it imports that are not listed above | The special columns, first positions and row intervals. |
| Steps 5–8 | `Index` | Boundary rows (B) and (O), Lemma 6, Lemma 7, the contradiction, and the equality. |

### Steps 1–3

[`real_coloring_gives_linear_order`](../../lean/Conjectures/CircularCompleteMinusEdgeOrder.lean)
takes $`h\ge2`$, a finite graph with $`2h-1`$ vertices and $`(2h-1)(h-1)-1`$ edges, a
nonempty edge type, and a real circular coloring of radius less than $`2h-1`$. It gives
a proper coloring `C'` and a `LinearEdgeOrder C'`, which contains an equivalence

**Lean excerpt**

```lean
G.edgeSet ≃ Fin (Fintype.card G.edgeSet)
```

such that every arc of the color relation increases the position, consecutive positions
are incident, and the color of an edge is its position plus one modulo $`2h-1`$.

The formal Step 3 replaces the level counting of the written proof by Hall's theorem.
The expansion conditions give bijections between successive color classes. The selected
arcs have indegree one except at the source and outdegree one except at the sink, and
well-foundedness excludes a second component, so they form one path through all edges.
An [independent source and statement review](LEAN_REVIEW.md) covers the ten modules of
Steps 1–3 only, as they stood when nothing later was formalized.

### Step 4

[`actual_deleted_edge_run_rigidity`](../../lean/Conjectures/CircularCompleteMinusEdgeStepFour.lean)
proves for $`h\ge4`$ that the gaps between successive positions of a normal vertex are
$`1`$ or $`2h`$, that exactly one normal vertex $`b`$ is at the first and at the last
position, that $`b`$ has $`h-1`$ runs and every other normal vertex $`h-2`$, and that the
two special vertices $`u`$ and $`v`$ are never at two consecutive positions.
Property (M) is `LinearEdgeOrder.adj_iff_unique_common_position`.

### Step 5

[`actual_normal_occurrence_intervals`](../../lean/Conjectures/CircularCompleteMinusEdgeActualTable.lean)
gives the special columns, two in each half and invariant under translation by $`h`$, and
for each normal vertex its first position and the interval of rows in every column it
visits, each interval beginning in the row where the previous one ends.

In the final module, `normal_staircases` writes the row intervals of a vertex as one
function: in column $`c`$ the vertex occupies the rows from `F c` to `F (c+1)`. For
a wrapped vertex the column index continues past $`2h-1`$: column $`c\ge 2h`$ of the
staircase is column $`c-2h`$ of the table, with rows one larger than those given by `F`.
The index is shifted by one against $`\rho_c`$ of the written proof, and the conventions of
(R) for the first and last column become the values of `F` at its two ends.
`no_linearEdgeOrder` also proves that every nonspecial column is the first position of a
normal vertex other than $`b`$, for this vertex $`b`$.

### Steps 6–8

`no_staircase_system` contains these steps as a statement about functions on the natural
numbers, without any graph.

- **(B).** `boundary_rows_ne` proves that different vertices cross a boundary in different
  rows. Only this injectivity and the range of the rows are used. The rows of $`b`$ in
  Lemma 6 then follow by counting the rows below and above.
- **(O) and Lemma 6.** `two_crossings` finds two different columns with a common row
  whenever one staircase starts and ends weakly below another but exceeds it in between.
  It is applied to $`x_p`$ and $`b`$, and to $`b`$ and $`x_{p+h}`$, so the second half of
  Lemma 6 needs no separate argument.
- **Lemma 7.** `eq_of_injOn_of_le` and `eq_of_injOn_of_ge` say that an injective self-map
  of a finite set of naturals which never decreases, or never increases, a value is the
  identity. Of part (2) only the rows of the unwrapped vertices $`x_p`$ are proved, since
  Step 8 uses no others.
- **Step 8.** The vertices of the two smallest elements of $`P`$ have two common positions.

`radius_ge` concludes that every circular coloring of the graph has radius at least
$`2h-1`$. The equality follows with the upper bound.

## What is not covered

The case $`d=4`$, where the value is $`9/2`$, is not formalized. The
finite checks by the Python scripts and the results on graphs with several deleted edges
are separate.

## Verification

`lake build Conjectures.CircularCompleteMinusEdgeIndex` succeeds with the pinned toolchain
(Lean 4.35.0). `#print axioms` lists only `propext`, `Classical.choice` and `Quot.sound`
for both main theorems.

The following receipts were recorded for Steps 1–5 when those modules were added. They
do not include the final module.

### Steps 1–3

The ten proof files are those of
[the checked archival commit](https://github.com/1337isnot1337/solved-conjectures/blob/acf92b0ec3296007e27f0ced3f5c143f3e1e6425/results/circular-index-complete-minus-edge/FORMALIZATION.md).
The [original receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/steps-1-3/original-receipt.json) has SHA-256
`274987ac5b90724de1be2ff3a401efa84cf533143c05d5af319759662faa307e`.
The original steps, audit inventory and verification controls are in
[the archived evidence directory](https://github.com/1337isnot1337/solved-conjectures/blob/acf92b0ec3296007e27f0ced3f5c143f3e1e6425/docs/verification/lean-circular-complete-minus-edge-partial-20261124-162051/).

A second pinned build of the same sixteen source files, six of them dependencies, has its own
[receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/steps-1-3/receipt.json) with 526 owned declarations and 417 theorems. A
per-module stock-kernel replay of all sixteen modules followed: see the
[completion receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/steps-1-3/independent-replay.json)
and the [raw replay log](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/steps-1-3/independent-kernel.log).

### Literal runs at each vertex (Step 4)

All 24 modules passed strict compilation, the axiom audit (669 declarations, 549 theorems,
31 private, 9 named endpoints) and a stock-kernel replay.
[Step 4 receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/step-four/receipt.json).

### Special column pairing and normal starts (Step 5)

The 39-module build, the axiom audit (816 declarations, 688 theorems, 53 private, 9 named
endpoints) and a stock-kernel replay passed.
[Paired-column receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/paired-columns/receipt.json).

### Normal occurrence intervals and transitions (Step 5(3))

All 47 modules, the 41 modules of Steps 1–5 and six dependencies, passed strict compilation
and a stock-kernel replay. The audit covers 891 declarations, 758 theorems, 53 private
declarations and 11 named endpoints, with standard axioms only.
[Occurrence-interval receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/circular-index-complete-minus-edge/verification/actual-table/receipt.json).
