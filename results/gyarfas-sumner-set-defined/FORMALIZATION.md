# Lean formalization of the set-defined theorem

The [Lean source](../../lean/Conjectures/GyarfasSumnerSetDefined.lean) proves the main theorem
of the [set-defined proof](PROOF.md) in full, with no `sorry` and no custom axioms. The other
results in this directory (edge-stable classes, geometric applications, shift subgraphs and
the Hasse diagram comb-or-ladder result) are not part of this module. An
[external Lean proof](README.md#external-lean-proof-of-the-mission-goal) of the edge-stable bound is recorded separately. Its statement does not include the
half-graph formulation or the geometric applications.

## Main statements

The final theorem is `GyarfasSumnerSetDefined.gyarfas_sumner_set_defined`.

**Lean excerpt**

```lean
theorem gyarfas_sumner_set_defined (d : ℕ) {W : Type*} [Fintype W] (F : SimpleGraph W)
    (hF : F.IsAcyclic) :
    ∃ C : ℕ, ∀ {V : Type u} {L : Type v} [Fintype V] (G : SimpleGraph V) (f : V → Fin d → L),
      Function.Injective f → ∀ P : Finset (Fin d × Fin d) → Prop,
      (∀ x y, x ≠ y → (G.Adj x y ↔ P (crossEq (f x) (f y)))) → ¬ F ⊴ G →
      ∀ w : ℕ, G.CliqueFree (w + 1) → G.Colorable (C * w ^ (2 ^ d - 1))
```

In words: fix a dimension $`d`$ and a finite forest $`F`$ (any finite acyclic `SimpleGraph`). There
is one constant $`C`$, depending only on $`d`$ and $`F`$, with the following property. Let $`G`$ be a
finite simple graph whose vertices carry pairwise distinct tuples $`f(x)`$ of $`d`$ labels from an
arbitrary label type. Let $`P`$ be a single test, and suppose that distinct vertices $`x,y`$ are
adjacent exactly when $`P`$ accepts

```math
R(x,y)=\{(i,j): f(x)_i=f(y)_j\},
```

which is `crossEq (f x) (f y)`. If $`G`$ has no induced copy of $`F`$ (`¬ F ⊴ G`, Mathlib's induced
containment) and $`\omega(G)\le w`$ (`G.CliqueFree (w + 1)`), then $`G`$ is properly colourable with
$`C\,w^{2^d-1}`$ colours. Repeated labels inside a tuple are allowed, and the bound is uniform in
the test, the label type and the tuple family.

Two corollaries restate it.

* `gyarfas_sumner_set_defined_chromaticNumber` gives `G.chromaticNumber ≤ ((C * G.cliqueNum ^ (2 ^ d - 1) : ℕ) : ℕ∞)`
  with Mathlib's chromatic number and clique number.
* `gyarfas_sumner_set_defined_directed` takes a directed test $`D`$ and joins $`x,y`$ when $`D`$
  accepts $`R(x,y)`$ or $`R(y,x)`$. This is the transposed disjunction described in the proof.

The exponent $`2^d-1`$ is the written one. The constant is existential. The Lean value
`(2 ^ d) ^ d * Bconst d t` is not the explicit $`C(d,F)`$ of the written proof, because the formal
partitions are counted differently.

## How the proof is organized

* **Diagonal patterns** (`diag_partition`, `stage1`). Within a class with no repeated labels, a
  maximal family with pairwise disjoint outside labels is a clique (`pat_eq_diag`). The covering
  colouring `cover_color` then removes each proper diagonal pattern with $`n^2w`$ colours, where
  $`n`$ is the number of positions. The full diagonal cannot occur between distinct tuples.
* **Equality types** (`type_color`, `colorable_of_tree`). The vertices split by their internal
  equality pattern into at most $`(2^d)^d`$ classes (the written proof counts $`d^d`$ equality types;
  the coarser formal count changes only the existential constant). Each class is re-indexed by the first position
  of every block (`FirstPos`, `rep`), and the test is pulled back along this re-indexing.
* **Closure and measure** (`clo`, `pats`, `meas`, `meas_lt`, `meas_le`). The closure operator
  $`D_X`$ is extensive, monotone and idempotent, and it grows when $`X`$ shrinks. The measure counts
  the realized ordered patterns plus the missing determined positions. It drops when a part
  loses a pattern or gains a determined position.
* **Functional case** (`split_functional`, `three_color`). If every source position lies in the
  closure $`Q`$ of the target, the arcs $`\beta(x)\to\alpha(x)`$ form a functional digraph with no
  fixed points. A three-colouring of it removes the chosen pattern.
* **Tree growth** (`Zs`, `RichF`, `Ant`, `Eplus`, `fixed_labels`, `reconstruct`, `good_extend`,
  `good_adj_par`, `good_nonadj`, `good_embed`). These are the rich-fibre layering, the
  anticipated labels, the enlarged forbidden set and the full case analysis excluding every
  unwanted edge, including the same-parent diagonal case. If the deepest layer is nonempty the
  construction yields an induced ordered tree, so under the hypothesis that layer is empty.
* **Failed layers** (`split_layers`). Rich vertices of one layer carry no ordered edge of the
  chosen pattern. Poor vertices are split by the covering colouring so that a new position
  becomes determined by $`\beta`$.
* **Induction** (`split_step`, `core_color`, `core`). Strong induction on the measure gives at
  most `Lc n t ^ (2 ^ (n * n) + 2 ^ n * n)` colours for each diagonal-free part, independent of
  $`w`$.
* **Forests** (`forest_in_tree`). Each finite forest is an induced subgraph of an ordered tree
  `treeGraph t par` with `par k < k`. Vertices are ordered by distance to a root of their
  component, and acyclicity gives each vertex at most one earlier neighbour.

The proof differs from the written text in two inessential ways. Tree vertex $`k`$ is placed in the
layer $`Z_{t-k}`$ instead of a depth layer, which uses $`t`$ layers. A forest is embedded in an
ordered tree using fresh connector vertices. The written proof joins the components by paths.

## Coverage

The module covers the complete main theorem of [PROOF.md](PROOF.md): the stated chromatic bound,
the explicit exponent $`2^d-1`$ and the quantifiers. It does not compute the explicit written
constant $`C(d,F)`$. The consequence for hereditary set-defined classes follows directly, since a
forest missing from a hereditary class is excluded as an induced subgraph from every member.
The module does not state this consequence as a separate theorem.

## Check

```text
cd lean && lake env lean -DwarningAsError=true Conjectures/GyarfasSumnerSetDefined.lean
```

The following lines report separate `#print axioms` checks. The repository also requires all three theorems in its [axiom audit](../../lean/ProofAudit.lean).

```text
'GyarfasSumnerSetDefined.gyarfas_sumner_set_defined' depends on axioms: [propext, Classical.choice, Quot.sound]
'GyarfasSumnerSetDefined.gyarfas_sumner_set_defined_chromaticNumber' depends on axioms: [propext, Classical.choice, Quot.sound]
'GyarfasSumnerSetDefined.gyarfas_sumner_set_defined_directed' depends on axioms: [propext, Classical.choice, Quot.sound]
```
