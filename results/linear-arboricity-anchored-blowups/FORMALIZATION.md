# Lean verification of the odd fibre case

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed this formalization with Claude. The source is [`LinearArboricityBlowups.lean`](../../lean/Conjectures/LinearArboricityBlowups.lean).

## Statement checked

**Lean excerpt**

```lean
theorem hasForests_blowup {k : ℕ} [Finite V] (T : Template V k) (Q : SimpleGraph V)
    (hQ : ∀ a b, Q.Adj a b ↔ ∃ F, (T.C F).Adj a b) (h : ℕ) :
    HasForests (blowup Q (2 * h + 1)) (k * (2 * h + 1) + 1)
```

`HasForests G r` says that the edges of `G` are partitioned into `r` graphs, each without cycles and of maximum degree at most two. `blowup Q m` replaces each vertex with `m` independent vertices.

A `Template` holds the hypotheses of the first statement in the [proof](PROOF.md):

- `k` edge-disjoint colour classes of maximum degree at most two;
- one anchor edge on every cycle of each class, and none elsewhere;
- anchors forming a graph of maximum degree at most two;
- on every cycle of anchors, an edge whose two neighbouring anchors have the same colour.

So every odd fibre size `m` has linear arboricity at most `k m + 1`. This includes the matching-anchor case for odd `m`, where there is no anchor cycle.

## Difference from the written proof

Each colour class is lifted by one matching on every template edge, with differences chosen so that a lap of a template cycle shifts the level by one. The written proof takes zigzag paths on the path components. The shifts on cycles are reused from [`GallaiBlowups.lean`](../../lean/Conjectures/GallaiBlowups.lean).

## Not covered

- Even fibre sizes, including the path stitching and the even-cycle and matching statements for them.
- The lower bound by edge count showing that `k m + 1` is optimal for regular templates.
- The toroidal grid example.
- The unrestricted linear arboricity conjecture.
