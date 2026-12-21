# Lean formalization of the Erdős 616 upper bound

The [Lean source](../../lean/Conjectures/Erdos616LocalTransversals.lean) proves the theorem of [the linear error proof](LINEAR-ERRORS.md) with its constant $`10^{-8}`$ and no unproved hypotheses. The [split lemma](SPLIT-SYMMETRY.md) and the minimum-pair normalization from [the first proof](PROOF.md) are included.

## Main theorems

All names are in the namespace `Erdos616LocalTransversals`.

`lt_of_lt_transversalNumber` states that for $`r\ge3`$, a positive integer $`t`$ and an $`r`$-uniform family $`\mathcal F`$ satisfying the local condition,

```math
 \tau(\mathcal F)\gt t\quad\Longrightarrow\quad r+2\gt(5+10^{-8})t.
```

**Lean excerpt**

```lean
theorem lt_of_lt_transversalNumber {r t : ℕ} (hr : 3 ≤ r) (ht : 0 < t) {F : Set (Finset V)}
    (unif : ∀ e ∈ F, e.card = r) (loc : LocallyIntersecting r F)
    (h : (t : ℕ∞) < transversalNumber F) :
    (5 + 1 / 10 ^ 8 : ℝ) * t < r + 2
```

`transversalNumber_le` is the resulting bound $`\tau(\mathcal F)\le\lceil(r+2)/(5+10^{-8})\rceil`$.

**Lean excerpt**

```lean
theorem transversalNumber_le {r : ℕ} (hr : 3 ≤ r) {F : Set (Finset V)}
    (unif : ∀ e ∈ F, e.card = r) (loc : LocallyIntersecting r F) :
    transversalNumber F ≤ (⌈((r : ℝ) + 2) / (5 + 1 / 10 ^ 8)⌉₊ : ℕ∞)
```

## Definitions

The vertex type `V` is arbitrary. A family is a set of finite subsets of `V`, and both may be infinite.

**Lean excerpt**

```lean
def LocallyIntersecting (r : ℕ) (F : Set (Finset V)) : Prop :=
  ∀ G ⊆ F, G.Nonempty → (⋃ e ∈ G, (e : Set V)).encard ≤ ((3 * r - 3 : ℕ) : ℕ∞) →
    ∃ v, ∀ e ∈ G, v ∈ e

def IsTransversal (F : Set (Finset V)) (T : Set V) : Prop := ∀ e ∈ F, ∃ v ∈ e, v ∈ T

noncomputable def transversalNumber (F : Set (Finset V)) : ℕ∞ :=
  ⨅ (T : Set V) (_ : IsTransversal F T), T.encard
```

`LocallyIntersecting` says that every nonempty subfamily whose union has at most $`3r-3`$ vertices has a common vertex. `transversalNumber` is the least cardinality of a set of vertices meeting every edge, with infinite cardinalities recorded as the top element.

## Proof structure

- `exists_finite_subfamily` reduces an arbitrary family to a finite one, and `normalize` carries out the minimum-pair argument.
- `Setup.compare` is the comparison of two rows by complementary exclusions. Averages over random edges are finite weighted sums.
- `Setup.start` constructs the starting triangle and `Setup.complete` completes any split of a starting row.
- `Sys.split` is the split lemma, with the same bound $`6\eta`$. The structure `Sys` records the hypotheses of [the written lemma](SPLIT-SYMMETRY.md), including $`\eta\ge0`$, $`a\le1/3`$, $`a\gt170\eta`$ and the condition that $`at`$ is an even integer. The last is stated as `Grid t a` and `Grid t (a / 2)`, which say that $`at`$ and $`at/2`$ are natural numbers. Positivity of $`a`$ follows from $`a\gt170\eta\ge0`$.
- `Setup.false` is the final contradiction from four edges.

## Scope

Both forms of the main theorem are fully formalized. The separate finite three-row lemma in [FINITE-ROWS.md](FINITE-ROWS.md), used only for the weaker constant $`10^{-28}`$, is not formalized. The $`3/16`$ lower construction of Erdős, Hajnal and Tuza is not formalized. The optimal coefficient remains open.

The two theorems depend only on the axioms `propext`, `Classical.choice` and `Quot.sound`.
