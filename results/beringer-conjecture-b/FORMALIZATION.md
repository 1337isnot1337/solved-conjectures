# Lean formalization of the counterexample to Beringer's Conjecture B

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3695) with Claude Opus 5.6.

The Lean module proves every theorem and lemma of the [written proof](PROOF.md). Zeng's theorem is proved as well, so no published result is assumed. The proofs contain no `sorry` and use only the axioms `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/BeringerConjectureB.lean), namespace `BeringerConjectureB`.

## Main statements

**Lean excerpt**

```lean
def ConjectureB : Prop :=
  ∀ (V : Type u) (G : Digraph V),
    (∀ (W : Type u) (H : Digraph W), IsSubdivision G H → StronglyKernelPerfect H) → Safe G

theorem not_conjectureB : ¬ ConjectureB.{u}

theorem exists_counterexample :
    ∃ (V : Type) (_ : Countable V) (G : Digraph V),
      (∀ v, ¬ Relation.TransGen G.Adj v v) ∧ ¬ Safe G ∧
      ∀ (W : Type u) (H : Digraph W), IsSubdivision G H → StronglyKernelPerfect H
```

`not_conjectureB` says that Conjecture B is false, in every universe. `exists_counterexample` says that some digraph on a countable vertex set, without directed cycles, is dangerous although all its subdivisions are strongly kernel-perfect. The proof uses Zeng's digraph `zeng`.

## Definitions

* `Digraph V` is Mathlib's type of digraphs: an arbitrary relation on `V`. Loops are allowed.
* `Network G` gives each vertex a Boolean function of the values at its out-neighbours. `Safe G` says that every network on `G` has a fixed point. Dangerous means `¬ Safe G`.
* `Subdigraph G` is a set of vertices of `G` with a set of arcs of `G` between them. `Subdigraph.IsKernel` is the definition of a kernel on the proof page, and `StronglyKernelPerfect G` says that every subdigraph of `G` has a kernel.
* `subdivide G n` replaces each arc `e` by a directed path with `n e` new internal vertices, so of length `n e + 1`. `IsSubdivision G H` says that `H` is isomorphic to `subdivide G n` for some `n`.
* `zeng` has the vertices $`v_{s,k}`$, given as pairs of a finite list and a natural number, and an arc from $`v_{s,k}`$ to $`v_{si,j}`$ for all $`j`$ and all $`i\ge\lfloor k/2\rfloor`$.

## Where each step is

| Written proof | Lean theorem |
| --- | --- |
| Features of the digraph | `zeng_adj_iff`, `zeng_acyclic` |
| Lemma 1 | `Subdigraph.exists_isKernel`, `stronglyKernelPerfect_of_isSubdivision` |
| Lemma 2 | `exists_isFixedPoint_of_isSignedConjunctive` |
| Every subdivision is strongly kernel-perfect | `stronglyKernelPerfect_of_isSubdivision_zeng` |
| Zeng's theorem | `not_safe_zeng` |
| Lemma 2 for gates that learn a finite amount from each child fibre | `exists_isFixedPoint_of_finiteInformation` |
| Converse of Conjecture B | `Safe.stronglyKernelPerfect_of_isSubdivision` |
| Safety under subdigraphs and subdivisions, and danger from a kernelless subdivision (Beringer, Proposition 2.6.4, Corollary 2.7.4 and Proposition 2.8.9) | `Safe.toDigraph`, `IsSubdivision.safe_iff`, `not_safe_of_isSubdivision` |

Three points differ from the text.

* Lemma 1 is proved for every digraph $`G`$, not only for Zeng's. The converse of Conjecture B then follows directly, without the two propositions of Beringer that the text cites.
* In Lemma 1 the values along a path are computed backwards from its end. The value at the first vertex is a function of the value at the target, and the four functions from one bit to one bit replace the cases for the parity of $`\ell`$ and $`m`$.
* In Lemma 2 one formula defines all stages, $`R_s^\alpha=\bigcap_{\beta\lt\alpha}\Phi_s(\prod_iR_{si}^\beta)`$. The ultrafilter argument then shows by induction that no stage is empty, with no separate case for successor ordinals.

## Not covered

The proof page also mentions Zeng's theorem on digraphs with at most countably many ends, which the counterexample does not use. It is not formalized here. Zeng's Question (1) stays open.
