# Lean formalization of the self-embedding results

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3679) with Claude Opus 5.6.

The results concern [Conjecture 3 in Żak's author manuscript](https://home.agh.edu.pl/~zakandrz/Publikacje/size_maxdegree.pdf#page=4). A finite simple graph $`F`$ of order $`n`$ embeds in its complement if some permutation of its vertices sends every edge to a nonedge. The conjecture says that this holds whenever

```math
e(F)+\Delta(F)\le 2n-7 .
```

The Lean module proves the counterexamples and the clique-union theorem of the [main page](README.md), and the theorem of the page on [subcubic graphs and small orders](SUBCUBIC.md). No published result is assumed as a hypothesis.

## Definitions

Graphs are Mathlib's `SimpleGraph V` on any finite type `V`. The number of edges is `F.edgeFinset.card` and the maximum degree is `F.maxDegree`. The bound is written without subtraction, as `F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * Fintype.card V`.

**Lean excerpt**

```lean
def SelfPacks (F : SimpleGraph V) : Prop :=
  ∃ f : Equiv.Perm V, ∀ x y, F.Adj x y → ¬ F.Adj (f x) (f y)

def IsException (F : SimpleGraph V) : Prop :=
  Nonempty (F ≃g k4s 2 11) ∨ Nonempty (F ≃g k4s 3 14)
```

Here `k4s r n` is the graph on `Fin n` that consists of $`r`$ disjoint copies of $`K_4`$ and isolated vertices. The two exceptions are therefore $`2K_4\cup 3K_1`$ and $`3K_4\cup 2K_1`$. The theorem `selfPacks_iff_exists_hom` shows that `SelfPacks F` holds exactly when there is an injective graph homomorphism from `F` to its complement.

## Theorems

All names are in the namespace `ZakSelfEmbedding`.

* `counterexamples`: both exceptional graphs attain equality in the bound and do not embed in their complements.
* `bound_not_sufficient`: the conjecture, stated for all orders, is false.
* `cliqueUnion_classification`: among the graphs that satisfy the bound and whose components are complete, exactly the two exceptions do not embed.
* `classification`: among the graphs that satisfy the bound and have order at most fourteen or maximum degree at most three, exactly the two exceptions do not embed.
* `selfPacks_of_card_le_ten`: a graph of order at most ten that satisfies the bound embeds. With `counterexamples` this gives `isLeast_counterexample_order`: eleven is the smallest order of a counterexample.
* `selfPacks_of_subcubic`: a graph of maximum degree at most three embeds when its order is fifteen, seventeen or at least nineteen, without any bound on the number of edges.

**Lean excerpt**

```lean
theorem classification (F : SimpleGraph V) [DecidableRel F.Adj] [Fintype F.edgeSet]
    (h : F.edgeFinset.card + F.maxDegree + 7 ≤ 2 * Fintype.card V)
    (hn : Fintype.card V ≤ 14 ∨ F.maxDegree ≤ 3) : SelfPacks F ↔ ¬ IsException F
```

## Proof

The [degree bound for self-embeddings](https://github.com/1337isnot1337/solved-conjectures/blob/main/lean/Conjectures/ZakSelfEmbedding/Size.lean#L91-L98) applies [`KaulReinigerGraphPacking.packs_of_topSum_lt`](https://github.com/1337isnot1337/solved-conjectures/blob/35a47ceeaf22255f0edfff65b0bf57e66ca925bd/lean/Conjectures/KaulReinigerGraphPacking/Basic.lean#L381) to two copies of the same graph. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) formalized that packing theorem with Claude Sonnet 5.6 in [the earlier contribution](https://github.com/1337isnot1337/solved-conjectures/pull/3196).

The clique-union theorem follows the written proof. The needed direction of the Gale–Ryser theorem, for equal row and column sums, is proved in the module.

The classification uses its own finite check instead of the C++ program. A checker written in Lean enumerates labelled graphs with prescribed degrees and finds a packing for each, apart from graphs contained in explicit lists. Two further functions of the checker add a vertex to a listed graph and remove edges from it. The soundness of all three functions is proved. Each evaluation is a theorem proved by `decide +kernel`, so the kernel performs the whole search and `native_decide` is not used.

Additional reductions make this search smaller than the written one. They remove a vertex of degree one, a vertex of degree two whose neighbours have degree two, an isolated vertex together with a vertex of maximum degree, or a component $`K_2`$ together with a vertex of maximum degree. For subcubic graphs, the orders from thirteen to eighteen are treated by reinserting a vertex of degree at most two, and the orders from nineteen on by the Sauer–Spencer bound. That bound is a consequence of a packing theorem already proved in the shared Lean package.

## Not covered

The large-order form of the conjecture is a separate result and is not part of this module. The C++ program and the counts in its table are not formalized. The remark on the main page about the Bollobás–Eldridge–Catlin conjecture is also not formalized.

[Lean source](../../lean/Conjectures/ZakSelfEmbedding.lean)
