# Lean formalization

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3712) with Claude Opus 5.6.

The [Lean module](../../lean/Conjectures/CommonUncountableChromatic.lean) proves the Theorem of [PROOF.md](PROOF.md) in full, together with its Lemma and the answers to Problems 4.2 and 4.3. No published theorem is assumed. The existence of a Countryman line, which the written proof cites from Shelah, is proved in the module. All names below are in the namespace `CommonUncountableChromatic`.

## Definitions

* `Omega1` is Mathlib's canonical well-ordered type of order type $`\omega_1`$. It and some basic facts about it come from the module [EGHShelahGraphAvoidance](../../lean/Conjectures/EGHShelahGraphAvoidance.lean), which [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed with Claude Opus 5.5 in [the Shelah-graph formalization](https://github.com/1337isnot1337/solved-conjectures/pull/2661).
* `chromaticCardinal G` is the least cardinality of a set of colours that admits a proper colouring of `G`. Mathlib's own chromatic number does not distinguish infinite cardinals. `chromaticCardinal_le_aleph0_iff` shows that this number is countable if and only if there is a proper colouring by natural numbers.
* `product G H` is the graph on pairs in which both coordinates have to be adjacent. The complement `Gᶜ` is Mathlib's.
* `F ⊑ G` is Mathlib's `SimpleGraph.IsContained`. It says that there is an injective homomorphism from `F` to `G`, so `F` is isomorphic to a subgraph of `G`, which need not be induced. A common subgraph of `G` and `Gᶜ` is a graph `F` with `F ⊑ G` and `F ⊑ Gᶜ`.
* `IsCountryman C` says that the linear order `C` is uncountable and that its square is the union of a sequence of chains in the coordinatewise order.
* `orderGraph φ`, for a map `φ` from $`\omega_1`$ to a linear order, joins two countable ordinals if `φ` orders them in the same way as the usual order. For a second linear order on the set $`\omega_1`$ and the identity map this is the graph of the written proof.
* `NoMonotoneSeq C` says that `C` has no strictly increasing and no strictly decreasing sequence of length $`\omega_1`$.

## Main theorem

**Lean excerpt**

```lean
theorem exists_graph : ∃ G : SimpleGraph Omega1,
    (chromaticCardinal G = ℵ₁ ∧ chromaticCardinal Gᶜ = ℵ₁) ∧
    (∀ (V : Type v) (F : SimpleGraph V), F ⊑ G → F ⊑ Gᶜ → chromaticCardinal F ≤ ℵ₀) ∧
    chromaticCardinal (product G Gᶜ) = ℵ₁
```

The common subgraph `F` can have any vertex type, in any universe. `theorem_of_countryman` proves the same three statements for `orderGraph φ` whenever `φ` is an injection of $`\omega_1`$ into a Countryman line.

* `problem_4_2` gives two graphs on $`\omega_1`$ whose product has chromatic number $`\aleph_1`$ and which have no common subgraph of uncountable chromatic number.
* `problem_4_3` states that the following is false: for every graph `G` on $`\omega_1`$ such that `G` and `Gᶜ` have uncountable chromatic number, there is a common subgraph of the two with uncountable chromatic number.

## Parts of the proof

* `exists_countryman_order`: there is a linear order on the set $`\omega_1`$ that is a Countryman line. The proof first constructs functions $`e_\alpha`$ for all $`\alpha\lt\omega_1`$ (`exists_coherent`). Each is finite-to-one below $`\alpha`$, and two of them differ only at finitely many places below both indices. The functions are ordered lexicographically. A pair $`\alpha\lt\beta`$ gets a finite code that records the small values of $`e_\alpha`$ and $`e_\beta`$ and all values where the two differ. Pairs with the same code form a chain (`first_difference`).
* `IsCountryman.noMonotoneSeq` is the Lemma.
* `chromaticCardinal_orderGraph` and `chromaticCardinal_compl_orderGraph` are part (1).
* `common_subgraph_countable` is part (2).
* `chromaticCardinal_product` is part (3).
* `IsCountryman.of_orderEmbedding`: an uncountable suborder of a Countryman line is a Countryman line.

## Remarks of the written proof

* Parts (1) and (3) are proved from `NoMonotoneSeq` alone, as the first remark says. `sierpinski_graph` applies them to every injection of $`\omega_1`$ into the real line. `IsAronszajnLine` defines Aronszajn lines, and `aronszajn_graph` applies the general statements to them.
* `common_subgraph_countable_of_product`: if the product of two graphs is countably chromatic, then so is every common subgraph of the two.
* The results of L. Soukup under $`\diamondsuit`$ and by forcing, and the statement that ZFC does not prove the existence of his graphs, are background and are not formalized.
