# Lean formalization of the commensurator theorem

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3827) contributed the Lean formalization with Claude Opus 5.6. The written proof is by Claude and Cinna Davis.

The Lean development proves all results of the [written proof](PROOF.md): the facts of Section 2, Lemmas 1 to 5, the Theorem, and Corollaries 1 and 2. No published theorem is assumed. The facts that the written proof cites, including Lubotzky's pro-$`p`$ form of a theorem of M. Hall, are proved.

The [main file](../../lean/Conjectures/FreeProPCommensuratorRank.lean) imports the [supporting modules](../../lean/Conjectures/FreeProPCommensuratorRank). The definitions of free pro-$`p`$ groups and of the commensurator, and Schreier bases for normal subgroups of index $`p`$, come from the [development on determinants](../../lean/Conjectures/FreeProPPerfectAutomorphisms.lean). All names below are in the namespace `FreeProPCommensuratorRank`, unless they are attributed to that development.

## Definitions

- `IsFreeProP p x` says that the family `x` is a basis of a free pro-$`p`$ group. The group is profinite, its quotients by open normal subgroups are $`p`$-groups, and every map from the index set to a pro-$`p`$ group extends uniquely to a continuous homomorphism. `FreePro p (Fin d)` is a concrete free pro-$`p`$ group of rank $`d`$. Groups are taken in Lean's lowest universe `Type`. These definitions belong to the development on determinants.
- `Comm F`, from the same development, consists of the isomorphisms of topological groups between open subgroups of `F`. Two of them are identified if they agree on an open subgroup. The product is composition.
- `emb` sends an element of `F` to the class of the conjugation by it. The images of the open subgroups of `F` are a basis of neighbourhoods of 1 for the topology of `Comm F`. For a free pro-$`p`$ group of finite rank at least 2 this topology is Hausdorff, and `emb` is an open embedding (`t2Space_comm`, `isOpenEmbedding_emb`).
- `transport hE hF φ` is the isomorphism $`g\mapsto\varphi g\varphi^{-1}`$ from `Comm E` to `Comm F`, for an isomorphism of topological groups `φ` between open subgroups of `E` and `F`.
- `IsCommensurated H` says that $`H\cap gHg^{-1}`$ has finite index in $`H`$ and in $`gHg^{-1}`$ for every $`g`$ (`isCommensurated_iff`).

## Theorem and corollaries

Let `E` be a free pro-$`q`$ group of rank $`e\ge2`$ and `F` a free pro-$`p`$ group of rank $`d\ge2`$, for arbitrary primes $`p`$ and $`q`$.

- `main` is the Theorem. For every isomorphism of abstract groups `ψ` from `Comm E` to `Comm F` it states that $`p=q`$, that there is an isomorphism `φ` between open subgroups of `E` and `F` such that `ψ` equals `transport hE hF φ`, and that `ψ` is a homeomorphism.
- `corollary1` is Corollary 1. For $`p=q`$ the abstract groups `Comm F` and `Comm E` are isomorphic if and only if $`(d-1)/(e-1)=p^s`$ for some integer $`s`$. `question8` is the same statement for the groups `FreePro p (Fin d)` and `FreePro p (Fin e)`. `question8_two` evaluates it for $`p=2`$: ranks 2, 3, 5 and 9 give isomorphic groups, and rank 4 gives a different one.
- `corollary2` is Corollary 2. Every automorphism of the abstract group `Comm F` is conjugation by an element of `Comm F`.

**Lean excerpt**

```lean
theorem main {e d : ℕ} (he : 2 ≤ e) (hd : 2 ≤ d) {x : Fin e → E} {y : Fin d → F}
    (hx : IsFreeProP q x) (hy : IsFreeProP p y) (ψ : Comm E ≃* Comm F) :
    p = q ∧
    (∃ (E₁ : Subgroup E) (F₁ : Subgroup F) (hE : IsOpen (E₁ : Set E)) (hF : IsOpen (F₁ : Set F))
      (φ : E₁ ≃ₜ* F₁), ∀ g, ψ g = transport hE hF φ g) ∧
    IsHomeomorph ψ
```

## Standard facts

- Fact 1: `torsion_free` states that `F` is torsion-free. `fact1_centralizer` states that the centralizer in `F` of a nontrivial element is isomorphic to $`\mathbb Z_p`$ as a topological group and is not open. `card_basis_of_isOpen` states that an open subgroup has index $`p^k`$ for some $`k`$, and that it is free pro-$`p`$ of rank $`1+p^k(d-1)`$.
- Fact 2: `fact2` states that a finitely generated closed subgroup `C` has a basis that is part of a basis of an open subgroup. There are further basis elements exactly if `C` has infinite index.
- Fact 3: `fact3` gives the open subgroup of index $`p^k`$ with its explicit basis.
- Fact 4: `eq_one_of_commute_emb` states that only the identity of `Comm F` commutes with an open subgroup of `F`.
- Fact 5: `fact5` states that the centralizer in `Comm F` of a finitely generated closed subgroup of infinite index is not trivial.
- `isCommensurated_range` and `IsCommensurated.inf` state that `F` is commensurated in `Comm F` and that the intersection of two commensurated subgroups is commensurated.

## Lemmas

- Lemma 1: `lemma1` states that two closed subgroups of infinite index with bases of the same finite size are conjugate in `Comm F`. By Fact 2 every finitely generated closed subgroup has such a basis. `lemma1_elements` states that any two nontrivial elements of `F` are conjugate in `Comm F`.
- Lemma 2: `lemma2` states that a nontrivial closed subgroup of `F` that is commensurated in `Comm F` is open in `F`.
- Lemma 3: `lemma3` states that $`F\cap\psi(E)\ne1`$.
- Lemma 4: `lemma4_open` states that each of $`N_E`$ and $`N_F`$ is trivial or open. `lemma4` states that both are trivial or both are open. The groups are `NE ψ` and `NF ψ`, defined with the closure `Del ψ` of the graph in `E × F`.
- Lemma 5: `lemma5` states that $`N_E`$ and $`N_F`$ are trivial.
- `isOpen_closure_Lam` states that the closure of $`\Lambda_E`$ is commensurated and open in `Comm E`. The statement for $`\Lambda_F`$ is the case of `ψ.symm`.
- `nonempty_mulEquiv_iff` states that `Comm E` and `Comm F` are isomorphic as abstract groups if and only if they are isomorphic as topological groups.

## Differences from the written proof

- Lemma 3 is proved without the scale function of Willis. Suppose that $`F\cap\psi(E)=1`$, let $`1\ne x\in F`$ and put $`z=\psi^{-1}(x)`$. Then `E` is a union of countably many cosets of the closed centralizers in `E` of the powers $`z^n`$ with $`n\ge1`$. By the Baire category theorem one of these centralizers is open, so $`z^n=1`$ by Fact 4. This contradicts Fact 1.
- The second part of Lemma 4 is proved with powers of one nontrivial pair $`(x,\psi(x))`$ of the graph. The written proof uses the isomorphisms (1) between the quotients, which are stated separately as `exists_quotient_equiv`.
