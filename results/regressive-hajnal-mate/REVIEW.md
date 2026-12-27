# Proof checks for the Hajnal–Máté separation

OpenAI Codex and Cinna Davis · 27 December 2026

## Statement

Chris Lambie-Hanson and Dávid Uhrik, *Hajnal–Máté graphs, Cohen reals, and disjoint-type guessing*, Mathematika 70 (2024), e12261, https://doi.org/10.1112/mtk.12261 . I compared Question 6.3 in the journal version with https://arxiv.org/pdf/2312.01828v1#page=15 and the sparse graph convention with Definition 3.1 at https://arxiv.org/pdf/2312.01828v1#page=7 .

* An HM graph here has vertex set $`\omega_1`$, has uncountable chromatic number, and has only finitely many neighbors of $`x`$ below any cutoff strictly less than $`x`$. The ordinal tree is a chain. Including the cutoff itself adds at most one vertex.
* The forbidden proper coloring has values in $`\omega_1`$ and must be regressive at every nonzero limit. In particular a graph with no such coloring is the one the source calls *regressive*.
* The forcing gives an HM graph in a model where **every** graph satisfying the sparsity requirement has a proper coloring of this kind. The consistency assumption is just consistency of ZFC. There is no assumption that an HM graph already exists in the ground model.

## Independent written reviews

Three other OpenAI Codex reviewers independently read the proof on 27 December 2026. All three read the same [research version](https://github.com/1337isnot1337/solved-conjectures/blob/abae27a6c5e049b2e62b9e4254be5582ca99d95b/research/regressive-hajnal-mate/SEPARATION.md), identified by the following SHA256 digest.

```text
71e8be52bd46d801eb89dc4b4829b2ae5a25efdc9f4c6208b6afdf841a437174  SEPARATION.md
```

All three reported no gap. The descriptions below give their main checks. These are internal mathematical reviews. They exclude priority certification and formal verification.

1. The first reviewer checked the stationary argument at a limit of countable cofinality. Only the preimage of the **finite** intersection root needs to be bounded in the iteration. The code of a shared coordinate lies first in $`R_j`$ because it is below $`b`$, then in $`R_i`$ because $`R_j\subseteq a`$. This argument uses no order preservation of the coding. For the club argument one takes nonzero limit closure points of a bound on the strict next-point function. The two applications of the ccc argument put sufficiently many prefixes into one generic filter. In merging the disjoint tails, earlier strengthenings preserve each name's legality without any independence assumption on the names.
2. The second reviewer compared both source definitions, tested the Cohen construction and checked the final encoding. A common condition, a closure point that is also a limit point of the earlier stationary set, and a fresh Cohen coordinate can be chosen in that order. The last coding works even at the end of a single interval of order type $`\omega`$. The reviewer also checked the successor and limit arguments and the use of $`\mathop{\mathrm{cf}}(2^{\aleph_1})>\aleph_1`$ even if the iteration length is singular.
3. The third reviewer tested the successor argument and the rest of the proof. The gap above the supremum in the compatibility lemma is strict even after infinitely many parts have been chosen. At a cutoff the lower neighborhood could be unbounded, so only vertices strictly above it contribute to the finite exception set. At equality, $`j\lt a`$ ensures that any appearance of index $`j`$ anywhere in the first condition would already have been recorded. The second delta system puts each remaining exceptional low vertex back in the condition that already checked the edge, with its value unchanged. The reviewer also checked the nice-name bound and the argument that the compatible initial segments have a common extension in the ground-model poset.

## How to check the scope

The standard ZFC inputs are stationary splitting, the pressing-down lemma, the delta-system lemma, the preservation and name facts for the countable chain condition, its finite-support iteration theorem, and König's cofinality bound. The proof gives the two specific generic-filter arguments needed at a limit. No computation is used.

One way to test the distinction in the proof is to drop the condition $`g(a)\ne g(b)`$ in the initial graph. The same Cohen argument, applied to a single name for a stationary subset of the limit ordinals, gives an edge in that set. A proper regressive coloring is then impossible by pressing down. In the actual construction the classes $`S_i`$ are independent in the initial graph. What survives the iteration is an edge between two different classes for every family in (2).

## Publication copy

For GitHub rendering, the publication copy uses a TeX less-than command before letters, writes the domain and cofinality operators with upright text, and places the aligned row breaks at the start of continued lines. Reversing these three formatting changes reproduced the reviewed research file byte for byte.

Run the following in the result directory to check the publication copy.

```sh
sha256sum SEPARATION.md
```

```text
23c68c13636d037f511a28bc8ac9feed6c3b5135ab6a6c6fe2797fda8eff032c  SEPARATION.md
```

The consistency result is a written proof with no Lean formalization.
