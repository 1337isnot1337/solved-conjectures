# Lean formalization of the bipartite-link construction

The module `TuranAugmentedPentagon` formalizes the main theorem of [PROOF.md](PROOF.md):
for all $n\ge r\ge2$ there is an $r$-uniform hypergraph on $n$ vertices with at least
$\binom nr/(728r)$ edges, all of whose links of $(r-2)$-sets are bipartite. The proof follows
the repository's own construction and counting for every $n$ and $r$. It does not assume the
core argument as a hypothesis.

[Lean source](../../lean/Conjectures/TuranAugmentedPentagon.lean)

## Main statements

**Lean excerpt**

```lean
theorem TuranAugmentedPentagon.exists_bipartite_links (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      n.choose r ≤ 728 * r * Hs.card

theorem TuranAugmentedPentagon.main_theorem (n r : ℕ) (hr : 2 ≤ r) (hrn : r ≤ n) :
    ∃ Hs : Finset (Finset (Fin n)), (∀ E ∈ Hs, E.card = r) ∧
      (∀ S : Finset (Fin n), S.card = r - 2 → (link Hs S).Colorable 2) ∧
      (∀ (W : Type*) (F : SimpleGraph W), ¬ F.Colorable 2 → ¬ ContainsAugmentation Hs r F) ∧
      (n.choose r : ℚ) / (728 * r) ≤ Hs.card
```

A hypergraph is a `Finset` of subsets of `Fin n`, and every edge has exactly $r$ elements.
`link Hs S` is the `SimpleGraph` on `Fin n` in which $x\sim y$ when $x\ne y$, both lie outside
$S$, and $`S\cup\{x,y\}\in`$ `Hs`. Mathlib's `Colorable 2` is bipartiteness.
`ContainsAugmentation Hs r F` says that $F^{(r)}$ embeds in `Hs`: an injective map sends the
vertices of $F$ and $r-2$ stem vertices into `Fin n`, and each edge of $F$ together with the
stem goes to an edge of `Hs`. `main_theorem` adds the remark from Section 5 that the same
hypergraph avoids $F^{(r)}$ for every non-bipartite $F$. The axiom check
`#print axioms` reports only `propext`, `Classical.choice` and `Quot.sound` for both theorems.

## What the development proves

- **Section 2, the ordered-set lemma.** `chain`, `col` and `col_ne` give the coloring
  $b_g(x)+u_g$ in closed form. Positions in an ordered set are ranks (`rk`), and condition (1)
  is `Alternates`.
- **Section 3, the tests.** `binPart`, `load`, `N`, `testVerts`, `transversals`, `Pass`,
  `digit` and `G` are the bins, the levels $N_j(E)$, the tested pairs, the transversal sums (2),
  the least passing index $d_p(E)$ and $`G(E)=\sum p!\,d_p(E)`$. `fact_digits_lt` and
  `fact_digits_inj` give identity (3) and the uniqueness of factorial digits.
  `transversal_sum_split` writes the test sum inside one bin as $B_p(x_{i,p})+B_p(x_{i,p+1})$.
- **Section 4, the checksum.** `H`, `Bstar`, `R`, `Lft`, `M`, `mid`, `V` and `checksum` are
  defined as in the source. `H_insert` is equation (4), `V_insert_bounds` places each increment
  in its interval, and `separation` shows that two extensions of an $(r-1)$-set with equal
  checksum use the same bin.
- **Section 5, the links.** `link_colorable` proves that every residue class `family f β r c`
  of eligible $r$-sets has bipartite $(r-2)$-links, for every bin assignment $\beta$ into
  $q\le16r$ bins and every bit table $f$. Neighbors of a vertex lie in one bin
  (`link_nbrs_same_bin`). Edges inside a bin are colored by Section 2 once the digits are
  shown to be fixed (`link_bin_coloring`).
- **Section 5, the count.** The probabilistic argument is an exact count over the finite space of
  all bin assignments `Fin n → Fin (4 * r)` and all bit tables. `caps_count` uses Markov's
  inequality and a union bound to show that at least $3/4$ of the assignments meet the caps.
  `tests_count` shows that, for each assignment, at least $1/2$ of the bit tables pass every
  required test. For this it shows that the $p+1$ parities at position $p$ are equidistributed:
  `card_fail_mul` uses a surjective additive map and `AddMonoidHom.card_fiber_eq_of_mem_range`.
  `M_le` proves $M\le273r$. Averaging and pigeonholing over the $M$ residues give
  $`\binom nr\le 728r\,\lvert H\rvert`$.

## Modeling choices

- The independent bits $f_{p,I,a}(z)$ are indexed by $(p,a,Z)$, where $Z\subseteq$ `Fin n` is
  the set of vertices that $z$ selects. Bins are disjoint, so $Z$ determines both $z$ and $I$.
  Different entries of one table therefore remain different, independent coordinates. The
  finite sample space is `Fin r × Fin r × Finset (Fin n) → ZMod 2`.
- The caps are imposed for $1\le j\le r$. The level-zero cap $q\le16r$ holds automatically and
  is the hypothesis `hq` of the deterministic part.
- The checksum is the representative of (5) in $`\{0,\ldots,M-1\}`$, computed as an integer
  remainder.

## Not covered

The development does not formalize the density limit $\pi(F^{(r)})\ge1/(728r)$ as a limit in $n$.
It proves the finite statement for every $n\ge r$ from which the limit follows. It also does not
formalize the known upper bound $\pi(F^{(r)})\le1/r$ of Section 6, which comes from earlier
work.
