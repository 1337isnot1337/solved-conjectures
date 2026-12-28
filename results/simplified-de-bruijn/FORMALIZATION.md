# Lean formalization: word-representability of simplified de Bruijn graphs

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3661) with Claude Opus 5.6.

Both theorems of [the written proof](PROOF.md) are proved in Lean. The main module is [SimplifiedDeBruijn.lean](../../lean/Conjectures/SimplifiedDeBruijn.lean), in namespace `SimplifiedDeBruijn`.

## Statements

`deBruijn n k` is $`S(n,k)`$: its vertices are all functions `Fin n → Fin k`, and two different words are adjacent when one is a shift of the other. `restricted m n k` is $`S_m(n,k)`$, the subgraph induced on the words whose consecutive letters differ by at least $`m`$. `WordRepresentable G` says that some list of vertices contains every vertex and that, for different vertices $`x`$ and $`y`$, deleting all other letters leaves no two equal consecutive letters exactly when $`x`$ and $`y`$ are adjacent.

**Lean excerpt**

```lean
theorem deBruijn_wordRepresentable (n k : ℕ) (hn : 4 ≤ n) :
    WordRepresentable (deBruijn n k)

theorem restricted_wordRepresentable (m n k : ℕ) (hn : 4 ≤ n) :
    WordRepresentable (restricted m n k)

theorem restricted_three_wordRepresentable_iff {m k : ℕ} (hm : 1 ≤ m) :
    WordRepresentable (restricted m 3 k) ↔ k ≤ 4 * m

theorem not_semiTransitive_one_three_five :
    ¬ ∃ D, SemiTransitive (restricted 1 3 5) D
```

The first two are Theorem 1, the third is Theorem 2 and the last is Proposition 3. For $`k=0`$ and positive length the graphs have no vertices and the statements are trivial.

The results that the written proof takes from the literature are proved here as well.

- `wordRepresentable_iff_semiTransitive` is the Halldórsson–Kitaev–Pyatkin theorem: a finite graph is word-representable if and only if it has a semi-transitive orientation. `SemiTransitive G D` says that `D` directs every edge of `G`, has no directed cycle, and that whenever an arc joins the ends of a directed path, all arcs from earlier to later vertices of the path are present.
- The positive half of Theorem 2, which the written proof cites from Huang, Kitaev and Pyatkin, follows here from a 3-colouring: replacing each letter $`a`$ by the integer part of $`a/m`$ reduces $`k\le4m`$ to a colouring of the 36 words of $`S_1(3,4)`$.
- The source condition of Kitaev and Sun is obtained for the word `012` by taking a representing word in which all letters occur equally often and rotating it (`exists_uniform`, `exists_order`).

## The finite refutation

The proof of Proposition 3 in Lean does not use the files or the clause system of the written proof. It uses its own unit-propagation refutation. Its input consists of clauses forbidding closed walks and shortcut walks, unit clauses saying that `012` precedes each of its eight neighbours, and nine clauses that break the four symmetries fixing `012`. [Data.lean](../../lean/Conjectures/SimplifiedDeBruijn/Data.lean) holds the clauses, input and learnt, and [Cert.lean](../../lean/Conjectures/SimplifiedDeBruijn/Cert.lean) the propagation hints. The checker in [Checker.lean](../../lean/Conjectures/SimplifiedDeBruijn/Checker.lean) is proved sound and is run by the kernel with `decide +kernel`; no native evaluation is used. The symmetry-breaking clauses are proved in the main module.

The clauses and hints are generated data, found with the SAT solver CaDiCaL. The scripts that generated them are not part of the repository. The solver is not trusted: the kernel checks every input clause and every step.

## Not covered

Lemma 2 of the written proof has no separate Lean theorem; its use is inside `no_fwd_cycle` and `no_bwd_cycle`. The remarks of the written proof are not formalized: the case $`m=0`$ with $`n\le3`$, which rests on Petyuk's theorems, the colouring computations for $`S(4,k)`$ and $`S(5,k)`$, and the extension to other ordered alphabets.
