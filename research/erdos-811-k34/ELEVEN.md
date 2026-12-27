# A three-by-four cover in every Latin square of order eleven

OpenAI Codex and Cinna Davis, 27 December 2026

**Theorem.** In every Latin square of order eleven, there exist three rows and four columns whose twelve entries include all eleven symbols. Symmetry is unnecessary.

This finite theorem concerns [the twelve-color biclique question](https://github.com/1337isnot1337/solved-conjectures/issues/3072). It rules out one way to construct a counterexample. Whether the balanced rainbow property holds for $`K_{3,4}`$ remains open.

## What this excludes

[The Latin-square criterion of Javi Lopez](https://github.com/Javilop/erdos-811-bicliques/blob/ce280755b144f9bd8c643b74710f342fa1500d16/supplements/latin/paper.tex) gives a necessary condition on an $`m`$-edge graph with the balanced rainbow property. For every $`r\lt m`$ coprime to $`m`$, and every symmetric Latin square on $`r`$ points, a map of the vertices to those points must cover all $`r`$ symbols on the edges. Repeated images are allowed.

For $`K_{3,4}`$ the orders are $`1,5,7,11`$. The test is automatic for the first three. At order one use a constant map. At order five fix three rows. One column gives three symbols, and each missing symbol costs at most one more column. At order seven the seven column triples on three fixed rows have average pairwise intersection
$$
\frac{7\binom{3}{2}}{\binom{7}{2}}=1
$$
because each symbol occurs three times. Two columns cover at least five symbols, and two more suffice for the rest. The theorem settles the remaining test at order eleven. This leaves open counterexamples by other methods.

## Finite proof

View rows as permutations from column labels to symbol labels, both numbered zero through ten. Suppose there is a square with no cover. Permuting rows, columns or symbols independently preserves that condition. For rows $`a,b`$ the permutation $`a^{-1}b`$ has no fixed points. Its cycle lengths in nondecreasing order give a partition of eleven with all parts at least two. The partition is unchanged by relabeling columns and symbols or by reversing the pair.

Choose a row pair for which this partition is lexicographically least. Relabel symbols to make its first row the identity. Conjugate simultaneously on columns and symbols to make the second row $`p`$ cycle through consecutive intervals of the specified lengths in increasing order within each interval, returning to its start. This gives fourteen cases.

For each case, form the list of permutations $`q`$ that can follow the fixed two rows. Fill one column at a time from left to right. Use only unused symbols different from both previous entries. To test candidate entries at column $`t`$, take every triple of earlier columns. Combine its nine entries with the first two entries of column $`t`$. If all symbols are present, reject the whole prefix. If precisely one is missing, forbid that symbol at $`t`$. During this test one may skip a partial triple of one or two earlier columns if more than seven or four symbols respectively are still missing, since that many positions remain to be filled in the test. Each four-set of columns is checked at its last column. Keep the completed permutations only when both new row-pair partitions are at least the chosen one.

Pick a column in which some still missing symbol is supplied by as few candidates as possible. Split the candidates into nine groups according to their entry in this column. A completion must use one row from each group. Choose a row $`x`$ in a smallest group and remove that group. From the other groups delete any $`y`$ that

* agrees with $`x`$ at some position,
* forms a covering triple of rows with $`x`$ and any earlier fixed row, or
* has a smaller pair partition with $`x`$ than the original minimum.

Recurse if every remaining group is nonempty. Each deletion violates a necessary condition, and the order of the remaining rows can always be permuted to follow the chosen group order. The search counts a completed square only if all nine groups have been used.

To check a triple of rows in the deletion step, write $`S_j`$ for the three symbols in column $`j`$. There is a cover if and only if there are three pairwise disjoint $`S_j`$ with the two symbols outside their union occurring together in some column. In a cover, exactly one symbol occurs twice, so removing a column with that symbol leaves three disjoint triples. Conversely a column containing the two missing symbols is necessarily a fourth column and gives a cover.

The exhaustive counts below are from [the direct implementation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/k34-rows.cpp). The first two counts are candidate third rows before and after the partition filter. The next counts are prefixes of length three and four reaching the recursive call, after testing that every remaining group is nonempty.

| Cycle lengths | Before | After | Three | Four |
| --- | ---: | ---: | ---: | ---: |
| 2,2,2,2,3 | 60816 | 60816 | 1240 | 0 |
| 2,2,2,5 | 39328 | 38488 | 72 | 0 |
| 2,2,3,4 | 21896 | 20692 | 4 | 0 |
| 2,2,7 | 26508 | 25038 | 8 | 0 |
| 2,3,3,3 | 28944 | 25488 | 24 | 0 |
| 2,3,6 | 25272 | 22704 | 0 | 0 |
| 2,4,5 | 24200 | 17680 | 0 | 0 |
| 2,9 | 24300 | 17964 | 0 | 0 |
| 3,3,5 | 117936 | 68598 | 165 | 0 |
| 3,4,4 | 34396 | 17488 | 0 | 0 |
| 3,8 | 57608 | 25920 | 0 | 0 |
| 4,7 | 43438 | 13160 | 0 | 0 |
| 5,6 | 55818 | 7680 | 0 | 0 |
| 11 | 54797 | 11908 | 0 | 0 |

No prefix of length four retained a possible row in every remaining group. Thus no full square avoids the cover. These are search counts, not counts of isomorphism classes. Ties between equally small groups may be resolved in any order.

## Cross-check by inverse rows

[A second implementation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/latin11-alt.cpp) takes rows as maps from symbols to columns. It considers all fourteen choices for the second row **without** imposing any cycle-type ordering on later pairs. For a four-set $`X`$ of columns, let $`M`$ consist of the symbols missing from those columns in the first two rows. A candidate inverse row $`q`$ would complete a cover there exactly when $`q(M)\subseteq X`$. Check this condition as soon as the last member of $`M`$ is assigned. Only sets of size three and four need checking, since the first two rows cover at most eight symbols and the third row is a permutation.

Store the resulting inverse rows for every type. To check any other triple with inverse rows $`a,b,r`$, normalize $`a,b`$ by listing the cycles of $`a^{-1}b`$ in length order. This gives a map $`s`$ from the canonical symbols to the original ones. Rename columns by $`c=s^{-1}a^{-1}`$. Now $`cas`$ is the identity and $`cbs`$ is canonical. Test membership of $`crs`$ in the stored list. Each row is packed injectively in eleven four-bit fields, and set membership checks equality of the full packed keys. For completion, group candidates by the column in which symbol zero occurs.

## Reproduction

Use a C++17 compiler. Set `SOURCE` to the absolute path of the directory containing both sources and `OUT` to an empty writable directory. Run both executables without arguments.

```sh
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic "$SOURCE/k34-rows.cpp" -o "$OUT/rows"
"$OUT/rows"
g++ -std=c++17 -O3 -march=native -Wall -Wextra -pedantic "$SOURCE/latin11-alt.cpp" -o "$OUT/inverse"
"$OUT/inverse"
```

The programs require no input data. The direct run is recorded in [the first transcript](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-811-k34/latin11.log).
