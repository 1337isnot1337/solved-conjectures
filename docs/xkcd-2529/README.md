# Marbles on a self-avoiding walk

In the middle puzzle of [Randall Munroe’s xkcd 2529](https://xkcd.com/2529/), three of the four marbles in the drawing lie on one line. How often does that happen if we stop at the fourth marble? Of the 17,245,332 walks of length 16, exactly 5,333,360 put three marbles on the best line. Another 240,500 put all four on it.

This is an unranked aside. The [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/2573) records the interpretation and earlier simulations. The [mathematical review](REVIEW.md) checks the drawing, probability law and bounds.

## Which walks count?

Take positive integers $`N`$ and $`K`$. Start at the origin on the square lattice. Each move goes one unit north, south, east or west. A walk may never revisit a vertex. Give each completed walk of length $`NK`$ the same weight. Choosing among the available neighbors at each turn would give different weights.

Put a marble down at steps $`N,2N,\ldots,KN`$. Leave the origin empty. Let $`M`$ be the largest number of marbles on a single straight line. Vertical lines count. When two lines tie, the walk still counts only once.

For $`N=K=4`$, the full distribution is

| Maximum on one line | Walks |
| ---: | ---: |
| 2 | 11,671,472 |
| 3 | 5,333,360 |
| 4 | 240,500 |

The weighted sum is 40,305,024. Dividing by 17,245,332 gives an expected maximum of $`1{,}119{,}584/479{,}037`$, about 2.3372. The [illustration proof](../../lean/Conjectures/Asides/Xkcd2529Illustration.lean) checks the first 16 steps in the drawing. The path continues past the fourth mark.

## An exact calculation for any spacing

Let $`C_h`$ count the walks with $`M\le h`$. Start with the empty walk. Extend every surviving walk by one block of $`N`$ steps, discarding a branch the moment it hits a visited vertex. At the end of the block, mark its last vertex. Discard the branch if some line now has more than $`h`$ marks. Repeat until there are $`K`$ marks.

Every completed walk has a unique prefix at each block boundary. No continuation can reduce the number of marks already on a line. Those two facts show that exactly $`C_h`$ walks survive. To test a line, two distinct marks suffice whenever there are at least two marks. A zero determinant tests collinearity without dividing by a slope. A single mark has score one.

The denominator $`C_K`$ counts every walk and is positive since the straight walk is legal. For $`1\le m\le K`$, successive differences give the probability of each score. A walk with score $`m`$ contributes to exactly $`K-m`$ of the counts from $`C_0`$ through $`C_{K-1}`$. Summing gives the mean.

```math
\Pr(M=m)=\frac{C_m-C_{m-1}}{C_K},\qquad
\mathbb E[M]=K-\frac{1}{C_K}\sum_{h=0}^{K-1}C_h.
```

The [walk definition](../../lean/Conjectures/Asides/Xkcd2529Walk.lean), [line test](../../lean/Conjectures/Asides/Xkcd2529Lines.lean) and [transfer proof](../../lean/Conjectures/Asides/Xkcd2529Transfer.lean) formalize this argument. A [matrix version](../../lean/Conjectures/Asides/Xkcd2529Matrix.lean) gives the same counts.

## How large can the best line get?

With the spacing fixed, the [expected maximum grows at least logarithmically](../../lean/Conjectures/Asides/Xkcd2529Log.lean) in the number of marbles. Its [expected share of all the marbles tends to zero](../../lean/Conjectures/Asides/Xkcd2529Means.lean), uniformly over positive spacings. For any fixed positive fraction, the [probability of reaching that fraction](../../lean/Conjectures/Asides/Xkcd2529Uniform.lean) is at most $`e^{-cK}`$ for some $`c>0`$ and all sufficiently large $`K`$, independently of the spacing.

For a fixed number of marks of at least two, the [mean tends to two](../../lean/Conjectures/Asides/Xkcd2529Means.lean) as the spacing increases. The sharp growth rate at fixed spacing remains open here. A [separate quantitative estimate](../../lean/Conjectures/Asides/Xkcd2529Conditional.lean) assumes both `CountInput` and `SpreadInput`. The [moment approximation](../../lean/Conjectures/Asides/Xkcd2529Queries.lean) bounds error and query counts. It gives no bit-operation bound.

## Reproduce the counts

[exact.csv](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/exact.csv) contains all 66 pairs with a walk length of at most 20. The Python checker joins two half-walks. The C++ program enumerates walks directly. A second [four-mark check](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/four.cpp) tests all triples without symmetry reduction. Their time and memory requirements grow quickly.

The [enumeration programs and proof checker](https://github.com/1337isnot1337/solved-conjectures/tree/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529) accompany this aside on the research branch. To use the exact versions reviewed here, run the following from the root of a clone. This copies the programs and the matching proof inputs to a temporary directory.

```sh
git fetch origin research
pin=27b23150f797ae6e86c43f52f57d825d631162fe
work=$(mktemp -d)
git archive "$pin" asides/xkcd-2529 lean/Conjectures/Asides lean/lakefile.toml \
  lean/lean-toolchain lean/lake-manifest.json scripts | tar -xf - -C "$work"
cd "$work/asides/xkcd-2529"
```

Run these commands in that directory with Python 3, a C++17 compiler and Boost headers. Keep Python assertions enabled.

```sh
python3 -B split.py 4 4
python3 -B transfer.py
python3 -B tail.py
python3 -B check.py
g++ -std=c++17 -O3 marbles.cpp -o marbles
python3 -B table.py ./marbles 20 > regenerated.csv
cmp exact.csv regenerated.csv
g++ -std=c++17 -O3 four.cpp -o four
./four
```

## Check the proof files

The [December 16 source](https://github.com/1337isnot1337/solved-conjectures/tree/05576aa6fbf4bdafd77b30b4e00cf385d2bd467c/lean/Conjectures/Asides) passed a Lean 4.35.0 build and stock-kernel replay for [this target](../../lean/Conjectures/Asides/Xkcd2529.lean). The audit covered 178 project modules and 3,799 declarations, including 549 private declarations and 2,759 theorems. It required 157 named endpoints. The permitted axioms were `propext`, `Classical.choice` and `Quot.sound`. The [original receipt](https://github.com/1337isnot1337/solved-conjectures/issues/2573#issuecomment-7784748766) has SHA-256 `242e9112d4bcb194f2b74d90e7cbcead91fdf1c9429d3a599dd2cec47827d029`. These checks cover this target’s imports only.

In the temporary directory above, run `python3 -B verify.py` to check the 178 source files, Lean configuration, manifest and three checking scripts. It also checks the import closure, all [157 required names](https://github.com/1337isnot1337/solved-conjectures/blob/27b23150f797ae6e86c43f52f57d825d631162fe/asides/xkcd-2529/endpoints.txt) and the generated Lean audit. The checker recognizes both the December 16 inputs and the [later audit parser](https://github.com/1337isnot1337/solved-conjectures/commit/45447dd21b85e0378197e51d23c2eacc1f73c767). That change permits names with trailing primes. Both versions must generate exactly the same audit for this target.

This first step runs no Lean code. To rebuild, audit and replay the complete import closure with Elan installed, run the following from the same directory. For the full repository check, run `bash scripts/verify_lean.sh` at the root of the original clone.

```sh
(cd ../../lean && lake exe cache get)
python3 -B verify.py --rebuild check-output
```

<details>
<summary>Citation and sources</summary>

OpenAI Codex worked out the enumeration and formalized the walk problem with Cinna Davis. If you use this calculation, please cite [itsdavis.com](https://itsdavis.com/) and the [proof source](https://github.com/1337isnot1337/solved-conjectures/tree/05576aa6fbf4bdafd77b30b4e00cf385d2bd467c/lean/Conjectures/Asides). Credit OpenAI Codex and Cinna Davis for this work and Randall Munroe for the question. For author background, see Cinna Davis on [GitHub](https://github.com/1337isnot1337) or [X](https://x.com/1337isnot1337).

</details>
