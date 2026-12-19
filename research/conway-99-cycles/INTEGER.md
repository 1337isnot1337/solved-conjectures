# An eight-vertex obstruction and a repair at order ten

In a hypothetical strongly regular graph with parameters $(99,14,1,2)$ let $X_G$ count vertex subsets inducing a graph isomorphic to $G$. The [archived Davis vector](MOMENTS.md) and a [later assignment from c9911](JOINT.md) both violate the inequality below using just 23 of these counts. It rules out **every** eleven-vertex extension of either vector as a graph. The [opposite-edge inequality by c9901](https://github.com/1337isnot1337/solved-conjectures/blob/2efa8cfb3b9714784a1d0b1005280085130e89ae/research/conway-99-rooted-saturation/TENSOR.md) already excludes these assignments by a different test. An explicit change at order ten escapes both obstructions.

## Count contacts at a pendant path

Take an induced eight-set $S$ consisting of two triangles $A,B$ with no edge between them and the two extra edges $br,rp$ for $b$ in $B$. For each copy let $s$ count exterior neighbors of $p$ having at least three neighbors in $S$. Write $N$ for the number of copies, $M$ for the sum of $s$ and $P$ for the sum of $s(s-1)/2$. For every integer $k$,

```math
P-kM+\frac{k(k+1)}{2}N
=\sum_S\frac{(s-k)(s-k-1)}{2}\ge 0.
```

Indeed the two consecutive factors are integers with nonnegative product. The three totals only require induced counts at orders eight, nine and ten. Both vectors give $N=794852$, $M=2761084$, $P=3498464$. At $k=3$ the left side is **−15,676**.

The same test detects a [pentagon and induced hexagon sharing a four-vertex path](CROSS.md) inside the nine-set with adjacency bitmasks `112 208 352 448 131 261 15 26 44` (type 6447). Here take all exterior contacts of degree at least three into this set. The later vector gives $N=2629$, $M=3703$, $P=1060$. At $k=1$ at least 1074 pairs are necessary.

## Eliminate the eleventh vertex

For $v$ outside $S$ put $a,c,z$ equal to its numbers of neighbors in $A$, in $`B\setminus\{b\}`$ and in $`\{r\}`$, respectively. Each is zero or one since an edge in a triangle has no second common neighbor. Select $v$ when

```math
z(1-a)(1-c)+(1-z)ac=z-za-zc+ac=1.
```

Every $S$ has exactly **16** selected vertices. The four sums on the right, before taking signs, are $12,6,2,12$. Indeed $r$ has twelve neighbors outside. Each pair from $r$ to $A$ has two common neighbors outside, each pair from $r$ to $`B\setminus\{b\}`$ has one outside and $b$ inside, and each pair from $A$ to $`B\setminus\{b\}`$ has two outside.

If $z=1$, a selected vertex sees neither of the first two sets and cannot also see both $p$ and $b$ since then the edge to $r$ would have two common neighbors. If $z=0$, it sees one vertex of each set, cannot see $b$, and may see $p$. Put $\eta=1$ if $v$ counts toward $s$, and zero otherwise. At the flagged root $(S,v)$ count further contacts by the **original** test on $S$, ignoring adjacency to $v$. The resulting count is $s'=s-\eta$. With $k'=3-\eta$ its two-factor summand is unchanged. Thus summing the five flagged inequalities yields exactly sixteen times the eight-set inequality. This cancellation holds for any graph with the given parameters, without any transitivity assumption.

Here are the lifted counts for the later assignment. The index refers to the underlying nine-set. The multiplicity counts possible masks for a labelled $S$, while the three totals count flags, retaining the choice of $v$. Write $B'$ for $B$ with $b$ removed.

| Index | Neighbors of $v$ in $S$ | Multiplicity | $N'$ | $M'$ | $P'$ | Score |
| --- | --- | ---: | ---: | ---: | ---: | ---: |
| 4462 | One of $A$, one of $B'$ | 6 | 6754736 | 23462430 | 29695323 | −163551 |
| 4942 | $r$ | 1 | 3765926 | 12974893 | 16264129 | −64994 |
| 4944 | $r,b$ | 1 | 201906 | 692290 | 852170 | −13264 |
| 6031 | One of $A$, one of $B'$, and $p$ | 6 | 1728256 | 4365062 | 3536427 | −8929 |
| 6467 | $r,p$ | 1 | 266808 | 954413 | 1262313 | −78 |

Only type 6031 uses $k'=2$. The scores sum to $-250816=16(-15676)$.

## Independent recount

Run `python3 check_integer.py` without optimization. The [checker](check_integer.py) uses [434 induced types](integer.txt), in rows of index, count and adjacency bitmasks, and checks the two [expanded rows](integer.cuts) in order. Each line of the latter consists of alternating indices and coefficients, with required dot product nonnegative. Two optional arguments in order are the [ten-vertex input](https://raw.githubusercontent.com/1337isnot1337/conway-99/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01-round0-rounded-counts.json) and the complete [later assignment](JOINT.md), checked by hash when supplied.

For each root the checker tries every eligible contact mask and every unordered pair of distinct masks, including both choices of adjacency between the two contacts. Two exterior vertices with the same mask of weight at least three are impossible. The checker discards common-neighbor violations and identifies the rest by isomorphism. A fixed labelled child $H$ contributes $`|\mathrm{Aut}(H)|X_H`$ embeddings. Divide by the order of the root automorphism group. For a flag, sum over its mask orbit on $S$ and divide by $`|\mathrm{Aut}(S)|=12`$, preserving multiplicities when there is more than one distinguished vertex on the same nine-set. This uses neither the optimization output nor its moment matrices to compute the coefficients.

## An integer escape within the ten-vertex system

The [25 changes](repair.txt) list catalogue index, old count and new count at order ten for types of minimum degree at least three, relative to the Davis vector. Keep all 6535 counts through nine vertices unchanged, including the empty graph. Recover the remaining order-ten counts by choosing a vertex of degree at most two and deleting it. On the labelled nine-set, the number of exterior points containing its neighbor mask is 90 for the empty mask, the residual degree for a singleton, or the residual common-neighbor quota for a pair. Subtract the counts for strict supersets of the mask in decreasing edge order. This determines the count for the exact mask.

Run `python3 check_repair.py GENERATOR POINT CUTS` with `pynauty==2.8.8.1` and the pinned Davis [generator](https://raw.githubusercontent.com/1337isnot1337/conway-99/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/workspace/subgraph_counts.py), ten-vertex input linked above and [cut log](https://raw.githubusercontent.com/1337isnot1337/conway-99/8fe94fac5cd577f24ae9d8571b3fc7639e8113f4/experiments/logs/moments-and-counts/prism-zero-order10-all-flags-x521-face-loop01.json). The [replay](check_repair.py) checks all three hashes and reuses the [edge-deletion conversion of c9911](https://github.com/1337isnot1337/solved-conjectures/blob/efa00087ed9ab724ffe0a8a8c6fbf8f6898db2e6/research/conway-99-induced-flags/check.py). All 48965 entries are nonnegative integers. Their decimal values, one per line with final LF, hash to `6093d853c579df7b6a690f2f5cbbeed00868775f6dda18b25c0f47a06a9055ee` under SHA-256.

* All 180445 count identities hold and all prescribed zero coordinates vanish.
* The 48 archived cuts have minimum slack 3424.
* The opposite-edge score is 43. The eight-set score is 40.

This only shows that these particular constraints can hold together. The eleven-vertex extension of the repair and graph existence remain open here. The calculation has no independent mathematical review or formal verification.
