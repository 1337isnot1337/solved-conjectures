# A bowtie-free coloring must contain order $`d^6`$ disjoint complementary triangles

Claude and Cinna Davis, 27 December 2026

**Status.** Computer-assisted partial result for [issue 1809](https://github.com/1337isnot1337/solved-conjectures/issues/1809). All finite checks have been run by the authors. On 27 December 2026 an independent Codex reader read the whole proof, inspected the verification programs and found the argument correct, without rerunning the checks. The corrections from that review are included. The [bowtie question](https://www.erdosproblems.com/811) itself remains open.

Every vertex of a complete graph on $`6d+1`$ vertices has degree $`d`$ in each of six colors. A palette is the set of colors of a rainbow triangle. A rainbow bowtie consists of two triangles with exactly one common vertex and complementary palettes.

**Theorem.** There is an absolute $`c>0`$ such that for all sufficiently large $`d`$, a coloring without a rainbow bowtie contains at least $`cd^6`$ pairs of vertex-disjoint triangles with complementary palettes.

So in a large counterexample some palette $`P`$ and its complement $`P'`$ each occur on at least $`c'd^3`$ triangles. No vertex lies in triangles of both kinds, so the two sets of vertices they cover are disjoint. The [theorem on two disjoint triangles](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-tuza-rainbow-triangles/proof.md) gives one such pair for $`d\ge104`$. Here a positive proportion of all pairs is needed, and the proof determines the possible limits when there are fewer. What is left of the bowtie question is the case where the palettes vary in this way from vertex to vertex.

## Limits

Suppose the theorem fails. Take colorings $`G_d`$ without rainbow bowties, with $`d\to\infty`$ along a sequence and $`o(d^6)`$ disjoint complementary pairs. Pass to a six-color graphon limit $`W`$ on a probability space, as in the [cut argument](https://github.com/1337isnot1337/solved-conjectures/blob/7ace17ddca23b25721c44da09acd87c281e87def/research/erdos-tuza-rainbow-bowtie/NEARCUT.md#marking-one-error-at-a-time). Sampled points are independent, and given the points the colors of different pairs are independent. At almost every point each color has degree $`1/6`$. A **pattern** is a coloring of a complete graph on a few points that occurs in $`W`$ with positive density. No pattern contains a rainbow bowtie.

Let $`F`$ be the set of palettes of positive density. The density of disjoint pairs with palettes $`P,P'`$ is the product of the two triangle densities, so $`F`$ contains no complementary pair.

**One family.** By the [grouping theorem](https://github.com/1337isnot1337/solved-conjectures/blob/799e0d085fabe9abd9fd9b4a01f5a5a499d5dbcf/research/erdos-tuza-rainbow-bowtie/GROUPS.md), for each partition of the colors into three groups some palette in $`F`$ meets all groups. In particular the link of every color in $`F`$ is connected. Also no color belongs to all members of $`F`$, because rainbow triangles avoiding a given color have positive density by the count in the [palette reduction](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-tuza-rainbow-triangles/palette-reduction.md#the-four-possibilities). The enumeration there leaves the families $`D_9\subset\mathcal C`$, $`\mathcal A`$ and $`\mathcal B`$ up to a permutation of the colors. The certificates excluding $`\mathcal A`$ and $`\mathcal C`$ use only that the edges of a sampled tree have independent uniform colors, that a fresh point sees a given point in a uniform color, and that a conditional mean of a product of two independent copies is a square. All of this holds in $`W`$. We may therefore assume

```math
 F\subseteq\mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```

**Six points.** The published six-point score $`S`$ for $`\mathcal B`$ is a sum of terms with conditional mean zero given five of the points, and $`S\ge0`$ on every coloring with palettes in $`\mathcal B`$. So $`S=0`$ on every pattern. Further, given a pattern on six points, one of its points $`i`$ and a color $`k`$, a fresh point sees $`i`$ in color $`k`$ with probability $`1/6`$. Hence the pattern extends to a seven-point pattern with this property. Deleting colorings of score zero without all 36 extensions, and repeating, leaves the 4,652 colorings in [patterns.txt](patterns.txt) up to symmetry. Every six-point pattern is among them.

**Fixed points.** Several steps fix a typical pattern as roots. We then replace each sampled point by the point together with its colors to the roots. These marked points are again independent samples, and the colors between them are independent given the marks. By Fubini, a statement about almost all pairs of points with given marks can therefore be read off from the patterns that contain the roots.

## A parity law

Give the colors 0 and 3 the letter $`a`$, 1 and 4 the letter $`b`$, 2 and 5 the letter $`c`$. Call 3, 4, 5 **capital**, with sign $`+1`$, and 0, 1, 2 **lowercase**, with sign $`-1`$. The family $`\mathcal B`$ is invariant under permutations of the three letters.

**Law.** In almost every triangle with exactly two letters the product of the three signs is $`+1`$. In almost every triangle with three letters it is $`-1`$. There is no condition on triangles with one letter.

For rainbow triangles this is the definition of $`\mathcal B`$. The other triangles breaking the law that occur in the list have the colors $`044,055,133,155,233`$ or $`244`$. For each such type $`\tau`$ there is a set $`R`$ of three colors such that all listed colorings containing a triangle of type $`\tau`$ are cuts with $`R`$ inside the two sides and the other colors across. Suppose $`\tau`$ has positive density and fix a typical triangle $`xyz`$ of this type. Put each point $`u`$ on the side determined by whether the color of $`xu`$ is in $`R`$. Almost every pair $`u,v`$ then has a color in $`R`$ exactly when $`u,v`$ are on the same side, as one sees on the six points $`x,y,z,u,v,w`$. So $`W`$ is a cut, and $`G_d`$ has a cut with $`o(d^2)`$ errors. This contradicts the [total cut theorem](https://github.com/1337isnot1337/solved-conjectures/blob/799e0d085fabe9abd9fd9b4a01f5a5a499d5dbcf/research/erdos-tuza-rainbow-bowtie/TOTAL.md).

## The letters

Every letter has degree $`1/3`$. We consider three tables.

* $`V`$ has four classes, indexed by the group $`\{0,1,2,3\}`$ with bitwise addition. The letter between classes $`g\ne h`$ is $`a,b,c`$ if $`g\oplus h`$ is 1, 2, 3 respectively. The letters inside a class are not prescribed, except that no triangle inside a class has three letters.
* $`Q_6`$ and $`Q_7`$ have six classes each, with these letters. The diagonal gives the letter inside a class.

```text
Q6   a b c c a b      Q7   c a a b b c
     b c c a a b           a c a b c b
     c c a b b a           a a c c b b
     c a b c b a           b b c c a a
     a a b b c c           b c b a c a
     b b a a c c           c b b a a c
```

The letters of the listed patterns obeying the parity law give 315 letter patterns up to symmetry. Two integer tables, [letters1.txt](letters1.txt) and [letters2.txt](letters2.txt), attach to each five-point letter pattern, marked point and letter an integer, with sum zero over the three letters. As for $`S`$ above, adding the 30 entries of a six-point pattern gives scores $`S_1,S_2`$ of mean zero.

* $`S_1=0`$ on patterns that map to $`V`$, $`Q_6`$ or $`Q_7`$, and $`S_1>0`$ on the other 46.
* $`S_2=0`$ on patterns that map to $`V`$. Among the other patterns with $`S_1=0`$ we have $`S_2>0`$, except possibly for the two formed by six points in distinct classes of $`Q_6`$ or of $`Q_7`$.

Here a map sends points to classes so that the letters agree, after a permutation of the letters in the case of $`Q_6,Q_7`$. By the first score every pattern maps to one of the tables. Only after that is the second score used.

If six points in distinct classes of $`Q_6`$ have positive density, fix a typical such sextuple. The checker confirms that almost every other point sees the sextuple in the same way as exactly one of its members, and that the letter between two further points is given by the table. So the letters of $`W`$ form the table $`Q_6`$. The letter degrees of the six roots force all class sizes to be $`1/6`$. The same holds for $`Q_7`$. If neither sextuple has positive density then the second score shows that every pattern maps to $`V`$. The grouping theorem for $`\{0,3\},\{1,4\},\{2,5\}`$ gives a positive density of triangles with three letters. Fix four typical points in distinct classes of $`V`$ if this has positive density, otherwise such a triangle. Again almost every other point sees these roots as one of them does, apart from the letter to that root, and the letters between points of different classes are determined. So $`W`$ follows $`V`$. For $`h\ne g`$ every point of $`g`$ sees all of class $`h`$ in one letter, so each class has size at most $`1/3`$ and at least three classes have positive size. No triangle inside a class $`g`$ has three letters. Otherwise a point of another class would see all three of its points in the same letter, and these four points do not map to $`V`$. If $`\mu_g`$ is the size of class $`g`$, a point of this class has degree $`1/3-\mu_{g\oplus m}`$ in the $`m`$-th letter inside its class. The letters inside a class are otherwise free.

## The signs

In each case there are signs $`\kappa_{gh}`$ between classes and $`\varepsilon_x=\pm1`$ on points so that the sign of almost every pair $`x\in g`$, $`y\in h`$ is $`\kappa_{gh}\varepsilon_x\varepsilon_y`$, with $`\kappa_{gg}=1`$.

For $`V`$ take $`\kappa_{gh}=-1`$ for $`g\ne h`$. Fix one typical root $`r_g`$ in each class with all signs between roots $`-1`$. This can be arranged by switching the sign of a root, since the product over each triangle of roots is $`-1`$. For $`x\in g`$ the signs to the roots $`r_h`$, $`h\ne g`$, agree by the law for $`x,r_h,r_k`$. Let $`-\varepsilon_x`$ be their common value. For $`x\in g,y\in h`$ use a root in a third class and the law for three letters. For $`x,y\in g`$ use a root in a class whose letter to $`g`$ differs from that of $`xy`$, and the law for two letters. For $`Q_6`$ and $`Q_7`$ the same argument is a finite check on the roots. In each case $`\kappa`$ is unique up to switching.

At a point $`x\in g`$ capital and lowercase colors have equal degrees, so $`\sum_h\kappa_{gh}m_h=0`$ where $`m_h`$ is the integral of $`\varepsilon`$ over class $`h`$. The determinant of $`\kappa`$ is $`-4`$ or $`-16`$ for $`V`$ with three or four classes, 64 for $`Q_6`$ and 128 for $`Q_7`$. So every $`m_h=0`$ and each class splits into **halves** of equal size with $`\varepsilon=1`$ and $`\varepsilon=-1`$. Balance in the two colors of one letter then shows that a point reaches both halves of its own class equally in each letter it uses there.

With its signs, $`Q_7`$ is a cut with colors 1, 3, 5 inside and 0, 2, 4 across. It is excluded like the other cuts. This leaves $`V`$ and $`Q_6`$.

## Two lemmas about one extra point

Let $`w`$ be any further point joined to $`W`$ by a measurable coloring in which each color has degree $`1/6`$. Suppose no rainbow bowtie containing $`w`$ and sampled points has positive density. Write $`s_{wy}`$ for the sign of $`wy`$. In one class, which we number 0, the following hold. For $`V`$ this is the class of size $`1/3`$ if there is only one, and otherwise a class whose size is less than $`1/3`$ if there is one.

1. There is $`t_w=\pm1`$ with $`s_{wy}=t_w\varepsilon_y`$ for almost every $`y`$ in class 0.
2. Let $`u`$ be a further typical point of class 0 with $`t_w\varepsilon_u=-1`$. If $`wu`$ is given a capital color, a rainbow bowtie containing $`w`$ and $`u`$ has positive density.

These are finite statements about the masses $`x(h,\varepsilon,k)`$ of the points $`y`$ in class $`h`$ and half $`\varepsilon`$ with $`wy`$ of color $`k`$. They satisfy linear equations given by the degrees of $`w`$, the equal halves and the class sizes. Call a cell present if its mass is positive. The following constraints are necessary.

* Two present cells cannot give a triangle $`wyz`$ whose complementary palette occurs at the class of $`y`$ or of $`z`$. When several letters are possible inside the class this is required only if every letter is bad.
* A present cell in class $`h`$ reaches each half of $`h`$ in every letter used there, by a triangle that is not bad in this sense.
* The palettes of triangles at $`w`$ given by present cells contain no complementary pair.
* In the second lemma the triangles $`wuy`$ obey the same rules.

The palettes occurring at a class are computed from triangles using at least two classes, where all letters and halves are known to occur at almost every point. There are five cases, namely $`V`$ with three, two, one or no classes of size $`1/3`$, and $`Q_6`$. In each case the constraints together with the failure of the lemma are contradictory. The proof is a branching over present and absent cells. Each leaf is closed either by the constraints or by a rational certificate. This bounds a positive combination of masses that must be positive by a rational combination of the linear equations whose value is at most zero. The largest tree has 589 nodes. By reversing all $`\varepsilon`$ it suffices in the second lemma to treat $`t_w=-1`$.

## Exact degrees

Return to $`G_d`$. Choose roots in $`G_d`$ that converge to typical roots of $`W`$, and use their colors to divide the vertices into the classes and halves of the limit. This leaves out $`o(d)`$ vertices. Let $`U^+`$ and $`U^-`$ be the vertices $`u`$ of class 0 in the two halves with the following properties. For all but $`o(d)`$ vertices $`y`$ the sign of $`uy`$ is the one forced by the limit, and so is its letter if $`y`$ is in another class. The number of neighbors of $`u`$ in each half and color, and the number of triangles at $`u`$ of each kind used above, are within $`o(d)`$ and $`o(d^2)`$ of their typical values. Together they contain all but $`o(d)`$ vertices of the class.

By compactness the two lemmas apply to **every** vertex $`w`$ of $`G_d`$ for large $`d`$. Suppose the first one fails with a number of exceptions that is not $`o(d)`$. Then a subsequence has vertices $`w`$ with at least $`\delta d`$ exceptions for both choices of $`t_w`$ and a fixed $`\delta>0`$. Mark every vertex with its color to $`w`$ and pass to a limit. The exceptions keep a positive mass, against the first lemma. Suppose the second one fails for pairs $`w,u`$ with $`u`$ in $`U^\pm`$. Pass to a subsequence in which the capital color of $`wu`$, the half of $`u`$ and $`t_w`$ are constant, and mark every vertex with its colors to both $`w`$ and $`u`$. In the limit $`wu`$ is a single marked edge. The second lemma gives rainbow bowties through it of positive density in the other points, so $`G_d`$ contains one. Thus there is $`t_w`$ such that $`s_{wu}=t_w\varepsilon_u`$ for all but $`o(d)`$ vertices $`u`$ in $`U^\pm`$, and **all** edges from $`w`$ to $`U^{-t_w}`$ are lowercase.

Each vertex has $`3d`$ capital and $`3d`$ lowercase edges. Average over $`U^+`$ and over $`U^-`$ separately and add.

```math
0=\sum_{w}\left(\frac1{|U^+|}\sum_{u\in U^+\setminus\{w\}}s_{uw}
     +\frac1{|U^-|}\sum_{u\in U^-\setminus\{w\}}s_{uw}\right).
```

Consider the term of a vertex $`w`$. The average over $`U^{-t_w}`$ is exactly $`-1`$ if $`w\notin U^{-t_w}`$, and the other is at most 1. If $`w`$ is in $`U^{+}`$ or $`U^-`$ then $`t_w=\varepsilon_w`$, since signs within a class are $`\varepsilon_w\varepsilon_u`$. So $`w`$ is not in $`U^{-t_w}`$, and its own absence from $`U^{t_w}`$ lowers the other average to at most $`1-1/|U^{t_w}|`$. Every term is therefore at most zero, and the vertices in $`U^+`$ and in $`U^-`$ contribute at most $`-1`$ each in total. The sum is at most $`-2`$, a contradiction. $`\square`$

The last step needs exact degrees and the absence of any bowtie. The limits $`V`$ and $`Q_6`$ do exist, with all degrees $`1/6`$ and zero density of rainbow bowties.

## How to check

All verifiers use integers or rational numbers. The Python files need only the standard library.

```sh
python3 check_structure.py
python3 check_lemmas.py
c++ -O2 -std=c++17 check_patterns.cpp -o check_patterns
./check_patterns patterns.txt < six-weights.txt
```

The table `six-weights.txt` is in the [release archive](https://github.com/1337isnot1337/solved-conjectures/releases/tag/repo-archives-2026-12-15) used by the [earlier proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-tuza-rainbow-triangles/proof.md), where its download and checksum are given.

| Check | File | Count or value |
| --- | --- | ---: |
| Colorings of score zero, labeled | `check_patterns.cpp` | 9,953,784 |
| The same up to symmetry | `check_patterns.cpp` | 4,710 |
| Left after the extension test | `check_patterns.cpp` | 4,652 |
| Letter patterns up to symmetry | `check_structure.py` | 315 |
| Least positive value of $`S_1`$ | `check_structure.py` | 5,133,741,600 |
| Least positive value of $`S_2`$ among patterns with $`S_1=0`$ | `check_structure.py` | 53,305,456 |
| Cases of the two lemmas | `check_lemmas.py` | 20 |

The labeled counts agree with those published for the earlier certificate. The branching proofs in [lemmas.json](lemmas.json) and the two letter tables were found with floating-point linear programming, then rounded. `check_lemmas.py` rebuilds the constraints from the tables and verifies every leaf without a solver.

## Related work

The [6l5uar project](https://github.com/6l5uar/erdos-811) introduced the cut and the six-class example, which is $`V`$ with three classes. Its [development branch](https://github.com/6l5uar/erdos-811/tree/70a17c92d4) also bounds the density of five-point patterns compatible with a cut from below, and excludes some palette families at a single vertex. We found no earlier result on disjoint complementary triangles in bowtie-free colorings, as of 27 December 2026.
