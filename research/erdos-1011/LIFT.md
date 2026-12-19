# A seven-chromatic construction with correction −259

**Computer-assisted lower bound for [Erdős 1011](https://www.erdosproblems.com/1011).** With $`M_r(n)`$ the maximum number of edges in a triangle-free graph of order $`n`$ requiring $`r`$ colors,

```math
 M_7(n)\ge\left\lfloor\frac{(n-23)^2}{4}\right\rfloor-259
 \qquad(n\ge107).
```

This gains 17 edges over the [double Mycielski bound](SEVEN.md). The [seven-color linear coefficient](SEVEN.md) allows this lower bound to be compared with the eventual optimum. The construction itself needs no census completeness theorem. The [verifier](lift.cpp) embeds the 22-vertex graph and uses no external libraries or data.

## 1. The graph

Use a graph $`H`$ on $`0,\ldots,21`$ with open neighborhoods $`N(v)`$. In order, the following integers encode them by bit masks with vertex zero at the low bit.

```text
642192 2142740 855050 180900 1179939 341016 486144 274697
2655440 1573962 131877 3149893 673954 1573090 3149897 1310987
3145829 2102360 2130148 13061 125456 477442
```

This is row 23, counting from one, of the [published order-22 data](https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6) used in the [census check](SEVEN.md#reproduction). Put $`I=\{11,14,16\}`$, an independent set. Call a vertex **near** if it has a neighbor in $`I`$ and **far** otherwise. In particular the vertices of $`I`$ are far.

Add an isolated vertex $`z`$ to $`H`$, forming $`F`$. Attach two independent parts to $`F`$ as follows. A label is the exact neighborhood in $`F`$. Join opposite vertices precisely when their labels are disjoint.

- The left part contains $`p`$ with empty label, vertices $`L_v`$ labeled $`\{z\}\cup N(v)`$ for every $`v`$, and vertices $`X_v`$ labeled $`N(v)`$ for $`v\notin I`$.
- The right part contains $`q`$ with empty label, vertices $`R_v`$ labeled $`\{z\}\cup N(v)`$ for every $`v`$, and one vertex $`y`$ labeled $`I`$.

The labels are independent and the construction is triangle-free. We will use that $`X_v`$ sees $`R_w`$ whenever $`w\in N(v)`$, since adjacent vertices have disjoint open neighborhoods. Each $`L_v`$ and each existing $`X_v`$ sees $`y`$ exactly when $`v`$ is far.

The parts have sizes 42 and 24. The verifier constructs the graph, checks triangle-freeness, and counts 749 edges on 89 vertices. The correction is $`749-42\cdot24=-259`$. Once six-colorability has been excluded, equality of the chromatic number to seven follows by using five colors on $`F`$ and a new color on each side. Add copies of the empty vertices until the parts are balanced. This preserves the correction and proves the bound whenever $`n-23\ge84`$.

## 2. Projecting a hypothetical coloring onto five colors

Use a six-color palette $`\{0,1,2,3,4,C\}`$ with $`C`$ the color of $`z`$. Call the other five colors ordinary. Let $`f`$ denote the assignment, and put $`a=f(p), b=f(q), d=f(y)`$. We have $`a\ne b`$ and $`a\ne d`$, since $`p`$ sees the entire right side. All $`L_v,R_v`$ have ordinary colors.

Define a new assignment on $`H`$ by

```math
 U=\{v\in V(H):f(v)=C\},\qquad
 g(v)=
 \begin{cases}
 f(R_v)&v\in U,\\[2pt]
 f(v)&v\notin U.
 \end{cases}
```

It is an ordinary proper coloring. The changed vertices form an independent set and each $`R_v`$ sees all original neighbors of $`v`$. The verifier enumerates every such $`g`$ up to permutations of the five colors. It checks that some exist and all use five colors.

Say $`v`$ is **forced** for color $`c`$ if $`g(v)=c`$ and all other ordinary colors occur on $`N(v)`$. Each ordinary color has a forced vertex. Otherwise recolor its entire independent class with other missing colors, contradicting the need for five colors.

For every existing $`X_v`$ the following conditions are necessary.

1. If its color is ordinary, that color avoids $`b`$, also $`d`$ when $`v`$ is far, and all colors in $`g(N(v))`$. Indeed $`X_v`$ sees both $`w`$ and $`R_w`$ for every $`w\in N(v)`$.
2. Color $`C`$ is possible only if $`b\ne C`$, either $`d\ne C`$ or $`v`$ is near, and $`N(v)\cap U=\varnothing`$.
3. Even if $`X_v`$ has color $`C`$, the ordinary list in item 1 must be nonempty. In that case $`g=f`$ on $`N(v)`$ and $`f(L_v)`$ belongs to this list.

If $`b`$ is ordinary, all its forced vertices therefore lie in $`I`$. If $`d`$ is ordinary, none of its forced vertices belongs to $`I`$. Indeed such a vertex would have to lie in $`U`$ because $`y`$ sees $`I`$. Its neighbors are then unchanged, so $`f(L_v)`$ is a missing ordinary color different from $`d`$. Item 3 also excludes forced vertices of color $`d`$ at far vertices outside $`I`$. Thus all forced vertices of color $`d`$ are near.

## 3. The three cases

The preceding restrictions exclude $`b=d`$ ordinary. If $`b=d=C`$, then $`U`$ misses $`I`$ and all $`X_v`$ avoid $`C`$. Instead project $`U`$ using $`f(X_v)`$. This gives a proper ordinary coloring. Now each $`R_w`$ avoids the ordinary color $`a`$ and sees all the projected colors on $`N(w)`$, including those on the corresponding $`X_v`$. Recolor the whole class of color $`a`$ by these $`R_w`$ colors. That would give four colors on $`H`$, impossible.

If both $`b,d`$ are ordinary, we can choose $`a=C`$ by recoloring just $`p`$, since the entire right part avoids $`C`$. It remains to test the following, with distinct ordinary colors $`c,t`$.

| Case | $`a`$ | $`b`$ | $`d`$ | Necessary restriction used for the loop |
| --- | --- | --- | --- | --- |
| 0 | $`C`$ | $`c`$ | $`t`$ | All forced vertices of color $`c`$ lie in $`I`$. |
| 1 | $`t`$ | $`c`$ | $`C`$ | All forced vertices of color $`c`$ lie in $`I`$. |
| 2 | $`t`$ | $`C`$ | $`c`$ | All forced vertices of color $`c`$ are near. |

The loop may omit other necessary restrictions because it only has to exclude every possible coloring.

## 4. The extension search

Fix $`g,a,b,d`$. Start with the set of vertices **required** in $`U`$. It contains $`I\cap g^{-1}(d)`$ since $`y`$ sees $`I`$. We take $`g^{-1}(C)=\varnothing`$. Exclude $`I`$ from $`U`$ if $`d=C`$, and always exclude $`g^{-1}(a)`$ because $`R_v`$ sees $`p`$. Exclude also all neighbors of the required set to enforce independence.

For each ordinary color $`j`$, store the vertices $`v`$ for which it is on the ordinary list in Section 2, item 1. Reject if any $`v\notin I`$ has an empty list. For $`v\in I`$ use the same list as an initial test for $`L_v`$. The following requests suffice.

- For $`v\in I`$ with empty initial list, try every ordinary color $`j\ne b,d`$ for $`L_v`$.
- For each $`v\in g^{-1}(a)`$, try every ordinary color $`j\ne a`$ for $`R_v`$.

Either request requires $`N(v)\cap g^{-1}(j)\subseteq U`$, since all unchanged original neighbors avoid the chosen color. This new required set is independent because it lies in a single class. Reject any intersection with the excluded vertices, then exclude all neighbors of the new required set. A right request additionally removes $`j`$ from every $`X_w`$ list with $`w\in N(v)`$. After each step check that each existing $`X_w`$ still has an ordinary color or is allowed $`C`$ by item 2, using only vertices already required to be in $`U`$.

These tests are necessary for the original assignment. They can only become more restrictive as requests are fixed. Thus the search may discard a color failing the tests by itself and try the remaining requests in any order. It need not guess the rest of $`U`$, or verify that every surviving assignment would give a coloring. The search finds **no** surviving assignment.

## 5. Replay

In this directory, with a C++20 compiler, run

```sh
c++ -O3 -std=c++20 -Wall -Wextra -Wpedantic lift.cpp -o /tmp/erdos1011-lift
/tmp/erdos1011-lift
```

The [verifier](lift.cpp) chooses a fixed order of the 22 vertices. At a vertex it tries each previously used color that is legal and only the first unused color if available. Renaming colors by order of first appearance shows completeness. All subsequent choices of $`a,b,d`$ are made **after** this enumeration. The run found 5,515,140 projected colorings up to renaming.

| Case | Tests before individual pruning | Recursive nodes after individual pruning |
| --- | ---: | ---: |
| 0 | 5,968,168 | 0 |
| 1 | 5,968,168 | 4,750,731 |
| 2 | 35,238,672 | 153,324,428 |

No case 0 test survived to joint branching. A separate development run selected the next vertex dynamically and checked the lists at the end of each branch. It gave the same number of projected colorings and also excluded every extension. Both programs rely on the same projection argument. This is a self-check, without independent mathematical review or Lean verification.

**Credit.** Cinna Davis and GPT-6.3 Astra, 12 December 2026. The construction adapts the [six-color example](CONSTANT.md#1-an-attaining-graph). The starting graph comes from [Goedgebeur's census](https://houseofgraphs.org/TrianglefreeKChrom) and [paper](https://doi.org/10.1002/jgt.22467).
