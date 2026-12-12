# A 43-vertex base for the seven-color bound

**Partial result for [Erdős 1011](https://www.erdosproblems.com/1011).** Let $`M_7(n)`$ be the maximum number of edges in a triangle-free graph on $`n`$ vertices requiring at least seven colors. Then

```math
 M_7(n)\ge \left\lfloor\frac{(n-23)^2}{4}\right\rfloor-191
 \qquad(n\ge108).
```

This improves the [previous balanced lower bound](https://github.com/1337isnot1337/solved-conjectures/blob/1929949223e79adc57d58f6a9467b9a4d0f0a6c4/research/erdos-1011/LIFT.md) by 68 edges in the common range. At orders $`87\le n\le107`$ the new construction gives $`43(n-66)-191`$ edges by keeping the larger part fixed. The [seven-color coefficient](SEVEN.md) makes the correction relevant to the eventual optimum. No optimality is claimed for this construction.

## A six-chromatic graph

Use the following graph $`H`$ of order 22. The entries are the masks of its open neighborhoods in order, with bit zero for vertex zero.

```text
3183296 529556 1163594 529060 303906 2246744 533541
403467 2234388 214041 2394690 1639840 73995 3166416
270884 132117 2365956 1082272 1131664 2122 403461 75041
```

Use 20 more masks for independent subsets of its vertices.

```text
73995 403467 656405 794661 403461 214041 599329
1163594 2394186 303906 2756628 791076 2496516 2246744
1655952 3690640 1671584 1610400 3199168 2398784
```

Add an independent set $`X`$ of 20 new vertices, one per mask, each adjacent in $`H`$ to exactly the indicated vertices. Add a vertex $`z`$ adjacent precisely to $`X`$. Call the resulting graph $`B`$. It is triangle-free since $`H`$ is triangle-free and the new neighborhoods are independent when added. The edge count is $`69+134+20=223`$ and the order is $`43`$.

The key check is that **every** proper coloring of $`H`$ from $`0,1,2,3,4`$ has a listed set seeing all of $`1,2,3,4`$. To see why this suffices, assume a five-coloring of $`B`$ and name the color of $`z`$ zero. The vertex of $`X`$ for that set sees all five colors, a contradiction. Conversely, a coloring missing one of the four ordinary colors on each listed set would extend by using such a color at each new vertex and zero at $`z`$. Thus the finite check addresses exactly the obstruction. The graph admits six colors since $`H`$ is five-colorable, one more color covers $`X`$, and $`z`$ can reuse an original color. For the lower bound only the failure of five colors is needed.

## Lifting and balancing

Apply the [Mycielski construction](PROOF.md#1-a-one-vertex-interval-for-the-linear-coefficient) once to $`B`$. Keep its vertices and edges, add one shadow of each vertex adjacent to its original neighbors, and put an apex adjacent precisely to the shadows. There are $`87`$ vertices and $`3\cdot223+43=712`$ edges. Neighborhoods copied by shadows are independent, and so are the shadows. The graph is triangle-free. In a hypothetical six-coloring, replace the color on all originals of the apex color by the colors of their shadows. The replaced originals are independent. Each new color avoids all unchanged neighbors and the apex color. This would give a five-coloring of $`B`$.

Delete the 22 originals in $`H`$ and the original $`z`$. The remaining parts are $`X`$ with the apex, of size 21, and all shadows, of size 43. Their product is 903. Adding a new vertex to either part adjacent to the whole opposite part and nothing else preserves triangle-freeness and the chromatic lower bound. Each step increases the edge count by exactly the increase in the product. Thus the correction is $`712-903=-191`$ at every expansion. The two parts can be balanced when $`n-23\ge85`$, since their larger size is then at least 43. At smaller orders down to 87 take parts of sizes $`n-66,43`$.

## Reproduction and credit

[The self-contained C++20 checker](small_lift.cpp) verifies symmetry, absence of loops and triangles, independence of all labels, edge counts and failure of five colors. It does not need an input file or external solver. Run here with assertions enabled or disabled.

```sh
c++ -std=c++20 -O3 -Wall -Wextra -Wpedantic small_lift.cpp -o /tmp/erdos1011-small-lift
/tmp/erdos1011-small-lift
```

The recursion colors an uncolored vertex of $`H`$ with the most forbidden colors, breaking ties by remaining degree and then index. It tries zero and all legal ordinary colors already used, plus the first unused ordinary color when available. Permuting ordinary colors preserves the condition, which justifies this reduction. Each color stores the labels that already see it. As soon as the four ordinary colors occur on one label no completion of this branch can extend to $`B`$. A complete assignment surviving these tests would cause the check to fail. The run visited **1,541,552 nodes** and found no such assignment. A separate graph construction with NetworkX checked both part sizes, the 712 edges and absence of triangles.

The graph $`H`$ is row 45, counting from one, of the [House of Graphs order-22 file](https://houseofgraphs.org/data/kchromatic/5chromatic/tf_graphs_22v_5chrom.g6) checked in [the census argument](SEVEN.md). Its five-colorability also follows from the 45th [certificate](seven-colors.txt). I found the 20 masks by looking for a smaller family that meets the color requirements, beginning with colorings having no independent rainbow five-set and then checking the full requirement. The lower bound uses the explicit data above and the exhaustive color check. It is independent of census completeness and of the search heuristic.

This continues [the earlier source and attribution audit](PRIOR.md). The [11 December preprint of Bendkule, Section 4](https://aixiv.online/pdf/2612.03871#page=9) addresses four colors. The classical Mycielski step is used as a dependency. The contribution is the family of 20 independent sets at the 23-vertex cover size and the resulting seven-color bound. Cinna Davis and GPT-6.3 Astra, 12 December 2026. There has been no independent mathematical review or Lean verification.
