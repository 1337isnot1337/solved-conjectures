# Two disjoint rainbow triangles in completely balanced colorings

**Theorem.** Suppose every vertex of a complete graph is incident with exactly $d$ edges of each of six colors, where $d\ge104$. Then the graph contains two vertex-disjoint triangles whose six edges have six distinct colors.

This answers the sufficiently-large-order question for $2K_3$ in [Erdős and Tuza, Problem 1](https://doi.org/10.1016/S0167-5060(08)70377-7). [Clemen and Wagner, p. 1](https://arxiv.org/pdf/2303.15476#page=1) recall the authors' specific interest in this graph. The host has $N=6d+1$ vertices and $d$ must be even. The bound need not be sharp. We make no claim here for smaller $d$, for a six-cycle or for the general classification in [Erdős problem 811](https://www.erdosproblems.com/811).

## The last family

A palette is the unordered set of colors of a rainbow triangle. Write a triple of digits for such a set. The [palette reduction](palette-reduction.md) says that if the theorem fails, a relabeling puts every palette in

```math
\mathcal B=\{012,013,014,023,025,045,124,125,135,234\}.
```

For the qualitative theorem one may also use [coleski's prior reduction](https://github.com/coleski/erdos811-class-a/tree/32932d01877b4bd1f6b94f4bad0fa588172de864) for $d\ge629137$. Its Class A becomes $\mathcal B$ under the substitution $`(0,1,2,3,4,5)\mapsto(0,1,4,2,5,3)`$. We will exclude containment in $\mathcal B$ for **every positive degree**, without a transitivity, commutation or other structural assumption on the coloring.

## Turning exact balance into a zero mean

Sample independent words, each an infinite sequence of independent uniform vertices of the finite coloring. Color two words by the edge between their letters at the first position where they differ. They are almost surely distinct, so ties may be ignored.

* Conditional on **any** fixed word, the color to a fresh word is uniform on the six colors. At the first difference there are $N-1=6d$ possible other letters, with $d$ in each color.
* At the first position where three words are not all equal, two equal letters force two equal edge colors. Three distinct letters read a triangle of the finite coloring. Thus every rainbow palette is still in $\mathcal B$.
* Six sampled words have positive probability of inducing an all-color-0 clique. Fix one color-0 edge $xy$ of the finite coloring. Prescribe six distinct three-letter prefixes over $x,y$, one for each word. This event has probability $N^{-18}$ and every first difference gives the required color.

The third property exploits the finite base. We do not assume a uniform lower bound on this probability as the base grows.

## Six-point certificate

For a coloring $F$ of five labeled vertices write $w(F,i,c)$ for an integer attached to a marked vertex $i$ and a color $c$. The [integer table](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/erdos-tuza-rainbow-triangles/six-weights.txt) and [verifier](check_six.cpp) establish the following finite facts.

1. For every $F$ with palettes contained in $\mathcal B$ and every $i$, the six entries sum to zero.
2. For every coloring $G$ of six vertices with palettes contained in $\mathcal B$, allowing all triangles with a repeated color, the following score is nonnegative.

```math
S(G)=\sum_{v\in V(G)}\ \sum_{i\in V(G)\setminus\{v\}}
       w(G-v,i,c_{iv}),
```

Here $c_{iv}$ is the color of $iv$. On the all-color-0 clique the score is $1554956781649920000000000000000$.

Now sample six independent words. For a fixed omitted vertex $v$, condition on the other five words. This fixes $G-v$. For each remaining $i$ the color $c_{iv}$ is uniform, so that term has conditional expectation zero. No joint independence of the five colors is needed. Summing gives $\mathbb E S=0$. Yet $S$ is nonnegative almost surely and strictly positive on the prescribed-prefix event. This contradiction proves the theorem.

## How to check the finite facts

Each table line has a ten-digit word for $F$ in edge order $01,02,12,03,13,23,04,14,24,34$, followed by five groups of six signed decimal integers in vertex order and then color order, both starting at zero. Extend the entries by all vertex permutations and the six color permutations obtained by permuting $0,1,2$ and simultaneously permuting $3,4,5$ the same way. The marked vertex and color travel with the relabeling.

The checker uses arbitrary-precision integer arithmetic. It checks preservation of the palette condition, zero sums, validity of the table roots and agreement on overlaps for all 30 entries. This last check ensures that the prescription is well defined and equivariant, including at roots with nontrivial automorphisms. It then independently grows every labeled five-vertex coloring edge by edge, rejecting a partial assignment only on completion of a forbidden triangle, and checks that every surviving coloring is covered.

Finally it appends a sixth vertex to each table root in every possible way, pruning only forbidden triangles. It evaluates all 30 terms by deleting each vertex in turn. This suffices because one may relabel the first five vertices of any admissible coloring to the stored representative, keeping the sixth in place and applying the same color permutation on all edges. The resulting star is tested and equivariance preserves the total score.

| Check | Count or value |
| --- | ---: |
| Labeled five-vertex roots | 3,329,856 |
| Root representatives | 6,222 |
| Allowable extensions of those representatives | 3,901,025 |
| Extensions of representatives with score zero | 28,253 |
| Labeled six-vertex colorings covered | 2,070,856,476 |
| Labeled six-vertex colorings with score zero | 9,953,784 |
| Least positive score | 10859082903102753874822496256 |
| Largest score | 3388839364575579340800000000000000 |

The labeled totals weight each extension by its five-vertex root's orbit size. From the repository root, download the [six-weights archive](https://github.com/1337isnot1337/solved-conjectures/releases/tag/repo-archives-2026-12-15), verify its SHA-256 checksum, unpack it, and compile the [checker](check_six.cpp) with a C++17 compiler and the header-only Boost.Multiprecision library.

```sh
curl -fsSL -o /tmp/erdos-tuza-six-weights.tar.gz \
  https://github.com/1337isnot1337/solved-conjectures/releases/download/repo-archives-2026-12-15/erdos-tuza-six-weights.tar.gz
echo "898fd531cb21b2acc1bd2083d312a45bc72d13db7b0c1b2278a5950a7cd8a96c  /tmp/erdos-tuza-six-weights.tar.gz" | sha256sum -c -
tar -xzf /tmp/erdos-tuza-six-weights.tar.gz -C /tmp
c++ -O2 -std=c++17 results/erdos-tuza-rainbow-triangles/check_six.cpp -o /tmp/check-erdos-tuza-six
/tmp/check-erdos-tuza-six < /tmp/results/erdos-tuza-rainbow-triangles/six-weights.txt
```

The search used real-valued optimization, then rational elimination on the zero-score equations, iterative refinement and integer scaling. These steps only found the table. Verification uses the displayed finite sum and the supplied integers without any numerical tolerance or optimization dependency.

OpenAI Codex and Cinna Davis, 12 December 2026. Computer-assisted proof. See the [source and verification audit](audit.md) for provenance, prior work and scope. No independent mathematical review or Lean verification is claimed.
