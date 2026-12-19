# A 47 percent cap on independent sets at a maximizing counterexample

**Theorem.** Give the vertices of a fixed finite triangle-free graph nonnegative masses summing to one. Charge an edge the product of its endpoint masses. Suppose the maximum, over those masses, of the minimum cost of edges missed by a cut exceeds $1/25$. At **every** maximizing weighting, every independent set has mass strictly below $47/100$.

Consequently any counterexample to [Erdős Problem 23](https://www.erdosproblems.com/23) gives one in which, after dropping zero masses, all degrees in the original adjacency kernel are strictly between $4/25$ and $47/100$. The independence conclusion is stronger than the degree bound. It concerns the maximizing weights and leaves the unrestricted conjecture open.

The elementary cap from stationarity is $1/2$. To go below it, mark a largest independent set and record an optimal cut only on the complement. The marks give a three-label sample, although two of the labels may have internal edges. The discarded signs still give an exact identity for the average cost on the complement. A finite certificate combines it with cuts and conditional squares.

[Integer certificate](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/erdos-triangle-free-bipartization/independence.json) · [Standalone checker](check_independence.py) · [Sources and checks](INDEPENDENCE-AUDIT.md)

## A marked independent set

Drop zero masses. Let $\beta$ be the maximum in the theorem and suppose $`\beta\gt1/25`$. We use the density bound and first variation from the [three-colour proof](THREE-COLOURS.md#constraints-at-a-smallest-counterexample). Neither step needs the colouring. For the density bound, [Balogh, Clemen and Lidický, Theorem 2(b)](https://arxiv.org/pdf/2103.14179#page=2) applies after rational approximation of the weights and blowing up the vertices. An optimal cut in the blow-up may be made constant on each independent twin class in turn. Thus the ordered edge density must be less than $8/25$, with room over their threshold $0.3197$.

Scale the adjacency by $`\lambda=1/(25\beta)`$ to a kernel $W$. Write $d$ for the scaled degree function, $p$ for its mean and $m=2/25$ for the ordered minimum loss. A sum or integral over vertices uses the given masses. Thus $`p\le 8/25`$. At these weights one may draw an optimal cut $f$ so that every vertex has expected scaled degree $m$ to its own side. Indeed, the gradients of the active unordered cut costs are their same-side degree vectors. Project them onto the space orthogonal to the all-ones vector. Their convex hull contains zero since a strictly separating direction would increase every active cost and preserve the strict gap for every inactive cut for a sufficiently small step. The common value before scaling follows by averaging against the masses.

Choose an independent set $A$ of largest mass $a$ and put $`D=V\setminus A`$. Write $T$ for the ordered edge mass on $D$ and $J_f(x,y)=W(x,y)$ if both vertices belong to $D$ and have the same sign under $f$, with $J_f(x,y)=0$ otherwise. Define $j_f(x)$ by integrating out $y$. The following tests hold.

- Each vertex has $`2m\le d(x)\le a`$. Flipping that vertex in an optimum gives the lower bound after averaging over $f$, and the unscaled neighbourhood is independent. Also $`2j_f(x)\le d(x)`$ for each optimum in the law.
- Cutting $A$ from $D$ gives $`T\ge m`$.
- The expected ordered missed mass on $D$ satisfies
```math
  \mathbb E_f\iint J_f(x,y)=m(1-2a). \tag{1}
```

Indeed no missed edge lies inside $A$. The total expected unordered missed mass incident to $A$ is the sum of the expected same-side degrees there, or $ma$. Subtract this from $m/2$ and double. In particular $`a\le1/2`$.

We will contradict $`a\ge 47/100`$.

## Five independent draws

Draw $f$ once. Label $A$ by $0$, and label the two signs on $D$ by $1,2$ in uniformly random order. Draw five vertices independently with replacement, indexed from $0$ through $4$. For each index pair independently draw an edge with probability $W$ at the sampled vertices. Set $E_{ij}$ equal to its indicator and $I_i$ equal to the indicator of label zero. Write $F_{ij}$ for $E_{ij}$ times the indicator of **equal nonzero** labels. The sampled graph is triangle-free and has no edge with both labels zero.

Here are the scalar tests. Entries are in hundredths in the checker. A test with $r$ roots conditions on the induced graph and labels on the first $r$ indices. When a vertex $i$ is specified it is a root.

| Tag | Test | Root count in linear terms |
| --- | --- | --- |
| `al` | $I_4-47/100$ | 4 |
| `ah` | $1/2-I_4$ | 4 |
| `min` | $E_{i4}-2m$ | 4 |
| `max` | $I_4-E_{i4}$ | 4 |
| `mono` | $E_{i4}-2F_{i4}$ | 4 |
| `side` | $E_{34}(1-I_3)(1-I_4)-m$ | 3 |
| `high` | $8/25-E_{34}$ | Used in square terms |
| `stat` | $F_{34}+2mI_3-m$ | 3, signs hidden |
| `core` | $1$ | Used in square terms |

For the degree tests the linear terms take $i=0$. All tests except `stat` have nonnegative conditional expectation even after fixing the actual roots and $f$. For `stat`, hide the distinction between labels $1,2$ on the roots. The root information is then independent of $f$, so (1) gives expectation zero. Its coefficient may have either sign.

For a square term, the root is fully labelled. Multiply the test by the product of two copies of the same real function on disjoint extensions of the root, using no draw assigned to the test outside the root. The conditional expectation of the product is a square, independent of the remaining test draws. The allowed tags and extension sizes $k$ are as follows.

| Tag | $r$ | $k$ |
| --- | --- | --- |
| `core` | 1 or 3 | $(5-r)/2$ |
| `side`, `high` | 1 | 1 |
| `al`, `ah`, `min`, `max`, `mono` | 0 or 2 | $(4-r)/2$ |

## Cut tests

Given $r$ fully labelled roots, assign a sign $s$ in $`\{-1,0,1\}`$ as a function of the one-vertex extension. For the next two draws $x,y$ use
```math
  \mathbf 1_{\{(s_x,s_y)\ne (0,0)\}}
     \big[E_{xy}(1+s_xs_y)-2m\big]. \tag{2}
```
Its conditional expectation is nonnegative. To see this, fix the roots and the underlying colouring. Split each original vertex into fractional parts according to its probabilities of receiving the three signs. Write $z$ for the total mass of the zero parts. Assign those parts an optimal cut for their weights, then flip that cut as a whole with probability one half. Their ordered cost is at most $mz^2$ since the original weights maximize the minimum loss on this graph. This includes $z=0$. All other ordered pairs contribute the expectation of $E_{xy}(1+s_xs_y)/2$ on the event in (2), since the random reversal balances edges to a zero part. The resulting fractional cut costs at least $m$ in expectation. Indeed one can sample each original vertex's part independently after fixing the reversal, preserving expected cost because loops have weight zero. Rearranging gives (2).

## Reading the certificate

Use edge bit $`j(j-1)/2+i`$ for $`i\lt j`$. A root with graph mask $g$ and labels $c_i$ has code
```math
  4^r g+\sum_{i=0}^{r-1}4^i c_i .
```
For `linear` entries use all distinct images of the specified root. Permute root indices, fixing index zero for four-root tests, and allow the global exchange of labels $1,2$. For `stat` first merge the two nonzero labels to $1$ and only permute the indices. Each entry gives the test, root code and coefficient.

For `cuts` and `squares` use the exact root code. Encode an ordered extension by starting from zero and appending adjacency bits, first from each root in turn to the free indices in order, then within the free indices in lexicographic pair order. Finally append the free labels as base-four digits. Take the minimum code over permutations of the free indices.

- A cut lists the root count and code, the extension codes given $+1$ and zero respectively, and the coefficient. All other extensions get $-1$.
- A square block gives the tag, root count, root code and any required vertex index, then the ordered extension codes and rows of integers. Each row specifies one function on the extension codes. The two extensions use the next $2k$ positions in consecutive groups of size $k$.

Run `python3 check_independence.py` in this directory. It enumerates all masks and label strings, discarding forbidden states and skipping any already visited orbit. Orbits use vertex permutations and a global label exchange. The integer score divided by 100 is the sum of the weighted tests. The checker reports

```text
orbits 469 labelled states 67017
largest average -5309194143865261/1200
```

Every orbit thus has strictly negative average. The sampling law is invariant under both permutation groups, so it is a mixture of uniform orbit laws. Its expected score cannot be negative by the tests above. This proves the theorem.
