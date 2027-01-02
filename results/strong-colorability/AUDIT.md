# Strong colorability with a separate palette bound

## The target and the partial theorem

The [Open Problem Garden entry](https://www.openproblemgarden.org/op/strong_colorability)
asks for a strong coloring with $2d$ colors at maximum degree $d$.
[Aharoni, Berger and Ziv](https://doi.org/10.1007/s00493-007-2086-y)
give the ordinary conjecture immediately before Conjecture 5.4 in the
[authors' manuscript](https://math.haifa.ac.il/berger/weightedisrs.ps).
Conjecture 5.4 itself asks for list coloring.
[Lo and Sanhueza-Matamala, Conjecture 1.1](https://arxiv.org/abs/1711.08214)
also discuss the ordinary problem. We use parts of size at most the
given width. Adding isolated vertices to short parts makes the sizes
equal, and removing them preserves the coloring.

Let $F(k,d)$ be the largest chromatic number obtained by adding cliques
on all parts of a partition of width $k$ of a finite simple graph of
maximum degree at most $d$. The degree bound is taken **before** adding
the cliques. The maximum exists since greedy coloring uses at most
$k+d$ colors. For integers $`k\ge d\ge1`$, uniformly as $k$ tends to
infinity, we obtain
```math
  F(k,d)=(1+o(1))\max\{k,2d\}.
```
In particular $`F(2d,d)=2d+o(d)`$. The conjecture requires equality
with $2d$ at that width for every $d$. Even an asymptotic bound on
the strong chromatic number would require a conclusion with **no**
extra colors at the larger width to which it applies. Neither conclusion
nor any list-coloring assertion follows here.

For the lower bound take two parts of size $k$, with a complete
bipartite graph joining $d$ vertices of each part to the $d$ designated
vertices of the other. Adding the cliques gives both a $k$-clique
and a $2d$-clique.

For the upper bound put $`b=\max\{k,2d\}`$. Fix $`0\lt\rho\lt1`$ and
pad all parts to
```math
  K=\left\lceil (1+\rho/128)b\right\rceil .
```
For $`b\ge128/\rho`$ this satisfies
$`(2+\rho/64)d\le K\le(1+\rho/64)b`$.
Apply the [packing theorem](PACKING.md) with width $K$ and parameters
$`\epsilon=\rho/64,\ \eta=\rho/4`$ once $b$ is sufficiently large.
It uses at most $`(1-\rho/16)K\le b`$ colors. At most
$`\rho K/4\lt\rho b/3`$ vertices in each part or original neighborhood
remain. With cliques added their induced maximum degree is below
$`2\rho b/3`$. Greedy coloring takes at most $`2\rho b/3+1\le\rho b`$
extra colors. Restriction to the original vertices proves the bound,
with every part and neighborhood meeting the extra palette on fewer
than $`\rho b/3`$ vertices.

## Source and priority checks

[Ishay Haviv, p. 4](https://arxiv.org/pdf/2607.01059v1#page=4) defines strong chromatic numbers of type $r$. The number of colors there also bounds the part size, and at most $r$ parts may be smaller. Here the part size bound is fixed before the palette is chosen, with no limit on the number of smaller parts. In particular, a few extra colors at fixed width need not give a bound at the same enlarged width.

* The weighted independent transversal theorem of Aharoni, Berger and
  Ziv supplies a fractional coloring. The new argument needs both
  near-uniform probabilities and locality in the random inputs. The
  simultaneous star search and the reversal in [the local proof](LOCAL.md)
  adapt their domination and weight arguments and those of
  [Graf, Harris and Haxell](https://arxiv.org/abs/1907.00033).
  The methods for finding a single full transversal do not impose
  the locality used in the batch concentration step.
* [Haxell](https://doi.org/10.1002/jgt.20300) gives strong coloring
  above $`(11/4+\epsilon)d`$ for sufficiently large $d$.
  [Lo and Sanhueza-Matamala](https://arxiv.org/abs/1711.08214)
  treat the dense regime. [Peng and Wu](https://doi.org/10.5281/zenodo.25035559)
  obtain full packings in the exponential-order regime. Their
  [December 10 source](https://github.com/zxcipo753/strong-chromatic-number-exponential-order/tree/988d23264543f6d7436acb6415e1cf40f1c03910)
  makes explicit the difference between spread and bounded dependence.
  Their [small-codegree](https://doi.org/10.5281/zenodo.25027435)
  and [structural results](https://doi.org/10.5281/zenodo.25036525)
  have other hypotheses. [Zhang](https://arxiv.org/abs/2612.00775)
  permits arbitrary order under a local degree bound. We have neither
  restriction but allow gaps in every column.
* The [research thread](https://github.com/1337isnot1337/solved-conjectures/issues/1770)
  records the broader eligibility search on 12 December 2026.
  Follow-up searches included approximate strong coloring and colouring,
  disjoint cliques added to bounded-degree graphs, the fractional
  strong chromatic number, almost complete packings and partial
  independent transversals. On main `8b9b4119d` and research `24a1eb3af`
  and in open and closed issues and pull requests, the correspondence
  packing problems [1508](https://github.com/1337isnot1337/solved-conjectures/issues/1508)
  and [1738](https://github.com/1337isnot1337/solved-conjectures/issues/1738)
  concern matchings between parts. Here a vertex can be adjacent to
  all $d$ vertices on the other side of a biclique in just one part.
  The strong chromatic **index** is also a different problem. No
  earlier proof of the unrestricted separate-palette estimate was
  located. This is a bounded priority check.

## Author checks

1. In the local search a leaf removed from $T$ decreases its level's
   leaf count before any center count can fall. An empty center still
   enables a move. The positional weights need dominate only the
   per-move changes in later coordinates. They do not depend on the
   order of the graph.
2. Weight reversal uses positive weights for the inner transversal.
   A zero-weight good leaf inserted under the reduced weights has
   positive original weight and exactly one incident center. Removing
   zero-weight choices after reversal is harmless. Incidences are
   counted with their sources, so several leaves can use one center.
3. The probabilistic construction gives a finite mixture. The batch
   uses each type exactly the same number of times. Choosing a random
   type globally for each color without balancing could introduce
   arbitrary long-distance dependence. The deterministic advice can
   depend on the residual graph because it is fixed before applying
   the local lemma separately in each batch.
4. Duplicate proposals cost at most the second inclusion-exclusion
   term. Truncation only lowers the number of distinct hits and is
   performed separately in the analysis of each test. Test failures
   have exponentially small probabilities with a polynomial dependency
   bound for fixed parameters.
5. The [finite diagnostic](check.py) enumerates all graphs on
   three pairs without intrapart edges, up to flips within the pairs.
   On all vertices active and two levels it checks preservation of
   the star conditions, strict improvement, and the incidence lower
   bound during simultaneous insertions. The homelab run gave 640
   graphs, 199,037 valid states, 984,141 updates and 1,213,368
   incidence checks. It does not verify the limiting or probabilistic
   arguments.

[Research proof of the local rule](https://github.com/1337isnot1337/solved-conjectures/commit/220460c3386a7d7877d9abd638b990983a753779)
and [batch argument](https://github.com/1337isnot1337/solved-conjectures/commit/20e09e5e43be1ed5c4d295d33c038720e367e5e6).
Written author audit only. No independent mathematical review. The theorems
were later [proved in Lean](FORMALIZATION.md).
