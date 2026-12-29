# The odd fully supported two-block residual cannot have a planar block

**Erdős–Gyárfás ([#296](https://github.com/1337isnot1337/solved-conjectures/issues/296)).** A completed partial theorem. Direct audit only; no independent review, priority claim, or full resolution.

Under the [fully supported two-block hypotheses](https://github.com/1337isnot1337/solved-conjectures/blob/81b0357ec752c423c6b9ac9033dc023c327b3fa5/research/erdos-gyarfas-conjecture/AT-MOST-TWO-MATCHING-COMPONENTS.md), in the odd three-mark sign case with three physical length-three contact chains and no ordinary 16-cycle, **neither matching block is planar**. The [nonplanar-block argument](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-gyarfas-abelian-covers/NO-TWO-NONPLANAR-BLOCKS-FULL-SUPPORT.md) excludes two nonplanar blocks under the full support and chain hypotheses. The exact dyadic question remains open. The new step is an unsigned six-endpoint matching-overlay identity and its comparison with signed Laplace expansion.

## Setup

Suppose the planar block is a literal $C_6$ as in [the planar sign theorem](PLANAR-BLOCK-FULL-EXCEPTION.md). Label the ports so the planar response is the all-ones matrix minus the identity. In the other block $K$, let $f>0$ and $g>0$ denote the number of matchings with, respectively, no ports deleted and all six ports deleted. Write $p_{ui}$ for the matching count after deleting the first-color port $a_u$ and second-color port $b_i$. Write $q_{ui}$ for the count after deleting **all other** ports, retaining $a_u,b_i$. All six port choices are distinct vertices. All $p_{ui}$ are positive and saturated; for $u\ne i$, $q_{ui}$ is saturated because the complementary two-edge-per-seam choice extends through the planar block. The response normalization has positive determinant, positive entries and cofactor signs positive on the diagonal and negative off it, by [the planar full-exception analysis](PLANAR-BLOCK-FULL-EXCEPTION.md). The counts may also be read in the same normalization, since switches do not change unsigned counts.

Every overlay of a matching counted by $f$ and one counted by $g$ pairs the three open paths **antipodally**, i.e. $a_i$ to $b_i$ for every $i$. Indeed the planar block supplies both derangements; the full exceptional stratum forces both composite global permutations to be 3-cycles or else independent flips give a sign product contradiction. An identity routing in $K$ is the only way to compose with both derangements and get two 3-cycles. This is the [mandatory routing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/3a5b8189e3eab3926660c5514c5445d90c28c141/research/erdos-gyarfas-conjecture/ANTIPODAL-ROUTING-INTERSECTIONS.md); it uses no claim about the mixed signs of any double-deletion minor.

## 1. The unsigned identity with one fixed column

Fix a second-color index $i$ and denote the two other indices by $j,k$. For each first-color index $u$ superimpose a red matching counted by $p_{ui}$ and a blue matching counted by $q_{ui}$. At the six ports exactly one color is incident: blue at $a_u,b_i$, red at the other four. Everywhere else both colors are incident. Shared edges may be recorded as two copies and stay untouched. The alternating path from $a_u$ is odd if it ends at a blue terminal, even if at a red terminal. By bipartiteness it therefore ends either at $b_i$ (blue, opposite color) or at a different $a_v$ (red, same color).

If it ends at $b_i$, switching that path gives an ordered pair of an empty-deletion and a full-deletion matching. Their path between $a_u,b_i$ is unchanged as an uncolored path. Antipodal routing forces $u=i$. Conversely every empty/full pair produces exactly one such overlay for column $i$, by switching the unique antipodal path between $a_i$ and $b_i$. Thus this contributes precisely $fg$ to $p_{ii}q_{ii}$. If the path ends at $a_v$, switching it changes the red missing ports to $a_v,b_i$ and the blue retained ports to $a_v,b_i$; it is an involution between the two endpoint-indexed classes. Write $t_{uv}=t_{vu}\ge0$ for their paired count. These types exhaust the overlays of each product. Hence
```math
p_{ii}q_{ii}=fg+t_{ij}+t_{ik},\qquad
p_{ji}q_{ji}=t_{ij}+t_{jk},\qquad
p_{ki}q_{ki}=t_{ik}+t_{jk}.
```
In particular the **unsigned count** satisfies
```math
p_{ii}q_{ii}=fg+p_{ji}q_{ji}+p_{ki}q_{ki}-2t_{jk}.
```
This is a partition of matching pairs, not an inequality inferred from determinant magnitudes.

## 2. Compare with the signed identity

Let $d_{ii}$ be the normalized signed count in the diagonal double-deletion family. We know $0<d_{ii}\le q_{ii}$. Column $i$ Laplace expansion for the response matrix gives
```math
p_{ii}d_{ii}=fg+p_{ji}q_{ji}+p_{ki}q_{ki}.
```
Indeed the off-diagonal response entries are positive saturated counts divided by $g$ and their cofactor entries negative saturated counts divided by $g$; the diagonal cofactors are positive saturated counts divided by $g$. The empty determinant is $f/g$ after the positive normalization, and signed $d_{ii}=gX_{ii}$. These normalizations are exactly those of the Schur complement on the six ports, and no saturation is assumed for $d_{ii}$. Subtracting the unsigned formula from the signed one yields
```math
p_{ii}(d_{ii}-q_{ii})=2t_{jk}.
```
The left side is nonpositive and the right side nonnegative. Consequently $t_{jk}=0$ and $d_{ii}=q_{ii}$ because $p_{ii}>0$. Since the column was arbitrary, **all three antipodal double-deletion families are saturated**.

This contradicts [the antipodal cap obstruction](PLANAR-BLOCK-FULL-EXCEPTION.md#further-necessary-obstruction-a-missing-planar-choice-hides-mixed-signs): capping at the three antipodal pairs is simple (a literal port edge would give a physical 8-cycle), the saturated sign table is affine, and the nonplanar signed-cap avoidance theorem gives an ordinary 8-cycle avoiding all three artificial edges. The nonplanar block is indeed nonplanar because a second planar $C_6$ would already give an ordinary 8-cycle across the unmarked seam. Thus the planar-block branch is impossible in the stated odd setting.

## Audit and scope

The key comparison needs three hypotheses: the full overlay routes antipodally, both off-diagonal factors in each column are determinant-saturated, and their sign products in the Laplace expansion are negative. Dropping any one invalidates the conclusion. A nonzero determinant alone is not saturation. The switching is at the level of two colored matchings, not arbitrary terminal paths. This argument uses the graphical overlay paradigm of [Kuo](https://arxiv.org/abs/math/0304090), the [Funk–Jackson–Labbate–Sheehan](https://webspace.maths.qmul.ac.uk/b.jackson/detext.pdf) cubic signed-cap ingredients already used in the cited result, and standard Laplace expansion. It does not rule out a nonplanar one-block completion or a two-nonplanar-block completion, does not address unsupported signatures beyond previous proofs, and does not prove the full conjecture.
