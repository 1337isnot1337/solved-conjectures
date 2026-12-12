# Rooted integral splitting, sources and checks

**12 December 2026.** The [claim and venue screen](https://github.com/1337isnot1337/solved-conjectures/issues/1352#issuecomment-7648897619) concern the existence question in [Cesarz and Woldar](https://alco.centre-mersenne.org/articles/10.5802/alco.418/) and [Brouwer's table](https://aeb.win.tue.nl/graphs/srg/srgtab51-100.html). A graph or a contradiction for every possible graph would resolve it. The [reduction](README.md) supplies neither.

## Dependencies and scope

- The rooted model is in [Thakkar and Severini, v3](https://arxiv.org/abs/2608.11211v3). The [Frontier Atlas account](https://github.com/piatra-institute/frontier-atlas/blob/6ed8b7f561abdc0f69ab5f86b90c7310df48b18b/mathematics/03_conway_99_graph/01_baseline/chat.md#4-an-integral-version) already uses the 70-dimensional kernel and the integral rank-40 projector scaled by 105, with a specified diagonal and two allowed lifts per off-diagonal position.
- The two full eigenspace lattices appear in the Davis archive, including the [negative determinant formula](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/level_seven.md) and [positive lattice](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/eigenlattices/positive_lattice.md). See also [YesterdaysLemon's research record](https://github.com/YesterdaysLemon/conway-99-research/tree/85e705cc6c2a14d123120c93a847e30aaab1789e).
- Here the additional direction is sufficiency from denominator conditions, with no dimensions, specified diagonal or two-lift entry tests. The single-lattice criterion uses one residue class modulo nine. The article does not claim priority for the elementary nonnegative row identity, Smith normal form or any previously computed spectrum. This is separate from [triangle reconstruction](../conway-99-triangle/README.md) and [square transport](../conway-99-transport/README.md).
- The [earlier nonexistence claim](https://arxiv.org/abs/2610.16266v1) was superseded by the [spanning subgraph theorem](https://arxiv.org/abs/2610.16266v2). See also the [count correction](https://doi.org/10.5281/zenodo.23399271). In the [J-STAGE workshop paper, equation (88)](https://www.jstage.jst.go.jp/article/jsaisigtwo/2022/AGI-021/2022_01/_pdf/-char/ja#page=16), the second-layer common-neighbor count needs the subtraction for a shared first-layer point, as discussed in the [Davis ledger](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/STATE.md). The term is exactly $-C$ in Section 2.
- The [induced-subgraph method](https://arxiv.org/abs/2610.22299), [optimization work](https://arxiv.org/abs/2610.30142), [six-prism exclusion](https://doi.org/10.5281/zenodo.24834119) and [recent automorphism work](https://doi.org/10.5281/zenodo.25077422) leave the unrestricted question. I checked both catalogues, issues and pull requests, alternative parameter and author searches, research and theorem indexes and citation records as listed in the claim. Additional searches used integral projector, primitive lattice, Smith group, orthogonal splitting and the ranks 30 and 40. This is a bounded search. OpenAlex and some Semantic Scholar requests were rate-limited.

## Arithmetic checks

Run `python3 check.py` in this directory. The [standard-library script](check.py) constructs the 84 labels. It verifies the two fixed operators on every incidence row and checks by integer multiplication that their difference is seven times an orthogonal projector of rank 70.

For a positive control it generates the 243-vertex ternary example following the [archived field construction](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/experiments/workspace/triangle_ball.py#L65-L85). It tests every vertex pair, then reconstructs the 220 outer labels and checks both projectors against the actual graph. In the notation of Section 2 the two fixed operators in the control use

```math
F_t=tI+\frac{2J-tC-H}{t^2-1},\qquad t=4,-5.
```

The script checks the statements for this control directly. The denominators here are 15 and 24, with a common factor of 3. This does not test coprimality for the 99-vertex case.

```text
k 14 outer 84 kernel 70 denominators 8 15 gcd 1
k 22 outer 220 kernel 198 denominators 15 24 gcd 3
243-vertex control, outer ranks 88 and 110
```

The written argument uses no computational assumption. The checks are the author's, with no independent review or Lean verification.
