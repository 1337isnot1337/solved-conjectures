# Conway–99 two-cross-edge triangle-pair lower bound

In a strongly regular graph with parameters $`(99,14,1,2)`$, write $g$ for the number of induced $`3\times3`$ rook grids and $n$ for the number of unordered pairs of disjoint triangles joined by exactly two edges. The four linked notes establish

```math
n\ge 1224,
```

with equality requiring $`g=95`$. Combining this with [Reimbayev’s order-six count](https://arxiv.org/pdf/2508.03377v2#page=6) ($`209{,}286+n`$ induced hexagons) and the opposite-side square identity $`4158=n+3P`$ gives **at least 210,510 induced hexagons and at most 978 triangular prisms**. Existence and attainability remain open; there is no Lean verification.

**Subsequent work.** [Hohyeon Song’s 21 December preprint](https://zenodo.org/records/25487004/files/paper.pdf#page=1) reports a stronger bound of 1,245 for the number of unordered pairs of disjoint triangles joined by exactly two edges. It cites the 1,224 bound above and describes a computer-assisted argument through 1,242 and exclusion of equality. This is a necessary condition on a putative graph. We have not checked all reductions or replayed the certificates.

## Prior bounds improved

- **1,188 bound (`210,474` induced hexagons):** Cinna Davis, [`1337isnot1337/conway-99`](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md#strengthening-the-count-to-1188), `research/grids-and-triangles/grid_intersections.md` (commit `483b97d5f3799a25b64244ab7a628b11eacfd485`), section `## Strengthening the count to 1,188` (line 63): proves $`m_p\ge 4e_p-24`$, giving $`n\ge 2079-9g\ge 1188`$ for $`g\le 99`$ and $`n\ge 36g-2376\ge 1224`$ for $`g\ge 100`$.
- **495 bound (`209,781` induced hexagons):** Tom Maciejewski, *"If Conway's 99-graph exists, it has at least 209,781 induced hexagons"*, [`certxiv:2611.00004`](https://certxiv.org/abs/certxiv%3A2611.00004) (`doi:10.5281/zenodo.22020005`, published 25 November 2026, updated 9 December 2026; companion repository [`tommac/conway99-hexagons`](https://github.com/tommac/conway99-hexagons)): proves at least `209,781` induced hexagons ($`n\ge 495`$ above Reimbayev's `209,286` floor) via a counting identity through $`D(x)\le 84`$ and a SAT refutation giving $`D(x)\le 74`$.

## Progression of bounds

- [Degree-sensitive crossing count](PROOF.md) (`n >= 1,206`): two crossing witnesses for the same opposite sides use distinct grids through each side, yielding $`2n\ge 54g-2871`$.
- [Red-line charging](REFINEMENT.md) (`n >= 1,209`): marking degree-one columns in grids with at least two red rows yields $`12n\ge 369g-21285`$.
- [Equality exclusion](ENDPOINT.md) (`n >= 1,212`): eliminates the $`g=97`$ equality profiles and applies $`3\mid n`$.
- [Stronger crossing and inactive-fiber bound](CROSSINGS.md) (`n >= 1,224`): pairs fiber-inactivity exceptions with double-unit credits at single-red centers, yielding $`50n\ge 954g-30294`$ and equality only at $`g=95`$.

## Review status, attribution, and prior-resolution search

- **Contributor and attribution:** contributed by [@orda-aska](https://github.com/orda-aska) (split from [#1739](https://github.com/1337isnot1337/solved-conjectures/pull/1739)). Builds on Cinna Davis's [`grid_intersections.md`](https://github.com/1337isnot1337/conway-99/blob/483b97d5f3799a25b64244ab7a628b11eacfd485/research/grids-and-triangles/grid_intersections.md) (for $`n\ge 2079-9g`$, the crossing-count framework, red-line terminology, and the `0044444` incidence obstruction), [Reimbayev's order-six count](https://arxiv.org/pdf/2508.03377v2#page=6), and [Maciejewski's SAT lower bound](https://certxiv.org/abs/certxiv%3A2611.00004).
- **Review status:** direct written self-audit and finite local checks only; **no independent review**, no Lean verification, and no global priority claim.
- **Bounded prior-resolution search (14 December 2026):** DataCite DOI queries, `1337isnot1337/solved-conjectures` issues and pull requests (the existing [`results/conway-99-transport/`](../../results/conway-99-transport/) package studies opposite-edge transport and binary incidence rather than two-cross-edge triangle-pair counts), `1337isnot1337/conway-99`, `the-omega-institute/trureturing`, `certxiv:2611.00004`, and indexed web searches did not locate a published improvement above Davis's `1,188` (`210,474` hexagons).

## Reproduction

Run from the repository root (requires Python 3.12+ and a C++20 compiler):

```sh
python3 docs/conway-99-crossings/check_all.py
```

The driver executes [verify_base.py](verify_base.py), [refinement.py](refinement.py), [crossings.py](crossings.py), and compiles and runs [check_labeled.cpp](check_labeled.cpp), which exhaustively checks all $`2^{21}=2{,}097{,}152`$ labeled seven-vertex graphs (`1,142,968` without degree five), reproducing the sole geometrically excluded profile `0044444` (`21` labelings, slack `-4`) and the four equality profiles (`1111226`: `105`, `1112236`: `420`, `1122246`: `420`, `2222266`: `21`). The finite checks verify the local inequalities and arithmetic; the geometric and double-counting steps are written arguments.
