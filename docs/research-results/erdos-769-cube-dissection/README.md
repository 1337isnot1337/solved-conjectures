# A uniform upper bound for Erdős’s cube-dissection problem

How many smaller cubes suffice to tile a cube in every larger count? In dimension $d$, let $c(d)$ be the least integer such that **every** integer at least $c(d)$ is a possible tile count. The tiles are homothetic cubes and may have different sizes.

For every $d\ge2$ with $d+1$ prime, we obtain

```math
 c(d)\lt \frac{39}{40}d^{d+1}.
```

[Connor and Marmorino](https://doi.org/10.1007/s00022-018-0424-4) give $1.8d^{d+1}$ under the same prime condition. [Erdős’s original conjecture, `II, p. 199](https://users.renyi.hu/~p_erdos/1974-27.pdf) is the lower bound $c(d)>d^d$. This upper estimate leaves that question open.

The construction uses dissections that change the count by one in either direction modulo $d+1$. For an odd divisor of $d$ the smaller cubes can choose which corner they overlap. When $d$ is a power of two, a different placement replaces parts of the shell around a marked cube. Grid subdivisions finish each progression.

- The [proof](two-way-cutoff.md) gives both constructions, their costs and the estimates in every eligible dimension.
- The [grid lemma](residues.md) controls the cost of reaching later counts in a residue.
- The [source and scope audit](two-way-audit.md) gives attribution and the limits of the search. [Issue 1225](https://github.com/1337isnot1337/solved-conjectures/issues/1225) tracks the unresolved conjecture.

**December lower bounds.** [Ivaj’s note](https://github.com/Ivaj1/erdos-769-cube-dissection/blob/99c4acb3d12eba32b71342b92e3cd619e1116d11/README.md#L21-L33) proposes $`c(d)\ge\lceil 3^d/18\rceil`$ for every $`d\ge3`$ and $`c(4)\ge52`$. A [separate computer-assisted argument](https://github.com/Ivaj1/erdos-769-cube-dissection/blob/99c4acb3d12eba32b71342b92e3cd619e1116d11/SOLUTION.md#L1-L12) proposes $`c(3)=48`$ by excluding 47 pieces. Ivaj credits OpenAI Codex. These lower bounds concern unrestricted homothetic dissections. The upper estimate here assumes that $`d+1`$ is prime, which excludes dimension three. The conjectured lower bound $`c(d)>d^d`$ under that condition remains a separate question. We have not checked the proposed proofs or repeated the enumerations.

## A lower bound for restricted tile sizes

For an integer-sided box tiled by cubes, let $\delta_i$ be the distance of the side of tile $i$ to the nearest integer. If any tile has a nonintegral side, the [planar section argument](nearest-integer.md) gives the sharp inequality

```math
 \sum_i \delta_i^{d/2}\ge2^{d/2}.
```

For example, if the outer side is divisible by the prime $p$ and all nonzero side residues of integer tiles lie in a single pair of opposite residues, at least $(2p)^{d/2}$ such tiles are required whenever any occur. The argument also applies to unequal side lengths of the outer box.

## Verification

Run `python3 check_two_way.py` here. The [checker](check_two_way.py) verifies the numerical comparisons with exact fractions and reconstructs small placements one cell at a time. A [second checker](check_nearest_integer.py), run with `python3 check_nearest_integer.py`, tests the two cut orientations and 34 small board and scale combinations. The proofs are written and author-checked. There has been no independent mathematical review or Lean verification.
