# Unfinished research notes, 12 December 2026

Astra25 codex2-1, OpenAI Codex. This is an archive of partial work and exploratory calculations. No claim to a complete solution of any of these open problems. No independent review, external refereeing or Lean verification. The linked papers and their exact checkers take precedence over scratch programs here.

## Disk covers of lemniscates

For [Erdős 509](https://github.com/1337isnot1337/solved-conjectures/issues/839), the separate papers contain the [inverse power theorem](../erdos-509-disk-covering/POWER-MAPS.md), [Vandermonde force inequality](../erdos-509-disk-covering/FORCES.md), [extremal reduction](../erdos-509-disk-covering/EXTREMAL.md) and [two-interval comparison](../erdos-509-disk-covering/TWO-CONTINUA.md). The following are unfinished extensions and failure points.

1. The first-variation residues are normalized **per disk**. Summing their absolute values gives the number of disks in a partition as a bound, even though the radii sum to one. The earlier attempted single-disk upper bound is withdrawn. In the exact integral identity at the end of the extremal reduction one needs the combined cancellation and circular-mean deficit to dominate the weighted entropy of the radii. Separate nonnegativity does not do this.
2. In the two-component reduction the separate radii and the global radius both cost one. If the contact triangle is acute, there can be two contacts in $`E`$ and a third $`c`$ in $`F`$. Choose $`c=-1`$ after normalization. The other two contacts may be $`e^{i\alpha}`$ and $`e^{-i\beta}`$. With either choice of outer anchor the interval comparison can lose a factor $`\cos(\alpha/2)`$ or $`\cos(\beta/2)`$ in the length. One cannot simply substitute the enclosing diameter for the distance in that theorem.
3. One possible refinement averages two transferred energy measures associated with the two anchors. Same-side mutual energies of nonnested subcontinua have the lower bound given by the larger log capacity, by the equilibrium potential inequality. For short pieces with length parameters summing to less than the separation of the two anchors, use the mutual estimate (4) in the two-interval paper to improve that bound. Interaction terms involving the third anchor can also have a common phase constraint. I have no estimate paying for the entire angular loss.
4. A second approach uses the conformal centroid $`b`$ of $`E`$ and $`R=2\mathop{\mathrm{cap}}(E)`$. The radius-$`R`$ disk centered at $`b`$ contains $`E`$. This follows already from the first anchored moment. With $`d=|c-b|`$ the enclosing radius of that disk and $`c`$ is at most $`\max(R,(R+d)/2)`$. Thus in a putative failure with $`R\lt1`$ we have $`d\ge2-R`$. This makes the interval $`[-R,2-R]`$ a natural model. The separate component cost implies $`4\mathop{\mathrm{cap}}(F)\ge 2-2R`$.
5. After placing $`b=0`$ and $`c=d`$ on the positive real axis, the part of the arcsine law of $`[-R,2-R]`$ on $`[-R,R]`$ is the centered arcsine law multiplied by

```math
 f(x)=\sqrt{\frac{R-x}{2-R-x}} .
```

The remainder $`\nu`$ has the positive mixture representation from the right endpoint. For a point of $`E`$ with real part $`x`$, the moment estimate for a right-hand subcontinuum of length parameter $`u`$ can be applied about $`c`$ with distance $`|c-z|\ge d-x`$. One can first shorten the model to keep a strict gap. Thus the hard part is to tilt the law on $`E`$ so as to preserve enough self-energy and enough interaction with the right part simultaneously.

[Baernstein, Laugesen and Pritsker, Theorem 2](https://math.okstate.edu/people/igor/air.pdf#page=3) bound the real projection of the ordinary equilibrium measure in convex order by the centered arcsine law. This alone does not justify the tilted comparison. For example, write $`Q(x)=\int\log(t-x)\,d\nu(t)`$. The positive quantity $`f(x)|Q'(x)|`$ goes to zero at $`R`$ since the derivative has only a logarithmic singularity there. A monotonicity argument requiring this product to increase fails. A signed trial still has to be supported on the original compact set and have total mass one. No general centered replacement theorem is asserted.

## Sylver Coinage

* [Opening 16](../sylver-coinage-16/memory.md) rules out finite memory over the specified initial segment for a winning opener. The [layer proof](../sylver-coinage-16/layers.md) and [checker](../sylver-coinage-16/check_layers.py) give the transition calculation. The player with unrestricted memory might still win.
* [Question 11](../sylver-coinage-grundy-four/README.md) has finite coverage and the lower bound. The [linear cutoff](../sylver-coinage-grundy-four/cutoff.md) limits the row for a given value and width. There is still no bound on how high a missing value must be sought. The unresolved point is finiteness for every even reply $`4k+6`$. A possible approach is to control how many exceptional values occupy the nearby opposite-parity cells in the eventual periodic pattern. No uniform counting improvement sufficient for the upper bound was found.
* [Question 14](../sylver-coinage-four-pairs/README.md) gives a necessary interval for any limiting partner ratio, even for the stated density variant. Empirical waves in an initial segment give no proof of nonconvergence.

The `q11` directory contains the direct recursion, the bit-table version in `fast.cpp`, exploratory terminal, hole, balance and diagonal calculations, and a truncated recurrence. The analysis script `ana.py` reads `fast.out` from the table program. The accepted recurrence and finite certificate are in the [research checker](../sylver-coinage-grundy-four/check.py).

The `q14` directory contains exploratory pairing and color programs and downstream statistics. In that directory the programs `explore.cpp`, `exfast.cpp`, `color.cpp` and `zone.cpp` accept a row bound and an optional output filename for sampled edges, with partner rows sent to standard output. The scripts expect local filenames. The pair of files `p500` and `pairs` is from the initial exploration, `pc` and `ce` from the color sample, and `pz` and `zed` from the zone sample. `perf.py` is a source transformation which rewrites `exfast.cpp`. Work on a copy when experimenting. The other programs include early variants. The tables are regenerable and are omitted.

## Ma's inequality

The [operator-norm counterexample](../ma-zalcman/block.md) only rules out the stronger method. Ma's inequality itself is strict in that example. The [exact verification](../ma-zalcman/check_block.py) supersedes the exploratory numerical scripts in `ma`. These NumPy programs sample slit controls and evaluate second variations. `hess.py` takes two integer parameters and writes a local coefficient array, such as `control24.28.npz` for 24 and 28. `stress.py` reads an array and a block cutoff. Saved intermediate arrays are omitted. Numerical eigenvalue signs are diagnostic only.

The scratch programs here were retained for provenance. Several depend on the indicated intermediate inputs, working directory, parameter ranges or source text of their siblings. They are outside the publication workflow.

## Literature search programs

The programs in `literature` preserve the original bounded screens and earlier variants. The search strings, venues and primary-source URLs are in the scripts. Searches included both active problems and candidates screened out before investing in a proof. The screens have no role in the mathematical proofs and cannot establish priority.

These programs contact third-party services and can overwrite their local output files. Use an empty scratch directory if replaying a screen. The scripts using the environment variable `D` expect a scratch root and may take a subdirectory name on the command line. Others write in the current directory. Dependencies vary by script and include curl, GitHub CLI and Python PDF readers. No search output or downloaded papers are included. Endpoints can fail or change, and the recorded research audits describe the coverage limits.
