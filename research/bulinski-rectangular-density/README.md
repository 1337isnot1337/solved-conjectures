# Strict growth for rectangular density

**Partial answer to [Kamil Bulinski’s Questions 1.6 and 7.1–7.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v24i3p34/pdf/#page=5).** In the nonnegative integer plane count the fraction of points in a set inside rectangles based at the origin. Take the lower limit as both sides grow. If $`A`$ has positive lower density and $`kB`$ has strictly larger lower density, then adding even one copy of $`B`$ strictly increases the lower density of $`A`$. This includes every additive basis of the plane when the starting density is strictly between zero and one.

The [proof](PROOF.md) gives a quantitative bound for every intermediate sumset and for the finite version with the minimum over all anchored subrectangles. It also determines the optimal conversion from lower rectangular density to lower density on unions of anchored rectangles. The distinction matters because a cluster of points at the origin can contribute to every one of several overlapping rectangles.

The [fixed-box estimate](AREA.md) and [path cuts](LAYERS.md) prove Bulinski’s proposed geometric mean for every starting rectangular density at least $`5/8`$. They also give it on two rows whenever $`(\beta/\alpha)^{1-r/k}\le2`$, where $`\alpha`$ is the positive starting density and $`\beta`$ is the density of $`kB`$. The argument counts only points added to the starting set. The cut inequality also strengthens the quantitative lower bound when the intermediate density is below the final density. [Exact tests](check_layers.py)

The [row and strip estimates](ROWS.md) give Bulinski’s geometric mean with rectangular starting density under conditions on the summands. In particular, whenever $`kB`$ covers a two-row box, every starting set $`A`$ satisfies the proposed finite inequality for every $`0\lt r\lt k`$. The proof sends a probability distribution to the last row and uses a maximum-entropy coupling to track its intermediate sums. [Exact row tests](check_rows.py)

The [two-row theorem](IMBALANCE.md) also gives the geometric mean whenever the two rows of the final sumset attain their minimum prefix densities at a common width, even if one row is empty. More generally it uses the smaller of the bottom minimum and the average of the two minima. A parity example explains why the simultaneous endpoint weights alone leave a gap for different minimizing widths. [Exact tests](check_imbalance.py)

The full geometric-mean bound remains open here. Our interpolation gives that bound when the two input densities of $`A`$ agree, and gives a strict improvement on the previous tableau-based estimate when they differ and $`d_R(A)\lt d_R(kB)`$. The examples proving optimality of the density conversion give no counterexample to the sumset conjecture.

[Scope, sources and self-audit](REVIEW.md) · [Exact checks](check.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1411)

Developed with OpenAI Codex in Cinna Davis’s solved-conjectures project. Written proof with a self-audit. There is no Lean formalization, independent review or external refereeing.

If you use this result, please credit the original author of the questions and cite [Cinna Davis](https://itsdavis.com/) and the [proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bulinski-rectangular-density/PROOF.md). For author context, see [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
