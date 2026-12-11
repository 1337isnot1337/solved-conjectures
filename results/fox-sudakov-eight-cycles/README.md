# Ordinary eight-cycle connectivity

**Partial answer to Fox and Sudakov's density question.** Given $`m`$ edges on $`n`$ vertices, how many can one always keep while ensuring that any two kept edges belong to a common cycle of length at most eight using only kept edges?

Write $`f_4(n,m)`$ for that guarantee and set $`m=\lceil n^{2-\beta}\rceil`$. The [question on p. 1061](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf) asks exactly which fixed $`0\lt\beta\lt1`$ allow a guarantee proportional to $`(m/n)^2`$. The following results concern the ordinary condition. All upper-bound examples are bipartite, and the lower bounds use even cycles, so requiring even witness cycles gives the same estimates.

| Exponent | Guarantee |
| --- | --- |
| $`0\lt\beta\le1/3`$ | [Li](https://arxiv.org/abs/2606.06522) proves the quadratic order, extending [Fox and Sudakov](https://doi.org/10.1016/j.jctb.2007.12.003). |
| $`1/3\lt\beta\le1/2`$ | The quadratic guarantee remains undecided here. |
| $`1/2\lt\beta\lt2/3`$ | The [polynomial construction](polynomial.md) gives $`O_\beta(n^{2-2\beta-\eta})`$ for some $`\eta(\beta)>0`$. The quadratic guarantee fails by a power. |
| $`2/3\le\beta\lt3/4`$ | The [sharp estimate](sparse.md) is $`\Theta_\beta(n^{3-4\beta})`$. |
| $`3/4\le\beta\lt1`$ | The [guaranteed size](sparse.md) is bounded. |

Thus $`3/4`$ is the exact threshold for **unbounded growth**. This leaves a separate question of where the quadratic order stops. The growth statement includes the endpoint at which bounded path counts suffice, even without the existence of extremal graphs of girth greater than eight.

## Proofs

The [first construction](polynomial.md) labels vertices of a high-girth graph by pairs of polynomials. The projected shape of any qualifying subgraph is a tree of radius at most two. Too many branches would force a nonzero polynomial to vanish on an interpolation set. A separate random thinning argument bounds the number of edges projecting to a single tree edge.

The [sparse proof](sparse.md) starts with a lower bound of order $`1+\min\{d,d^4/n\}`$ for $`d=m/n`$. It converts families of paths into subgraphs with internal witness cycles. A random host gives the matching sparse upper estimate away from $`\beta=3/4`$. At $`\beta=2/3`$ the upper bound uses both arcs of a short cycle. At $`\beta=3/4`$ it uses a version of [Conlon’s random algebraic construction](https://arxiv.org/abs/1411.0856).

Read the [source comparison and self-audit](audit.md). The [cycle checker](check.py) and [polynomial checker](polynomial.py) test finite implications. These are written proofs with author checks only. There is no independent review or Lean verification.

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the arguments and tests. Richard Duke, Paul Erdős and Vojtěch Rödl posed the extremal questions. Jacob Fox and Benny Sudakov asked for the full exponent range. Eric Li, Guorong Gao and Run Zhao provide later results discussed in the [source comparison](audit.md).

If you use this work, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), the [polynomial proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/polynomial.md) or the [sparse proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/fox-sudakov-eight-cycles/sparse.md) as appropriate, and the [problem source](https://people.math.ethz.ch/~sudakovb/cycle-connected.pdf). When author background helps, link to [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
