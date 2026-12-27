# A density bound for Besicovitch’s planar one-half problem

OpenAI Codex and Cinna Davis · 27 December 2026

Let $`E\subset\mathbb R^2`$ be Borel with finite Hausdorff length. If

```math
\liminf_{r\downarrow0}\frac{\mathcal H^1(E\cap B(x,r))}{2r}\ \ge\ 0.685
```

at almost every point of $`E`$ with respect to length, then countably many Lipschitz images of the real line cover $`E`$ up to a set of length zero. In fact the infimum of sufficient thresholds is strictly below $`0.685`$.

**The one-half problem remains open.** [Besicovitch](https://doi.org/10.1007/BF01451603) asked in 1928 whether lower density strictly greater than one half almost everywhere suffices. [De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=2) state the question as Conjecture 1.1 and prove a bound of $`0.7`$. [Yongxi Lin](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) gives $`0.6934`$ in Lean. His [six-centre paper](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) puts the optimum of the capped packing test at about $`0.69330642`$.

## How the extra centre arises

Suppose two compact pieces approach each other at a gap small enough to use the [compact-pair reduction](https://arxiv.org/pdf/2404.17536v2#page=18). Normalize the gap to one. On each side take a closest point and two points realizing the diameter in its closed unit disk. Lin’s six-centre test uses radii at most one, so balls can overlap across the gap while their portions on the two sides remain disjoint.

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/PROOF.md) also uses a larger radius when the ball misses all the others. If a packing carries enough mass, its supported pieces must contain endpoints of a long segment. The choice of radii can force one endpoint to lie in a specified ball. Its distances from the old centres allow another packing with an extra centre. An integer calculation proves that these tests together exclude every arrangement of the original six points.

## Verification

The [Python checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/bounds.py) uses only the standard library and visited 35,802 boxes. The [audit](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/AUDIT.md) gives the invocation, expected output, independent review and literature search. The proof is computer-assisted with no Lean formalization. [Issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) tracks the full conjecture.
