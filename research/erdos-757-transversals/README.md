# Transversal inequalities for Erdős 757

[Joint tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1345) · [Sources and scope](SOURCES.md) · [Proof of the degree reduction](DEGREE.md)

**Research draft, 11 December 2026.** Neither the exact constant nor the proposed transversal inequality is proved here. No independent review or Lean check of this draft.

[Erdős 757](https://www.erdosproblems.com/757) asks for the best fraction of a finite set of real points that can always be retained with all positive distances distinct, assuming that any four points determine at least five distances. The [constant 5b ledger](https://teorth.github.io/optimizationproblems/constants/5b.html) gives bounds 8/15 and 5/9.

The three-term progressions form a linear triple system without the configuration $F_7$ defined in the proof. Write $n,m,c$ for its nonisolated points, triples and nonempty components. A Sidon subset is the complement of a transversal. [Amin Ouahchi, section 8](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex) asks about the inequality

```math
11\tau \le 3n+2m+c
```

for **all** linear triple systems free of this configuration. In a progression system the middles are distinct, and neither extreme of any component can be a middle. Hence $m\le n-2c$, and a positive answer would give a Sidon subset of size at least $`(6N+3c)/11`$ among all $N$ points, including isolates.

## A shorter radius and a stronger gain

Combining the [parallel local cover argument](../erdos-757-stability/UNIFORM.md) with a [radius-three exclusion and a layer count](RADIUS_THREE.md) gives a candidate bound of $8/15+1/64800$. The [checker](check_radius_three.py) verifies the local table and small-cover margins. The classification and proof are also given by hand.

## First uniform bound

[The new argument](UNIFORM.md) gives a candidate bound of $8/15+1/12103200$ on the fraction for **all** sets. It uses the [parallel three-point deletion proof](../erdos-757-stability/CLAWS.md) and excludes a pair of common neighbors on an edge. The remaining six possible neighborhoods admit a short clique analysis. The [optional profile check](check_profiles.py) tests this six-point list only. The full proof is a research draft, pending audit.

## Progress on the stronger inequality

In a counterexample with as few edges as possible the maximum degree is at most **four**. Degree four forces a split into exactly two equality cases of very different roles. The argument uses a construction with two copies of a system with two specified points, followed by a matching argument. The earlier calculation in [Open Problems Lab, section 2](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/erdos757/proof/six-elevenths) gives degree at most six for this version. Its degree-three bound concerns a different inequality with extra sparsity.

## What remains

The two-copy construction needs a size comparison. It does not prove that every equality case has flexible minimum transversals. Next, analyze the larger component of a degree-four split and the case in which deleting a degree-three point leaves a connected system. This argument uses no ordering of the original real points.
