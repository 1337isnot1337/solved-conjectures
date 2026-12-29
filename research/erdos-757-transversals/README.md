# Transversal inequalities for Erdős 757

**Update, 29 December 2026.** [Peilin Liu’s 14 December manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) gives the critical-system argument. [Xiru An’s account](https://github.com/TheJustinSunPrize/awards/pull/5822) describes the missing marked-centre case in that version and its repair in Lean. See also [Liu’s version 3](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.pdf) of 15 December. The [registered proof by An](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000012-v1.json) gives the sharp proportion $`5/9`$ for finite sets of reals with at least five distinct positive distances on every four-point subset. The [earlier $`95/174`$ bound from this project](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-8011259136) is a partial result. The [project account](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/README.md) also credits the construction for the upper bound. We matched the statement and solution files to the registry hashes without rebuilding the proof.

**Earlier finite examples.** [Karam Gill, Theorem 1.1](https://zenodo.org/records/24521014/files/Erdos_757_Sidon_Extremizers%20%282%29.pdf#page=1) constructs integer $`(4,5)`$-sets of size $`12+9k`$ with largest Sidon subset of size $`7+5k`$ for every integer $`k\ge0`$. At $`k=2`$ the resulting upper bound, together with the Henning–Yeo lower bound used by Ma and Tang, gives $`f(30)=17`$. The [November deposit](https://zenodo.org/records/24521014) predates our lower bound. These ratios approach $`5/9`$ from above.

[Joint tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1345) · [Sources and scope](SOURCES.md) · [Proof of the degree reduction](DEGREE.md)

**12 December 2026.** The [new argument](GENERAL.md) proves Ouahchi's proposed transversal inequality in full generality. Its [finite checks](check_general.py) build on the [sparse I11 proof](../erdos-757-stability/THIRTY-THREE.md). There has been no independent review or Lean verification. This draft gives a partial bound.

[Erdős 757](https://www.erdosproblems.com/757) asks for the best fraction of a finite set of real points that can always be retained with all positive distances distinct, assuming that any four points determine at least five distances. The [constant 5b ledger](https://teorth.github.io/optimizationproblems/constants/5b.html) records the 7/13 report and the 5/9 construction. Our sparse theorem gives 6/11.

The three-term progressions form a linear triple system without the configuration $F_7$ defined in the proof. Write $n,m,c$ for its nonisolated points, triples and nonempty components. A Sidon subset is the complement of a transversal. [Amin Ouahchi, section 8](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound/blob/main/paper.tex) asks about the inequality

```math
11\tau \le 3n+2m+c
```

for **all** linear triple systems free of this configuration. In a progression system the middles are distinct, and neither extreme of any component can be a middle. Hence $m\le n-2c$, and the general theorem gives a Sidon subset of size at least $`(6N+3c)/11`$ among all $N$ points, including isolates.

## A shorter radius and a stronger gain

Combining the [parallel local cover argument](../erdos-757-stability/UNIFORM.md) with a [radius-three exclusion and a layer count](RADIUS_THREE.md) gives a candidate bound of $8/15+1/64800$. The [checker](check_radius_three.py) verifies the local table and small-cover margins. The classification and proof are also given by hand.

## First uniform bound

[The new argument](UNIFORM.md) gives a candidate bound of $8/15+1/12103200$ on the fraction for **all** sets. It uses the [parallel three-point deletion proof](../erdos-757-stability/CLAWS.md) and excludes a pair of common neighbors on an edge. The remaining six possible neighborhoods admit a short clique analysis. The [optional profile check](check_profiles.py) tests this six-point list only. The full proof is a research draft, pending audit.

## Progress on the stronger inequality

In a counterexample with as few edges as possible the maximum degree is at most **four**. Degree four forces a split into exactly two equality cases of very different roles. The argument uses a construction with two copies of a system with two specified points, followed by a matching argument. The earlier calculation in [Open Problems Lab, section 2](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/erdos757/proof/six-elevenths) gives degree at most six for this version. Its degree-three bound concerns a different inequality with extra sparsity.

## Completion of the degree reduction

The [general proof](GENERAL.md) avoids the two-copy size comparison. First we show that a minimum counterexample to the critical bound would be regular with every proper edge family missing at least two edges sparse. The proof rules out a triangle by a three-point deletion and a neighbourhood calculation. In the triangle-free case a deletion following a shortest cycle maintains criticality, minimum degree two and small slack until the cycle closes. The incompatible leaf in the degree-four argument can then be confined to a single triple by replacement, giving a contradiction.
