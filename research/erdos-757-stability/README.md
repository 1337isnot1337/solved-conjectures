# Stability in the Sidon subset problem

**Update, 29 December 2026.** [Peilin Liu’s 14 December manuscript](https://github.com/peilinliu66-dev/number-theory-notes/blob/db012ce289bc6803402d1827601ba7cb976285fb/JSP-000621.pdf) gives the critical-system argument. [Xiru An’s account](https://github.com/TheJustinSunPrize/awards/pull/5822) describes the missing marked-centre case in that version and its repair in Lean. See also [Liu’s version 3](https://github.com/peilinliu66-dev/number-theory-notes/blob/408ba48498f5bb07c29dd7352c6378887fac37f5/JSP-000621.pdf) of 15 December. The [registered proof by An](https://data.palomar-registry.org/entries/PALOMAR-2026-12-22-000012-v1.json) gives the sharp proportion $`5/9`$ for finite sets of reals with at least five distinct positive distances on every four-point subset. The [earlier $`95/174`$ bound from this project](https://github.com/1337isnot1337/solved-conjectures/issues/1345#issuecomment-8011259136) is a partial result. The [project account](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-757-sidon-subsets/README.md) also credits the construction for the upper bound. We matched the statement and solution files to the registry hashes without rebuilding the proof.

**Earlier finite examples.** [Karam Gill, Theorem 1.1](https://zenodo.org/records/24521014/files/Erdos_757_Sidon_Extremizers%20%282%29.pdf#page=1) constructs integer $`(4,5)`$-sets of size $`12+9k`$ with largest Sidon subset of size $`7+5k`$ for every integer $`k\ge0`$. At $`k=2`$ the resulting upper bound, together with the Henning–Yeo lower bound used by Ma and Tang, gives $`f(30)=17`$. The [November deposit](https://zenodo.org/records/24521014) predates our lower bound. These ratios approach $`5/9`$ from above.

[Tracking issue 1345](https://github.com/1337isnot1337/solved-conjectures/issues/1345) · [Source and overlap audit](SOURCES.md) · [Proof](PACKING.md) · [Two-sided strengthening](TWO-SIDED.md)

**Research draft, 12 December 2026.** The sharp constant in [Erdős #757](https://www.erdosproblems.com/757) was undetermined in this draft. The [bounds ledger](https://teorth.github.io/optimizationproblems/constants/5b.html) records the interval from 7/13 to 5/9. No independent review or Lean verification of this draft.

Suppose every four points of a finite set of reals determine at least five distances. Draw a triple for every three-term progression. Let $N$ count all points, $n$ the nonisolated points, $m$ the triples, and $c$ the nontrivial components. Let $h$ be the largest size of a subset with all positive distances distinct.

## Beyond six elevenths

The [exceptional-edge proof](FIFTY-THREE.md) gives $h\ge(29N+15c)/53$. The uniform gain over $95/174$ is $11/9222$. The gap to $5/9$ is $4/477$. The main new step is a linear compression of the ten-point attachments. It allows copies of $F$ through selected edges and charges four units per selected edge in the degree-three theorem.

The [simultaneous argument](CENTRES.md) gives $h\ge(95N+57c)/174$. It uses the earlier degree-three and transfer estimates and a matching of pairs after several high points are deleted. The uniform gain over $131/240$ is $1/6960$. The gap to $5/9$ is $5/522$.

The [degree-three bound](FORTY-TWO.md) and [transfer argument](TRANSFER.md) give the candidate bound $h\ge(131N+79c)/240$ in unrestricted degree. The gain over $6/11$ is $1/2640$ and the gap to $5/9$ is $7/720$. This uses the exclusion of $Q_8$ proved by Open Problems Lab. The degree-three result alone gives $23N/42$ when no point is in more than three progressions. The [chains](CHAIN.md) explain why some stronger choices of coefficients fail even without $Q_8$.

The finite checks for the new steps are [prescription closure](check_prescriptions.py), [small configurations and 27-point attachments](check_forty_two.py) and [the 17-point test](check_transfer.py). These results continue the same unresolved problem. No independent review or Lean verification.

## Six elevenths

The [proof](THIRTY-THREE.md) gives the sparse I11 inequality $11\tau\le3n+2m$ of [Turcotte, Section 7](https://github.com/hturcotte1/Erdos-757/blob/19e4584ad10efc9dcff1c781035a97eaeb098fc4/results/FINAL_REPORT.md). It uses $33\tau\le8n+7m+4$ on connected critical systems, where every edge deletion lowers the minimum transversal size. It follows that $h\ge(6N+4c)/11$. The gap to the construction is $1/99$ in density.

The [ten-point](check_thirteen.py), [four-colour](check_leaf.py) and [attachment checks](check_thirty_three.py) are part of the argument. The last checks 103,880,481 ways of attaching a new point on three triples to the remaining leaf cases. This is a candidate proof without independent review. The earlier bounds and intermediate steps below are historical.

## Thirteen twenty-fourths

The [proof](TWENTY-FOUR.md) gives a candidate lower bound of $13/24$ using

```math
24\tau\le6n+5m+c,\qquad h\ge(13N+9c)/24.
```

The gain is $1/312$ over [Rahim Iqbal’s reported 7/13](https://github.com/teorth/optimizationproblems/pull/706), missed in our initial screen. See the [priority correction](SOURCES.md). The proof uses the [ten-point cases](check_thirteen.py), [extension and four-color tests](check_leaf.py) and [final attachment checks](check_twenty_four.py). These finite checks form part of the argument.

## Historical seven-thirteenths argument

The [12 December argument](THIRTEEN.md) gave the earlier inequality

```math
13\tau\le3n+3m+c,\qquad h\ge(7N+5c)/13.
```

Here $\tau$ denotes the minimum number of points meeting all triples. The proof uses the structure of equality with a leaf, then shows a hypothetical smallest counterexample would have no two cubic points on a triple. This is a partial result. The [self-similar upper bound](https://erdosproblemaday.com/day/757-reader-five-ninths-refereed) is still 5/9.

The [finite check](check_thirteen.py) tests deletion counts and enumerates completions with ten vertices and seven edges after fixing the leaf and its two outer edges. It finds 372 admissible labelings when those two edges are disjoint and 318 when they intersect. Exactly two types with the distinguished leaf are tight, with 32 and 33 minimum transversals, agreeing with [the earlier examples](ZERO.md). These checks do not prove the general inequality. The proof is written, with no independent review or Lean verification.

## Earlier partial reduction for 6/11

The [I11 leaf classification](LEAF.md) shows that under the smaller-system induction hypothesis the only connected subcubic zero-slack systems with a leaf are a single edge and the two ten-point examples. It uses a [finite obstruction and extension check](check_leaf.py). In particular a smallest violation of the [6/11 proposal](I11.md) must have slack minus one. That approach stopped at the slack-one component after a cubic deletion.

## Earlier uniform gain

The [hand proof](UNIFORM.md) gives the candidate bound

```math
h\ge\left(\frac8{15}+\frac1{43200}\right)N.
```

The key step is to forbid a ball of radius three consisting entirely of cubic points in a smallest counterexample. Three simultaneous deletions handle claws, and small local covers rule out the remaining shapes. The [local check](check_local.py) independently enumerates the neighborhood table and checks the inequalities for the deletion steps. The no-internal-triple cases and layer count incorporate the [parallel radius-three proof](https://github.com/1337isnot1337/solved-conjectures/blob/f00a030c19058839c156f4f0451b4545971dbadb/research/erdos-757-transversals/RADIUS_THREE.md). This is a lower bound only.

## Earlier claw count

The [three-point deletion proof](CLAWS.md) counts $g$ nonisolated points which either have degree at most two, or have degree three with three pairwise nonadjacent neighbors. It gives

```math
60h \ge 32N+28(N-n)+15(n-m)-25c/4+g/512.
```

This includes all the points counted in the earlier overlap argument. Thus the density can approach 8/15 only if almost every point has degree three and its six neighbors contain no independent triple. The graph joining points in a common progression would be locally claw-free at almost every point.

## Earlier packing argument

For $b$ disjoint [local configurations](PACKING.md#configuration), the argument gives

```math
60h \ge 32N + 28(N-n) + 15(n-m) - 6c + b.
```

The improvement over four times [Ouahchi's inequality](https://github.com/aminouahchiao-lab/erdos-757-8-15-Proposed-Improved-Bound) is $b-(n-m-2c)$. Thus for a sequence approaching density 8/15, even a positive density of disjoint configurations is impossible. In particular the configuration occurs around every point with a cubic, tree-like neighborhood. The key calculation tracks the cuts left by deleting **two** neighbors of a point. If the rest stays connected, both remaining neighbors would have to tolerate a new leaf. If it disconnects, compatibility of small transversals restricts how the pieces attach.

## Overlapping configurations

The [stronger estimate](OVERLAP.md) removes the separation requirement. For $g$ points satisfying its local test we get

```math
60h \ge 32N+28(N-n)+15(n-m)-25c/4+g/2048.
```

In particular, if the progression hypergraph has maximum degree three and no Berge triangles or quadrilaterals, the guaranteed density is at least $8/15+1/122880$. For general sets the unresolved case involves many short cycles.

## Attempt ledger

- A single degree-three deletion uses up the entire leading budget in Ouahchi's inequality. Merely changing the three coefficients while keeping that deletion free runs into the hypertree obstruction in [Open Problems Lab's analysis](https://github.com/kyleglsn22-spec/open-problems-lab/tree/main/explorer/erdos757/proof/six-elevenths).
- Instead give a small cost to each deletion and use local sparsity to pay the initial cost. The point of the packing term is to get this cost back with a gain.
- The minimum counterexample argument for the stronger estimate eliminates degrees above three. The uniform step treats the short-cycle configurations left by the claw estimate.

## Work toward 6/11

For the stronger sparse I11 proposal, the [leaf reduction](I11.md) leaves degrees two and three in any minimum-edge counterexample. The [matching bridge bound](BRIDGES.md) makes the perfectly matched part contribute nonnegative slack and identifies four types of small unmatched components that could still give a deficit.

[Leaf obstructions at zero slack](ZERO.md) include two different ten-point systems. The [direct count](check_zero.py) distinguishes them by the number of minimum transversals.
