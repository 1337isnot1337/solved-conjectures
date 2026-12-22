# Source and author checks for the explicit transversal bound

12 December 2026 · [Proof](PROOF.md) ·
[Geometric lemma](FINITE-ROWS.md) ·
[Issue 1019](https://github.com/1337isnot1337/solved-conjectures/issues/1019)

**Scope.** This is an effective partial result. Under the original
local condition it gives an all-r upper bound with a numerical
coefficient strictly below $1/5$. The old integer estimate can still be
stronger at small ranks. It does
not match the asymptotic lower coefficient $3/16$ or determine the
extremal function. There has been no independent review. The
stronger [linear error bound](LINEAR-ERRORS.md) is
[proved in Lean](FORMALIZATION.md).

## Sources and distinction

The problem statement is [Erdős 616](https://www.erdosproblems.com/616).
The source is P. Erdős, A. Hajnal and Zs. Tuza,
[Local constraints ensuring small representing sets](https://doi.org/10.1016/0097-3165%2891%2990074-Q),
JCTA **58** (1991), 78–84. The publisher file remained inaccessible.
See the [earlier source audit](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/GAP-AUDIT.md), including the
[theorem record](https://erdosproblems.ai/wiki/problems/extremal_graph_theory/E0616/claims/1991_09_01_erdos_hajnal_tuza).
We use the statement as recorded by the problem database and the
repository's [direct proof of the minimum-pair bound](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/NEAR-THRESHOLD-PETALS.md).
We do not rely on interpreting the rounding of the published summary.

The additional bounded search checked the title, DOI, authors, problem
number, equivalent local covering language, the problem discussion and
claims, citation records from Semantic Scholar and OpenCitations, indexed
preprints and DataCite records, the two repository branches, issue and
PR history, and problem libraries including Formal Conjectures and
Omega. The earlier [SAT certificate](https://doi.org/10.5281/zenodo.23441106)
is for rank 21. [Projective subspaces](https://doi.org/10.5281/zenodo.24765926)
give a restricted problem. A [tree recurrence](https://github.com/lefttosolve2/open-math-agents/pull/260752)
evaluates a finite search for an individual rank. It gives no
uniform estimate with this coefficient. No earlier explicit unrestricted
improvement was located in the checked material. The publisher access
limit and incomplete citation coverage preclude an exhaustive priority
claim.

The [repeated-trace argument](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/MULTIPLICITY.md) and
[maximum-escape proof](https://github.com/1337isnot1337/solved-conjectures/blob/ec74dbb02363778531f9c5e754e4df889b323fe9/research/erdos-hajnal-tuza-local-transversals/COVER.md) in this repository already obtained
an unspecified strict improvement. The present proof credits and
uses those ideas. It builds all three initial sets simultaneously from
the three lists, only needs to split the initial sets, and tests the
resulting approximate isometry at four inputs. The result is a
quantitative refinement of that earlier partial theorem.

## Checks

* The bound for repeated samples of one list includes its diagonal.
  Between lists the exterior overlap follows by Cauchy–Schwarz on
  point probabilities. No independence between points is required.
* In the second application, the edge missing one half can use
  points in the exterior of the original representatives. Testing
  against the union of the two chosen edges before taking the
  representative controls that contribution.
* The exterior $D$ in the [geometric argument](FINITE-ROWS.md) is
  chosen once. The construction allows the third coordinate to
  change freely only when the other two moves permit it. At most
  three prescribed changes are used from the initial triple for
  any selected triple, even if the choice depends on earlier ones.
* In the last quartet the ban includes **all** the actual common
  intersection of the first three edges, including points outside
  the three initial units. Changing the completing unit costs an
  error in each of the two representative estimates. The last
  span bound charges the uses of the common omitted set by the
  first three and the fourth edge separately.

Run `python3 -I -B check.py` from this directory.
The [script](check.py) checks the constants with rational
arithmetic and a remaining normalized margin greater than $69/1000$.
It tests all 60 oriented splits of the three starting rows in the
30-row modular example, then excludes a disjoint isometry on the
15 pairs of a six-set by exhaustive extension of partial assignments.
These are numerical and small-instance checks. The two written
arguments establish the uniform claim.
