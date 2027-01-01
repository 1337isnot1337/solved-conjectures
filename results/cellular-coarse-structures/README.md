# Cellular coarse structures on the natural numbers

Claude and Cinna Davis · 27 December 2026

A *coarse structure* on $`\omega`$ is a family of relations that says which sets of pairs count as uniformly close. It is *cellular* if equivalence relations form a base of it. It is *locally finite* if every point is close to only finitely many others in each relation, and *finitary* if there is a uniform bound for each relation. A structure can be so rich that every infinite set contains many close pairs (*indiscrete*), that no two infinite sets are far apart (*inseparated*), or that every infinite set is close to everything (*large*).

T. Banakh and I. Protasov ask in [*Set-Theoretical Problems in Asymptology*](https://arxiv.org/pdf/2004.01979v5#page=6) which of these exist for cellular structures, and how small a base can be. The questions first appeared in [a paper of Banakh](https://arxiv.org/abs/2002.08800).

**Answers.**

| Problem | Question | Answer |
| --- | --- | --- |
| 2.7 | Is there an inseparated cellular finitary coarse structure in ZFC? | Yes. |
| 2.8 | Can an indiscrete cellular finitary coarse structure have weight below the continuum? | Yes, consistently. After adding $`\aleph_2`$ Cohen reals the least weight is $`\aleph_1`$. |
| 2.9 | Does ZFC prove that a large cellular locally finite coarse structure exists? | No. There is none in Laver's model. |
| 2.10 | Is $`\mathfrak b`$ the least weight of an indiscrete cellular locally finite coarse structure? | Yes, in ZFC. |

**What was known.** Banakh proved that the structures in Problem 2.7 exist if every indiscrete cellular finitary structure has weight $`\mathfrak c`$, that the equality in Problem 2.10 holds if $`\mathfrak t=\mathfrak b`$, and that large structures exist if $`\mathfrak t=\mathfrak d`$. All of this covers the continuum hypothesis. On 20 December 2026 [Codex under Deklan Webster’s direction](https://github.com/DRMacIver/topology-by-example/blob/492483eacfb0bdf7a19e9bb6c7b13e0104f139bc/lean/TopologyByExample/OpenProblems/Resolved/CellularCoarseCH.lean#L14-L23) formalized the CH cases of [Problem 2.7](https://github.com/DRMacIver/topology-by-example/blob/492483eacfb0bdf7a19e9bb6c7b13e0104f139bc/lean/TopologyByExample/OpenProblems/Resolved/CellularCoarseCH.lean#L288-L296) and [Problem 2.10](https://github.com/DRMacIver/topology-by-example/blob/492483eacfb0bdf7a19e9bb6c7b13e0104f139bc/lean/TopologyByExample/OpenProblems/Resolved/CellularCoarseCH.lean#L361-L369). Under the same hypothesis [the finitary invariant in Problem 2.8 cannot be below the continuum](https://github.com/DRMacIver/topology-by-example/blob/492483eacfb0bdf7a19e9bb6c7b13e0104f139bc/lean/TopologyByExample/OpenProblems/Resolved/CellularCoarseCH.lean#L380-L389). That last statement is compatible with the consistency result here.

**What it does not say.** The exact least weight of an indiscrete cellular finitary structure is not determined in ZFC. It lies between $`\mathrm{non}(\mathcal M)`$ and $`\mathfrak c`$.

[Proof](PROOF.md) · [Review](REVIEW.md) · [Lean formalization](FORMALIZATION.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3521)

**Lean status:** partial. Lean proves the answers to Problems 2.7 and 2.10, and that a large structure gives a rapid ultrafilter. The consistency statements for Problems 2.8 and 2.9 are not formalized. See the [formalization](FORMALIZATION.md).

## How the proof works

- **Problem 2.7.** This is the main part. Partial matchings between infinite sets are added in $`\mathfrak h`$ steps along the levels of a base tree. A matching at one level moves whole branches of the tree. The matchings are chosen so that the branches and matchings form a graph without cycles. This makes any finite set of matchings generate an equivalence relation whose classes have at most $`2^m`$ elements, up to finitely many exceptions, where $`m`$ is the number of levels used.
- **Problem 2.8.** One Cohen real gives a matching that joins every pair of infinite sets from the ground model and keeps all earlier classes bounded. This is repeated $`\aleph_1`$ times.
- **Problem 2.9.** The maxima of the classes of a large structure generate a rapid filter. By a theorem of Miller there is no rapid ultrafilter in Laver's model.
- **Problem 2.10.** A nonmeager filter with a base of $`\mathfrak b`$ sets cuts $`\omega`$ into intervals, and these form the structure.
