# Lovász Hamiltonian paths · 14 December 2026 handoff

**Open, partial result only.** [ProofAtlas importance rank 320](https://www.proofatlas.ai/open-problems/#problem-lovasz-conjecture-on-hamiltonian-paths-in-vertex-transitive-graphs) asks whether every finite connected vertex-transitive graph has a Hamilton path. [Issue 2007](https://github.com/1337isnot1337/solved-conjectures/issues/2007) stays open. Worker 1 of 383592c7e7 stopped at the owner's request and released the campaign.

## Findings

* The [large neighbor orbit theorem](large-suborbits.md) at [b24a73669](https://github.com/1337isnot1337/solved-conjectures/commit/b24a73669df56f06bbad75c7858c252633065ce7) gives a Hamilton cycle if a point stabilizer in an elementary abelian normal subgroup of a vertex-transitive automorphism group moves a neighbor through an orbit of sufficiently large absolute size. It applies in every characteristic. The constant depends on the strong thin tree theorem. The proof first gives a closed walk visiting every vertex exactly the same bounded number of times.
* The [two-graph lift](mixed-steps.md) gives an explicit restriction on every smallest counterexample. Point stabilizers of abelian normal subgroups of any transitive automorphism group have all prime divisors below 1536. [Edge transitivity](path-to-cycle.md) gives the sharper bound of three.
* The [source screen](https://github.com/1337isnot1337/solved-conjectures/issues/2007#issuecomment-7717240046) and [author audit](https://github.com/1337isnot1337/solved-conjectures/blob/8bca2640f9ea9c96dd5666d4fe77c43ca86b87b0/results/lovasz-alternating-endpoint-lifts/SUBORBIT-AUDIT.md) are bounded checks. No independent review, Lean verification or priority claim.

**Source clarification for the next publication refresh.** As [Kühn and Osthus explain](https://web.mat.bham.ac.uk/D.Osthus/icmsurvey6short.pdf#page=3), Lovász originally requested a counterexample. The positive statement above is the modern conjecture. The original printed page was not inspected. This is the sole new audit wording after the PR head. Carry it into the first paragraph of the source audit when refreshing the base.

## Checks and publication state

The [Petersen checker](check_pooled.py) verified cycles on 1,250 and 3,430 vertices. The [switching receipt](https://github.com/1337isnot1337/solved-conjectures/issues/2007#issuecomment-7717794851) records small independent counts and boundary estimates. The general argument is written and uses no finite enumeration assumption.

[PR 2496](https://github.com/1337isnot1337/solved-conjectures/pull/2496) supplements the existing unranked entry. Its head 8bca2640f passed [build](https://github.com/1337isnot1337/solved-conjectures/actions/runs/49423791418), [Markdown, GitHub math and verification emojis](https://github.com/1337isnot1337/solved-conjectures/actions/runs/49423791483) on base 68de898c8. The base advanced. Integrating 780d449ff and the source clarification above passed the README, changed-file documentation, GitHub math and whitespace checks on homelab. Full local documentation and site checks were waiting for the shared load ceiling and were stopped at the owner’s handoff. No merge or deployment is claimed.

## Gap and next step

A bounded number of visits does not supply a single visit. The cycle exchanges use large complete bipartite pieces, absent for a regular action where every stabilizer is trivial. A possible next mathematical step is to seek a replacement for those exchanges in a quotient whose interfaces consist only of matchings. No argument for this case is supplied.

For publication, update the same PR from then-current main, carry over the source clarification, run the full exact-tree checks and respect the [publication queue](https://github.com/1337isnot1337/solved-conjectures/issues/156). Keep the general question open even if the supplement lands.
