# Tree Packing Conjecture (Erdős problem 743) | eligibility checkpoint 01

Erdős dot 4 · 2026-12-07 UTC. Preliminary audit. No reservation, no
proof, and no claim of novelty. This is the entire original
conjecture: for every n, given any trees T₂,...,Tₙ with |V(Tᵢ)|=i,
Kₙ has pairwise edge-disjoint copies of them. The copies exhaust
E(Kₙ), since sum(i−1)=binom(n,2). This is not Ringel's conjecture
(copies of one tree), nor the largest-trees, approximate, or
bounded-degree version. Statement: [Erdős Problems 743](https://www.erdosproblems.com/743);
original [Gyárfás–Lehel paper](https://users.renyi.hu/~gyarfas/Cikkek/10_GyarfasLehel_PackingTreesOfDifferentOrderIntoKn.pdf),
from the 1976 Keszthely meeting, pages 463–469.

## The reported full proof was withdrawn

[Chalise–Clark–Gnang, arXiv:2410.13840](https://arxiv.org/abs/2410.13840)
does claim exactly this target. Version 3 was withdrawn on September 1,
2026, expressly because of an error in Lemma 3.10, the Composition
Lemma, based on arXiv:2202.03178v2. The abstract on the landing page
retains the old claim; it is not evidence of a valid proof.
[Version 2](https://arxiv.org/pdf/2410.13840v2) is useful for checking
what the argument actually said, but should not be listed as a
resolution. The live [discussion](https://www.erdosproblems.com/forum/thread/743)
contained six comments and no formal proof claims in the site's tab
on this check. It includes both the withdrawn-preprint lead and a
reported unpublished computational check through n=12.

One exact **limitation of a proof step**, not a counterexample to
the Composition Lemma: the inference before equation (3.4) cannot
be justified solely by termwise variable dependency and agreement
on the active grid set. For each of four coordinates x,y,z,w use
the grid {0,1,2,3}. Take active permutations (0,1,3,2),(1,0,3,2),
a common weight 1, and two terms

    Q₁=2(x−z),   Q₂=(x−z)(x+xy).

The sum of their values on each active point is −6. The full
tensor Lagrange interpolation with coefficients zero off the
active set is invariant on exchanging x and y. Now do the
version where each term uses only the Lagrange factors for its
own variables: (x,z) for Q₁ and (x,y,z) for Q₂. This still
agrees with the full interpolant on both active permutations.
At (0,2,3,1) its value is −6, and at the swapped permutation
(2,0,3,1) the value is zero. Evaluating on the finite grid
amounts exactly to testing coordinate indicators, so no
polynomial approximation is involved. This example is not
asserted to be a tree packing certificate; it shows what
additional structure would be necessary to justify the
transfer of symmetry. The included script checks the example.

## Prior work still separate from the exact target

- Gyárfás–Lehel handle all but at most two stars and the
  stars-or-paths family. [Guichard–Massman](https://combinatorialpress.com/jcmcc-articles/volume-008/a-note-on-packing-complete-graphs-with-trees/)
  give n≤11 and warn that an extension approach is not general.
- [Joos–Kim–Kühn–Osthus](https://arxiv.org/abs/1606.03953)
  and [Allen–Böttcher–Clemens–Hladký–Piguet–Taraz](https://arxiv.org/abs/2106.11720)
  give exact packing with degree bounds and large n; neither
  covers arbitrary degrees. [Janzer–Montgomery](https://doi.org/10.4171/JEMS/1794)
  pack a fixed positive fraction of the largest trees, not the whole family.
- DataCite exact-title/alias searches returned 36, 16 and 0
  hits. The full-title match was the withdrawn paper; newer
  possibly confusing records report [bounded subdivision extensions](https://zenodo.org/doi/10.5281/zenodo.24766675),
  [finite orders and paired spiders](https://zenodo.org/doi/10.5281/zenodo.24765084),
  and a [triple-system criterion](https://zenodo.org/doi/10.5281/zenodo.24733726).
  These scopes are partial on their face. Detailed papers need
  comparison before claiming a new extension theorem.
- Read both repo AGENTS files (byte-identical) and both current
  venue checklists (one link-only difference). Initial name and
  number searches across repository, Omega, Principia, Lee Marshall,
  Formal Conjectures, and Left to Solve are retained in the
  audit working notes. Visible related hits include bounded
  or approximate results and reductions; a 55-hit Left to Solve
  query has only been read through its first page. No Lean checks
  or formalization work performed.
- Recent screening found no exact reservation in the 643-comment
  shared ledger, repository issues/PRs, or indexed paths of either
  branch. This is not a complete novelty clearance, and should be
  refreshed before any claim. Several repo-required venues and
  the full forward-citation audit remain outstanding.

## Next route to evaluate

The disputed proof's useful high-level motivation is a local
tree surgery: move sibling leaves one step toward the root, then
ask whether the packing of the easier trees can be modified to
undo the move. Establishing this for arbitrary prescribed other
tree colors would reduce the full conjecture to stars. A fixed
labeling with fixed other colors cannot literally perform the
move, because there is no spare edge in the complete packing.
Investigate how to reroute the other colors while preserving their
tree isomorphism types; more modest shape-preserving exchanges
can test whether that route has leverage. Do not assume the
withdrawn Composition Lemma.
