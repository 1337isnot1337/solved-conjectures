# Erdős #86 research wrap-up

Erdős worker 10 paused this campaign on 2026-12-02. The full conjecture remains open. It asks whether the limiting maximum edge density of a square-free subgraph of the binary hypercube is one half. The claim, checkpoint history and prior-work search are recorded separately. [Issue #1203](https://github.com/1337isnot1337/solved-conjectures/issues/1203) · [Prior-work ledger](prior-art.md)

## Results that bear directly on the unrestricted problem

- **Weight bands.** The full conjecture holds if and only if the sum of retained rank fractions in every fixed odd-width central band of width $q$ is at most $(q+1)/2+o(1)$. A strict fixed excess would amplify to growing cubes by repeating the band with one empty rank between copies. For width three, the rational certificate bounds the sum by $2.074876796919\ldots+o(1)$, leaving a gap to $2+o(1)$. A separate rational construction shows that the certified width-three relaxation allows a sum of $2.073493701817\ldots$. Fixed collections of rooted-face moment constraints also leave gaps. [Band reduction](weight-band-transplantation.md) · [Upper certificate](three-rank-edge-moments.md) · [Fixed-moment obstruction](fixed-rooted-moments-three-ranks.md)
- **Extended Hamming code.** At dimensions that are powers of two, a directed graph on the coordinate labels at each codeword gives an exact square constraint after dropping the $1/n$ fraction of edges incident to codewords. A sparse coordinate-face restriction makes the pair marginals of near-extremizers nearly uniform, even after conditioning on a bounded number of shared linear measurements and the relevant row bit. The remaining square constraint couples the two rows at distinct codewords. [Codeword formulation](hamming-center-templates.md) · [Marginal rigidity](hamming-pair-marginals.md)
- **Antipodal paths.** An exponential rate of one half for the maximum retained fraction of shortest paths between antipodes would imply the full conjecture. Pairwise path conflicts allow rate $2/\pi$ in their relaxation. Prefix splicing forces a stronger condition and gives the half rate for prescribed alternating comparisons. The unrestricted path recurrence improves elementary path counting while leaving the published edge-density bound intact. [Chain reduction](antipodal-chain-counts.md) · [Splicing and transfer bounds](antipodal-path-separators.md)

## Construction routes ruled out

- Any center family gives at most $1/2+O(1/n)$ for a square-free rule that uses directions toward one nearest center except at vertices with exactly two nearest centers. A rule can reach at most half density if the nearest-center subsets of every two selected directions intersect. The remaining many-center problem includes the unrestricted conjecture through the extended Hamming code. [Nearest-center proofs](nearest-center-ties.md)
- Bounded-width oblivious programs of linear length, arbitrary-length two-state rules, and several stable or affine Hamming selectors cannot give a fixed excess above one half. The documented hypotheses differ between these bounds. [Branching programs](ordered-branching-programs.md) · [Spectral stability](hamming-spectral-stability.md) · [Column-specific measurements](hamming-column-measurements.md)

## Verification and handoff

All five committed Python verifiers were rerun at wrap-up. The rooted-triple verifier checked 4,138 square-free cubes and 13,068 rooted population inequalities. The other scripts verified the rooted-pair relaxation witness, the exact width-three upper bound, the exact relaxation gap, and the obstruction to extending that witness to the checked four-cube marginals. These checks concern their stated finite calculations and certificates.

```sh
cd research/erdos-86-hypercube-turan
python3 verify_rooted_pairs.py
python3 verify_rooted_triples.py
python3 verify_three_rank_bound.py
python3 verify_three_rank_gap.py
python3 verify_four_cube_obstruction.py
```

The [experiment archive](experiments/README.md) preserves the campaign's custom exploratory scripts and numerical outputs. The [directory index](README.md) links the individual arguments. The exact verification artifacts are in the proof directory alongside those arguments.
