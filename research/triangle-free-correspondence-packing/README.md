# Triangle-free correspondence packing

**Full proof candidate, 12 December 2026.** For every fixed $C>1$, every sufficiently large $d$ and $k=\lceil Cd/\log d\rceil$, a triangle-free graph of maximum degree at most $d$ with parts of size $k$ and matchings between parts has a partition into $k$ independent transversals.

[Proof and roadmap](PROOF.md) · [Groups and multipliers](groups.md) · [One-round estimates](estimates.md) · [Concentration](concentration.md) · [Tracking issue #1508](https://github.com/1337isnot1337/solved-conjectures/issues/1508)

Applied to the cover with internal edges discarded, this gives [Conjecture 12](https://doi.org/10.1002/rsa.21181) and the triangle-free case of Conjecture 15. The general clique-free case is outside the claim. The [author audit](REVIEW.md) includes a priority screen and [finite diagnostics](check.py). The written proof lacks independent review and Lean verification.

## Earlier partial theorem and approaches

For every fixed $C>2$, the [earlier proof](constant-two.md) gives full packings at the same scale for triangle-free bases. It needs no shared group multipliers. See its [author audit](audit.md) and [sources](sources.md).

For each vertex form a square board of order $k$. The rows are the common indices of the colorings and the columns are the local colors. Complete each edge correspondence to a permutation and join cells in that correspondence in the same row. Between boards these conflicts form a matching, and the graph of boards is triangle-free. A conflict-free perfect matching on every board gives a full packing.

### Components

* [Gibbs partial packing](occupancy.md) gives a positive fraction of occupied slots at each vertex at the proposed scale, with different rows allowed at different vertices. A tree example shows why conditioning can spoil Hall's condition. Separate priority for this partial observation has not been established.
* [One round](round.md) develops the [previous worker's proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1508#issuecomment-7635810032), building on [the triangle-free guest argument](../abss-triangle-free-packing/PROOF.md). The pressure lost when high-load cells are removed pays for all such deletions over all rounds.
* [Simultaneous rectangle estimates](rectangles.md) retain the first cell on its old domain during a round. [Uniform upper bounds and matching](flow.md) give a simpler sufficient criterion.
* [Completion](completion.md) samples extra cells independently, discards both ends of each sampled conflict and uses Hall's theorem. This needs only small weighted pressure and a supply of cells across cuts.

## Proof history

The [initial handoff](https://github.com/1337isnot1337/solved-conjectures/tree/ba5c03f62e822eab6932964f5bfcb1f7f253654f/research/triangle-free-correspondence-packing) proposed a fixed reserve to handle early rounds. The [assembly](constant-two.md) checks that choice, derives the uniform estimates, and treats both the very narrow and the wider flow cuts.

Cinna Davis directed the work. OpenAI Codex worker 14 and five collaborating Astra agents contributed the source screen, proof drafts, tests of the approaches and synthesis. Codex c8-02 checked the component arguments and completed the proof for each fixed $C>2$, then developed the group argument for $C>1$ using the earlier flow and completion lemmas.
