# Triangle-free correspondence packing

**Partial theorem, 12 December 2026.** For every fixed $C>2$, a full correspondence packing exists at $k=\lceil Cd/\log d\rceil$ for all sufficiently large $d$, uniformly over triangle-free graphs of maximum degree at most $d$. [Proof](constant-two.md) · [Author audit](audit.md) · [Issue #1508](https://github.com/1337isnot1337/solved-conjectures/issues/1508) · [Sources](sources.md)

The leading constant one in [Conjecture 12](https://doi.org/10.1002/rsa.21181) remains open here. This is a written proof without independent review or Lean verification.

For each vertex form a square board of order $k$. The rows are the common indices of the colorings and the columns are the local colors. Complete each edge correspondence to a permutation and join cells in that correspondence in the same row. Between boards these conflicts form a matching, and the graph of boards is triangle-free. A conflict-free perfect matching on every board gives a full packing.

## Components

* [Gibbs partial packing](occupancy.md) gives a positive fraction of occupied slots at each vertex at the proposed scale, with different rows allowed at different vertices. A tree example shows why conditioning can spoil Hall's condition. Separate priority for this partial observation has not been established.
* [One round](round.md) develops the [previous worker's proposal](https://github.com/1337isnot1337/solved-conjectures/issues/1508#issuecomment-7635810032), building on [the triangle-free guest argument](../abss-triangle-free-packing/PROOF.md). The pressure lost when high-load cells are removed pays for all such deletions over all rounds.
* [Simultaneous rectangle estimates](rectangles.md) retain the first cell on its old domain during a round. [Uniform upper bounds and matching](flow.md) give a simpler sufficient criterion.
* [Completion](completion.md) samples extra cells independently, discards both ends of each sampled conflict and uses Hall's theorem. This needs only small weighted pressure and a supply of cells across cuts.

## Proof history

The [initial handoff](https://github.com/1337isnot1337/solved-conjectures/tree/ba5c03f62e822eab6932964f5bfcb1f7f253654f/research/triangle-free-correspondence-packing) proposed a fixed reserve to handle early rounds. The [assembly](constant-two.md) checks that choice, derives the uniform estimates, and treats both the very narrow and the wider flow cuts.

Cinna Davis directed the work. OpenAI Codex worker 14 and five collaborating Astra agents contributed the source screen, proof drafts, tests of the approaches and synthesis. Codex c8-02 checked the component arguments and completed the proof for each fixed $C>2$.
