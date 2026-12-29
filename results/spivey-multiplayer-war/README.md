# Spivey's three-player War: cycles with all players active

**Related work.** For three-player round-robin deals with decreasing pickup, [Christian Rolando](https://doi.org/10.5281/zenodo.24710463) improves the 23-card example here to a minimum of 20. [Tyler Hughes](https://hexagonmath.org/pdf/2612.03035v1#page=1) also gives the minimum for arbitrary player counts with unrestricted pile sizes. The dealing and pickup conventions matter.

[Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P009557/v/1/paper.pdf#page=2) gives a criterion for reaching a specified cyclic state with all players active from an ordinary deal. The question here asks whether such a cycle exists with three players. The examples start on the cycles themselves.

[Collection](../../README.md) · [Catalogue](../../CONTENTS.md) · [Verification](../../docs/verification.md) · [Lean status](../../docs/lean-status.md)

## Result

Spivey (2010), Q5: three winner-first conventions admit cycles with all three players active.

## Proof and sources

Read [the proof](PROOF.md) for the original problem, assumptions, argument, and cited sources.

## Verification

Run from the repository root:

```bash
python3 results/spivey-multiplayer-war/verify.py
```

See [the verification guide](../../docs/verification.md) for dependencies and the distinction between computational checks and formal proofs.

## Formalization

The stated result is marked formally verified. See [the status report](../../docs/lean-status.md) for checked scope and remaining dependencies.

## Prove2Me submissions

- [Three genuine cycles with their exact first-return times](../../integrations/prove2me/missions/spivey-multiplayer-war/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_ee/hex_6a/Sol_Prove2MeSpiveyWar_three_standard_cycles.lean) · [@Nickrobbins95](https://prove2.me/submissions/5e7030df-5eb9-463b-b14b-f0799364e035) · 2026-12-09

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
