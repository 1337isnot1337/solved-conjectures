# A packing bound for positive clause certificates in Levine’s game

Research note, 12 December 2026. [Issue 1452](https://github.com/1337isnot1337/solved-conjectures/issues/1452) · [Source and related work](SOURCES.md).

Let $`t`$ players have independent finite stacks of fair hats. Write black as one. Fix a conjunction $`F`$ of positive clauses, each asking for at least one black hat among a specified set containing at most one hat per player. For each player $`i`$, let $`R_i`$ consist of the positions in that player's stack that occur in a clause whose other hats are all white. This set is determined entirely by the other stacks.

Consider the event $`W`$ that $`F`$ holds and every $`R_i`$ is nonempty. On this event the players can all succeed by each choosing any position in their own set, with an arbitrary fallback when the set is empty. The uniform probability of $`W`$ is at most $`1/(t+1)`$.

**Proof.** For each $`i`$, send a configuration in $`W`$ to the configuration obtained by turning all hats of $`R_i`$ white. They were all black because $`F`$ held. The image violates $`F`$. The map is injective because the other stacks still determine $`R_i`$, and restoring all those hats to black recovers the input.

Suppose a configuration $`y`$ were in the images for two different players $`i`$ and $`j`$. Its preimage for $`j`$ is obtained by turning some white hats in stack $`j`$ black. At this preimage, the set for $`i`$ is a subset of $`R_i(y)`$, since making other hats black can only remove requirements. The whole set $`R_i(y)`$ is white in stack $`i`$, which the restoration for $`j`$ leaves unchanged. This contradicts the requirement that the preimage satisfy $`F`$ with a nonempty set for $`i`$. Thus the $`t`$ images and $`W`$ are pairwise disjoint and have equal size, proving the bound.

This bounds only the specified certificate event. The same strategies may win elsewhere. The unrestricted many-player question in [AFKK, Conjecture 1.1](https://arxiv.org/pdf/2208.06858v2#page=1) remains open here. No priority claim, independent review or formal verification is made.
