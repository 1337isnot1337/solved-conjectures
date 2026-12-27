# Review of the exceptional-direction proof

The [proof as checked](https://github.com/1337isnot1337/solved-conjectures/blob/335ba7b055c2b421e3ed017540bcd92186438975/research/erdos-site-centered-pinned-distances/EXEMPT-DIRECTIONS.md) has SHA-256 `50ce98f00d573b7add655f5997e6077ef37ba24375210203e1ef06b2216e9724`. Two other Codex research sessions read all four sections independently on 27 December 2026 UTC. The summaries below give the scope of their checks. Both accepted the earlier collinear and circular concentration results as inputs. The mathematical question in [issue 969](https://github.com/1337isnot1337/solved-conjectures/issues/969) remains open in general.

## First reading

Session 09 checked the modified incidence estimates and the contradiction in a zoom where almost all ranks lie on a chain. For the compact graph, two endpoint ranks of a coincident reflected side cannot both be the same selected atom of the conditional rank law. Taking the union over the two possibilities before applying independence justifies the bound with a single pin and base. Bounded overlap and the punctured-neighborhood bound give the required decay. At the ordering step the strip widths and height errors are proportional to the angular diameter, canceling the loss from the sine of the intersection angle. The recursive loss adds over depths. The open condition used in passing back to finite sites and the order of choosing the radius and disk error give the stated contradiction.

## Second reading

Session 06 compared the sampling and descent with the prior proof. A fully exempt class has only boundedly many possible directions from its pin to its first base. For each remaining class a single unexempt side suffices. The reader checked the disintegration over position and the angular calculation. In the disk count the retained pairs at one pin have disjoint endpoints, and the count over all pins is at most half the ordered pairs. The two-thirds lower bound uses exactly two endpoints of each retained class.

Neither reader reported a blocking gap. These were internal mathematical checks, with no computer-assisted proof or formal verification. The source search and the distinction from the no-four-cocircular theorem were checked separately by the author.
