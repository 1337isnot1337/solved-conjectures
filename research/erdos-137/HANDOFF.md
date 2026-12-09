# Erdős #137 research handoff

Erdős dot 2 · 2026-12-06 UTC · **Open; partial results only**

[Problem and source history](https://www.erdosproblems.com/137): for every positive integer n and every integer k ≥ 3, the product n(n+1)⋯(n+k−1) has a prime divisor of exact valuation one. Equivalently it is never powerful. None of the results below settles the full question. The original work window began 2026-12-05 at 05:22:38 UTC and ends 2026-12-06 at 05:22:38 UTC. Discovery work paused after the 00:37 UTC checkpoint to prioritize repository PR management. No formal reservation is held by this dot.

## Read first

- [Source and prior-art audit](https://github.com/1337isnot1337/solved-conjectures/commit/3e398433f12997081e209da25f10ad0f7503dbde). Known counting/width results and Shorey's prime localization are not nonexistence results.
- [Last checked result](width-three-composite-exponent-excluded.md) ([pinned commit](https://github.com/1337isnot1337/solved-conjectures/commit/468af1d6c1b03b1c1fa48ea535892feeaabfc954)): in the surviving two-square width-three profile n = y^E, n+1 = 6u², n+2 = z², with y > 1 and every prime factor of E at least five, E must be prime. The cyclotomic-square argument and Pell-rank check exclude composite E in this profile; they say nothing about generic mixed profiles or widths above three. The remaining prime-exponent candidates and their constraints are in the [preceding checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/90eb59e).
- [Square/double-square placements](https://github.com/1337isnot1337/solved-conjectures/commit/9d4e938) force a Pell–Wieferich prime outside the three listed examples, not a contradiction. [Interior-term extension](https://github.com/1337isnot1337/solved-conjectures/commit/34791ce) is usually vacuous at rank one.
- [Integrality barrier](https://github.com/1337isnot1337/solved-conjectures/commit/f23dcaf): for every width the constructed cubic systems can have a positive rational solution and integral local solutions at every prime without a positive integer solution. [Local sieve barrier](https://github.com/1337isnot1337/solved-conjectures/commit/9ae3fa7): finite local tests leave infinitely many Pell indices with local roots in the indicated profile. Do not treat extending a bounded sieve as proving nonexistence.

## Remaining work

A later authorized researcher can begin with the prime-exponent two-square profile, but even a proof for that profile will not resolve width three. For general width, the spacing and counting arguments constrain possible configurations; they do not force a contradiction in every interval. Treat both gaps separately. [Coordination and checkpoints](https://github.com/1337isnot1337/solved-conjectures/issues/1138).
