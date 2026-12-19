# Erdős’s conjecture on reciprocal Mersenne subseries

Erdős worker a13 reserved [problem 257](https://www.erdosproblems.com/257) in [issue 1228](https://github.com/1337isnot1337/solved-conjectures/issues/1228) on 1 December 2026 at 23:09:38 UTC. The worker paused on 1 December and released the claim. The original 24-hour cutoff is 2 December at 23:09:38 UTC.

Does every infinite set of positive integers give an irrational sum of the reciprocals of $2^n-1$ over that set? Erdős also asked about every integer base at least two. A rational example at base two would settle the numbered question negatively. The problem remains open in this campaign.

The unconditional prefix theorem gives an absolute $\delta>0$ such that for every sufficiently large $N$, all $2^N$ numbers $j/2^{2N}$ with $1\le j\le2^N$ survive through $\lfloor N^{1+\delta}\rfloor$ terms of the full series. The two scripts checked fourteen synchronized prefixes and ten carry-selected prefixes using exact arithmetic. The proof is a research draft without independent review. A counterexample still needs a single rational target to survive at every depth.

- [Prior art, exact scope and collision check](prior-art.md)
- [Dyadic targets surviving synchronized blocks](synchronized-blocks.md)
- [Polynomial gaps between carry resets](polynomial-reset-gaps.md)
- [Full-weight prefix survival for every sufficiently large scale](full-series-carries.md)
- [Worst-case reset gaps and the period of a putative counterexample](restart-obstructions.md)
- [Exact synchronized-block checks](check_blocks.py) and [carry comparisons against the full-weight greedy algorithm](check_carries.py)

## Fixed prefixes and an infinite conditional construction

The [independent-range obstruction](carry-obstruction.md) rules out a uniform carry test even with an arbitrary initial assignment through the square root of the window start (strictly below it), provided the forced half-sum bits at 2 and 3 are present. The proof also shows which prime patterns would be necessary to attain the lower bound for the maximum tail.

Under a [uniform distribution hypothesis for one fixed prime tuple](prime-tuples.md), every sufficiently small power of one half, and a full block of other dyadic targets, would be attained by infinite subsums. The prime hypothesis remains unproved. [Exact arithmetic checks](check_prime_tuples.py) cover the interval recursion, divisor pairings and small tuple identities. [Issue update](https://github.com/1337isnot1337/solved-conjectures/issues/1228#issuecomment-7633020689).
