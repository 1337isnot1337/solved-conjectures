For a natural number h, let mₕ be the product of the first h primes, with the empty product equal to 1. Given natural numbers m and n, a representation is a nonempty finite strictly increasing list of positive integers summing to n. Each entry divides every later entry and the last entry divides m. Write R(m) for the number of integers n in [1,m] with at least one such representation. A singleton is allowed. An integer represented by several different chains is counted once.

As h tends to infinity through the natural numbers, the ratio of the hth root of R(mₕ) to h/(e log 2) tends to 1. Here log is the natural logarithm.

This strengthens the power bound by determining the leading constant after taking hth roots. It counts all admissible chain lengths. The written proof also treats the separate count that restricts to maximum length.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and J. H. Loxton, Some problems in partitio numerorum, J. Austral. Math. Soc. Ser. A 27 (1979), end of Section 2, p. 323, <https://www.renyi.hu/~p_erdos/1979-19.pdf#page=5>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-loxton-chain-sums/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/59d55d01cd8dad11f527fa1e1f10e3793e05fdad/research/erdos-loxton-chain-sums/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/59d55d01cd8dad11f527fa1e1f10e3793e05fdad/research/erdos-loxton-chain-sums/REVIEW.md>
