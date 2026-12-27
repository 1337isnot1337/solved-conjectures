Count unordered triples of distinct noncollinear points having at least two equal side lengths. An equilateral triangle counts once. Define C(c) = c⌊(c−1)/2⌋, subtracting ⌊2c/3⌋ when c is 3 modulo 6. Put L(c) = binom(c,3) − C(c) and δ(c) = 1 if c is 2 modulo 6 and 0 otherwise. Exactness means both a universal upper bound and attainment.

Fix an integer p ≥ 2. For all sufficiently large n the exact maximum in each of dimensions 2p and 2p+1 equals binom(n,3) minus a minimum loss. Minimize over nonnegative integers c₁,…,cₚ and, in odd dimension, m. In dimension 2p require 1 + ∑ cᵢ = n and minimize ∑ (L(cᵢ) + δ(cᵢ)). In dimension 2p+1 require m + ∑ cᵢ = n and minimize ∑ L(cᵢ) + binom(m,3) + (∑ cᵢ)(binom(m,2) − m − ⌊m/2⌋).

The two dimensions share a threshold depending on p. Their minimizers can differ. This is the value theorem for ordinary triangles, excluding triples with a midpoint on the segment between the others.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős, 1957, p. 89, and the spatial question of Erdős and Purdy (1971), <https://users.renyi.hu/~p_erdos/1957-03.pdf#page=5>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-isosceles-triangles/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/7f874aafcb29fbf3b654d1ceb7bc05c207cf4768/research/erdos-purdy-isosceles-triangles/DIMENSIONS.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/7f874aafcb29fbf3b654d1ceb7bc05c207cf4768/research/erdos-purdy-isosceles-triangles/REVIEW.md>

Erdős and Purdy restated the question in 1971, Section 4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>. Their spatial construction appears at <https://users.renyi.hu/~p_erdos/1975-40.pdf#page=5>.
