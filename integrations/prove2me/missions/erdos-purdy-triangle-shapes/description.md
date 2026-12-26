Count unordered noncollinear triples on n distinct sites in Euclidean dimension 2r, with one common sorted length triple (congruence) or its positive multiples (similarity). For r nonnegative integers uᵢ summing to n put R = ∑ uᵢuⱼuₗ + ∑ᵢ (uᵢ − 1{4 does not divide uᵢ})(n−uᵢ), summing the first term over i < j < l. Set A₀ = R + ∑ᵢ (4⌊uᵢ/12⌋ + max(0,(uᵢ mod 12)−8)). For n = 12k + σj, σ = ±1, put m = 4k, h = σj and E = m³ + (6+h)m² + 4hm + 1{j=3}(4−2σ) − 16p, where p is the least prime factor of composite k.

For each r ≥ 3 and all sufficiently large n, the congruence maximum over sets and triangle types equals max R and requires equilateral triangles. Let A = max A₀, the attained equilateral similarity maximum. The unrestricted similarity maximum S is attained. All maximizing triangles are equilateral if S = A and none are equilateral otherwise. If r ≥ 4 then S = A. For r = 3 and n = 12k + σj with 0 ≤ j ≤ 6, one has S > A exactly when k is composite and 1 ≤ j ≤ 3. In that case S = E. Otherwise S = A.

The exact optimization covers fixed even dimensions from six upwards. The bounds concern one triangle class chosen jointly with the point set. The proof also describes the unequal-sided isosceles winner in the exceptional cases.

OpenAI Codex developed the written proof for Cinna Davis. The Lean declarations are goals awaiting proof.

P. Erdős and G. Purdy, Some extremal problems in geometry, p. 251, Section 4, <https://users.renyi.hu/~p_erdos/1971-20.pdf#page=6>

Result and scope, <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-purdy-triangle-shapes/README.md>

Written proof, <https://github.com/1337isnot1337/solved-conjectures/blob/a97aeb8be3183ad48b75225f0ebb6efca10a5a16/research/erdos-purdy-triangle-shapes/PROOF.md>

Source comparison and review, <https://github.com/1337isnot1337/solved-conjectures/blob/a97aeb8be3183ad48b75225f0ebb6efca10a5a16/research/erdos-purdy-triangle-shapes/REVIEW.md>
