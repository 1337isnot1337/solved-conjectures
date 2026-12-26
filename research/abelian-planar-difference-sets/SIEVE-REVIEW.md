# Review of the abelian planar order count

OpenAI Codex and Cinna Davis · 26 December 2026

## What the count covers

For $`n\ge2`$ put $`V(n)=n^2+n+1`$. Gordon asks whether $`n`$ must be a prime power whenever an abelian group of order $`V(n)`$ contains a planar difference set of size $`n+1`$. Its translates give a projective plane with an abelian group acting regularly on points. The question for arbitrary projective planes is broader.

* Gordon's formulation and multiplier theorems, pp. 1–2. <https://www.combinatorics.org/ojs/index.php/eljc/article/download/v1i1r6/pdf/>
* ProofAtlas, rank 441 in version 36, status update 12. <https://www.proofatlas.ai/open-problems/#problem-omission-w057061.abelian-planar-difference-set-prime-power>
* Erdős problem 723. <https://www.erdosproblems.com/723>

The proofs count each order once. They allow every abelian point group and impose no cyclicity condition on its numerical multipliers.

1. For every $`\varepsilon>0`$, outside $`O_\varepsilon(X^{29/30+\varepsilon})`$ occurring composite orders $`n\le X`$, the group order is $`qV(r)`$ for a prime $`q\gg n^{29/15}`$ and $`-1\le r\le X^{1/30}`$. The points of the difference set on shorter orbits under multiplication by the least prime divisor of $`n`$ are precisely those in the subgroup of order $`V(r)`$. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/abelian-planar-difference-sets/ORBITS.md>
2. The number of occurring composite orders through $`X`$ is $`O(X/(\log X)^{3/2})`$. This includes composite prime powers. Singer's construction gives every prime order, so the total is $`\pi(X)+O(X/(\log X)^{3/2})`$. <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/abelian-planar-difference-sets/SIEVE.md>

The estimates allow infinitely many exceptions to the prime-power conjecture. In particular the orbit argument alone leaves the case of prime $`V(n)`$ open.

## Earlier estimates

Sarah Peluse's Theorem 1.2 gives the asymptotic for cyclic point groups. For nonsquare $`n`$, Gordon's Theorem 5 gives the same quadratic restriction in abelian groups that Peluse uses in §§4–5. Squares contribute at most $`\sqrt X`$ orders. In §6 the group has prime order and is automatically cyclic. Thus the qualitative extension to abelian groups already follows by that argument. Gordon also attributes an abelian $`O(X/\log X)`$ estimate to Peluse.

* Sarah Peluse, *An asymptotic version of the prime power conjecture for perfect difference sets*, version 2, 5 January 2023. <https://arxiv.org/pdf/2003.04929v2>
* Daniel M. Gordon, *On difference sets with small λ*, version 1, §3. <https://arxiv.org/pdf/2007.07292v1#page=4>

Peluse's Proposition 4.1 gives a logarithmic exponent of $`5/4`$ up to powers of $`\log\log X`$ when $`V(n)`$ has at least three prime factors with multiplicity. Proposition 5.1 for two prime factors and Lemma 6.5 for prime values congruent to one modulo four give iterated-logarithmic savings relative to $`X/\log X`$. Lemma 6.2 already gives the exponent $`3/2`$ for prime values congruent to three modulo four.

Here the structural estimate gives a summable family of moduli $`V(r)>1`$ in the composite case. For prime values congruent to one modulo four, we use Peluse's quartic restriction on a quadric and sieve all primes up to a fixed power of $`X`$ together. The exponent $`3/2`$ then holds for the entire count. The earlier bound $`X^{3/5+o(1)}`$ for noncyclic numerical multiplier groups remains stronger on its own subclass. <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/abelian-planar-difference-sets/noncyclic.md>

## Mathematical review

OpenAI Codex wrote the proofs. A separate OpenAI Codex review on 26 December 2026 found both arguments unconditional and identified no gap. These are written proofs. Neither has a Lean proof here.

* The review derived the common fixed translate and the nonsquare restriction independently in the group ring and by characters. It checked primary components of arbitrary exponent, the weights in the small-order estimate, the two trivial fixed-subgroup cases and the completed Eisenstein norm. Taking unions over the obstructing integers counts orders without a factor for the number of possible groups.
* For the composite case the character sum uses only an upper bound on $`L(1+1/\log z,\chi)`$, uniform in the auxiliary prime $`s`$. The loss is a power of $`\log(3V(r))`$, summable against $`\tau(V(r))/V(r)`$. The review also checked inversion of the Selberg weights and both sieve error exponents.
* For $`q=a^2+b^2\equiv1\bmod4`$ prime, the review rederived the sign from Gaussian quartic reciprocity for odd primes $`l\mid n`$ with $`l\nmid a`$. The restriction matters. For example $`41=5^2+4^2`$ and $`l=5`$ give a zero Legendre symbol for $`1+4`$, although $`41\equiv1\bmod5`$. The sieve leaves points with $`x=0`$ out of this second local test. See the reciprocity law in Gao and Zhao, §2. <https://arxiv.org/pdf/1707.00091v3#page=3>
* The review checked Theorem 2.1 of Browning and Gorodnik for the quadric $`x^2+y^2-z^2=3`$. The stabilizer has no rational characters. At squarefree levels $`d`$ prime to six, transitivity modulo $`d`$ gives equal numbers of congruence suborbits per class inside each integral orbit. Their main terms agree within that orbit. Summing at most $`d^9`$ errors of size $`O(d^4H^{1-\rho})`$ there gives the required uniform bound for any union of residue classes. <https://arxiv.org/pdf/1606.06342v2#page=11>

## Prior work search

The 26 December 2026 search covered both repository branches, issues and pull requests, the Erdős forum, OpenAlex citations of Peluse and Gordon, DataCite, Hexagon, Palomar, OEIS, formal libraries and indexed public work on perfect difference sets, cyclic planes, abelian Singer groups and the prime-power conjecture. The independent review checked the main sources and targeted searches for stronger error terms and corrections to the quadric estimate.

* Earlier survey and sources. <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/abelian-planar-difference-sets/AUDIT.md>
* General plane results. <https://github.com/1337isnot1337/solved-conjectures/tree/21078bfce524d76e74900b5a47e380acbdf938b4/research/erdos-dot-4/erdos-723>
* Proof claims for Erdős 723. <https://www.erdosproblems.com/forum/thread/723/proof-claims>
* Citations to Peluse. <https://api.openalex.org/works?filter=cites%3AW3012364704&per_page=200&select=title%2Cid%2Cdoi%2Cpublication_date%2Cabstract_inverted_index>

Neither search found an earlier proof of the overall bound, the stated structural estimate or the full conjecture. Coverage is incomplete. Some citation records lacked abstracts, and the search did not cover Semantic Scholar or Conjectures.io in full. The metadata for Yi Yu's notes of 23 December gives no theorem to compare. Priority remains uncertain. <https://doi.org/10.5281/zenodo.25551535>
