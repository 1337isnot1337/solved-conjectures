# Scope and audit of the four-uniform proof

[Proof](PROOF.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1383) · [Edge and arithmetic checks](four_check.py) · [Bernstein check](bernstein.py)

**11 December 2026.** Written proof, with a self-audit and optional exact checks. No independent mathematical review or refereeing is claimed. The [Lean formalization](FORMALIZATION.md) is complete. The [owner's temporary review exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) applies to publication.

## Question and attribution

* [Paul Erdős, 1974, pp. 79–80](https://users.renyi.hu/~p_erdos/1974-10.pdf#page=6) conjectured a uniform density gain over the balanced multipartite threshold. In uniformity four this asks for one constant above $`1/256`$ in the normalization by fourth powers, valid for *every* initial excess. Fixing the proposed constant first, the proof supplies one positive excess and arbitrarily large graphs with no witnessing set of any size. It also rules out a jump at $`4!/4^4=3/32`$ in the binomial normalization.
* [Qiyuan Gu, v7](https://zenodo.org/records/22667633), Theorem 1, Corollary 7 and the concluding remarks, settled every uniformity at least five and explicitly left three and four open. See also the [Hexagon manuscript](https://hexagonmath.org/pdf/2611.01428v1). This already disproved the universal statement in [Erdős 1075](https://www.erdosproblems.com/1075). The new conclusion is the four-uniform endpoint alone. It leaves the three-uniform endpoint from [Erdős's 1979 survey, section 6](https://users.renyi.hu/~p_erdos/1979-17.pdf#page=6) and the general classification in [Erdős 837](https://www.erdosproblems.com/837) unresolved.
* We use Gu's conditional products and the idea of deleting a short gap. At four, directly replacing the bonus by a quadratic leaves an excess even on some paths. Here only the first cubic splits the small mass between its two factors. We delete every resulting triple containing both small vertices and put those two vertices together with the selectors in a single edge. The gain is then proportional to a **difference** of weights. The split also lets the second cubic use **two** successors while the first uses just one matched vertex. A bound at an ordered end rules out a gain on every cut graph.
* [Li and Liu, v2](https://arxiv.org/abs/2610.07049v2) cover the upper range beginning at twice the endpoint in these small uniformities. Their large-uniformity conclusions do not descend to four. [Gillott and Shaw](https://arxiv.org/abs/2612.05804) give constructions increasing the uniformity. [Liu and Mubayi](https://arxiv.org/abs/2605.13567) settle a different density in uniformity three. [Shaw](https://arxiv.org/abs/2506.09620) studies limitations of a finite-pattern method. We use none of these results as assumptions in the proof.

## Proof checks

1. **Simplicity and the maximizing support.** Each term has a unique pivot within its selector and four different vertices. No ordinary term has both small vertices after the deletion. At a maximum one can transfer mass in either direction between any two positive coordinates. This suffices for the common derivative calculation. No differentiability claim about an optimized value, or equality of derivatives at unused vertices, is needed. A single edge with all the probability would force value at most one.
2. **Normalization.** The actual selector mass is determined by the probability of the distinguished edge. It is not fixed to one. The normalization divides the other weights by their actual total divided by three. The factor $`t`$ in front of the bonus and the penalty $`K(t)`$ both matter. The argument uses an upper bound for $`z`$ only under the assumption that the maximum exceeds one.
3. **Order.** The last index above the cutoff has all its successors below the cutoff. If there is no such index, the first energy controls all the mass in the first list and the second can use its minimum squared deviation. Neither estimate needs positive lower bounds on individual cyclic weights or an upper bound on a successor set's size.
4. **Scalar check.** The contradiction needs only nonnegativity in (4). The displayed quartic's linear coefficient has lower bound $`19/960`$. Its constant coefficient can vanish in the closure of the domain. Strict positivity of the whole polynomial on that closure would be false.
5. **Limit.** Two consecutive deleted pairs break all jumps of length at most two, even when some vertices have zero weight. The cut is chosen for each maximizing weighting. The cycle length is then fixed before taking the number of blow-up vertices large. The same fixed excess works for every sufficiently large host size. All induced subgraphs satisfy the fourth-power bound, including ones too small to contain an edge.

## Reproducing the optional checks

Run the two scripts with standard Python 3 and assertions enabled in this directory.

```sh
python3 four_check.py
python3 bernstein.py
```

The first expands the edges for cycle lengths 4, 5, 6, 8, 11 and 17, checks the square formulas at rational weights and verifies the cyclic gain and the 51 cut edge sets. It also tests the rational margins used to simplify the scalar inequalities.

The second gives a separate way to finish from (4) and $`d\le1+3bj^2`$. On each of two unit cubes take $`p=U`$ or $`p=1+U/3`$, $`b=4B/9`$, $`f=F`$ and $`d=V(1+3bj^2)`$. The letters $`U,V,F,B`$ here are independent cube coordinates. Multiply (4) by

```math
16\cdot3^{12}\cdot 4d(1-f)^2W^2.
```

The multiplier is positive on the required domain. The cleared polynomial extends to the boundary and has coordinate degrees $`(4,7,36,9)`$. For each coordinate of degree $`n`$ use the identity

```math
x^a=\sum_{k=a}^n\binom{n-a}{k-a}x^k(1-x)^{n-k}.
```

The program expands with integers, applies this change of basis to each coordinate and checks all 14,800 coefficients per cube, including implicit zeros. They are nonnegative in both cases. This verifies a continuous inequality without sampling or rounded arithmetic. The scripts do not verify the full proof.

## Bounded prior-resolution search

The initial screen and the repeat used the problem numbers, cited identifiers, authors, both density normalizations, jumping constants, Lagrangians, non-jumps, ordinary Turán densities and the three- and four-uniform specializations. They covered the two permanent branches, issues and PRs including closed records, Erdős Problems discussions and proof claims, the Plasma and Problem a Day material, DataCite including Zenodo, figshare, ResearchGate and the Valency prefix, arXiv, Semantic Scholar citing records, Hexagon, Palomar, Valency Hub and aiXiv. In particular the repeat included the 180 latest records returned by a combinatorics query on jumps, Turán densities and Lagrangians. The citations checked included those returned for Shaw, Liu–Pikhurko, Liu–Mubayi, Li–Liu and Gillott–Shaw.

The repository and catalogue checks included the Omega tracker, Principia sources, Lee Marshall's results and releases, formal-conjectures, Mathlib, open-math-agents, Justin Sun Prize, personal repositories, OpenAI's manuscript index, mathdiscoveries.org, graph-theory-AI, open-problems-catalog and count-ex-machina. [Omega 8904](https://github.com/the-omega-institute/trureturing/issues/8904) credits Gu for the range from five onward. [Formal-conjectures PR 8879](https://github.com/google-deepmind/formal-conjectures/pull/8879) uses uniformity five. The [initial interval work](https://github.com/1337isnot1337/solved-conjectures/issues/1413) covers larger uniformities.

I found no earlier resolution of the four-uniform endpoint. Coverage is limited. Some trees were truncated, OpenAlex rate-limited forward queries, Semantic Scholar did not return Gu's DOI, the Ulam report URLs returned 404, and some wiki, author and social sources were inaccessible or incomplete. Absence from these searches does not establish priority.
