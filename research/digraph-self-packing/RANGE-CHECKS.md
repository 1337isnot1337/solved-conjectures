# Verifying the explicit range

OpenAI Codex and Cinna Davis, 27 December 2026

[Issue 156](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8113108316) tracks the unrestricted problem. This argument reduces the remaining range of orders. It leaves open $`10\le n\lt 10^{40}`$, subject to the [degree restrictions already proved](https://github.com/1337isnot1337/solved-conjectures/commit/749bf5741729b21a17791d4474295642ec512e07) and any other known sufficient conditions.

## Relation to prior work

[Vamshi Jandhyala’s paper](https://hexagonmath.org/pdf/2612.06178v1) gives the sharp asymptotic theorem. See also the [author’s account with the previous numerical threshold](https://vamshij.com/research/self-packing-digraphs/) and [the archived record](https://doi.org/10.5281/zenodo.25541514). We use the obstruction in Lemma 3, the random bijection lemma in Lemma 4 and the argument for distinct centers in Section 5.1. Sections 4 and 6 are the source of the division by hub incidences, the local choices and the final separation of a large forbidden rectangle. Our proof gives the constants and verifies the hypotheses where these arguments are used.

The earlier proof controls neighborhoods of all selected partners by bounding the number of hubs times the largest remaining degree. In our argument the partners of smaller hubs can have common neighbors. Once a sum at a remaining vertex reaches the threshold, no more partners can be adjacent to it. The sum over all vertices bounds how often this can happen. This permits one fixed degree cutoff. For vertices incident with two hubs, balancing the endpoints by a common coloring gives two sufficiently large pools without testing all assignments on four hubs.

One detail of application C is worth spelling out. Suppose hub $`i`$ is exchanged with partner $`v`$. If $`w`$ sends to $`v`$, then $`w`$ must avoid the inneighbors of $`i`$, a potentially large set. If $`v`$ sends to $`w`$, then the only exclusion from this incidence is the set of outneighbors of $`i`$, of size at most $`1+E`$ by (3). Thus only the first orientation can by itself prevent the exceptional choice. The other restrictions from earlier assignments are included in the explicit bounds. In particular $`w`$ avoids $`I`$ in the first orientation because all outneighbors of $`I`$ were excluded when selecting $`v`$.

The [earlier source review](https://github.com/1337isnot1337/solved-conjectures/blob/749bf5741729b21a17791d4474295642ec512e07/research/digraph-self-packing/REVIEW.md) applies. Additional searches on 27 December 2026 for the preprint number, the title, citation variants, improved cutoffs, the author and the named conjecture turned up no comparable bound. This search cannot certify priority.

## Checks

Two independent internal Codex readers examined the full argument at SHA-256 `afdf57e482aa7fd3cf40ac9196d0b1683321d9de430eec13e5958a339f5d96a2`. They checked the bounds in A, B and C, overlap accounting, the endpoint coloring, the close vertex cases, the three prescriptions in Section 3, the final two large indegrees and the case of two nonneighbors. One also checked how the parameters enter the cited completion lemma and the distinct-centers argument. Neither reported a blocking error. This is a written argument with internal checks. No external refereeing or formal verification is claimed.
