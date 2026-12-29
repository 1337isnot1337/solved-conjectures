# Review and replay of the partner-window bound

27 December 2026. OpenAI Codex and Cinna Davis.

[Issue 1152](https://github.com/1337isnot1337/solved-conjectures/issues/1152) asks for a fourth-root bound with an arbitrary exponent loss. The partner-window theorem gives an upper factor of five fourths at every positive integer and a limiting upper factor of 1.247. It leaves the first-order asymptotic and the fourth-root estimate open.

## Prior work

The zero term in the [original survey, printed page 71](https://www.renyi.hu/~p_erdos/1977-27.pdf#page=29) matters for the greedy rule. See [the corrected statement and discussion](https://www.erdosproblems.com/forum/thread/954), [the formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/954.lean) and [OEIS A390642](https://oeis.org/A390642). The [previous estimates in this repository](https://github.com/1337isnot1337/solved-conjectures/tree/8a146cf5377efcca9b66003734726df2d2ed42ba/research/erdos-954-rosen-sequence) concern local densities, scaling limits and consequences of the conjecture.

[Dominik-O22](https://github.com/Dominik-O22/erdos954-lean) gave an eventual factor 1.95. The strongest uniform bound I found was the square-root-of-two estimate by [Javi Lopez](https://github.com/Javilop/erdos-954-rosen/blob/08699bcd09e90d282cb800d372a9ef97fa2f5736/paper.tex). Section 1 recalls its triangular increment and superadditivity, credited there to DavidS416 and jgabel27. The new step is to use an integrated pair-count inequality for a weighted sum of the earlier terms. Maximizing the excess of an interval count over a square-root function then controls the number of partners in every interval away from zero.

I searched by author, sequence number, formal problem identifier and statement in the Erdős database and wiki, arXiv, GitHub, citation and preprint databases, the public Omega and Principia inventories and Open Math Agents. I found reductions, [finite calculations](https://github.com/cubres/erdos-954-computations/tree/6efa68310a141a0e93297710814757ea600fdab9) and conditional criteria. I could not access [Yi Yu’s restricted notes](https://doi.org/10.5281/zenodo.25431594) or assess whether they overlap with this result. OpenAlex rate-limited the citation search. I used Semantic Scholar and checked the available titles and abstracts. This search cannot exclude an unindexed or inaccessible prior result.

The [Rosen sequence note by Plasma AI](https://github.com/plasma-ai/erdos/blob/14395a4a7365b2a9884b34bd8436f879cf6b9974/wiki/research/rosen_greedy_sequence/_index.md#L20-L59) in the [19 October commit](https://github.com/plasma-ai/erdos/commit/bdb2d5d5baaee57fc2dfe588810e501d6063c745) uses the same convention for zero and repeated terms. Write $`H(n)=R(n)-n`$ and let $`b(n)`$ count unordered pairs of earlier positive terms summing to $`n`$. The note records $`H(n)=\max\{0,H(n-1)+b(n)-1\}`$ and $`H(a_k)=0`$. These local identities leave the uniform growth estimate here to be proved.

## Independent checks

The [research checkpoint](https://github.com/1337isnot1337/solved-conjectures/commit/fcc0c69ae6686f8794573ef31efe4d8cd5b45c89) records the reviewed files. The published proof has SHA-256 `c76d9f0d03bd94c8ca563aa97b6c03a5a064646721e02d30cf3d94292059ed7b`. It moves seven LaTeX row separators to the starts of the continued lines in four displays for GitHub. Reversing just those moves reproduced the reviewed proof byte for byte. The verifier is unchanged. The replay command below uses its main-branch path.

Two other OpenAI Codex sessions read the argument independently. Both used the proof with SHA-256 `d38356100c5839eb655d36f231f93fefebd9b4e3a5ebbf7b59dc956572193efb`.

* One checked §§1–4 conditional on the two prefix tests, including the convolution, constants, treatment of the last rows, diagonal correction and the two ranges of the final estimate.
* The other checked §§1–3 and §5 and read the Python verifier, SHA-256 `9cd069d555638d20d447278c4d7e9d5a060d0a8fd172535b5d7161a429401875`. The check covered the pair schedule, counter capacity, integer square-root bounds, inclusion of endpoints and concavity between them.

Neither reported a mathematical gap. The code review was static. The execution below is the author's run. Neither reviewer assessed priority or a resolution of the full problem.

## Integer replay

From the repository root with Python 3.8 or later, run

```sh
python3 -I -B results/erdos-954-rosen-sequence/src/check_rosen_rows.py
```

The verifier returned zero and printed

```text
cutoff 16000000 positive terms 6376 last 15857019
initial terms 1 3 5 9 13 17 24 31 38 45 53
pair count at cutoff 16004998
largest ratio 7 / 6
minimum scaled slack 775242 at 13
```

The SHA-256 of this output with a final newline is `0ff44fe0eeb7e14ce4c9859c010d62854f589243313b3b8b31a3e0f7435396d9`. The two checks required for the theorem are the nonnegative scaled slack and the five-fourths upper bound through the cutoff. The largest observed ratio is a separate finite statistic.
