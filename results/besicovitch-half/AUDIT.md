# Sources, review and reproduction

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/PROOF.md) gives a sufficient lower density of $`0.685`$ in the plane. It uses an exhaustive integer calculation over real intervals. The strict one-half assertion in [issue 3041](https://github.com/1337isnot1337/solved-conjectures/issues/3041) remains unresolved here.

## Sources and dependencies

* [Besicovitch, 1928, p. 454](https://doi.org/10.1007/BF01451603) gives the question in terms of irregular sets. The modern form is [Conjecture 1.1 of De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=2). Their Definition 1.2 uses a non-strict inequality in defining the infimum of sufficient thresholds. The [example discussed by Capdevila, p. 2](https://arxiv.org/pdf/2607.05206#page=2) has lower density one half almost everywhere and is purely unrectifiable.
* The input to the geometric argument is [Definition 6.4 and Proposition 6.5 of De Lellis et al.](https://arxiv.org/pdf/2404.17536v2#page=18). If the infimum were at least $`0.685`$, the compact-pair condition would fail at every smaller parameter above one half. The proof uses the quantifiers on the leakage and gap, so each fixed bounded radius needed after rescaling lies in the available range. It does not use the simultaneous all-radii assertion in Lemma 6.1 of that version.
* [Yongxi Lin’s project](https://github.com/CoolRmal/Besicovitchs-1-2/tree/8b0e98aa712374c96da7e619624f5b36ed8d5fd3) reports a Lean proof for $`0.6934`$ in Hilbert spaces. His [six-point analysis](https://github.com/CoolRmal/Besicovitchs-1-2/blob/8b0e98aa712374c96da7e619624f5b36ed8d5fd3/paper/six-point-constant.tex) gives an optimum near $`0.69330642`$ with radii capped at the gap. We use his four-child and triangle ideas, including the two-variable minimax test. We give the needed geometric arguments and a separate verifier. We do not assume the classification of the capped optimum.

Here larger balls are permitted if they are disjoint from every other ball. A nearly diametral pair of points in the actual mass-carrying subsets supplies a new centre for a second packing. The weighted mean estimates and the choice of a specified cross pair control this new centre. This uses more information than the six original centres alone. The interval parametrization is specific to the plane.

## Reproduction

Use Python 3.11 or later. In a checkout of the repository run

```sh
python3 -I -B "$(git rev-parse --show-toplevel)/results/besicovitch-half/bounds.py"
```

The [checker](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/besicovitch-half/bounds.py) uses arbitrary-precision integer arithmetic, including integer square roots. No compilation or third-party package is needed. The endpoints are in units of $`10^{-8}`$. The run at the reviewed source gave

```text
137000000 100000000 Counter({'visited': 35802, 'split': 7316, 'other': 3994, 'marked': 3871, 'four': 2410, 'empty': 311, 'depth': 48})
```

Every split keeps both closed children. The 17,902 leaves consist of 311 impossible boxes, 2,410 four-child exclusions, 3,994 triangle exclusions, 7,316 exclusions by an endpoint split and 3,871 by forcing a specified pair. With two initial boxes the count of visited nodes is twice the number of leaves minus two. An undecided box at the grid limit or an exceeded work budget raises an error. A separate exploratory C++ implementation of the same method visited 35,426 boxes to depth 48. The argument uses the Python computation only.

## Independent mathematical review

On 27 December 2026 separate OpenAI Codex readers checked the compact-pair contrapositive, shrinking and leakage, strict Helly cases, caps, and the interval parametrization. The [earlier review record](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md) covers the initial tests. The [review of the new endpoint arguments](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/audit.md) included the negative correction in the weighted-mean identity, the limiting choice of the weight when the error vanishes, the directions of the integer bounds, and the two repackings using a specified pair.

A second reader of the [integrated argument](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/threshold.md) and [checker](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/bounds.py) traced the proof and code, including the case where the extra centre comes from the other side, and found no blocking objection under the cited compact-pair hypotheses. The reader suggested clarifying the difference between the limiting available distance and the fixed bound used in the code. The published proof incorporates that clarification and editorial changes. The checker is unchanged. The reviews did not include execution or a literature audit. The computation and search were performed separately.

The SHA-256 digests are

```text
5a8fc8c66c88a5ea716b19d80c526bb9ec47228129e9f9f020bf5ac99de4a772  reviewed research proof
da26619abe2e09ddfba884460349501bffbb6f55d93f856868791fda344d080f  publication proof
3ee07f8b2c8ceaefa89d02c020ee238dad15f483a79f47c6999a4bca2043c3ca  Python checker
```

## Bounded literature and catalogue search

The search on 27 December 2026 used Besicovitch, the one-half and lower-density problems, planar rectifiability, the authors of the modern papers, the original and [modern DOI](https://doi.org/10.1090/tran/9609), arXiv 2404.17536, the six-point and one-stable tests, and the constants 0.693306, 0.69, 0.685 and 0.68. It covered current preprints, author pages, forward citations, DataCite, indexed forum discussions, individual repositories, and the proof databases and project mirrors listed in the [research search record](https://github.com/1337isnot1337/solved-conjectures/blob/e487594afb73753ae7de6fe2a68ae3f0d39a63b4/research/besicovitch-half/audit.md). The search found no earlier proof of the full statement or a bound at least as strong as the one here. Some sources were accessible only through indexes and some citation queries were throttled. This is a report of what was found, with no claim of exhaustive coverage.

The catalogue check covered main at [b9dd6205](https://github.com/1337isnot1337/solved-conjectures/tree/b9dd620542cfe8ac8147b614ef22437a6f74458e), research at [c726d4c6](https://github.com/1337isnot1337/solved-conjectures/tree/c726d4c615ba9d74ef4daff9a539a05067003462), and open and closed issues and pull requests. The research files belong to the same campaign. [Issue 821](https://github.com/1337isnot1337/solved-conjectures/issues/821) concerns primitive sequences. [Lin’s Lean Pool record](https://github.com/CoolRmal/Besicovitchs-1-2/issues/1) concerns his earlier bound. Neither supplies the result above.
