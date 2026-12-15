# Proof and verification record for 39 and 40

**12 December 2026 UTC.** The [theorem](README.md) gives the sharp value 26 for every minimum proper edge colouring at both orders. In the even case any prescribed vertex may have wild degree zero. The [full conjecture](https://arxiv.org/html/2610.22142v1#S6) is still tracked in [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). This package is a computer-assisted partial result of the repository's research agent. It has no independent mathematical review, external refereeing or Lean verification. The [owner's time-limited exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permits publication without the independent review.

## Sources and scope

The primary statement is Conjecture 6.1 of [Dawkins, Nappo, Tong and Zimbizi, arXiv:2610.22142v1](https://arxiv.org/abs/2610.22142v1). The original large-order proof in this collection is due to [@aadrianvv](https://github.com/1337isnot1337/solved-conjectures/pull/245). The [earlier subdivision certificates](../subdivision/) supply the harmonic projection lemma and the two-colour counting formulas used here.

We build on Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), including work credited there to @joint_wild. In particular, the rerun below uses the pinned [nine-point blocker enumeration](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/blocker-catalog.md) and [alternating cycle counts](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py). The upstream [short-cut theorem](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/near-long.md) allows four excess components at order 39. The [one-failure theorem](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/one-failure) allows one disconnected colour. The [general work of arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46) allows an additional wild edge. The argument here forces zero failed colours at the sharp edge budget. Its main new ingredients are the simultaneous lower estimate for a first-degree projection on passing frames and an upper estimate using one or two prescribed exterior triples.

The [earlier search](../subdivision/audit.md#attribution-and-search) covers the collection's prior-art venues. The order-specific searches also used 39 and 40, $K_{39}$ and $K_{40}$, one-factorizations, fixed root or vertex deletion, the author names, the source identifier, the statement number, wild number and colour-connecting terminology. Both branch catalogues, open and closed GitHub issues and contributions, upstream repositories, the authors' pages, theorem and formal-library indexes, the Omega tracker, arXiv, Semantic Scholar, DataCite including Zenodo, Hexagon, Palomar and AFTD were checked. The primary PDF matched on refresh and the latest upstream commit remained the pinned one. The OpenAlex citations query returned HTTP 429. The bounded search found no prior resolution covering every colouring at these orders. It cannot exclude unindexed work.

## Replaying the proof

Use Python 3.12 or later with assertions enabled, Git, tar and a C++20-capable GCC with the undefined-behaviour sanitizer runtime. Keep the neighbouring subdivision package in place. Run the following from the directory containing [verify_39.py](verify_39.py).

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 verify_39.py wild-number
```

The driver extracts the relevant source at `94729409d8ef452d4998e4e6e83ae3c95839bf37` into temporary storage. It compiles the pivot enumeration and the marked-pair counter with bounds and signed-overflow checks. The latter holds up to $9139^2$ signed 64-bit entries for a single cycle type. Allow about 1 GiB of memory and several minutes of CPU time.

Two compressed JSON files are data. [inequalities.json.gz](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/order-39/inequalities.json.gz) contains scaled integer multipliers and rows of squared norms. [prices.json.gz](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/wild-number-complete-graphs/order-39/prices.json.gz) contains pair prices in units of $10^{-14}$, ordered by the sorted role triples in [diagonal.py](diagonal.py) or the sorted canonical pair masks in [offdiagonal.py](offdiagonal.py). Numerical semidefinite and linear optimization with Clarabel and HiGHS helped find them. Neither solver is used for verification.

## Arithmetic checks

The [frame calculation](frames.md) checks 6,428 blocker leaves, 196 identities, 10,323 inequalities and 288 matrices. Charging the residual coefficients costs at most 9,908 units of $10^{-9}$. The two extrema have a root cycle of length eight with eight squares elsewhere, and ten squares, respectively.

The [marked calculation](marks.md) uses 37,344 integer table entries for the three mark counts. The order-39 enumeration covers 385 rooted cycle types and 256,985 orbits of the first marked triple. The largest adjusted contribution is below 0.002540 at the first extremal type above. The checker also tests the one- and two-mark marginal identities with outward rounding. The difference between an upward-rounded unmarked kernel and the mean of its downward-rounded one-mark rows is at most $2^{10}+2^{13}$ table units. The corresponding two-mark versus one-mark allowance is $2^{16}+2^{13}$. Each bound counts at most nine untouched cycles and respectively one, four or seven paths.

The two estimates give the following integer bounds in units of $10^{-9}$, including rounding costs.

| Coefficient | Lower under no win | Upper without that hypothesis | Difference |
| --- | ---: | ---: | ---: |
| Constant | 18,245,873 | 17,811,766 | 434,107 |
| $\delta$ | 20,000,000 | 19,866,402 | 133,598 |
| $\rho$ | 9,000,001 | 8,955,316 | 44,685 |

As separate checks, a direct bit-assignment calculation on the diagonal and on the type with one eight-cycle through the root and eight squares agreed numerically with the Fourier kernel across 8,483 configurations. A weaker variant of the two-mark estimate also gave a contradiction across all 385 types, with constant gap at least 247,905 in the same units. The proof uses the stronger integer replay above.
