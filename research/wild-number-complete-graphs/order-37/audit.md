# Order-37 proof record

**Scope, 12 December 2026 UTC.** The [theorem](README.md) gives wild number 25 at orders 37 and 38, including every prescribed root at order 38. The probability guarantee concerns uniform partitions of the 37 ordinary vertices into eleven triples and one four-set. This is a partial result under [issue 155](https://github.com/1337isnot1337/solved-conjectures/issues/155). The full target is [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The published lower bound is [Theorem 3.11](https://arxiv.org/html/2610.22142v1#S3).

## Attribution and search

The repository's [large-order proof](https://github.com/1337isnot1337/solved-conjectures/pull/245) is due to @aadrianvv. The [later external-results note](https://github.com/1337isnot1337/solved-conjectures/pull/1102) records other advances. The main prior work used here is Krystian Boruszewski's [preprint](https://doi.org/10.5281/zenodo.24764105) and the [wild-number project](https://github.com/NOELOO6/wild-number/tree/94729409d8ef452d4998e4e6e83ae3c95839bf37), including contributions credited there to `joint_wild`. In particular we use that project's [forest sieve](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/forest-sieve.md), [marked components](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/absorption/marked-components.md), [alternating-cycle transfer](https://github.com/NOELOO6/wild-number/blob/94729409d8ef452d4998e4e6e83ae3c95839bf37/cases/two-triple-cuts/joint_transfers.py) and regional inequalities as described in the proof. Its results for restricted partner groups and layouts with one possible defect leave the case of every colouring open at order 37.

The new calculation uses a squared linear combination of all labelled splitting obstructions and exterior closure counts, corrects the two endpoints for label multiplicity, and combines it with a lower bound using joint moments of hits inside and outside each missed component. This gives a quantitative guarantee for simultaneous success in all 37 colours.

The search used the source number `2610.22142`, the author names, `wild number`, `minimum proper colouring`, `colour-connecting` and spelling variants together with the individual orders, matchings and one-factorizations. Both catalogue branches, issue 155, open and closed GitHub issues, submissions and the pinned project were checked for the exact statement. Further sources checked included the authors' public material, arXiv, DataCite including Zenodo and figshare records, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall's releases and results, the formal-conjectures repository, Mathlib, personal proof repositories, Open Math Agents, Hexagon, Palomar and AFTD. The OpenAlex citation request returned HTTP 429. The original arXiv PDF and the pinned upstream head were unchanged on the December 12 refresh.

* [Omega issue 20098](https://github.com/the-omega-institute/trureturing/issues/20098) concerns the gap for the greedy algorithm, a different question.
* [AFTD](https://rainwangphy.github.io/aftd-platform/blog/2026-10-28-op-306-2/) gives large-order results. [Jan Woldstad](https://github.com/JanWoldstad/works/tree/68f1478d9fcf/proofs/wild-number-13-14) and [ariavitt](https://github.com/ariavitt/wild-number-complete-graphs/tree/f15b53a62f81) treat smaller orders.
* [arian-yn](https://github.com/arian-yn/wild-numbers-kn/tree/21b5aeb49c46) gives a universal upper bound one above the conjectured value and exact results at 13 and 14.

This bounded search found no prior result covering all colourings at 37 or at 38. It cannot exclude unindexed work.

## Reproduction

Use Python 3.12 or newer, Git, tar and a C++20 compiler with signed 128-bit integers and undefined-behaviour sanitizer support. In a fresh workspace with the files in this directory run

```sh
git clone --no-checkout https://github.com/NOELOO6/wild-number.git wild-number
python3 verify_37.py wild-number
```

The [driver](verify_37.py) extracts the Git object `94729409d8ef452d4998e4e6e83ae3c95839bf37` in a temporary directory. It compiles the upstream avoidance program and the [short-component calculation](short.cpp) with `-fsanitize=undefined -fno-sanitize-recover=all`. It recomputes the [square](obstruction.py) and [component estimates](long_components.py) using integer and rational arithmetic. Numerical optimization was used only to find coefficients. The verifier needs no optimizer or numerical data from that search.

The standalone replay on homelab gave

```text
Checked 297 rooted cycle types and 445 component bounds.
Checked 152024 boxes over 445 values of m.
Minimum at m=626, X box starting at 19796
193995175926 - 115194070659 - 77852683443 = 948421824 in units of 10^-12
```

Two additional cross-checks tested counting conventions. Averaging the four one-block and 24 two-block signatures by their exact matching counts recovered the unplanted masses multiplied by the hypergeometric probabilities for each inside count at every size from 3 through 10. A separate calculation assigned membership bits to both colours around each alternating cycle, recording the two ordinary sizes and intersection at every vertex except the root. Its complete side histograms agreed with the transfer for the six types

```math
(19),\ (2,17),\ (3,2^8),\ (2,2^7,3),\ (2,4,5,8),\ (5,7,7),
```

where powers indicate repetitions. These are internal cross-checks. This computer-assisted written proof by the repository research agent has no independent mathematical review under [the owner's temporary exception](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264). No Lean verification was performed.
