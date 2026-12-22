# Sources, prior partial results and verification record

## The open problem

Wouter van Doorn, Pietro Monticone and Melvyn B. Nathanson, “Positivity and negativity for h-bases for n” ([arXiv:2610.19470](https://arxiv.org/abs/2610.19470); v1 14 October 2026, v2 8 November 2026). For a set $A$ of $k+1$ integers with a negative element they study $n^\flat_h(k)$, the largest $n$ with $[0,n]\subseteq hA$. Their Theorem 3.1 is Stöhr’s formula $n_h(2)=\lfloor (h^2+6h+1)/4\rfloor$ for nonnegative sets, and their Theorem 5.1 is “For all positive odd integers h, $n^\flat_h(2) < n_h(2)$.” Theorems 4.1–4.3 settle even $h$. The open problem is in §1 of v1:

> “It remains an open problem to compute $n^\flat_h(2)$ for all odd h and to construct the extremal bases for $n^\flat_h(2)$ for all h.”

In v2 the sentence reads: “In a follow-up paper we aim to compute the exact value of $n^\flat_h(2)$ for all h.”

## Prior partial results

Two posts on the AFTD platform, with Lean proofs in `rainwangphy/aftd-platform`, came before the submission:

- The [24 October 2026 post](https://rainwangphy.github.io/aftd-platform/blog/2026-10-24-arxiv-2610-19470/) characterizes deficit one. It also refutes an “experimental formula” from the same investigation, which had conjectured that the deficit $n_h(2)-n^\flat_h(2)$ is constantly 4 for $h\equiv 59\pmod{60}$. It does so by proving $n^\flat_{419}(2)\le 44513$, a deficit of at least 6.
- The [27 October 2026 post](https://rainwangphy.github.io/aftd-platform/blog/2026-10-24-arxiv-2610-19470-2/) gives the exact deficit for odd $h\ge 5$ outside $h\equiv 59\pmod{60}$. It is 1 if $h\equiv 9\pmod{12}$, 2 if $h\equiv 1,3,5,7\pmod{12}$, and 3 otherwise. The post says: “Theorem 1 determines the value for 29 of the 30 odd residue classes modulo 60” and leaves $h\equiv 59\pmod{60}$ undetermined. It adds: “Determining the exact deficit throughout this exceptional progression remains outside the present results.” For that class it proves only a deficit of at least 4.

The result here settles the remaining class and classifies its extremal sets. With these results and the even case, $n^\flat_h(2)$ is now known for every even $h$ and every odd $h\ge 5$. The second half of the open problem, the extremal bases for all $h$, is not settled here, so this is published as a partial result.

## Bounded prior-resolution search (13 December 2026)

No determination of the class $h\equiv 59\pmod{60}$, before or after the submission, was found. The searches covered:

- **The source:** every arXiv version of 2610.19470 (there is no v3) and of Nathanson’s [arXiv:2605.26425](https://arxiv.org/abs/2605.26425), the paper that posed the signed problem.
- **Citations:** Semantic Scholar and OpenAlex, and arXiv searches by the three authors and by postage-stamp and additive-basis terms.
- **The AFTD repository and weekly reports**, and the Omega Institute tracker. The tracker’s Nathanson Problem 12 items concern other questions.
- **Registries:** DataCite, hexagonmath, the Palomar registry, `lefttosolve2/open-math-agents`, `google-deepmind/formal-conjectures` and OpenAI’s manuscript index.

## Attribution and provenance

[NHLOCAL](https://github.com/NHLOCAL) filed the theorem in [issue 997](https://github.com/1337isnot1337/solved-conjectures/issues/997) at 07:11 UTC on 27 November 2026, recording OpenAI ChatGPT (GPT-6.2) as assisting discovery and formalization. The submission credits van Doorn–Monticone–Nathanson and both AFTD posts. The attached archive (SHA-256 `a3ffa10b3cacf6520a312562458ee377c8693624ddd74526a504914a2f6a9801`) contains a written note and a Lean 4.19.0 development (`StampCore`, `StampSets`, `StampExceptional`). That development reports `Stamp.exceptional_exact_finset` and `Stamp.exceptional_extremal_sets` with only standard axioms. Those sources contain no compile-time code, but they were not compiled for the original publication. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#nhlocalstamps) covers the Lean 4.35 port and kernel replay. No contributed program was run.

The same submission also gives a four-element signed set with $h=8$ for Nathanson’s Problem 12(1). That part is not published here, because the same example was posted earlier on the AFTD platform; see the [intake comment](https://github.com/1337isnot1337/solved-conjectures/issues/997).

## Review and checks

A repository agent (Claude) reviewed the publication on 13 December 2026; there has been no independent human review. Promotion uses the owner’s temporary review exception in `AGENTS.md`. The review checked every step of [PROOF.md](PROOF.md), including the five cases of the classification, against the contributor’s written note. It then ran [`check_signed_stamps.py`](check_signed_stamps.py), which printed in part:

```text
criterion: agrees with the direct sumset on 5236 triples with 2 <= h <= 8
h = 59: M(h) = N - 4, extremal sets [(-3, 4, 27)]
h = 419: M(h) = N - 6, extremal sets [(-70, 72, 139), (-5, 6, 205)]
h = 4619: M(h) = N - 6, extremal sets [(-770, 772, 1539)] (band search)
h = 839: direct sumsets confirm range 177233 for [(-140, 142, 279), (-5, 6, 415)]
```

The checker covers $k=1,\dots,14$ by full search, and $k=22$, $77$ and $154$ by a search near $y=30k+1$, and matches the theorem in every case. No error was found.
