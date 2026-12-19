# Sources, priority and verification record

## The question

Oren Friman and Gabriel Nivasch, “Some i-Mark games”, [arXiv:2007.00721](https://arxiv.org/abs/2007.00721) (v1 1 July 2020, v2 3 March 2021, v3 30 June 2021; *Theoretical Computer Science* 885 (2021) 116–124). In i-Mark(S, D) “a player can subtract s ∈ S from the current pile, or divide the size of the pile by d ∈ D, if the pile size is divisible by d.” The game here is i-Mark({1}, {2, 3}). The paper uses $G(0)=0$, and Nivasch and Rubinstein state the division rule “as long as n > 0 and d divides n”, as in [PROOF.md](PROOF.md).

Quotations from v3:

- Introduction, p. 3: “We observe experimentally that for each 0 ≤ i ≤ 3, instances of the value i in the sequence are never missing for too long, meaning, for every i there seems to exist a constant $c_i$ such that every interval $[n + 1, n + c_i]$ contains a position with SG value i. We prove the existence of $c_0$, $c_1$ and $c_2$, we leave the existence of $c_3$, as well as a more precise characterization of the sequence, as open problems.”
- §4, p. 8: “In this section we prove the existence of the constants $c_0$, $c_1$, $c_2$, and leave the existence of $c_3$ as an open problem.” Table 1 lists maximum gaps 4, 8, 19 and 240 for values 0, 1, 2 and 3 for $n\le 2^{31}-1$. (In v1 the range was $n\le 10^8$ and the value-3 entry was 234.)
- §5, p. 11: “the existence of the constant $c_3$ could probably be established in a very tedious way by a similar but more extensive case analysis.”
- Acknowledgements (added in v3): “One of the referees carried out the computation of Table 1 up to n = 943 700 000 000 … and found that the maximum gaps did not change.”

Nivasch and Rubinstein, “A convergence technique for the game i-Mark”, [arXiv:2503.23196](https://arxiv.org/abs/2503.23196) (29 March 2025; *Theoretical Computer Science* 1057 (2025) 115557), §1.2: “They observed experimentally that there also seems to be an upper bound on the gap between consecutive occurrences of Grundy value 3, though they did not manage to prove that.” Their result gives polynomial-time evaluation of single values and does not address the gaps.

The theorem in [PROOF.md](PROOF.md) proves that $c_3$ exists and that its least value is $240$, the value seen in Table 1.

## Bounded prior-resolution search (13 December 2026)

No proof that value 3 has bounded gaps in this game, before or after the submission, was found. The searches covered:

- **Forward citations:** Semantic Scholar and OpenAlex list only Nivasch–Rubinstein as citing arXiv:2007.00721, and nothing citing arXiv:2503.23196.
- **arXiv and the web:** searches for “i-Mark”, Nivasch with Grundy, and subtraction–division games found only the known i-Mark papers and an unrelated 2011 floor-division paper.
- **DataCite:** Nivasch (52 records), “i-Mark” with Grundy, and Friman with Nivasch returned only the arXiv records.
- **Registries and trackers:** the Omega Institute tracker (issues and pull requests); `rainwangphy/aftd-platform`; `PrincipiaMathOrg/math-solutions` and mathdb.com; `google-deepmind/formal-conjectures`; `lefttosolve2/open-math-agents`; the Palomar registry; hexagonmath; conjectures.io; GitHub issue and code search. None has anything on this question.

The journal versions of the two papers were not read; their arXiv versions were.

## Attribution and certificate provenance

[NHLOCAL](https://github.com/NHLOCAL) filed the theorem in [issue 997](https://github.com/1337isnot1337/solved-conjectures/issues/997) at 07:11 UTC on 27 November 2026, recording OpenAI ChatGPT (GPT-6.2) as assisting discovery and formalization. The attached archive `Discrete-Research-Submission-2026-11-27.zip` has SHA-256 `a3ffa10b3cacf6520a312562458ee377c8693624ddd74526a504914a2f6a9801`, and its nested `Discrete-Mathematics-Lean-Proofs.zip` has `f8e66eca0bd590ec2ebeb16588797ec1f448b8c0789dd35e47ddd0007a5e66a1`. Both match the contributor’s posted digests.

[`imark_windows.json`](imark_windows.json) is the contributor’s file `DiscreteProofs/checks/imark_windows.json` from that archive, unchanged (SHA-256 `f9d0a5dc69d0a8ec5ae763d40a1f223658eea2972f3b9a8705d1694e05183159`). Each entry is `[left endpoint, equations, candidates]`, with progressions written as `[s, j]`. The checker treats it as data only: it validates every entry against the rules in [PROOF.md](PROOF.md) and re-encodes the constraints itself. No contributed program was run.

The contributor’s Lean 4.19.0 development (`IMarkRules`, `IMarkPrefix`, `IMarkWitness`, `IMarkWindow00`–`IMarkWindow12` and `IMark`, Mathlib `c44e0c8ee63ca166450922a373c7409c5d26b00b`) reports `IMark.grundy_spec`, `IMark.gap_240_witness` and `IMark.sharp_gap` with only standard axioms. The Lean sources contain no `#eval`, `run_cmd`, `initialize`, `@[extern]`, `IO`, `unsafe`, `implemented_by`, `native_decide` or `sorry`. They were not compiled for the original publication. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#nhlocalimark) covers the Lean 4.35 port and kernel replay.

## Review and checks

- **Intake review (27 November 2026).** [WadeDavis’s review in the submission thread](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7221120321) checked the source question and re-encoded the thirteen windows in a separate two-bit SAT encoding. All thirteen were satisfiable without the candidate constraints and unsatisfiable with them, with 1,956 equations and 78 candidates in all. That review also checked the interval coverage and computed $G$ directly through $147707820$.
- **Publication review (13 December 2026).** A repository agent (Claude) reviewed the publication; there has been no independent human review. Promotion uses the owner’s temporary review exception in `AGENTS.md`. The review compared the statement with the sources quoted above, checked the argument in [PROOF.md](PROOF.md), and ran [`check_imark_gap.py`](check_imark_gap.py) with python-sat 1.9 (CaDiCaL 1.5.3). It printed:

```text
prefix: every n < 3888 has a value-3 position within 240 (first is 60)
window [3888,4044): 129 equations, 170 values, 5 candidates; consistent alone, unsatisfiable with every candidate != 3
...
window [5052,5226): 83 equations, 112 values, 2 candidates; consistent alone, unsatisfiable with every candidate != 3
windows: 13 windows, 1956 equations, 78 candidates cover every r in [3888,5184)
sharpness: G(147707580) = G(147707820) = 3 with no value 3 strictly between (65 s)
```

No error was found.
