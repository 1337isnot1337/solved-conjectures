# Scope, prior work and checks on the congruence argument

**11 December 2026.** [Issue 223](https://github.com/1337isnot1337/solved-conjectures/issues/223#issuecomment-7635206534) · [Proof](PROOF.md) · [Earlier audit](https://github.com/1337isnot1337/solved-conjectures/blob/58fc99f3a4aece438adf8b342249c2b74a40b32b/research/bounty-continuation-2026-11-21/erdos789/target-and-prior-audit.md)

## Target

This note concerns the method. The [result page](README.md) records the later disproof for arbitrary hosts. There is no prize submission, Lean claim or independent review. This is a limitation of one proof strategy and a sufficient criterion for positive results. It does not give a new unconditional bound on the original threshold.

- [Erdős 1965, pp. 187–188 and the addendum](https://users.renyi.hu/~p_erdos/1965-02.pdf#page=8) and [Erdős 1973, p. 130](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=14) discuss this $h(n)$. The different $h(n)$ on p. 125 of the latter paper is unrelated.
- I used the distinct-element convention in [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/789.lean) and [Korsky's 12 September 2026 manuscript](https://drive.google.com/file/d/1w7arDZ57UIkNRGcTG1eTGdhVPeYkob3k/view). A label indexes one position, even if another position has the same value. An original zero relation with support at most $k$ is preserved in his model, on a retained sublist of at least half the host. This implication goes in just the one direction needed here.
- Korsky already proves $`h(n)\gg\sqrt{n\log\log n/\log n}`$. The single-prime upper estimate on certificate-free list size is his argument. [Deshouillers and Freiman, Theorem 1](https://numdam.org/item/AST_1999__258__141_0.pdf) settle the distinct question about a full interval as host. [Sharp growth and gap exponents for admissible sequences](https://hexagonmath.org/2611.00581v1) concern infinite sequences.
- [Sun16z's research](https://github.com/Sun16z/erdos789) includes the idea of a private modulus per group and estimates with a common difference. The [November project reduction](https://github.com/1337isnot1337/solved-conjectures/blob/58fc99f3a4aece438adf8b342249c2b74a40b32b/research/bounty-continuation-2026-11-21/erdos789/model-height-and-visibility-gap.md) already rules out a naive choice of one fixed prime. The claims here concern randomized simultaneous thresholds and a sharp obstruction that works against **all** families of the modular certificates in Section 1 on the same list.
- I checked the [problem record](https://www.erdosproblems.com/789), [forum](https://www.erdosproblems.com/forum/thread/789) and [claims](https://www.erdosproblems.com/forum/thread/789/proof-claims), [Erdős Problem a Day](https://www.erdosproblemaday.com/report/789), repository history, both branches, issue and PR searches, Formal Conjectures, open-math-agents, Omega, Justin Sun Prize, public repository indices, DataCite, Palomar, Hexagon and indexed papers. Searches used the problem number, Korsky, Straus, same cardinality, admissible subsets, valuation levels and congruence obstructions. Some were title or path checks only. The Ulam and direct contribution URLs did not return records, and OpenAlex rate-limited queries. This bounded search did not identify a resolution of the square-root question or an earlier instance of the two stated refinements. It cannot certify priority.

## Author checks

- The random thresholds may take the value $-1$, so a prime can impose no constraint. A label on two threshold boundaries is counted zero times. One assigned to a prime is divisible by the full modulus of every other selected group. This last property is essential. Selecting just one class at each of several valuations of the same prime would lose it.
- In the example, $D^4$ absorbs all small prime powers of the units. A common residue of high order $s$ implies the same valuation at **any one** prime dividing $s$, even for a composite modulus. The within-layer count uses $s$ as a lower bound on the modulus acting on the units. The bound need not hold for residues of small order. A group of size $k$ would force order strictly greater than $k$.
- The construction does **not** give a hard host for the original problem. Its layers grow so rapidly that separately admissible selections can be joined. Nor does it show that a different choice of the model in Korsky's lemma has too small a certificate.

Run [check_extraction.py](check_extraction.py) with Python 3.11 or later and assertions enabled. The 4,032 choices of thresholds and nonempty sublists on the six permuted valuations pass a direct subset-sum test. The script also checks divisibility, scale separation and finite bounds for the examples below.

| $k$ | Layers | Labels | Upper bound for one group of order at least $k$ | Upper bound within one layer | Joined size |
| ---: | ---: | ---: | ---: | ---: | ---: |
| 64 | 1 | 202 | 4 | 39 | 4 |
| 1,024 | 3 | 113,199 | 64 | 627 | 141 |
| 256 | 32 | 85,888 | 32 | 156 | 448 |

The first two examples also meet the height cap $`k^{2k}`$. The third illustrates the wider range of the layered construction, with larger height. Its 448-element admissible selection follows by checking the single-layer set and separation of the scales. The script does not enumerate all moduli or all subsets of that host. The asymptotic statements follow from the proof.
