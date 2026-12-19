# Sources and checks for the Erdős–Freud constructions

These arguments were developed with OpenAI Codex under Cinna Davis's direction. The checks below are a self-audit dated 11 December 2026. There has been no independent mathematical review. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#erdos819final) covers the limit in Problem 819. The Python programs check finite identities used in the proofs. Neither limiting argument depends on the programs.

## Sources and scope

[Erdős and Freud, *On sums of a Sidon-sequence* (1991), Proposition 1 and pp. 203–204](https://doi.org/10.1016/0022-314X(91)90083-N) discuss the truncated sumset and quasi-Sidon formulations. The [source notes](https://erdosproblems.ai/wiki/research/erdos_864/source_notes/erdos_freud_1991_sums_sidon_sequence) distinguish these from their Sidon-only and one-exception questions. The latter is tracked separately in [#1120](https://github.com/1337isnot1337/solved-conjectures/issues/1120). [#1350](https://github.com/1337isnot1337/solved-conjectures/issues/1350) and [#1353](https://github.com/1337isnot1337/solved-conjectures/issues/1353) require a single infinite set.

The benchmark for the new lower bound is [Yu Leon Liu, *Erdős #819, Reflected Sidon Lower Bound*](https://leon2k2k2k.github.io/assets/pdf/erdos/erdos819.pdf), linked from the [discussion](https://www.erdosproblems.com/forum/thread/819). His construction gives $`(16\sqrt2-17)/12=0.468951\ldots`$. It uses a reflected Sidon set and averages over the reflection parameter. [Wang's cyclic construction](https://doi.org/10.5281/zenodo.24987419) gives a smaller constant. [Yu's upper estimate](https://aixiv.online/abs/2612.00902) concerns the second-order term. Our argument deliberately allows several representatives of the same residue and computes the resulting deficits in both sums and differences.

For 840, [Pikhurko, Theorem 3](https://arxiv.org/abs/math/0309029), [autoconvolution estimates](https://doi.org/10.5281/zenodo.24760300), [rational certificates](https://doi.org/10.5281/zenodo.24995096) and [work on triple differences](https://doi.org/10.5281/zenodo.24760322) give bounds or results with additional hypotheses. [Cilleruelo](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf) requires many *differences*. Our two-period method has a positive fraction of repeated sums when the extension has fixed positive length.

[Johnson's preprint](https://doi.org/10.5281/zenodo.24760322) discusses both the original [Ruzsa phenomenon](https://doi.org/10.1007/BF00050906) without the interval bound and the outstanding density restriction. The new proof addresses the latter. A further search by the exact proposed lemma, difference multiplicity, small difference set, almost maximal sums and quasi-Sidon, including the subsequent desk discussion, DataCite, OpenAlex, Semantic Scholar, Hexagon, Palomar and GitHub, found no matching density construction. Citation queries on Ruzsa's 1992 paper returned 44 OpenAlex and 61 Semantic Scholar records, with overlaps. For Erdős–Freud, the subsequent successful queries returned 28 and 24 records respectively.

## Bounded search on 11 December 2026

I checked both problem and discussion pages and their proof-claim tabs, the DeepMind statements and linked proof records, the [819](https://erdosproblemaday.com/report/819) and [840](https://erdosproblemaday.com/report/840) working reports, the two permanent branches and open and closed issue and PR searches. I searched by problem number, quasi-Sidon, the authors and titles, and the truncated sumset formulation. Relevant formal work included [the classical constructions](https://github.com/laughingbear/erdos-sidon-constructions-lean) and [an upper bound](https://github.com/Sully2490/erdos-840).

The screen included arXiv, DataCite including Zenodo and Valency, Semantic Scholar citations of Erdős–Freud and Pikhurko, OpenCitations, aiXiv, Hexagon, Palomar, the OpenAI index, Mathlib, Principia sources, personal GitHub repositories, Lee Marshall's releases and results, Omega, open-math-agents and Justin Sun Prize issues and PRs. I also checked indexed text or filenames for Math Discoveries, the two graph-theory-AI collections, open-problems-catalog and count-ex-machina. I found no resolution or matching larger lower constant in the material checked. Coverage is limited. The initial OpenAlex citation search was rate-limited, the recursive Omega tree was truncated, ULAM returned no paper at either numbered address, and Wikipedia and social search coverage was limited to indexed results. This search does not establish priority.

The catalogue recheck on main at `2f6d08539` and research at `80104ee21` found this project, a spacing problem and the one-exception work mentioned above. None of the latter results covers the unrestricted sum count or the density-scale implication. The [working report](https://www.erdosproblemaday.com/report/819) and [formalization notes](https://www.leangenius.org/research/erdos-840) also distinguish upper or lower estimates from an answer to the original questions.

## Proof audit

* [Cutoff bound](repeated-period.md). The modular construction distinguishes unordered pairs even on the diagonal. The exact difference count separates equal residues from equal integers. The middle sumset lies entirely below the cutoff, so its two intersections may be subtracted before truncation. The average counts witnesses and therefore bounds the overlap from above even in the presence of repeated representations. The parameter interval has fixed positive relative length before the large-$`N`$ limit. The exact cardinality adjustment costs $`o(N)`$.
* [Few differences](few-differences.md). Jamar Johnson's [version 2 of 2 December](https://doi.org/10.5281/zenodo.24760322) states the target in Section 1 and contrasts it with Ruzsa's construction in Section 3. The conclusion fails already at $`c=1`$. The proposed signed excess counts both directions. Restricting to positive differences alone halves it. The proof retains the full interval scale by using one mixed-radix integer and distinct primes. Only a single factor of two is lost when differences are lifted to integers. The two zero positions in an ordinary graph allow a carry to be determined before decoding around the cycle. The limit with the number of labels fixed comes first, so no prime gap estimate uniform in that number is assumed.

## Reproduction

Run these commands from the repository root with assertions enabled.

```sh
python3 results/erdos-819-quasi-sidon/check.py
python3 results/erdos-819-quasi-sidon/check_digits.py
```

The [first script](check.py) verifies the rational estimate, both lift identities for all nonempty cyclic Sidon sets of modulus 2 through 17 with all permitted partial extensions, and the reflection identity at 245 shifts. It also checks the averaging inequality by counting quadruples directly.

The [second script](check_digits.py) checks the special graphs for seven primes, 15,150 retained pairs for the linear graphs and 28,672 pairs for the mixed blocks. It includes both signs, both incoming carries and cuts at the beginning, middle and end. Small prime factors are deliberately reused in the mixed test, which only tests decoding of a vector output. The proof uses distinct primes to convert the vector into one integer.
