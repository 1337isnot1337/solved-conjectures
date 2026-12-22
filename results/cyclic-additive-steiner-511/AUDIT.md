# Sources, priority and verification record

## The question

Marco Buratti, Mario Galici, Alessandro Montinaro, Anamari Nakić and Alfred Wassermann, “EA(q)-additive Steiner 2-designs”, [arXiv:2511.01073](https://arxiv.org/abs/2511.01073) (v1, 2 November 2025; the only arXiv version), published in *Journal of Algebraic Combinatorics* 63, article 50 (2026), [doi:10.1007/s10801-026-01535-6](https://doi.org/10.1007/s10801-026-01535-6), online 9 May 2026.

Quotations from arXiv v1:

- §1: “A design is said to be cyclic if it admits an automorphism cyclically permuting all its points.” “A (v, k, λ)-design is said to be additive if, up to isomorphism, its points are elements of an abelian group G and its blocks are all zero-sum in G. As in [13], a design as above will be said G-additive.”
- §1: “In the last section, we discuss the possible existence of cyclic EA(2^n)-additive (2^n − 1, k, 1)-designs. At the moment they are known to exist only when k = 3 (they come from Theorem 1.1 (ii)) and when (n, k) = (13, 7) in view of Theorem 1.1 (iii). The least possible unknown case is (n, k) = (9, 7): does there exist a cyclic EA(2^9)-additive (511, 7, 1)-design? Unfortunately, we are still not able to answer this question. If it exists, however, it cannot be the 2-analog of a (9, 3, 1)-design.”
- §5: “Given that cyclic (511, 7, 1)-designs exist (see Theorem 3.1 in [9]), it makes sense to try using Theorem 2.3. For now, however, an exhaustive computer search with the only use of this theorem seems to be unfeasible.” Theorem 5.3: “A putative 2-analog of a (9, 3, 1)-design cannot be cyclic.”

The journal version states the same question as the smallest open case. Its PDF could not be read through the publisher’s bot protection, so the quotations above come from arXiv.

**Statement match.** The question is a single existence question. The design in [PROOF.md](PROOF.md) has 511 points in EA(2⁹), the nonzero elements of $\mathbb F_{512}$. Its blocks have 7 points, every pair lies in exactly one block, and every block sums to zero. Multiplication by a primitive element is an automorphism that permutes all 511 points cyclically. So it answers the question affirmatively and completely. It also has the extra structure the authors tried to use: the blocks come from base blocks under the Singer cycle $x\mapsto\alpha x$, and the design is Frobenius-invariant.

## Bounded prior-resolution search (13 December 2026)

No construction of such a design, before or after the submission, was found. The searches covered:

- **Forward citations:** Semantic Scholar (one citing paper, on zero-sum magic squares) and OpenAlex (that paper and a July 2026 paper on subset-sum designs, which cites the source only in passing). Crossref and zbMATH list no others.
- **arXiv:** searches for “additive Steiner”, “(511,7,1)”, “cyclic additive”, zero-sum block designs and $q$-Steiner systems, and by the authors Buratti and Wassermann. Only the source matches “(511,7,1)”.
- **DataCite:** “additive Steiner”, Buratti, “511,7,1”, “EA(512)”, “2-(511” and “additive design”.
- **Registries and trackers:** the Omega Institute tracker (issues and pull requests); `rainwangphy/aftd-platform`; hexagonmath; the Palomar registry; `lefttosolve2/open-math-agents`; OpenAI’s manuscript index; GitHub issue and code search.
- **The authors’ earlier work:** Buratti–Nakić’s earlier additive-design papers ([arXiv:2202.04588](https://arxiv.org/abs/2202.04588), [arXiv:2307.08134](https://arxiv.org/abs/2307.08134)) and related talks pose other questions, not this case.

The existence of the binary $q$-Steiner system $S_2[2,3,9]$ is still open. By Theorem 5.3, such a system could not have given a cyclic design.

## Attribution and provenance

[NHLOCAL](https://github.com/NHLOCAL) filed the construction in [issue 997](https://github.com/1337isnot1337/solved-conjectures/issues/997) at 07:11 UTC on 27 November 2026, recording OpenAI ChatGPT (GPT-6.2) as assisting discovery and formalization. The base blocks $A$, $B$ and $H$ and the modulus $X^9+X^4+1$ are copied from the submission. The attached archive (SHA-256 `a3ffa10b3cacf6520a312562458ee377c8693624ddd74526a504914a2f6a9801`) matches the contributor’s posted digest. Its Lean 4.19.0 development reports `Steiner511.exists_cyclic_additive_Steiner_511` with only standard axioms. Those Lean sources contain no compile-time code, but they were not compiled for the original publication. The later [Lean verification](../../docs/verification/shared-lean-20261218.md#nhlocalsteiner511) covers the Lean 4.35 port and kernel replay. No contributed program was run.

## Review and checks

- **Intake check (27 November 2026).** [WadeDavis’s intake comment](https://github.com/1337isnot1337/solved-conjectures/issues/997#issuecomment-7221067160) reports an independent computation of the 6,205 zero-sum blocks and all 130,305 pairs.
- **Publication review (13 December 2026).** A repository agent (Claude) reviewed the publication; there has been no independent human review. Promotion uses the owner’s temporary review exception in `AGENTS.md`. The review compared the statement with the source quoted above, checked the proof in [PROOF.md](PROOF.md), and ran [`check_steiner_511.py`](check_steiner_511.py). It printed:

```text
6205 blocks of size 7, 130305 pairs each covered once, all blocks zero-sum
invariant under multiplication by alpha (order 511) and under squaring
73 blocks are 3-dimensional subspaces minus zero (the cosets of H)
```

No error was found.
