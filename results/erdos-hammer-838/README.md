# Erdős–Hammer convex-subset problem

**Related earlier work (note added 29 November 2026).** Nikol Savova's [`erdos-838-convex-subsets`](https://github.com/NikolSavova/erdos-838-convex-subsets), created 24 September 2026, already proves the upper coefficient one half, $`\limsup\log_2 f(N)/(\log_2 N)^2\le1/2`$. Its iterated order-type blow-ups come with exact substitution formulas for caps, cups and convex subsets. Cite it for that coefficient and the substitution counts. The binary-limit probability and the density exponent in this folder are not in it.

**Lean status:** partial. Prove2Me verified @soup’s proofs of the [binary probability estimate](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/GOALS.md#L107) with exponent $`1/4`$ and the [limiting density bound](https://github.com/1337isnot1337/solved-conjectures/blob/660f80b8aa75a573f1bc283cbe1c57db55e24dbc/integrations/mission-proofs/SIDE-PROOFS.md#L171) with exponent at least $`1/2`$. The comparison with the finite cup–cap product remains a written proof.

The binary Erdős–Szekeres order-type limit has convex-subset probability $`2^{-k^2/4+O(k\log k)}`$. Balanced substitutions give a quadratic exponent of at least one half for the minimum limiting density.

**Two different limits.** A [26 December research draft](https://github.com/1337isnot1337/solved-conjectures/blob/3aefdf4a449bcfc4e3413ad013384acaa1ed2841/research/erdos-guy-polygon-density/README.md) relates the minimum limiting density $c_k$ to the total-count constant $c$ of Howe, Huffman, Kohlmeyer and Kruer. Its proposed asymptotic $`c_k=2^{-k^2/(4c)+o(k^2)}`$ concerns large $k$ after the point-count limit. The Lean checks above cover only the indicated estimates. The research draft and the total-count theorem in Erdős 838 have different targets.

The density estimate first lets the number of planar points tend to infinity at fixed subset size. [Howe, Huffman, Kohlmeyer and Kruer](https://github.com/Ghuffy1/erdos-838) proved that the total-count limit asked for by Erdős and J. Hammer exists and is positive. [Qin Zhao’s formalization](https://github.com/Drag0ndddd1118/jsp-000694-formalization/blob/1c3a5374356c07bbdb8499d75fa7e12dd324e2fb/JSP694/Main.lean#L622-L650) has a [passing build](https://github.com/Drag0ndddd1118/jsp-000694-formalization/actions/runs/49285846091). The lower bound below improves on the coefficient in that formalization. The finite upper coefficient of one half and its size profile were already in the repository on 24 November. [Earlier proof and attribution](https://github.com/1337isnot1337/solved-conjectures/tree/9d2f8f10/research/erdos-hammer-838) [Erdős problem 838 and its original reference](https://www.erdosproblems.com/838)

**Formalizations of the count problem.** The [Open Math Agents file for part (i)](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos838.erdos_838.parts.i.lean#L7-L22) compares logarithms using a finite table and adapts Qin Zhao’s formalization. The [file for part (ii)](https://github.com/lefttosolve2/open-math-agents/blob/6f4821596c99a2d13fe9a782681ad4d7bd0c7bec/proofs/Erdos838.erdos_838.parts.ii.lean#L4-L21) credits Zhao, names the paper by Howe, Huffman, Kohlmeyer and Kruer as its mathematical source, and lists Davis’s chain bound as prior work. These credits concern different steps.

**Lower bound for the total count.** With $`f(N)`$ the minimum number of nonempty convex subsets, we obtain

```math
 \liminf_{N\to\infty}\frac{\log_2 f(N)}{(\log_2 N)^2}
 \ge\frac{1056250}{4215849}>0.25054 .
```

This improves the lower coefficient $`1/4`$ from double counting. Savova’s upper coefficient was $`1/2`$. These are historical bounds.

**Subsequent bounds for the total count.** [Carlos Ibáñez Sánchez](https://doi.org/10.5281/zenodo.25490913) reported $`3267/13000\le c<0.466`$ on 21 December. The [23 December Palomar record by wispiANt](https://data.palomar-registry.org/entries/PALOMAR-2026-12-23-000009-v1.json) gives computability of the limit and $`3/8\le c\le0.45373338733412`$. [Alejandro Perez-Valseca’s 28 December manuscript](https://github.com/alejandroperezvalseca/erdos-838/tree/739277457f26bce308f05867a3c115c7485bfb50/sharper-bounds) reports $`0.393634<c\le0.44326`$. Its lower bound depends on intermediate arguments of Howe and coauthors. The last pair of estimates is unrefereed and separate from the fixed-size density question.

Let $`L=\log_2 N`$. The [chain-count reduction](LOWER.md) compares the minimum number of convex subsets with the minimum product of the numbers of cups and caps over all point sets. Their base-two logarithms differ by $`O(L^{3/2}\sqrt{\log L})`$. Dividing by $`L^2`$ gives the same convergence question for either minimum. [Sources, scope and author checks](LOWER-REVIEW.md) · [Research proof](https://github.com/1337isnot1337/solved-conjectures/blob/2ced98d1201999cb23bfea6cda4767d712fa2ce2/research/erdos-hammer-838/LOWER.md)

**Sharp bound for trees of clusters.** Partition recursively to singletons with at most $`N^{o(1)}`$ children per node. For each child require that each point in a sibling lies above all lines through pairs in that child or below all of them. There is no balance condition, and the children may interleave in horizontal order. The minimum log count in this class is $`(1/2+o(1))L^2`$. The proof also restricts the families of clusters that an unrestricted near-minimizer can contain if the general lower coefficient is below one half. [Proof](CLUSTERS.md) · [Scope, priority and tests](CLUSTERS-REVIEW.md) · [Research record](https://github.com/1337isnot1337/solved-conjectures/blob/2edeff3b0394624d645a952f948ee49927f81eef/research/erdos-hammer-838/CLUSTERS.md)

## Proofs

- [Lower bound by counting chains at two resolutions](LOWER.md)
- [The sharp coefficient for interleaved cluster trees](CLUSTERS.md)
- [Exact convex probabilities in the binary limit](BINARY-LIMIT.md)
- [Extremal density from balanced substitutions](DENSITY.md)
- [Varying templates](FLAT-SUBSTITUTION.md)
- [Earlier finite upper construction](STEEP-SUBSTITUTION.md)
- [Earlier size-profile recurrence](COUNT-PROFILE.md)

**Reproducible check.** Enumeration of planar subsets and exact limit coefficients. Run `python3 results/erdos-hammer-838/check_binary.py` from the repository root. [Verifier](check_binary.py) For the new lower bound, run `python3 results/erdos-hammer-838/check_lower.py` to verify the rational matrix certificate used in the proof. It also checks threshold counts and the numbers of inputs giving the same hull in finite configurations. [Certificate and hull checks](check_lower.py)

Run `python3 results/erdos-hammer-838/check_clusters.py` to check the marked chain lengths, their encodings and the turns when an internal chain replaces a representative. [Cluster checker](check_clusters.py)

**Review record.** Independent proof review is pending. [Discussion and checks](https://github.com/1337isnot1337/solved-conjectures/issues/832) · [Original research files](https://github.com/1337isnot1337/solved-conjectures/tree/17fbd24838da0aff7b8081d6338b5e03d601893b/research/erdos-hammer-838).

If you use these results, please credit the authors of the original problem and the proof you use, and cite [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof in this repository](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-hammer-838/BINARY-LIMIT.md).

## Prove2Me submissions

- [The actual binary order-type limit has the exact recurrence and exponent](../../integrations/prove2me/missions/erdos-hammer-838/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_84/hex_3c/Sol_Prove2MeErdosHammerConvexDensities_binary_probability.lean) · [@soup](https://prove2.me/submissions/1d3489be-8acd-4628-9ddc-61757c98f6eb) · 2026-12-18

**Supporting statements**

- [Minimum limiting density has decay exponent at least one half](../../integrations/prove2me/missions/erdos-hammer-838/extremal-density.lean) · [@soup](https://prove2.me/submissions/97d3651a-140e-4caa-82d2-e6e4f1233b5e) · 2026-12-20 · [Lean proof](../../integrations/mission-proofs/live/side/erdos-hammer-838/extremal-density.lean)

  For each k ≥ 3 the minimum fraction of convex k-subsets among n planar points in general position has a limit as n grows, and for every ε > 0 that limit is at most 2^(−(1/2 − ε)k²) for all sufficiently large k. @soup formalized the balanced Erdős–Szekeres substitution argument of OpenAI Codex and Cinna Davis. Nikol Savova supplied earlier substitution counts for the finite problem. [Source](https://github.com/1337isnot1337/solved-conjectures/blob/44df818f6acde0c803cbca15127bdb5a27190054/results/erdos-hammer-838/DENSITY.md) · [Separate proof](https://github.com/1337isnot1337/solved-conjectures/blob/f45f1798363a3cce6d38e6bf541cadf6a6bc16fb/integrations/mission-proofs/extremal_density.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Minimum limiting density has decay exponent at least one half](../../integrations/prove2me/missions/erdos-hammer-838/extremal-density.lean) · [Lean proof](../../integrations/mission-proofs/extremal_density.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. This is the decay bound for the minimum limiting density, not the binary-limit goal above. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
