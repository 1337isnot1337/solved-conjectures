# Source and proof checks for the residue construction

OpenAI Codex and Cinna Davis, 26 December 2026

## Scope

Erdős and Turán ask whether the number of representations as a sum of two members of an asymptotic basis must be unbounded. See question (2) on p. 215 of <https://old.renyi.hu/~p_erdos/1944-02.pdf#page=5> and Erdős problem 28 at <https://www.erdosproblems.com/28>. Translation between positive and nonnegative integers preserves the question. Counting both orders changes multiplicities by at most two.

The theorem constructs **one** basis of positive integers. It has square-root growth, ordered counts at most a constant times $`\log n/\log\log n`$ for large $`n`$, and $`O(\sqrt Q)`$ occupied classes for the entire set at each modulus in a strictly increasing divisibility chain. The construction chooses the chain. It does not give a bounded-count basis. Section 8 shows why even a bounded mean square would be impossible with this residue condition. The unrestricted question remains open.

## Prior work and search limits

Asaka Astronage already obtained the thinness and pointwise bounds together in *A thin asymptotic basis with sublogarithmic representation function*, 4 December 2026, <https://hexagonmath.org/pdf/2612.00888v1>. Sections 2–5 there supply the parabola tables, linear projections, exponential estimate by prefix and correction for carries. The paper credits Tang and Chen for the plane construction. Our proof needs a common table for a family of inputs, including short windows of future digits. The estimates for those windows and the shifts attached to groups of low labels allow the pointwise bound to survive a sum over many possible low pairs.

The additional finite result gives two complementary subsets of a cyclic group, each within a prescribed factor $`1+\varepsilon`$ of square-root size for arbitrarily large groups. Both self counts and the mixed count are bounded in terms of $`\varepsilon`$. The first large part uses the Bose–Chowla construction, described at <https://arxiv.org/abs/2104.12711>. For the other part a prime-field linear space supplies the needed line intersections. The separate polynomial calculation controls self products and nontrivial ratios. All finite estimates used here are proved in the manuscript.

The two-set construction at <https://hexagonmath.org/pdf/2611.00758v1> controls mixed counts for infinite additive complements. Ignacio Rosales's work at <https://github.com/Iro007/erdos-problem-28> gives spacing and enumeration control for a thin basis with sublogarithmic counts. The earlier residue obstruction at <https://github.com/1337isnot1337/solved-conjectures/issues/379#issuecomment-7605247457> concerns a necessary condition under a bounded mean square. These statements differ from imposing square-root support on the entire basis along a chain while retaining the sublogarithmic upper bound.

The 26 December search covered both project branches, the issue and pull request history, <https://www.erdosproblems.com/forum/thread/28>, the prior audit at <https://github.com/1337isnot1337/solved-conjectures/blob/e27443ab956ecdcfd5eef8e22b917834d36c2bf2/results/erdos-turan-additive-basis/AUDIT.md> and updates from arXiv, OpenAlex and Semantic Scholar citation records, DataCite, Hexagon, Palomar, GitHub and formal libraries. Search terms included additive complements, efficient cyclic coverings, bounded self and mixed representations, thin bases, occupied residue classes and sparse projections. Abstracts and citation records were incomplete. The Conjectures.io catalogue did not respond and the Ulam problem PDF was unavailable. No earlier proof of the combined statement was identified in this bounded search.

## Mathematical review

A separate OpenAI Codex reviewer on 26 December 2026 found the three source arguments sound for the stated partial theorem. The review covered the following SHA-256 versions before consolidation.

| Argument | SHA-256 |
| --- | --- |
| Finite alphabets | `3f85e9025177aaaf88ce4026f22007a7058b3be3515c4df8d88f4a2628489dfa` |
| Family and window estimates | `34010a41c401428b8aa3b6d934457fdabd415bf4fd2a64787af616e93f5a9de6` |
| Grouped shifts and assembly | `4ca660433f5aee1f0898065a617246ad9bb314e3877c65f97f8f4eb4066fcb14` |

The reviewer checked the projective parameter count, the two pole calculations including a zero first coordinate of the target, the exceptional coset and the summability of the alphabet size losses. In the common projection estimate the depth-four variance exponent is $`41+64/1000`$. The triple exponent is negative at depth 29. These inequalities leave room for the extra family of earlier sets. For the final three planes the independent variables are the contributions of the starting prefixes to an upper bound on the count. Different targets need not be independent.

The review also checked that label groups refine, the low-pair lists have no repeated first or second label, the window estimate counts repeated residues in different windows separately, and conditioning on the successful earlier-stage bounds costs at most a factor of two. The next modulus is chosen only after fixing all thresholds. Across levels the first integer fixes the second, so the estimate for the next alphabet pays for every higher level at once.

The proof is written and uses no computational certificate. The independent review applies to the source arguments identified above. The consolidated exposition has no Lean verification or external referee report.
