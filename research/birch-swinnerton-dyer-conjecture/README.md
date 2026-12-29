# Birch and Swinnerton-Dyer's conjecture

**Source update, 29 December 2026.** [OpenAI’s 25 December preprint](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/preprints/The-strong-Birch-and-Swinnerton-Dyer-conjecture-for-elliptic-curves-over-Q-December-25-2026/paper.pdf#page=1) claims the strong Birch and Swinnerton-Dyer formula for every elliptic curve over $`\mathbb Q`$. This includes both rank equality and the leading coefficient asked about below. I compared the statement with this note. I have not verified the argument. The earlier search and suggestions below predate that claim.

**Rank versus the leading coefficient.** [OpenAI’s release history](https://github.com/openai/math/blob/0364b3e06d1c3b91010358658966a9ae79491f15/history.md#L7-L28) distinguishes the rank result from the later strong formula. [Tokuhiro Eto](https://hexagonmath.org/pdf/2612.05339v1#page=1) examines a Riemann-hypothesis argument within the earlier rank formalization. He identifies a classical comparison of internally defined zeta functions with the usual ones that his account does not formalize. This paper provides no independent check of the leading coefficient in the December 25 claim.

## Original research question

For an elliptic curve $`E/\mathbb Q`$, Birch and Swinnerton-Dyer predict

```math
\operatorname{rank}E(\mathbb Q)=\operatorname{ord}_{s=1}L(E,s),
```

together with an explicit leading-coefficient formula involving the regulator, periods, Tamagawa factors, torsion, and the Tate–Shafarevich group.

See the [Clay Mathematics Institute problem page](https://www.claymath.org/millennium/birch-and-swinnerton-dyer-conjecture/) for the official problem statement.

## Prior art

The rank statement and the finiteness of the Tate–Shafarevich group are proved for analytic rank (0) and (1) through work of Gross–Zagier and Kolyvagin. Large families and positive-proportion results are known, including work on quadratic twists. These are substantial partial results, not the all-curves theorem.

The strong formula is strictly more than equality of ranks: it identifies the leading Taylor coefficient of (L(E,s)) at (s=1) with arithmetic invariants. A proof of only a rank bound, a Selmer-corank-one case, or a density-one family would not settle BSD.

## What the original search left unresolved

The search did not establish either the rank formula for arbitrary analytic rank $`r`$ or the full leading-term identity. The hard arithmetic inputs are controlling Mordell–Weil generators and the Tate–Shafarevich group in every rank while matching the analytic normalization exactly.

## Historical research checkpoint

A valid next target is a source-audited extension beyond analytic rank (1) that preserves the full leading-term constants, or a theorem reducing the universal formula to a precise finiteness-and-descent statement for the Tate–Shafarevich group. Conditional or family-specific results must remain labeled as such.

This project note contains no proof of the general conjecture.
