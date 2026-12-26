# López Pouso–Segura's node conjecture

**Lean status:** complete. One exact two-node Gauss–Legendre example refutes the upper bounds in Conjectures 3 and 7. The stronger eventual violation in even degrees remains a separate claim. [Prove2Me](https://prove2.me/submissions/4cf72ba7-1a98-45bf-81d9-fed281d216b7).

The strict upper inequalities in published Conjectures 3 and 7 are false. One exact two-point Gauss–Legendre rule disproves both. For Conjecture 3, a controlled asymptotic expansion also proves failure at the smallest positive node for every sufficiently large even degree.

With $`\kappa=n+1/2`$, primary node $`x_i`$ and the source's secondary node $`z_i`$, the conjectured bound is
```math
\frac{x_i}{z_i}-1<\frac{\pi^2}{12\kappa^2}.
```
For $`n=2`$ the relevant ratio equals $`2/\sqrt3-1>1/7>\pi^2/75`$. For $`n=2m\to\infty`$, the stronger obstruction is
```math
\frac{x_{m+1}}{z_{m+1}}
=1+\frac{\pi^2}{12\kappa^2}
+\frac{\pi^4}{120\kappa^4}+O(\kappa^{-6}).
```
The positive fourth-order term rules out an eventual version of the exact upper bound. The leading asymptotic constant is unchanged.

Source: Óscar López Pouso and Javier Segura, *Uniform relations between the Gauss–Legendre nodes and weights*, Journal of Inequalities and Applications (2025), article 40, [published full text](https://link.springer.com/article/10.1186/s13660-025-03283-w), Sections 4.1 and 4.3.

- [Complete disproof](PROOF.md)
- [Independent mathematical audit](AUDIT.md)
- [Source and prior-resolution audit](SOURCES.md)
- [Research discussion, issue 184](https://github.com/1337isnot1337/solved-conjectures/issues/184)

The Legendre equation, weight formula, gamma-ratio asymptotics and prior general node/weight expansions are credited as existing mathematics. The contribution is their explicit contradiction to the published strict upper bounds. The two related assertions count as one package. The separate [Bessel-limit package](../lopez-pouso-segura-bessel/) concerns different limits and is compatible with this disproof.

The complete disproof passed independent internal review. No earlier explicit refutation was found in the documented search. A related inaccessible full text remains an explicit priority-audit limit.

**Shared Lean package.**

The exact two-node disproof is checked in [`Conjectures.LopezPousoSegura`](../../lean/Conjectures/LopezPousoSegura.lean), including the roots, weights, cubic quadrature and both inequalities. Strict compilation and isolated kernel replay passed; the eventual-even-degree strengthening and combined repository gate remain pending. An [external Lean proof](#external-lean-proof-of-a-mission-statement) of the violation at the smallest positive node in all sufficiently large even degrees is recorded separately.

## Prove2Me submissions

- [Both inequalities fail on the exact two-node rule](../../integrations/prove2me/missions/lopez-pouso-segura-quadrature/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_4e/hex_96/Sol_Prove2MeLopezPousoSeguraNodes_two_node_counterexamples.lean) · [@Nickrobbins95](https://prove2.me/submissions/4cf72ba7-1a98-45bf-81d9-fed281d216b7) · 2026-12-09

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.

## External Lean proof of a mission statement

[Violation at the smallest positive node in all sufficiently large even degrees](../../integrations/prove2me/missions/lopez-pouso-segura-quadrature/eventual-even-failure.lean) · [Lean proof](../../integrations/mission-proofs/eventual_even_failure.lean) by [Jaaaayden](https://github.com/Jaaaayden) using Claude Opus 5.6. For every sufficiently large even degree $`2m`$, the smallest positive Gauss–Legendre node $`x`$ and its secondary node $`z`$ satisfy $`x/z-1>\pi^2/(12\kappa^2)`$ with $`\kappa=2m+1/2`$, so the strict upper bound of Conjecture 3 fails there. Conjecture 7 and the fourth-order asymptotic expansion are not part of the statement. [Source and checks](../../integrations/mission-proofs/README.md#reproduce-the-checks).
