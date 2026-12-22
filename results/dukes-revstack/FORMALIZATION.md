# Lean verification of Dukes’s revstack interlacing conjecture

Lean proves [Dukes’s Conjecture 5.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p2/pdf/) for every $`n\ge3`$, with no hypothesis left open. [Main module](../../lean/Conjectures/DukesRevstackAllOrders.lean) · [Written proof](PROOF.md).

## Main theorem

**Lean excerpt**

```lean
theorem dukes_conjecture (n : ℕ) (hn : 3 ≤ n) : literalInterlaces n
```

The full name is `DukesRevstackAllOrders.dukes_conjecture`. The predicate `literalInterlaces n`, defined in [DukesRevstackCutCertificate](../../lean/Conjectures/DukesRevstackCutCertificate.lean), says the following. There are $`n-1`$ strictly increasing negative numbers $`a_i`$ and $`n`$ strictly increasing negative numbers $`b_i`$ with
```math
W_n(x)=x\prod_{i=1}^{n-1}(x-a_i),\qquad W_{n+1}(x)=x\prod_{i=1}^{n}(x-b_i),\qquad b_i\lt a_i\lt b_{i+1}\quad(1\le i\le n-1).
```
So both polynomials have only simple real roots, zero is a root of both, and their negative roots strictly interlace.

Here $`W_n`$ is `revstackDescentPolynomial n (n-2)`, the sum of $`x^{1+\mathrm{des}(w)}`$ over the permutations $`w`$ of $`0,\dots,n-1`$ that $`n-2`$ passes of the revstack map turn into the increasing word. The [revstack map](../../lean/Conjectures/DukesRevstackSort.lean) sends a word $`LmR`$ with maximum $`m`$ to the image of $`R`$, then the image of $`L`$, then $`m`$.

## The Prove2Me form

`DukesRevstackAllOrders.negative_roots_interlace` is the statement of the [Prove2Me mission](../../integrations/prove2me/missions/dukes-revstack/goal.lean): for every $`m\ge2`$ it gives the same factorizations and interlacing for the sizes $`m+1`$ and $`m+2`$. The module [Mission](../../lean/Conjectures/DukesRevstackAllOrders/Mission.lean) restates the [mission’s definitions](../../integrations/prove2me/Definitions/Def_Prove2MeDukesRevstack.lean) in its own namespace. There the sorting map has a fuel argument, and the polynomial is a sum over `Equiv.Perm (Fin n)`. The theorem `Mission.revPoly_eq` proves that this polynomial equals `revstackDescentPolynomial n (n-2)` for every $`n`$.

## How the proof is assembled

Let $`E_n`$ denote the unshifted Eulerian polynomial, $`a=\lfloor(n-1)/2\rfloor`$ and $`b=\lfloor n/2\rfloor`$.

1. **Enumeration, every $`n\ge3`$.** The [enumeration theorem](../../lean/Conjectures/DukesRevstackEnumeration.lean) characterizes the permutations that fail the penultimate pass and counts their descents: $`W_n(x)=x\big(E_n(x)-xE_a(x)E_b(x)\big)`$.
2. **Transitions from $`3\to4`$ through $`127\to128`$.** [`finite_interlacing`](../../lean/Conjectures/DukesRevstackFiniteInterlacing.lean) proves these 125 cases from exact integer sign certificates.
3. **Induction step.** [`reducedRevstack_interlace_step`](../../lean/Conjectures/DukesRevstackInterlacing.lean) passes from $`n`$ to $`n+1`$ if `RemainderDominated n` holds, a strict inequality at every negative root of $`W_n(x)/x`$.
4. **The inequality for every $`n\ge128`$.** [`remainderDominated`](../../lean/Conjectures/DukesRevstackAllOrders/Dominated.lean) proves `RemainderDominated n`. With $`x=-e^{-t}`$ and $`F_n=S_n+S_aS_b`$ it is $`|F_n'(t)|\gt|S_a(t)S_{b+1}(t)|`$ at every real zero of $`F_n`$. For $`t\ge0`$ this is inequality (5) of the written proof.

## The estimate for $`n\ge128`$

- [Expansions](../../lean/Conjectures/DukesRevstackAllOrders/Expansions.lean): the alternating exponential series of $`S_m`$ for $`t\gt0`$, the expansion over the odd imaginary poles for $`t\ge0`$, and the reflection $`S_m(-t)=(-1)^{m-1}S_m(t)`$, all for $`m\ge1`$.
- [Bulk](../../lean/Conjectures/DukesRevstackAllOrders/Bulk.lean): the case $`t\ge0`$, $`t^2+\pi^2\le10(n+1)`$, from the nearest pair of poles.
- [Endpoint](../../lean/Conjectures/DukesRevstackAllOrders/Endpoint.lean): the case $`t\gt0`$, $`t^2\ge9n`$, from a largest term of the exponential series and its two neighbours.

Lean follows the plan of the written proof with these changes:

- The pole expansion is not proved by a contour integral. For $`t\gt0`$ it is imported from the modules for Rossi’s permutohedron conjecture ([poles](../../lean/Conjectures/RossiPermutohedronPoles.lean)), and continuity gives $`t=0`$. The [series](../../lean/Conjectures/RossiPermutohedronNearSeries.lean) and the [reflection](../../lean/Conjectures/RossiPermutohedronReflection.lean) also come from those modules.
- Near the poles, Lean works with real and imaginary parts instead of the angle $`\theta`$. Its constants differ from (8) and (9).
- In the endpoint case, Lean uses both neighbours of the largest term and bounds their product, instead of choosing a partner.
- Negative $`t`$, that is $`x\lt-1`$, is handled by the reflection of $`S_m`$ instead of the reciprocity of $`W_n`$.

## Scope

The theorem covers the whole range $`n\ge3`$ of the written result. The printed degenerate case $`n=2`$, where the polynomial is $`x`$, is outside it. Dukes’s separate conjectures on general revstack real-rootedness and on sorting are not claimed.

## Receipts

The main module builds with the pinned toolchain. `#print axioms` lists `propext`, `Classical.choice` and `Quot.sound` for both theorems, and the modules contain no `sorry` and no native computation.

The following receipts are for the earlier parts, items 1 to 3 above. They do not cover the estimate for $`n\ge128`$ or the two final theorems.

- The [finite proof on research](https://github.com/1337isnot1337/solved-conjectures/commit/a9899dfa9a3cdfdcfaeac0a5d0aa33dd5a193218) supplies the rows and signs. The [kernel replay](../../docs/verification/shared-lean-20261218.md#dukesrevstackfiniteinterlacing) checks the finite proof with its 47 project modules and audits 8,166 declarations.
- The earlier research and publication runs each compiled 14 project modules. Each audited 279 declarations, including 243 theorems, 89 private declarations and 12 explicitly required endpoints. The publication run used a separate stock kernel checker process for each module. The permitted axioms were propositional extensionality, classical choice and quotient soundness. [Kernel receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/dukes-revstack/verification/lean-receipt.json).
- The original [Python checker](check.py) tests the same 125 finite transitions by exact rational signs. The Lean proof does not depend on it.
