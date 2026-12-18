# Lean verification of Dukes’s revstack descent polynomials

Lean constructs the descent polynomial from actual permutations that sort within $n-2$ revstack passes. It proves Dukes’s Eulerian formula for every $n\ge3$, proves that the reduced polynomial is monic of degree $n-1$, and verifies every strict interlacing transition through order 128. [Dukes’s Conjecture 5.6](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v21i2p2/pdf/) · [Written proof](PROOF.md).

Let $E_n$ denote the unshifted Eulerian polynomial, $a=\lfloor(n-1)/2\rfloor$ and $b=\lfloor n/2\rfloor$. The literal descent polynomial satisfies
```math
W_n(x)=x\big(E_n(x)-xE_a(x)E_b(x)\big).
```
The proof characterizes exactly which permutations fail the penultimate sorting pass and then counts their descents. For $n=3$ and $n=4$, Lean obtains two and three distinct negative roots respectively, proves their strict interlacing, and accounts for the common zero root. [Enumeration](../../lean/Conjectures/DukesRevstackEnumeration.lean) · [Interlacing theorem](../../lean/Conjectures/DukesRevstackFiniteStart.lean).

For a general order, a separate Lean theorem gives strict interlacing from an inequality bounding the remainder at every negative root of the reduced polynomial. The written proof supplies the uniform analytic estimate and the original Python verifier checks all 125 transitions from $3\to4$ through $127\to128$ by exact rational signs. Lean now proves [the same 125 transitions](../../lean/Conjectures/DukesRevstackFiniteInterlacing.lean) for the literal descent polynomials without the analytic hypothesis. [Root inequality](../../lean/Conjectures/DukesRevstackInterlacing.lean) · [Exact finite checker](check.py).

The [finite proof on research](https://github.com/1337isnot1337/solved-conjectures/commit/a9899dfa9a3cdfdcfaeac0a5d0aa33dd5a193218) supplies the rows and signs. The [new kernel replay](../../docs/verification/shared-lean-20261218.md#dukesrevstackfiniteinterlacing) checks the proof with its 47 project modules and audits 8,166 declarations. The statement for transitions starting at order 128 and above still needs the uniform estimate.

The earlier research and publication runs each compiled 14 project modules. Each audited 279 declarations, including 243 theorems, 89 private declarations and 12 explicitly required endpoints. The publication run used a separate stock kernel checker process for each module. The permitted axioms were propositional extensionality, classical choice and quotient soundness. [Kernel receipt](https://github.com/1337isnot1337/solved-conjectures/blob/7ab4f7d87840/results/dukes-revstack/verification/lean-receipt.json).
