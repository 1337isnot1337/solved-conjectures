# Chandran–Di Stefano–Haritha–Thomas–Tuite monophonic product conjecture

**False.** Expand the vertices of a prism into triangles and then subdivide every edge once. For a prism with two cycles of length $s\geq3$, the resulting graph has $15s$ vertices and requires $\lceil13s/2\rceil$ independent monophonic colors. Its complement requires $9s$. At $s=3$ the product is $540$, above the conjectured ceiling $529$. All larger members of the family are counterexamples too.

- [Complete written proof](PROOF.md)
- [Source, priority and review](AUDIT.md)
- [Exact independent finite checker](verify.py), run with `python3 verify.py`
- [Discovery issue #847](https://github.com/1337isnot1337/solved-conjectures/issues/847)

This resolves the monophonic product assertion of Conjecture 9.3, not either general-position assertion. The written proof uses the classical Watkins–Mesner cycle theorem and does not depend on the checker. Outside refereeing remains open.

**Lean status:** full. Lean verifies the whole counterexample family for every prism length $`s\ge3`$, with both exact color counts. [Formal scope and verification receipt](FORMALIZATION.md).

## Prove2Me submissions

- [Exact independent monophonic color counts at every stated order](../../integrations/prove2me/missions/monophonic-product-nordhaus-gaddum/goal.lean) · [@vincentmele](https://prove2.me/submissions/58ef587b-29ab-4c82-b6a4-465d0ee392d9) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/monophonic-product-nordhaus-gaddum.lean)

  For each integer s ≥ 3, a graph on 15s vertices and its complement have independent monophonic chromatic numbers ceil(13s/2) and 9s respectively, so their product exceeds (15s + 1)²/4 and refutes the product assertion of Conjecture 9.3. Cinna Davis’s Lean proof covers the initial prism and all complements. @FarzanAhmedHossain extended it to every prism length with Claude Sonnet 5.6. @vincentmele ported both proofs and showed that the path and coloring definitions agree. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/fa5a66041f44fe6c25c40614dd1145b509caec83/lean/Conjectures/MonophonicPrismFamily.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
