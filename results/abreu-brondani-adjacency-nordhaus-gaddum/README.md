# Abreu–Brondani–de Lima–Oliveira’s adjacency Nordhaus–Gaddum conjecture

For every simple graph on at least two vertices, the sum of its second-largest adjacency eigenvalue and that of its complement is at most $`-1+\sqrt{n^2/2-n+1}`$. Equality requires four equally sized vertex classes arranged along a path, with clique endpoints and independent inner classes. The proof also determines the exact maximum spectral spread of a Seidel matrix at every order, giving a stricter bound on the adjacency sum at odd orders. [Theorem and proof](PROOF.md) · [Original Conjecture 17](https://doiserbia.nb.rs/img/doi/1452-8630/2017/1452-86301701123A.pdf#page=11)

Cinna Davis recorded the claim and its sharp Seidel-spread strategy. WadeDavis and Codex reconstructed the complete proof during publication review. A separate mathematical reviewer checked the argument. Verification is by written proof and finite exact spectral checks, without external refereeing. [Original research record](https://github.com/1337isnot1337/solved-conjectures/issues/499) · [Sources and attribution](AUDIT.md) · [Independent review](REVIEW.md)

**Lean status:** full. [`AbreuBrondaniAdjacencyNG.lean`](../../lean/Conjectures/AbreuBrondaniAdjacencyNG.lean) proves the conjectured bound for every simple graph, the sharp Seidel spread bound and its attainment, and equality for the balanced four-block path. [`AbreuBrondaniEqualityCase.lean`](../../lean/Conjectures/AbreuBrondaniEqualityCase.lean) proves that equality holds for no other graph. Only the standard axioms are used. See the [formalization scope](FORMALIZATION.md).

Run `python3 verify.py` from this directory. The checker tests all labeled graphs of orders two through five, every threshold creation word through order ten and all 256 switching sign choices of the order-eight sharp matrix. Integer characteristic polynomials and rational root counts certify the comparisons. [Verifier](verify.py)

## Prove2Me submissions

- [Sharp bound with every equality case](../../integrations/prove2me/missions/abreu-brondani-adjacency-nordhaus-gaddum/goal.lean) · [@vincentmele](https://prove2.me/submissions/a54321b7-67ea-43b0-97a8-db9d439156be) · 2026-12-24 · [Lean proof](../../integrations/mission-proofs/live/abreu-brondani-adjacency-nordhaus-gaddum.lean)

  For every simple graph on n ≥ 2 vertices, the second adjacency eigenvalues of the graph and its complement sum to at most −1 + √(n²/2 − n + 1), with equality exactly for balanced four-block paths with clique endpoints and independent inner blocks. Cinna Davis proposed the Seidel-spread approach, and Wade Davis and OpenAI Codex reconstructed the proof. @vincentmele ported @FarzanAhmedHossain’s Lean bound and equality case, written with Claude Opus 5.5 and 5.6. [Lean source](https://github.com/1337isnot1337/solved-conjectures/blob/f4e0126be714ffb50587353c3adc86b55e4867d5/lean/Conjectures/AbreuBrondaniEqualityCase.lean) · [Inequality](https://github.com/1337isnot1337/solved-conjectures/blob/d76353a4283325baa59de5ede7f09f44fa384170/lean/Conjectures/AbreuBrondaniAdjacencyNG.lean)

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
