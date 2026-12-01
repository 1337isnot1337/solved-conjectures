# Lean verification of the Németh–Seberry–Shu disproof

Lean proves both that $V(p)/p\to\infty$ along the primes and that $V(p)\ge cp^2$ for an absolute $c>0$ and all sufficiently large primes. Here $V(p)$ counts distinct values of Mathlib's `Matrix.permanent` over every binary circulant of order $p$. [Lean source](../../lean/Conjectures/NemethSeberryShu.lean) · [Original conjecture, p. 171](https://documents.uow.edu.au/~jennie/WEBPDF/071_1979.pdf#page=1).

| Lean theorem in namespace `NemethSeberryShu` | Statement |
| --- | --- |
| `tendsto_permanentCount_div_prime` | The ratio tends to infinity along prime orders. |
| `no_eventual_linear_bound` | The conjectured eventual linear upper bound is false. |
| `quadratic_lower_bound` | There are absolute constants $c>0$ and $N$ such that $V(p)\ge cp^2$ for every prime $p\ge N$. |
| `nearFull_permanent_families` | Each near-full row sum has at least $\lfloor p/W\rfloor$ pairwise distinct permanents for a fixed positive integer $W$ and all sufficiently large primes. |

The [finite rook proof](../../docs/nss/near-full-finite-rook.md) derives the permanent estimate within Lean on the interval $1-1/8192\le k/p\le1-1/16384$. It evaluates the pairing contribution using the exact Fourier modes, bounds the remaining terms by $O(1/p)$, and uses single-element exchanges to obtain linearly many distinct values at each of linearly many row sums. The prime-order congruence then keeps the row counts disjoint. The original [written proof](PROOF.md) uses the McCullagh–Divoux–Wang asymptotic on a different interval. The [written quadratic refinement](../../docs/nss/quadratic-refinement.md) gives the additional per-row bound for all $p/3\le k\le2p/3$.

Cinna Davis and GPT-6.2 Astra are credited with the original disproof. Evi Németh, Jennifer Seberry and Michael Shu posed the conjecture. The modular congruence is the binary case of Brualdi and Newman's Theorem 3.2. An independent review checked the near-full argument against the original prime-order counting statement, the hypotheses of the uniform estimate, and the two asymptotic endpoints. [Congruence source](https://nvlpubs.nist.gov/nistpubs/jres/69B/jresv69Bn3p159_A1b.pdf) · [Earlier external review by Yair Lavi](https://yair-lavi.com/mincs-list/conjecture-27/index.html).

## Verification

The pinned target checks rebuild the full 32-module local closure, audit all 667 owned declarations, including 243 private declarations, and replay the closure with the stock Lean kernel. The receipt requires 29 named endpoints. The allowed axioms are `propext`, `Classical.choice`, and `Quot.sound`. [Full verification receipt](verification/full/receipt.json) · [Runnable audit source](verification/full/TargetAudit.lean).

Run from the repository root with the pinned Mathlib cache installed.

```bash
python3 scripts/verify_lean_target.py \
  --root Conjectures.NemethSeberryShu \
  --per-module-replay \
  --require NemethSeberryShu.tendsto_permanentCount_div_prime \
  --require NemethSeberryShu.no_eventual_linear_bound \
  --require NemethSeberryShu.quadratic_lower_bound \
  --require NemethSeberryShu.nearFull_permanent_families \
  --out /tmp/nemeth-seberry-shu-lean
```

The earlier scoped [counting receipt](verification/counting/receipt.json) and [spectral receipt](verification/spectral/receipt.json) record the [25 November checkpoint](https://github.com/1337isnot1337/solved-conjectures/tree/69a8cd0aaeb7de8eada373f9e24c19120e84df3c/results/nemeth-seberry-shu).
