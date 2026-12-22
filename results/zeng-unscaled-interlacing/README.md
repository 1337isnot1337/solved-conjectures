# Zeng’s unscaled interlacing question

**Lean status:** full. All unscaled consecutive Narayana rows have strictly interlacing negative roots on the full parameter interval. The proof gives the stronger factor q² and accounts for every root in the ordered lists. [Lean source](../../lean/Conjectures/ZengUnscaledInterlacing.lean) · [Scope, credit and checks](../../docs/verification/shared-lean-20261218.md#zengunscaledinterlacing)

Jiang Zeng asks whether consecutive original rows of his two-parameter Narayana kernel have strictly interlacing negative zeros. The [proof](proof.md) gives a stronger bound for every degree, every $0<q<1$ and every $\theta>-1$. If $r_{n,i}$ is the $`i`$th smallest root magnitude, then

```math
r_{n+1,i}\lt r_{n,i}\lt q^2r_{n+1,i+1}.
```

The argument factors the coefficients into simple dilations and uses the reciprocal symmetry of each original row. The independent review checked the infinite-product and strictness steps, reran the signed remainder checks, and certified another 176 indexed inequalities by rational root isolation. [Review receipt](https://github.com/1337isnot1337/solved-conjectures/issues/792#issuecomment-7192093300) [Version 2, closing question 1](https://arxiv.org/abs/2610.28691v2) · [Source audit](sources.md) · [Issue 792](https://github.com/1337isnot1337/solved-conjectures/issues/792)

Run `python3 results/zeng-unscaled-interlacing/check.py` from the repository root. Exact signed polynomial remainders test both strict interlacings, including the factor $q^2$, with rational parameters. [Verifier](check.py)

## Citation

If you use this proof or its exact check, please credit OpenAI Codex and Cinna Davis, cite this proof and the project, and cite Jiang Zeng for the kernel and original question. [Cinna Davis](https://itsdavis.com/) · [Proof record](https://github.com/1337isnot1337/solved-conjectures/blob/01123eea5516ad43f09d92173d8cefed0e9ae190/results/zeng-unscaled-interlacing/proof.md) · [Zeng’s paper](https://arxiv.org/abs/2610.28691v2)

## Prove2Me submissions

- [Strict interlacing with a uniform factor q²](../../integrations/prove2me/missions/zeng-unscaled-interlacing/goal.lean) · [Lean proof](../../integrations/mission-proofs/formalpedia/Solutions/hex_b3/hex_26/Sol_Prove2MeZengUnscaled_unscaled_root_separation.lean) · [@solvestairs](https://prove2.me/submissions/729924d6-a68b-43d5-bcc0-9b10e9fd64a3) · 2026-12-19. Credits the dilation argument in the written proof and uses finite induction to obtain strict separation.

The [proof archive](../../integrations/mission-proofs/) records the sources and verification scope.
