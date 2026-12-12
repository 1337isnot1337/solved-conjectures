# Billey–Konvalinka–Swanson’s tableau log-concavity conjecture

**Proposed full solution of [Conjecture 8.4](https://arxiv.org/pdf/1905.00975#page=25).** For a uniformly chosen partition of $`n`$, count standard Young tableaux of that shape by major index. The probability that the resulting coefficient sequence fails log-concavity is $`\exp(-\Theta(\sqrt n))`$. In fact all interior inequalities are strict outside an exceptional set of this order.

The [proof](PROOF.md) shows that having many hooks of each short length and no very large hook suffices. The [random partition argument](SHAPES.md) verifies these conditions with exponentially small exception probability. The analytic step uses [one contour displacement near the center](CENTER.md) and [direct estimates in both tails](TAILS.md).

See the [source, checks and scope](AUDIT.md), [exact examples](check_shapes.py) and [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1700). Written proof with author checks. No independent review or Lean verification.

[Original research package](https://github.com/1337isnot1337/solved-conjectures/tree/4299ea4f700ac03abe90d1ebba55b4e41779eb52/research/bks-tableau-log-concavity).
