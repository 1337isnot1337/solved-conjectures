# How close can one get to the Ajtai–Komlós–Szemerédi bound?

[Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1531) · [Proof](proof.md) · [Sparse-pair estimate](sparse-pairs.md) · [Source audit](sources.md) · [Checks and limitations](review.md)

**Research candidate, 11 December 2026. Partial result.** For every fixed integer $s\ge4$ and large $t$, the proposed inequality is

```math
 r(s,t)\ \ge\ c_s
 \frac{t^{s-1}}{(\log t)^{s-2}(\log\log t)^{2(s-1)}}.
```

The goal is the same inequality **without** the factor $(\log\log t)^{2(s-1)}$. For example the proposed bound for $r(4,t)$ still loses $(\log\log t)^6$. For each fixed $\eta>0$ the displayed factor is eventually smaller than $(\log t)^\eta$. A fixed-exponent bound for every $\eta>0$ by itself does not imply this rate.

The candidate uses the ordered flag construction of Bradač and the entropy and geometric methods of OpenAI. It replaces an all-vertices success requirement in a moment calculation by repairing an exceptional set. It then uses two overlapping partitions, a joint information inequality for all sampled positions, and a balanced tree of geometric tests. These changes permit a number of rounds growing with $t$ while losing only a small total fraction of the selected flags.

This package is a written derivation with a self-audit. There is no independent mathematical review or Lean verification of the change of parameters. Do not count it as a resolution of the constant-factor problem or of any of the earlier numbered Erdős questions.

An [auxiliary line-count argument](high-hit.md) addresses a separate obstacle in dimension three. It applies even when a target has no known rank or marginal bounds.

A [direct sparsity reduction](sparse-reduction.md) in projective dimension three bounds the number of frequently hit positions simultaneously in all consistent subsequences. The same note tracks entropy after removing positions that can be reconstructed in order and uses the first exposed hit to control later tests. The remaining low-incidence problem is open here.
