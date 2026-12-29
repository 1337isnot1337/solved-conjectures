# Shumyatsky’s conjugate prime-spectrum conjecture

**Proved.** Every finite group $`G`$ contains two conjugate elements whose generated subgroup has the same prime divisors as $`G`$. This answers [Kourovka Notebook Question 17.125](https://arxiv.org/pdf/1401.0300v50#page=123). The proof lifts conjugate pairs through products of simple groups using independent labels on closed walks, and uses an almost-simple generation theorem for the singleton factors.

**Same-day solution.** [Charles O’Neill, Max Kirkby and Astra, Theorem 1](https://charlesponeill.com/maths-releases/conjugate-generation/conjugate-generation.pdf#page=1), also answer Question 17.125 for all finite groups. The [project proof](https://github.com/1337isnot1337/solved-conjectures/blob/bd6c6f5360c80937577a5c689fd008a8741772f6/results/shumyatsky-conjugate-prime-spectrum/PROOF.md) and their [release commit](https://github.com/charlieoneill11/maths-releases/commit/9761a9be99c27b26535599505bf21f64d4a6296e) both date to 25 November 2026. We make no claim about discovery order. Their [general Lean theorem](https://github.com/charlieoneill11/maths-releases/blob/df499d7f102b99d02b0d596fc01eeff966f0b902/conjugate-generation/lean/Shumyatsky/Theorem.lean#L24-L28) uses [four explicit inputs](https://github.com/charlieoneill11/maths-releases/blob/df499d7f102b99d02b0d596fc01eeff966f0b902/conjugate-generation/README.md#L20-L31). The [soluble case](https://github.com/charlieoneill11/maths-releases/blob/df499d7f102b99d02b0d596fc01eeff966f0b902/conjugate-generation/lean/Shumyatsky/Theorem.lean#L67-L72) is proved without those assumptions.

- [Complete proof](PROOF.md)
- [Independent review, sources and attribution](AUDIT.md)

The written proof has been reviewed within the project. [Partial Lean verification](FORMALIZATION.md) establishes the exact finite-group conclusion from four explicit finite-simple-group automorphism and generation inputs. External refereeing is pending.
