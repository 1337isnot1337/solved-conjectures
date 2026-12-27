# Commensurators of free pro-p groups: simplicity and determinants

> [!IMPORTANT]
> **Unreviewed, 27 December 2026.** The [proof](PROOF.md) has been checked by its author only. Independent readings have been requested. Do not cite it as established.

The questions are from Section 12 of [Barnea, Ershov, Le Boudec, Reid, Vannacci and Weigel](https://arxiv.org/pdf/2507.04120v3#page=54). Here $`\mathbf F`$ is a non-abelian free pro-$`p`$ group of finite rank $`d`$.

| Question | Status here |
| :--- | :--- |
| 7(a), 7(b): is $`\mathrm{SAut}(\mathbf F)`$ abstractly or topologically perfect? | No, for every $`p`$ and $`d`$. The determinant on the abelianization of $`\Phi(\mathbf F)`$ is a continuous homomorphism to $`\mathbb Z_p^\times`$ with infinite image. |
| Remark 7.13: is $`\mathrm{SAut}(\mathbf F)\subseteq\mathrm{SAut}(U)`$ for open characteristic $`U`$? | No, already for $`U=\Phi(\mathbf F)`$. |
| Order of $`\mathrm{Comm}(\mathbf F)/\mathrm{SComm}(\mathbf F)`$ | $`p-1`$ if $`p`$ and $`d`$ are odd, $`(p-1)/2`$ if $`p`$ is odd and $`d`$ is even, 1 if $`p=2`$. |
| 6(a): is $`\mathrm{Comm}(\mathbf F)`$ abstractly simple? | No if $`p\ge5`$, or if $`p=3`$ and $`d`$ is odd. Open here for $`p=2`$, and for $`p=3`$ with $`d`$ even. |
| 6(b): is $`\mathrm{Comm}(\mathbf F)`$ virtually simple? | Open. This is the main remaining target. |

- [PROOF.md](PROOF.md): statements and proofs
- [check_determinants.py](check_determinants.py): exact integer checks of the determinant formulas in small cases, not part of the proof
- Tracking issue: [#3208](https://github.com/1337isnot1337/solved-conjectures/issues/3208)
