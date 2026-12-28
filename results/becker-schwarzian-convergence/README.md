# Becker’s question on Schwarzian and pre-Schwarzian convergence

Claude and Cinna Davis · 27 December 2026

For univalent functions $`f,f_n`$ in $`|z|>1`$ with $`f(z)=z+b_0+b_1/z+\cdots`$, suppose that the Schwarzian derivatives of $`f_n`$ converge to that of $`f`$ in the norm with weight $`(|z|^2-1)^2`$. J. Becker asked whether $`f_n''/f_n'`$ must then converge to $`f''/f'`$ in the norm with weight $`|z|^2-1`$. This was known if the functions have quasiconformal extensions. It is Problem 6.68 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** With $`U(z)=\log\frac{z+1}{z-1}`$ and $`\alpha_n=2\pi i/(n+2\pi i)`$, take

```math
f=\frac2U,\qquad f_n=\frac{2\alpha_n}{e^{\alpha_nU}-1}.
```

The first difference is at most $`8\pi^2/n^2`$ in its norm, while the lower limit of the second is at least $`2/\pi`$. All the $`f_n`$ even have quasiconformal extensions. So the known result needs an extension of the limit function $`f`$.

## The idea

The function $`U`$ maps the region onto a strip. In the strip the $`f_n`$ come from $`e^{\alpha_n\zeta}`$, whose period $`n+2\pi i`$ is long and only slightly tilted. Its Schwarzian derivative $`-\alpha_n^2/2`$ is tiny everywhere. But near $`U=n`$, almost a full period from the pole, $`f_n`$ already feels the next pole of the periodic function, which lies just outside the strip. The function $`f`$ has no second pole, so the two pre-Schwarzian derivatives differ there.

## Proofs and checks

- [Written proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/becker-schwarzian-convergence/PROOF.md).
- [Review and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/becker-schwarzian-convergence/REVIEW.md).

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3743) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md). The proof uses no computation. See also the [tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/3379).
