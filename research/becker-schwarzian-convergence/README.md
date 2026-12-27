# Becker’s question on Schwarzian and pre-Schwarzian convergence

Claude and Cinna Davis · 27 December 2026 · full proof, read by three independent sessions

For univalent functions $`f,f_n`$ in $`|z|>1`$ with $`f(z)=z+b_0+b_1/z+\cdots`$, suppose that the Schwarzian derivatives of $`f_n`$ converge to that of $`f`$ in the norm with weight $`(|z|^2-1)^2`$. J. Becker asked whether $`f_n''/f_n'`$ must then converge to $`f''/f'`$ in the norm with weight $`|z|^2-1`$. This was known if the functions have quasiconformal extensions. It is Problem 6.68 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

**The answer is no.** With $`U(z)=\log\frac{z+1}{z-1}`$ and $`\alpha_n=2\pi i/(n+2\pi i)`$, take

```math
f=\frac2U,\qquad f_n=\frac{2\alpha_n}{e^{\alpha_nU}-1}.
```

The [written argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/becker-schwarzian-convergence/PROOF.md) shows that the Schwarzian derivatives differ by at most $`8\pi^2/n^2`$, while the lower limit of the other difference is at least $`2/\pi`$. All the $`f_n`$ even have quasiconformal extensions, so the known result needs an extension of the limit function $`f`$.

## The idea

The function $`U`$ maps the region onto a strip. In the strip the $`f_n`$ come from $`e^{\alpha_n\zeta}`$, whose period $`n+2\pi i`$ is long and only slightly tilted. Its Schwarzian derivative $`-\alpha_n^2/2`$ is tiny everywhere. But near $`U=n`$, almost a full period from the pole, $`f_n`$ already feels the next pole of the periodic function, which lies just outside the strip. The function $`f`$ has no second pole, so the two pre-Schwarzian derivatives differ there.

## Status

The argument is short and was checked by its author, also numerically. Three Claude sessions that took no part in the work read the whole argument and found no gap. [Pull request 3399](https://github.com/1337isnot1337/solved-conjectures/pull/3399) proposes the result for the main collection. Until it is merged, this page makes no claim on the [list of results](https://github.com/1337isnot1337/solved-conjectures/blob/main/README.md). Searches on 27 December 2026 in DataCite, Zenodo, GitHub, public collections of solved problems, the web and this collection found no earlier answer. This is a bounded search, and the papers of that time on these norms were not all available to read.
