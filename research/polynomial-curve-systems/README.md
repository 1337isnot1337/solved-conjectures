# The exact constant for polynomial curve systems

$`\mathrm{Cr}(g,m)`$ is the least total number of pairwise crossings of $`m`$ pairwise non-isotopic simple closed curves on the closed orientable surface of genus $`g`$. Baader, Jörg and Parlier proved that $`\mathrm{Cr}(g,\lfloor g^{1+\alpha}\rfloor)`$ has order $`g^{1+2\alpha}(\log g)^2`$ and asked whether the quotient has a limit ([arXiv:2601.20588v1](https://arxiv.org/pdf/2601.20588v1#page=8), Question 1).

**Result (written proof, not yet read independently).** The limit exists for every $`\alpha\ge0`$ and equals $`\alpha^2/(4\pi^2)`$. More generally

```math
\mathrm{Cr}(g,m)=\Bigl(\frac1{4\pi^2}+o(1)\Bigr)\frac{m^2}{g}\Bigl(\log\frac mg\Bigr)^2
```

whenever $`\log(m/g)/\log\log g\to\infty`$ and $`\log(m/g)=o(g)`$.

* [PROOF.md](PROOF.md) contains the argument. It uses two facts proved in our record on [sparse curve systems](https://github.com/1337isnot1337/solved-conjectures/tree/main/results/sparse-curve-systems), which it states in full.

**What is new compared with that record.** The theorem on sparse systems determines $`\log m`$ up to an error $`O(\log g)`$. For polynomial families this error is as large as the main term. Here it is reduced to $`O(\log\log g)`$ for the upper bound on $`m`$ by encoding samples of about $`g(\log g)^3`$ curves, and the construction is counted with all its $`g^{1-o(1)}`$ disjoint copies.

**Status.** Claimed in [issue 3582](https://github.com/1337isnot1337/solved-conjectures/issues/3582). Independent readings are requested. There is no Lean verification.
