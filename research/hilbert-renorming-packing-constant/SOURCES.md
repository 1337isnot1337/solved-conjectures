# Sources and prior-art check

Claude and [Cinna Davis](https://itsdavis.com/) · 27 December 2026

## Where the question comes from

- C. A. De Bernardi, T. Russo, Ş. Sezgek and J. Somaglia, *Packings in classical Banach spaces*, [`arXiv:2602.12934v2`](https://arxiv.org/abs/2602.12934v2) (18 February 2026).
  - [Problem 7.4, p. 38](https://arxiv.org/pdf/2602.12934v2.pdf#page=38): "Is there a norm $`|||\cdot|||`$ on $`\ell_2`$ such that $`\gamma((\ell_2,|||\cdot|||))\gt\sqrt2`$?" On p. 5 the authors write that they do not know whether this is possible.
  - Page 2: $`(\gamma_n)^n\delta_n\ge1`$ and therefore $`\liminf\gamma_n\gt\sqrt2`$ for the Euclidean spaces $`\mathbb R^n`$. Our Section 2 repeats this argument and adds an explicit dimension.
  - Fact 2.5: $`\gamma(X\oplus_\infty Y)\le\max\{\gamma(X),\gamma(Y)\}`$.
  - Theorem 6.9(iii): $`\sqrt2\le\gamma(\ell_2(\kappa)\oplus_\infty Y)\le\max\{\sqrt2,\gamma^*(Y)\}`$ for spaces $`Y`$ of density less than $`\kappa`$. Our Theorem 1 shows that the lower bound is strict when $`Y`$ is finite-dimensional and $`\gamma(Y)\gt\sqrt2`$.
  - Page 38: $`K\ge\sqrt2`$ for every equivalent norm on $`\ell_2`$. The authors credit this to C. A. Kottman, *Subsets of the unit ball that are separated by more than one*, Studia Math. 53 (1975), 15–27. Their Section 3 has other spaces with $`\gamma\gt2/K`$, so our norm is not the first example of this kind.
  - Proposition 6.8: an equivalent norm on $`\ell_2(\kappa)`$ with $`\gamma^*=1`$.

## Facts used in the proof

- K. J. Swanepoel, *Simultaneous packing and covering in sequence spaces*, [`arXiv:0806.4473`](https://arxiv.org/abs/0806.4473), Discrete Comput. Geom. 42 (2009), 335–340: $`\gamma(\ell_2)=\sqrt2`$. For $`\ell_2(\kappa)`$ with uncountable $`\kappa`$ see Theorem 6.9 of the source paper. We use this only for the remark that $`\gamma(Y\oplus_\infty H)=\sqrt2`$ if $`\gamma(Y)\le\sqrt2`$.
- G. A. Kabatiansky and V. I. Levenshtein, *Bounds for packings on a sphere and in space*, Problems Inform. Transmission 14 (1978), 1–17: sphere packing densities are at most $`2^{-(0.5990\ldots+o(1))n}`$. We quote the bound from equation (1.1) of H. Cohn and Y. Zhao, [`arXiv:1212.5966`](https://arxiv.org/abs/1212.5966).
- V. I. Levenshtein, *Bounds for packings in $`n`$-dimensional Euclidean space*, Soviet Math. Dokl. 20 (1979), 417–421: the explicit bound with Bessel zeros. We quote it from Section 6 and [Proposition 6.1](https://arxiv.org/pdf/math/0110009#page=14) of H. Cohn and N. Elkies, *New upper bounds on sphere packings I*, Ann. of Math. 157 (2003), who also prove it.

The weaker classical bounds of Blichfeldt and Rogers have order $`2^{-n/2}`$ up to factors that are polynomial in $`n`$. They only give $`\liminf\gamma_n\ge\sqrt2`$, which is not enough here.

## Prior-art search, 27 December 2026

| Place | Search | Outcome |
| --- | --- | --- |
| This repository | issues and pull requests by arXiv number and terms | only our earlier result on Problem 7.5 |
| arXiv | packing and covering constant, Kottman constant, packings in Banach spaces, renormings and packings, newest first | nothing after the source paper on this question. Version 2 is the latest version |
| Semantic Scholar | papers citing the source | one, [`2604.15092`](https://arxiv.org/abs/2604.15092), about $`\ell_1`$ |
| Crossref, DataCite, OpenAlex | packing, covering, constant, Banach, renorming, Kottman | no solution |
| GitHub issues and code | `2602.12934`, title, terms | our repository and feed archives. [`10m-u/open-problems-catalog`](https://github.com/10m-u/open-problems-catalog) lists the problem as Q1844, open, last checked on 6 October 2026 |
| Hexagon, Palomar, OpenAI manuscript index | packing, covering, renorming, Kottman | no match on this question |
| Web search | statement of the problem and of the theorem | no solution found |
