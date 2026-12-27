# One-systems of curves with few crossings

A 1-system is a family of pairwise non-isotopic simple closed curves that cross pairwise at most once. Hubard and Parlier asked whether a 1-system of $`m\ge cg`$ curves on a surface of genus $`g`$ must have at least $`c'm^3/g^2`$ crossings ([arXiv:2403.15261v2](https://arxiv.org/pdf/2403.15261v2#page=2), Question 4).

**Result (written proof, not yet read independently): no.** For every $`m\le c_0g^2/(\log g)^5`$ there is a 1-system of $`m`$ curves with

```math
\mathrm{Cr}(\Gamma)\le C_0\,\frac{m^2(\log g)^2}{g}.
```

For $`m=\lfloor g^{1+\alpha}\rfloor`$ with fixed $`0\lt\alpha\lt1`$ this is the right order, by a lower bound of Hubard and Parlier that holds for all curves.

* [PROOF.md](PROOF.md) contains the complete proof. The curves are the cycles of length about $`2\log_2g`$ in a random cubic graph, drawn on a ribbon surface.
* [checks/cycles.py](checks/cycles.py) counts cycles and pairs of cycles in random cubic graphs with 200, 400 and 800 vertices and prints the bounds of Lemma 2.1 next to them. It is not a part of the proof.

**Status.** Claimed in [issue 3591](https://github.com/1337isnot1337/solved-conjectures/issues/3591). Independent readings are requested. There is no Lean verification.
