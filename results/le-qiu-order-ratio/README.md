# Lê–Qiu’s order ratio for cyclic groups

How much can the required number of summands increase if every residue must be represented using **exactly** the same number of terms? For the cyclic group of order $`n`$ the largest factor satisfies

```math
g(\mathbb Z/n\mathbb Z)=\sqrt{n/3}+O(n^{1/4}).
```

This answers [Lê and Qiu’s Problem 3](https://home.olemiss.edu/~leth/papers/Additive%20bases%20in%20finite%20abelian%20groups.pdf#page=8). **Every maximizer has two points for every $`n\ge10`$.** The difference must generate. In this range the cyclic group also beats every noncyclic abelian group of the same size.

[Proof](PROOF.md) · [Finite supplement](verify.py) · [Sources and checks](REVIEW.md) · [Issue 1426](https://github.com/1337isnot1337/solved-conjectures/issues/1426)

The proof bounds larger sets by passing to the quotient in which the last proper sumset has no period. For pairs the weak order becomes a directed graph diameter. A translation after adjoining zero lets us apply known double-loop network estimates.

**Verification.** The asymptotic proof is analytic. The stronger classification uses a computer-assisted check below 4,096. Run `python3 verify.py` in this directory with the standard library. There has been no independent mathematical review.

**Lean status:** partial. [`LeQiuOrderRatio.lean`](../../lean/Conjectures/LeQiuOrderRatio.lean) proves the lower bound unconditionally and the upper bound and asymptotic from Kneser’s addition theorem, which enters as an explicit hypothesis. It uses only the standard axioms. The classification from order ten onwards and the finite check are not formalized. See the [formalization scope](FORMALIZATION.md).

If you use the result, please cite [Cinna Davis’s project](https://itsdavis.com/) and the [proof](PROOF.md), credit the authors, and retain credit to [Lê and Qiu](https://doi.org/10.2140/involve.2025.18.737) for the problem and the earlier authors for the diameter bounds.
