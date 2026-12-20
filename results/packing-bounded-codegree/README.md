# Cames van Batenburg–Kang’s bounded-codegree graph packing problem

**A logarithmic improvement at every order.** Two graphs pack if one can relabel their vertices so their edge sets are disjoint. Let the two graphs have $`n`$ vertices each and maximum degrees $`D,d\ge1`$, respectively. Fix a positive integer $`t`$.

- If every **three** distinct vertices of the first graph have at most $`t`$ common neighbors, the graphs pack whenever

```math
 n\ge D+1+C_t\,\frac{Dd}{\log(D+2)} .
```

- If every **two** distinct vertices of the first graph have at most $`t`$ common neighbors, it also suffices that

```math
 n\ge D+C_t d^2 .
```

Here $`C_t`$ depends only on $`t`$. Either condition in the pair case can be used. Both degrees may grow with the order. The examples in the proof show why a logarithmic barrier occurs and why the quadratic term in the second bound can be necessary.

This answers the request to improve the degree-product terms on pp. 738–739 of [Cames van Batenburg and Kang, Packing Graphs of Bounded Codegree](https://doi.org/10.1017/S0963548318000032). It leaves open the optimal constants. The separate questions on arbitrary triangle-free graphs and general Bollobás–Eldridge–Catlin packing have different hypotheses.

## Proof and checks

- [Full argument, concentrated degrees and sharpness examples](PROOF.md)
- [Middle range by a random partial bijection](BIJECTION.md)
- [Large orders by extending the grouped matching argument](GROUPS.md)
- [Source statement, mathematical credits and search limits](SOURCES.md)
- [Self-audit and verification receipt](REVIEW.md) and [exact checks](check.py)

**Lean verification.** Lean proves both the [logarithmic bound for triples](../../lean/Conjectures/TripleResult.lean) and the [quadratic bound for pairs](../../lean/Conjectures/PackingBoundedCodegree.lean). For the latter one may take $`C_t=30000\,t`$. See the [formalization notes](FORMALIZATION.md) for the differences from the written arguments and the [verification report](https://github.com/1337isnot1337/solved-conjectures/issues/1791#issuecomment-7882897652) for the checks performed. The sharpness examples remain part of the written proof.

## Credit and citation

Cinna Davis directed this research. OpenAI Codex developed the argument and checks. Wouter Cames van Batenburg and Ross J. Kang posed the improvement problem. The proof draws on [the earlier triangle-free packing argument](https://github.com/1337isnot1337/solved-conjectures/issues/1455), [Kim and Liu](https://arxiv.org/abs/2612.10346) and [Yi Yu](https://aixiv.online/abs/2612.00130).

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/), [this repository](https://github.com/1337isnot1337/solved-conjectures) and the [original paper](https://doi.org/10.1017/S0963548318000032). For a specific claim, link to the corresponding proof or check above. Where author context helps, include [GitHub](https://github.com/1337isnot1337) and [X](https://x.com/1337isnot1337).
