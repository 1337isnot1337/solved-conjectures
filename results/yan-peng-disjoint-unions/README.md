# Yan–Peng’s disjoint-union conjecture

**Lean status:** full. [`YanPengDisjointUnions.lean`](../../lean/Conjectures/YanPengDisjointUnions.lean) and its submodules prove the theorem, the splitting theorem, the description of equality and the small-component corollary, with only the standard axioms and no assumed theorem. See the [formalization scope](FORMALIZATION.md).

For each fixed $`r\ge3`$, two Lagrangian-perfect $`r`$-uniform hypergraphs of orders $`a,b\ge r`$ have a Lagrangian-perfect disjoint union whenever **their total order is sufficiently large**. In the normalization of the authors, the density of this union is

```math
\frac{(a+b-1)_r}{(a+b-1)^r}.
```

This proves [Yan and Peng, Conjecture 1.5(2)](https://arxiv.org/pdf/1810.13077v1#page=4), also [Conjecture 1.6 of the later paper](https://arxiv.org/pdf/2209.13250v1#page=4). Their conjecture requires both orders to be large.

The [proof](PROOF.md) splits a weighted host into two disjoint vertex sets above the respective clique thresholds. It also describes equality. For very unequal orders a separate sampling argument uses the equal derivatives of the objective to control the density left after deleting the smaller copy.

The [last section](PROOF.md#7-a-small-component-of-arbitrary-structure) allows one constituent to have arbitrary structure when its order and maximum degree are both small enough relative to the order of the perfect constituent. In particular that component can be any fixed hypergraph.

[Source, attribution, self-audit and bounded prior search](AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1865)

This is a written proof with finite arithmetic checks. It has had no independent mathematical review or external refereeing.

```bash
python3 results/yan-peng-disjoint-unions/check.py
```
