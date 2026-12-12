# The least maximum degree of a path-pairable graph

[Proof](PROOF.md) · [Sources and audit](REVIEW.md) · [Finite checks](verify.py) · [Issue 1541](https://github.com/1337isnot1337/solved-conjectures/issues/1541)

How many neighbors must the busiest vertex have if a graph can connect
every pairing of its vertices by edge-disjoint paths?

For every sufficiently large even order $`n`$, the minimum possible maximum
degree of a simple undirected path-pairable graph satisfies

```math
\Delta_{\min}(n)=(1+o(1))\frac{\log n}{\log\log n}.
```

This gives the leading constant in the [asymptotic sharpness
conjecture](https://arxiv.org/pdf/1606.06826#page=1). It also answers
the [Faudree–Gyárfás–Lehel question, pp. 155–156](https://users.renyi.hu/~gyarfas/Cikkek/91_FaudreeGyarfasLehel_PathPairableGraphs.pdf#page=11)
to leading order in the logarithm. If $`f(k)`$ is the maximum order
at maximum degree $`k`$, then $`\log f(k)\sim k\log k`$. Exact finite
values and a relative asymptotic for $`f(k)`$ are outside the claim.

A route in the main graph changes the coordinates of an address one
at a time. Each terminal gets a list of possible starting addresses
and another list of ending addresses. A single choice of these lists
works against every future pairing. Once the pairs are known, a linear
program chooses routes, and rounding leaves few pairs for a second,
smaller network. Every switch in both networks is itself a terminal.

**Lean status:** none. Written proof and supplementary finite checks.
No independent mathematical review or external refereeing is claimed.
Run `python3 -I -B verify.py` in this directory with Python 3.12 or later.
