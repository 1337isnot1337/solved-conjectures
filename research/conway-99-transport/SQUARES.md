# Two real square spans in Lean

[Issue #1352](https://github.com/1337isnot1337/solved-conjectures/issues/1352) · [Written theorem](DIRECTED.md#4-two-real-spans-of-square-vectors) · [Spans](SquareSpans.lean) · [Dimensions](SquareDimensions.lean)

Assume a finite simple graph $`G`$ with Mathlib's `G.IsSRGWith 99 14 1 2`. The signed boundaries of squares span the real cycle space of dimension **595**. The alternating square vectors span the kernel of unsigned incidence, of dimension **594**. These are the two assertions in Section 4 of [DIRECTED.md](DIRECTED.md). Their [earlier Lean status](https://github.com/1337isnot1337/solved-conjectures/blob/e7623cef6c2ce324007221c367b67f6ec15c78ed/results/conway-99-transport/FORMALIZATION.md#L56-L61) records both as outstanding. The existence of the graph remains open.

## The two kernels

Use real functions on ordered vertex pairs, zero off edges, with $`X_{yx}=\varepsilon X_{xy}`$. The sign $`\varepsilon=-1`$ represents directed incidence, and $`\varepsilon=1`$ represents unsigned incidence. Choosing one direction of each edge gives coordinates for this space. Incidence takes row sums and its kernel is `flows` in the Lean file.

Write $`e_{xy}`$ for the unit entry at $`(x,y)`$ and $`d_{xy}=e_{xy}+\varepsilon e_{yx}`$. For a cyclically ordered square $`xyzw`$ the Lean definition `boundary` gives

```math
d_{xy}+\varepsilon d_{wz}-d_{xw}-\varepsilon d_{yz}.
```

For either sign this has zero row sums. With both directions included, pairing against $`d_{xy}`$ gives $`2X_{xy}`$. Thus a flow orthogonal to the square vectors satisfies

```math
X_{xy}+\varepsilon X_{wz}=X_{xw}+\varepsilon X_{yz}.
```

## Why a maximum forces zero

Take a nonzero flow with that orthogonality property. Negate it if needed to attain its largest absolute entry $`M`$ at $`(x,y)`$ with positive sign. Let $`m`$ be the unique common neighbor of $`x,y`$. As the squares through this directed edge vary, $`w`$ runs once through the neighbors of $`x`$ other than $`y,m`$. Indeed, for any such $`w`$, the nonadjacent pair $`y,w`$ has exactly two common neighbors, namely $`x`$ and the required $`z`$. The corresponding statement at $`y`$ holds for $`z`$. These are `first_sum` and `second_sum`.

Summing the orthogonality identities and using both zero row sums gives

```math
\sum_{xyzw}(M+\varepsilon X_{wz})+(M+X_{xm})+(M+\varepsilon X_{ym})=0.
```

Every summand is nonnegative. Hence $`X_{xm}=-M`$, $`X_{ym}=-\varepsilon M`$ and $`X_{wz}=-\varepsilon M`$ for every square. This is `max_edge`.

* For the negative sign, ordered transport propagates $`M`$ to the reversed edge. Skew symmetry forces $`M=0`$.
* For the positive sign, apply the same argument to $`-X`$ at $`(x,m)`$ with third vertex $`y`$. It gives $`X_{my}=M`$, whereas symmetry gives $`X_{my}=X_{ym}=-M`$.

Thus the annihilating flow vanishes. Pairing injects the flow space into the dual of the square span. The reverse dimension inequality follows from containment, proving `signed_span` and `alternating_span`.

## Dimensions

Counting one direction per edge gives $`99\cdot14/2=693`$ free edge coordinates. A functional annihilating the incidence image has values $`a_i`$ on the vertex unit vectors satisfying $`a_i+\varepsilon a_j=0`$ on every edge. Any two distinct vertices have a common neighbor, so all values agree. For signed incidence all constants work, since the sum of the row sums vanishes by skew symmetry. For unsigned incidence the only possibility is zero. The incidence ranks are therefore 98 and 99, respectively. Rank-nullity gives `signed_dimension` and `alternating_dimension`.

## Prior work and reproduction

The written theorems belong to the [collection](https://github.com/1337isnot1337/solved-conjectures) by OpenAI Codex and [Cinna Davis](https://itsdavis.com/), [#1592](https://github.com/1337isnot1337/solved-conjectures/pull/1592) and [#1899](https://github.com/1337isnot1337/solved-conjectures/pull/1899). The [source review](REVIEW.md) credits the [YesterdaysLemon opposite-edge graph](https://github.com/YesterdaysLemon/conway-99-research/blob/85e705cc6c2a14d123120c93a847e30aaab1789e/agents/2026-07-22-wave6-opposite-edge-graph.md). [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed [#2718](https://github.com/1337isnot1337/solved-conjectures/pull/2718), which credits Claude Code. We reuse his `IsSquare`, local neighbor lemmas and [`dart_closed`](https://github.com/1337isnot1337/solved-conjectures/blob/e7623cef6c2ce324007221c367b67f6ec15c78ed/lean/Conjectures/ConwayNinetyNineTransport/Ordered.lean). His commuting-matrix verification also uses a maximum principle. Here we apply a local maximum argument to the two incidence kernels.

With the dependencies pinned in `lean/` and the published commit `e7623cef6c2ce324007221c367b67f6ec15c78ed` available in Git, run from the repository root

```sh
python3 research/conway-99-transport/check.py
cd lean
lake env python3 ../research/conway-99-transport/verify_squares.py
```

The [verifier](verify_squares.py) reads the five transport modules from that commit using `git show`. It rebuilds them and four local modules, including [square defects and walk parity](defects/README.md), audits 31 local theorems and runs `leanchecker`. The existing [finite checks](check.py) cover auxiliary calculations and smaller control graphs. The real span and dimension theorems are proved in Lean. The integral and finite-field statements in [RANK.md](RANK.md) remain separate. Independent review of this verification is pending.
