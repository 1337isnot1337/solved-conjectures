# Square defects and walk parity

Let $`G`$ be an SRG(99,14,1,2).

**Defects.** Orient each triangle cyclically. Let $`S`$ contain all vertices on squares with a nonparallel pair of opposite sides. Write $`e(S)`$ for the number of edges induced by $`S`$. Summing the [three-step count](../DIRECTED.md) at vertices outside $`S`$ gives the [defect bound](Defects.lean#L867).

```math
546|S|+30e(S)\ge16632,\qquad |S|\ge27.
```

If squares contained in any set of at most 26 vertices are forbidden, square moves and triangle rotations still [reverse some ordered edge](Defects.lean#L938).

**Parity.** Using only parallel moves across squares, [any two ordered edges are joined by walks of both parities](Parity.lean#L264). Fix the starting edge. The difference of the even and odd reachability indicators changes sign at each step, hence [vanishes](Parity.lean#L182). Apply [ordered-edge connectivity](https://github.com/1337isnot1337/solved-conjectures/pull/2718).

[Verification](../SQUARES.md#prior-work-and-reproduction) · [Adam Betka’s defect bound](https://github.com/adambetka2/solved-conjectures/blob/783cd72cc208310b3805967398b98d6f74fbf322/conjectures/partial/conway-99-graph/docs/signed_transport.md) · [Odd walks](https://github.com/adambetka2/solved-conjectures/blob/783cd72cc208310b3805967398b98d6f74fbf322/conjectures/partial/conway-99-graph/docs/odd_walks.md) · [MIT](LICENSE)
