# Six regular dipoles: an exact certificate without response symmetry

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

The [five-dipole balance-cone proof](regular-five-split-positivity.md) extends to six matching diameters with oriented directions $`\theta_i=i\pi/6`$ and equal cable multipliers, with no symmetry assumption on their response. It proves PSD for every disk network in this class, and a strict gap off the coordinate modes whenever any nonsingleton split has positive weight.

There are thirty nonsingleton signed circular intervals: six possible starts for each of lengths two through six. The balance columns have five retained rows since their full six components sum to zero. The extreme supports therefore have size at most six. As in the five-cable case, cofactor vectors in the null space of the balance columns are checked for strict same sign and tested on all five rows. After radial correction the stress kills the two direction columns, so subtract their combination to set its test vector to zero at indices $`0,1`$ and check the block at $`2,3,4,5`$.

The [exact checker](verify-regular-six-split-cone.js) uses $`\mathbb Z[\sqrt3]`$. To verify its angular tables, the sine entries divided by $`\sin(\pi/6)=1/2`$ are $`0,1,\sqrt3,2,\sqrt3,1,0,-1,-\sqrt3,-2,-\sqrt3,-1`$ in order. The doubled cosine entries are $`2,\sqrt3,1,0,-1,-\sqrt3,-2,-\sqrt3,-1,0,1,\sqrt3`$. Run:

```math
 \texttt{node research/erdos-103/verify-regular-six-split-cone.js}.
```

The counts by support size one through six are $`0,0,10,105,696,11256`$, totaling 12067. All fifteen principal minors of the four-dimensional block are strictly positive on every ray. The zero nonsingleton case gives identity normalized inverse response by radial cancellation. This proves the same definite-or-diagonal dichotomy as for five.

The [compactness argument](robust-five-split-positivity.md) extends this to nearly regular directions and nearly equal multiplier ratios, and [projective invariance](split-circulation-criterion.md#projective-invariance-of-the-balance-test) extends it under common invertible linear deformations of the weighted directions. Neither extension controls arbitrary cable families or proves #103.
