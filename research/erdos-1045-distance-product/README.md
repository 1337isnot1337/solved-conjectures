# Erdős 1045 and the odd regular polygon

**Partial result, 11 December 2026.** [Issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363)
tracks [Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(i)](https://arxiv.org/pdf/2603.07088).
For every odd $`n\ge3`$, is the regular polygon the unique maximizer up to
isometry and relabelling of the product of all ordered pair distances
among $`n`$ planar points of diameter at most two?

[The chain inequality](proof.md) bounds the excess of a chord over its
endpoint mean after division by the chord of the unit circle at the same
angle. The bound holds on arbitrary angular meshes for boundary points of
a maximal diameter-two set about its circumcenter. It gives the sharp
perimeter inequality for the stated equally spaced rays, with variable
radii and side lengths. In that case it gives precisely

```math
\prod_{i\ne j}|z_i-z_j|\le
n^n\sec\left(\frac{\pi}{2n}\right)^{n(n-1)}
```

under the diameter constraint. A [second proof](angular-stability.md) reaches that same bound with
**unequal angles** when all angular gaps are within 3% of their mean,
the log radii lie within 0.1 of their mean and have zero first harmonic
in the vertex index, and their successive differences are at most 0.3
times the corresponding angular gaps. The proof works for every order
from four on and includes a sharp perimeter inequality.

It remains to cover configurations outside these two regimes.
The even-order symmetry and classification
questions have a [separate campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1379).

[Sources and scope](audit.md) record the prior-art check. The proof is written,
without independent review or Lean verification. Run the [numerical
cross-check](check.py) with Python 3 in this directory.

```sh
python3 check.py
```
