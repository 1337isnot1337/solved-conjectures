# Erdős 1045 and the odd regular polygon

**Source update, 29 December 2026.** [Brian Yu’s preprint](https://hexagonmath.org/pdf/2612.09875v2#page=1) of 28 December reports a classification at every order, including the odd regular polygon problem considered here. This is an external proof claim. The project has not independently checked it. [Catalogue entry and sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-1045-even/README.md).

**Partial result, 12 December 2026.** [Issue 1363](https://github.com/1337isnot1337/solved-conjectures/issues/1363)
tracks [Cambie, Decadt, Dong, Hu and Tang, Conjecture 4(i)](https://arxiv.org/pdf/2603.07088).
For every odd $`n\ge3`$, is the regular polygon the unique maximizer up to
isometry and relabelling of the product of all ordered pair distances
among $`n`$ planar points of diameter at most two?

[The current bound](hundred.md) proves the assertion for every odd
$`n\ge101`$. It uses an [arclength estimate](localization.md) for
any constant-width completion of a maximizer, then recovers regularity
by studying the polar angles. The proof is written and self-checked.
It leaves at most 42 odd orders from 17 through 99 after the prior
results through 15.

[The preceding cutoff of 1,000](thousand.md) uses a
[harmonic extension estimate](radial-pairs.md) for the radial
differences and polynomial interpolation for the largest angular gap.
[An earlier argument here](large-orders.md) gives the cutoff
$`100\,000`$ via an [angular transport inequality](transport.md)
for arbitrary positive gaps. Hu had already established the eventual
theorem. The new results give explicit smaller cutoffs.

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

A [separation and covering estimate](separation.md) treats both
parities. In every maximizing configuration, the $`k`$-th nearest
neighbor of each point is at distance at least $`k/(8(n-1))`$. At
order 17 the separate finite-order bound gives a minimum distance
greater than $`0.0199`$. This supplies an explicit constraint of the kind
asked for in [Eren, Problem 9.6](https://doi.org/10.5281/zenodo.23730135).
Whether this simplifies the numerical verification of any further
odd order is open.

The [arclength and area estimates](localization.md) show that for
every odd $`n\ge65`$ the area of every maximal diameter-two completion
of a maximizing configuration is at least
$`\pi(1-(44/15)(\pi/n)^2)`$. They also bound the angular loss of
the arclength positions by $`0.4(\pi/n)^2`$. A
[weighted comparison on the circle](weighted-circle.md) supplies
the chord estimate. The resulting localization still allows nonregular
polygons.

The two geometric criteria also apply below the effective cutoff.
The even-order symmetry and classification
questions have a [separate campaign](https://github.com/1337isnot1337/solved-conjectures/issues/1379).

[Sources and scope](audit.md) record the prior-art check. The proof is written,
without independent review or Lean verification. Run the [numerical
cross-check](check.py) and rational margin checks for [the earlier estimate](check_constants.py),
[the 1,000 cutoff](check_thousand.py), [separation](check_separation.py)
[localization](check_localization.py)
and [the 100 cutoff](check_hundred.py)
with Python 3 in this directory.

```sh
python3 check.py
python3 check_constants.py
python3 check_thousand.py
python3 check_separation.py
python3 check_localization.py
python3 check_hundred.py
```
