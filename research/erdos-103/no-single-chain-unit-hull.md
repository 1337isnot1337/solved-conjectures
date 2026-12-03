# A large finite optimizer cannot have a single-chain unit hull

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1.

**Theorem.** For sufficiently large diameter, no finite-multiplicity exact optimizer can have an all-unit hull whose side directions all lie in one surviving ternary chain. Here a chain consists, after a common rotation, of the unit vectors $`\zeta^j t^k`$, where $`\zeta=e^{i\pi/3}`$, $`k\in\mathbb Z`$, and $`t`$ is the $`(1,3,3)`$ angle generator. No restriction on the chain's exponent span or on the interior contacts is needed. This excludes the restricted hull geometry left open by the [S-unit checkpoint](diameter-step-and-s-unit-obstruction.md), and the new proof uses no S-unit finiteness theorem.

The conclusion is not the full conjecture. Hulls with multiple chains, higher-arity imbalance, or nonunit sides are not excluded.

## Step identities and the valuation

Use the [diameter sweep](diameter-step-and-s-unit-obstruction.md). Normalize the hull by rotation and translation so each side vector is of the indicated form. List the oriented diameter vectors $`w_i`$ cyclically in increasing angle, using a local real lift of their arguments $`\phi_i`$. The angular gaps $`\Delta_i=\phi_{i+1}-\phi_i`$ are positive and $`O(D^{-1})`$. In the interval $`(\phi_i,\phi_{i+1})`$, either one or both supporting endpoints advance a single side. Each side advance contributes a signed side vector to $`w_{i+1}-w_i`$: negate the side if the negative support endpoint moved. The argument of each signed side vector is 90 degrees ahead of its event angle in this very interval. Such an event angle is the side normal at the positive end, or the side normal shifted by 180 degrees at the negative end. No event is at a diameter argument, by uniqueness of the support vertices of a diameter.

In a double step let $`u_i,v_i`$ be these two unit contributions. In a single step put $`v_i=u_i`$, but use only $`u_i`$ in the increment. Write $`p_i,r_i`$ for their chain indices in either case. Set $`E=\mathbb Q(\sqrt{-3},\sqrt{-11})`$. All chords lie in $`E`$ as unit-edge-walk sums. The previous [valuation construction](ternary-chain-adic-constraints.md) gives a nonarchimedean additive valuation $`\nu=\nu_+`$ on $`E`$ with $`\nu(t)=-1`$, $`\nu(\zeta)=0`$, and residue characteristic 3. In particular $`\nu(2)=0`$. Define
```math
x_i=-\nu(w_i),\qquad V=\nu(D^2).
```
The exact norm identity $`w_i\bar w_i=D^2`$ holds in $`E`$; hence $`\nu(\bar w_i)=V+x_i`$.

There are two identities for each step:
```math
w_{i+1}=-u_i v_i\,\bar w_i,\qquad
-\nu(w_{i+1}-w_i)=\max(p_i,r_i).                     \tag{1}
```
For the first in a double step, put $`z=u_i+v_i\ne0`$. This is nonzero because the two vectors have arguments within the same interval of length $`O(D^{-1})`$. The equality $`|w_i+z|^2=|w_i|^2`$ gives $`w_{i+1}=-(z/\bar z)\bar w_i`$, and $`z/\bar z=u_i v_i`$ since $`\bar u_i=1/u_i,\bar v_i=1/v_i`$. In a single step $`z=u_i`$, so $`z/\bar z=u_i^2`$ gives the same identity. For the second identity, if the double indices differ then the two contributions have distinct valuations. If they are equal, their directions differ by a multiple of 60 degrees. Since both lie in an argument interval of length $`O(D^{-1})<60^\circ`$, they are equal vectors, so their sum is twice either one and $`\nu(2)=0`$. The single case is direct.

## Two local obstructions force a contradiction

Call a step *preserving* if $`x_{i+1}=x_i`$ and *changing* otherwise.

**There cannot be two successive preserving steps.** The first identity in (1) gives $`p_i+r_i=x_i+x_{i+1}+V`$. For two preserving steps in succession this exponent sum is fixed. Thus the ratio of the two products $`u_{i+1}v_{i+1}`$ and $`u_iv_i`$ is a sixth root of unity. On the other hand their arguments, by the same identity in (1), differ by $`\phi_{i+2}-\phi_i`$. This is strictly between zero and 60 degrees for large $`D`$, a contradiction.

**A maximal valuation level cannot be bracketed by changing steps.** For a changing step the two valuations of $`w_i,w_{i+1}`$ differ. Taking the valuation of their difference and using the second identity in (1) gives
```math
\max(x_i,x_{i+1})=\max(p_i,r_i).
```
In particular if one endpoint has the largest $`x`$ in the cyclic list, a changing step touching it uses a genuine side advance with that very chain index. Now choose a maximal contiguous run with $`x_i=\max_j x_j`$. The list cannot be constant, and the run has length one or two, because two successive preserving steps are impossible. The two changing steps on its left and right therefore both have a side advance of the same chain index, the maximum $`x`$. Their event angles differ by a multiple of 60 degrees, because the signed vectors of a given index differ by powers of $`\zeta`$. But the event angles are in two disjoint open diameter intervals no more than three consecutive diameter gaps apart. They are distinct, and their distance is strictly less than 60 degrees for large $`D`$. Again this is impossible.

Both alternatives are exhausted. This proof uses only the physical diameter sweep and a valuation for which a level consists of six uniformly spaced unit directions and products of fixed total level also lie in six uniformly spaced directions. It does not use the first-residue success patterns or an upper bound on the exponents.

## Remaining gap

The [saturated ternary face theorem](balanced-additions-and-ternary-saturation.md) puts the imbalanced orientations of each connected chain in such a coset; it does not show that all actual hull sides have unit lengths or belong to one coset. In particular hull sides in balanced-only classes, distinct imbalanced components, and faces of arity at least four may escape this obstruction. Extending the argument would require a valuation or geometric replacement separating all these directions and their products at the diameter-gap scale, or an independent way to prevent them from carrying the rim.
