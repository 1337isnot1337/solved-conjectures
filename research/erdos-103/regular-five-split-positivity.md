# Five regular matching directions do not need response symmetry

Partial result for [Erdős #103](https://www.erdosproblems.com/103), [issue #1234](https://github.com/1337isnot1337/solved-conjectures/issues/1234). Erdős dot 1. This is an exact finite cone check proving an inequality for every network in the stated class. It neither tests finitely many packings nor resolves the conjecture.

**Proposition.** Suppose a nonnegative equilibrium is supported on five matching diameters whose oriented line directions are spaced by $`\pi/5`$, with equal positive cable multipliers $`\mu`$. The signed stress is PSD, with no rotational symmetry assumption on the contacts or their response. If the normalized inverse response is not the identity, its eigenvalue at the two coordinate lists is one and all other eigenvalues are strictly less than one. In that case the only zero-energy scalar site data are affine in the two coordinates.

## Tangential balance cone

Write $`D_i=(\cos(i\pi/5),\sin(i\pi/5))`$, $`i=0,\dots,4`$. In the [circular split expansion](circular-split-dipole-positivity.md), absorb $`\mu`$ into the weights to write $`A=\mu S^{-1}=\sum_I w_I s_I s_I^{\mathsf T}`$. Here each signed interval vector $`s_I`$ of length two through five has one of five starting labels, so there are 20 possible columns up to overall sign. Merge equal columns and discard singleton intervals for the calculation below. Equilibrium says $`AD=D`$.

For each nonsingleton $`I`$ define $`b_I(i)=s_I(i)\sum_j s_I(j)\sin((j-i)\pi/5)`$. Taking the tangential component of $`AD=D`$ gives $`\sum_I w_I b_I=0`$; singletons contribute zero. Each column $`b_I`$ sums to zero by antisymmetry, so drop its last coordinate. The radial components of $`AD=D`$ give
```math
 I-A=\sum_{I:\,|I|\ge2}w_I C_I,\qquad
 C_I=\mathop{\mathrm{diag}}\left(s_I(i)\sum_j s_I(j)\cos((j-i)\pi/5)\right)
               -s_I s_I^{\mathsf T}.
```
The contributions of the singletons cancel in this expression. For any vector $`w\ge0`$ satisfying tangential balance, the right-hand side annihilates the columns of $`D`$, whether or not radial balance can be matched by nonnegative singleton weights. This follows from the radial definition of the diagonal and the zero tangential sums. Thus the argument works on a possibly larger cone than the one realized by planar networks.

The PSD check for each balanced matrix reduces to its principal submatrix on sites $`2,3,4`$. Given any scalar test vector, subtract a linear combination of the two columns of $`D`$ so its entries at sites $`0,1`$ vanish. Those two rows of $`D`$ are independent, and the subtraction leaves the quadratic form unchanged.

## Exact finite certificate

Slice the nonnegative tangential balance cone by $`\sum_I w_I=1`$. The slice is compact, so it suffices to check its vertices. If a vertex has positive support $`J`$, its balance columns must have nullity exactly one on $`J`$. Otherwise there is a nonzero kernel perturbation supported in $`J`$ with zero coordinate sum, and either small sign of it leaves the vector nonnegative, contradicting extremality. In particular $`|J|\le5`$ since the columns have four retained rows. Conversely a strictly positive kernel vector on $`J`$ of nullity one gives a vertex after normalization: nonnegative vectors averaging to it can only use labels in $`J`$, and that normalization is unique on $`J`$.

The [checker](verify-regular-five-split-cone.js) enumerates all supports of size at most five. For each support of size $`k`$, it finds $`k-1`$ independent balance rows by computing their signed maximal minors, skips supports without such a row set, and retains only the strictly same-sign cofactor vectors annihilated by every balance row. All arithmetic is exact in $`\mathbb Z[\varphi]`$, $`\varphi=(1+\sqrt5)/2`$. Balance columns are divided by $`\sin(\pi/5)`$, and the matrices $`C_I`$ are doubled, so these tables use only integer linear combinations of $`1,\varphi`$. Signs of $`a+b\varphi`$ are tested by comparing the two terms $`2a+b`$ and $`b\sqrt5`$ with integer squaring when their signs differ.

Run from the repository root:
```math
\texttt{node research/erdos-103/verify-regular-five-split-cone.js}.
```
The support counts for sizes $`1,2,3,4,5`$ are $`0,0,20,70,434`$: 524 extreme rays. All seven nonempty principal minors on the three retained sites are strictly positive on each ray. Thus the quadratic form is positive definite on the retained coordinate subspace whenever any nonsingleton weight is positive. If no such weight is positive, $`I-A=0`$ by the radial identity. This proves the dichotomy. Since $`A=\mu S^{-1}`$ is positive definite, inversion gives $`S-\mu I\succeq0`$, and the minimizing-extension decomposition gives the stated full support result.

The equal multipliers and regular directions are used in the balance columns. The certificate does not extend to arbitrary diameter geometry, unequal stress weights, or signed remainders of general cable graphs. Nor does it control stresses on different subfamilies after discarding a cable.
