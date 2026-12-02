# Doubled translation symmetry for arbitrary site weights

**Partial result** for [Erdős–Davies #657](https://www.erdosproblems.com/657), [issue #1182](https://github.com/1337isnot1337/solved-conjectures/issues/1182). This goes beyond the [weighted progression count](weighted-progression-barrier.md): for near-floor sets fitted to a sufficiently fine regular grid, *every doubled difference of occupied sites* is an approximate translation period of the point-weight law, uniformly, with no density or mass-balance assumption.

## Abstract dichotomy

Let $`\mu`$ be a probability on a finite cyclic group $`G`$, with support $`S`$. Write $`T_h`$ for translation by $`h`$, $`R`$ for inversion, and $`d(h)=\|T_h\mu-\mu\|_{\rm TV}`$. Assume the symmetrized pinned laws $`\nu_x=(T_{-x}\mu+T_xR\mu)/2`$, $`x\in S`$, have pairwise TV distance at most $`\varepsilon`$, where $`0<\varepsilon`$ is sufficiently small. Then either
```math
 \sup_{x,y\in S}d(2(x-y))\le16\sqrt{\varepsilon},
```
or $`\mu`$ is $`O(\varepsilon)`$-close in TV to the uniform probability on two distinct cosets of an exact subgroup. All constants are independent of $`|G|`$ and the weights.

### A single nonempty progression gives a doubled period

If $`x,x+h,x-h\in S`$, center $`\mu`$ at $`x`$, calling it $`F`$, and write $`E=(F+RF)/2,\ O=(F-RF)/2`$. With $`T=T_h`$, the average and difference of the two pinned profiles about $`x\pm h`$, compared to $`E`$, yield
```math
 \|(T+T^{-1}-2)E\|_1\le4\varepsilon,\qquad
 \|(T-T^{-1})O\|_1\le2\varepsilon.
```
For the second bound directly compare the two profiles; for the first sum their differences from $`E`$. The first bound also gives $`\|(T-I)^2E\|_1\le4\varepsilon`$ by translation. For a positive integer $`L`$,
```math
 T^LE-E=L(T-I)E+\sum_{j=0}^{L-1}(T^j-I)(T-I)E.
```
The final sum has norm at most $`2\varepsilon L(L-1)`$, by telescoping again, and $`\|T^LE-E\|_1\le 2`$. Using $`L=\lceil\varepsilon^{-1/2}\rceil`$ gives $`\|(T-I)E\|_1\le4\sqrt\varepsilon`$. Since $`T^2-I=(T+I)(T-I)=T(T-T^{-1})`$,
```math
 d(2h)\le 4\sqrt\varepsilon+\varepsilon\le 8\sqrt\varepsilon.
```
The proof allows both coincident neighbors and arbitrarily small weights on the three witnessing sites.

### Far pairs give reflections; far anchors separate two classes

Put $`\gamma=8\sqrt\varepsilon`$, and use the translation-invariant pseudometric $`D(x,y)=d(2(x-y))`$. If $`D(x,y)>\gamma`$, the previous calculation says there is no support progression of step $`x-y`$. Thus the [weighted reflection estimate](weighted-progression-barrier.md#weighted-reflection-bound), with $`a(x-y)=0`$, gives
$`\|\mu-(u\mapsto x+y-u)_*\mu\|_{\rm TV}\le4\varepsilon`$.
If two far pairs share an endpoint, their reflections compose to show that the two other endpoints have **ordinary** translation distance at most $`8\varepsilon`$; their doubled distance is at most $`16\varepsilon`$.

If there are anchors $`a,b\in S`$ with $`D(a,b)>2\gamma`$, every support point is within $`\gamma`$ of exactly one anchor: it cannot be close to both by the triangle inequality, nor far from both by composing reflections. This partitions the support into $`S_0,S_1`$. Each class has ordinary translation diameter at most $`8\varepsilon`$, by reflecting from the opposite anchor. Its doubled diameter is at most $`16\varepsilon`$. Every cross pair is therefore far, since its doubled distance is at least $`D(a,b)-32\varepsilon>\gamma`$ for sufficiently small $`\varepsilon`$.

The reflection $`u\mapsto a+b-u`$ exchanges the two classes wherever the image stays in $`S`$, by the metric and the anchor definitions. Let $`\mu_j=\mu|_{S_j}`$. The reflected $`\mu_0`$ and $`\mu_1`$ differ by at most $`8\varepsilon`$ in $`\ell^1`$: on the union of their supports the other two components of the full reflection comparison vanish. Hence both masses are $`1/2+O(\varepsilon)`$, and the normalized class laws are $`O(\varepsilon)`$-close after reflection.

### Convert a class to an exact coset

For $`x\in S_0`$, translation by $`x-a`$ has ordinary distance at most $`8\varepsilon`$ and doubled distance at most $`16\varepsilon`$. It cannot move a point from one class to the other. On the union of the supports of $`T_{x-a}\mu_0`$ and $`\mu_0`$ the complementary parts of $`T_{x-a}\mu`$ and $`\mu`$ thus vanish. The translated and original $`\mu_0`$ differ by at most $`16\varepsilon`$ in $`\ell^1`$. Recenter the normalized first class law at $`a`$, calling it $`f`$. By averaging over the centered first-class pins, $`\|f*f-f\|_1=O(\varepsilon)`$.

Here is the required finite-group idempotent stability argument. If a probability $`f`$ satisfies $`\|f*f-f\|_1=\delta`$ sufficiently small, let $`e`$ be the Dirac convolution identity and $`A=2f-e`$. Then $`\|A*A-e\|_1\le4\delta`$. Form $`B=A*(A*A)^{-1/2}`$ using the absolutely convergent binomial series about $`e`$ in the convolution algebra. It has $`B*B=e`$, and $`p=(e+B)/2`$ is idempotent and obeys $`\|p-f\|_1=O(\delta)`$, since $`\|A\|_1\le3`$. Thus $`\widehat p`$ takes only the values zero and one. The locus where it is one is a subgroup of the character group: it contains the trivial character and is inversion invariant, and on it a character $`\chi`$ satisfies $`\mathbb E_f|1-\chi|^2=O(\delta)`$. The triangle inequality in $`L^2(f)`$ gives the same bound for the product of two such characters. Its coefficient of $`f`$ then has real part $`1-O(\delta)`$, so its coefficient of $`p`$ must be one. Fourier inversion identifies $`p`$ with Haar probability on the annihilator subgroup. This supplies the required exact subgroup with TV error $`O(\delta)`$.

Consequently the normalized first-class law is $`O(\varepsilon)`$-close to uniform on $`a+H`$ for some subgroup $`H`$. By reflection the second-class law is just as close to uniform on $`b+H`$. The cosets are distinct for sufficiently small $`\varepsilon`$, since the normalized class laws have disjoint support and hence TV distance one. Combining these with the mass balance proves the abstract dichotomy.

## Planar consequence

In the near-floor planar setting of [the weighted progression transfer](weighted-progression-barrier.md#planar-transfer-even-for-arbitrary-sparse-weights), there are exclusive nominal bands at all but shrinking neighborhoods of the endpoint angles and the omitted point mass is uniformly $`o(1)`$ at every occupied pin. The common exact palette then gives $`\varepsilon=o(1)`$ for the weighted symmetric offset laws. If the two-coset alternative held along a subsequence, TV closeness allows deletion of $`o(n)`$ points to retain a density-one subset of the ideal cosets with asymptotically equal populations uniformly. In detail, delete sites outside the model and those where the relative discrepancy from the common ideal mass exceeds a threshold tending to zero slowly; TV bounds both their count within the model and their total mass. This works without assuming a lower bound on average population. There are increasingly many retained sites by the weak uniform circle limit. Retaining points cannot shrink the set of exclusive separations among the separations still realized, and the discarded endpoint mass remains $`o(1)`$ uniformly after renormalizing. The [chord-separation obstruction](chord-separation-inverse.md) now applies: it requires TV closeness to uniform on the remaining sites, not any population lower bound or density in the ambient grid. The defect remains $`o(n)`$ after deletion, so that obstruction is a contradiction.

Thus a hypothetical near-floor regular-grid sequence, including sparsely and unevenly occupied grids, must satisfy
```math
 \sup_{x,y\in S}\|\mu-T_{2(x-y)}\mu\|_{\rm TV}=O(\sqrt{\varepsilon})=o(1).
```
The small-diameter branch is **approximate** invariance only. Iterating an $`o(1)`$ error along arbitrarily long sums of doubled differences need not give an $`o(1)`$ error. A density-free inverse theorem for this remaining branch, a grid decomposition in the first place, and the unrestricted superlinear bound are not proved here.

**Check.** The progression and reflection estimates and the two-anchor partition were tested on 1,110 integer-weight perturbations of one- and two-coset cyclic laws, including 578 separated two-anchor cases. The proof does not rely on the tests.
