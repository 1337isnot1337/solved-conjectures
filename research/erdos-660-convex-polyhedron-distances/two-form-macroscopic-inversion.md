# Isolating a macroscopic central inversion

Use the setting of the [translation moment argument](two-form-translation-moment.md). In particular, the triaxial joint palette has size $J\le(1-\varepsilon)n/2$ for fixed $\varepsilon\gt0$. Let $`R_t`$ be the vertices matched by the inversion $p\mapsto t-p$, with occupancy $`r_+(t)`$. Suppose there is a parameter $`t_*`$ with $`s=r_+(t_*)\ge\alpha n`$ for fixed $\alpha\gt0$.

Then all other inversions together match $`o_{\varepsilon,\alpha}(n^3)`$ ordered nonscalar triangles. More precisely, let $`A_1,A_2`$ be the largest layers in the two scalar plane directions, of sizes $`M_1,M_2`$, and put $`s_i=|R_{t_*}\cap A_i|`$. The [triangle class inequality](two-forms-no-four-coplanar.md#count-triangles-with-exactly-two-zero-edges-separately) gives
```math
8J^3\ge n^3-\frac{s^3-s_1^3-s_2^3}{2}
+3\max(M_1,M_2)^3-\min(M_1,M_2)^3-o_{\varepsilon,\alpha}(n^3).
```
In particular the nonscalar excess, when macroscopic, is concentrated at a single parameter. The unrestricted distance conjecture does not assume the second form used here.

## A shifted label pair on an eigenaxis

Let $v$ be a nonzero eigenaxis shift and $\lambda$ its eigenvalue. Put $g=w^{\mathsf T}(H-\lambda I)w$. Then $g$ is unchanged by replacing $w$ by $w+v$. If the joint palette contains $`m_g`$ labels with this value of $g$, there are $`O(m_g^2)`$ vectors $w$ with both labels in the palette and this value of $g$. Indeed a pair of labels fixes the axial coordinate of $w$ by subtracting its two squared lengths, and the two forms then fix both squared perpendicular coordinates. Thus groups with $`m_g\le M`$ use at most $O(JM)$ different vectors.

For $g\ne0$, the condition $g=w^{\mathsf T}(H-\lambda I)w$ on $w=p-q$ becomes a fixed nonsingular quadratic form of the projected planar displacement equal to $g$. If $p\in A,q\in B$ with $A,B\subset P$, the number of pairs with this value of $g$ is at most
```math
O\bigl((|A||B|)^{2/3}+|A|+|B|\bigr).
```
To see this, project along $v$. Each fibre contains at most two vertices, and the projected condition is an incidence with translates of one irreducible conic. Two distinct translates meet at most four times. Two distinct query points lie on at most two translates, since subtracting their equations gives a nontrivial linear condition on the center. Apply the planar incidence bound as in the [eigenaxis calculation](two-form-translation-overlaps.md#eigenaxis-shifts).

As an application, under the same fixed-deficit assumption the individual eigenaxis translation bound improves to $`r(v)=O_\varepsilon(\sqrt n)`$. Indeed, write $h=r(v)$ and assume $h\ge\sqrt n$. For $`p\in S_v`$ and $`q\in P_0`$ from the [ordinary pair argument](two-form-translation-moment.md#scalar-layers-and-ordinary-label-pairs), there are $`\Omega_\varepsilon(nh)`$ pairs with both labels of $w=p-q$ and $w+v$ ordinary, and hence $g\ne0$. For $`M=C_\varepsilon\sqrt n`$, the pairs in groups with $`m_g\gt M`$ number at most $O((J/M)((nh)^{2/3}+n))$. Since $h\ge\sqrt n$, this is at most a constant times $`nh/C_\varepsilon`$. Take the constant $`C_\varepsilon`$ large enough to leave $`\Omega_\varepsilon(nh)`$ pairs in the light groups, supported on $`O_\varepsilon(n^{3/2})`$ vectors. The energy of these pairs is at least $`\Omega_\varepsilon(n^{1/2}h^2)`$ by Cauchy–Schwarz. The full mixed energy is at most $`O_\varepsilon(nh+n^{1/3}h^2)`$ by its expansion into internal differences of $`S_v`$. Here noneigenaxis differences have global multiplicity $`O_\varepsilon(n^{1/3})`$, and there are at most $3h$ internal eigenaxis pairs. Absorbing the $n^{1/3}h^2$ term gives $`h=O_\varepsilon(\sqrt n)`$.

## Compare each inversion to the macroscopic parameter

Fix $0\lt\eta\lt1$. Call a parameter $u$ balanced if at least $`\eta r_+(u)`$ of its matched vertices are outside $`A_i`$ for each $i$. When this fails, at most $`3\eta r_+(u)^3`$ of the ordered triples in $`R_u`$ are nonscalar, since every such triangle must have a vertex outside the heavily occupied scalar layer. All unbalanced parameters contribute $O(\eta n^3)$ in total, using $`\sum_u r_+(u)^3\le n^3+O_\varepsilon(n^{8/3})`$ from the [shape identity](two-form-translation-moment.md#a-further-gap-in-the-inversion-range).

For each parameter $t$, remove from $`R_t`$ the vertices whose membership in $`A_i`$ changes under reflection, for either $i$, and the vertices on $`A_1\cap A_2`$ and their reflection partners. The resulting set $`R^{\prime}_t`$ is reflection invariant and loses only $O(\sqrt n)$ vertices. If the reflection does not fix one largest layer, it exchanges that layer with a different parallel layer of at most $O(\sqrt n)$ vertices. If it fixes the layer, membership is preserved. The intersection $`A_1\cap A_2`$ has at most two vertices since it lies on a line.

Now put $`A=R^{\prime}_{t_*}`$ and $`B=R^{\prime}_u`$ for a balanced $`u\ne t_*`$ of occupancy $`k\ge C_\eta\sqrt n`$ with sufficiently large $`C_\eta`$. For each $p\in A$, choose $q\in B$ so that $p,q$ do not belong to the same largest scalar layer. As $p$ belongs to at most one largest layer and $u$ is balanced, this gives at least $\eta k-O(\sqrt n)$ choices. The same restriction holds for the reflected pair $`t_*-p,u-q`$ because the layer memberships are preserved. At most another $O(\sqrt n)$ choices have a nonordinary label in either pair, by the smaller scalar layer bounds and the two-vertices-per-line limit for the extreme eigenvalues. Consequently $`\Omega_{\alpha,\eta}(nk)`$ pairs give ordinary labels for both $w=p-q$ and $`w+(u-t_*)`$. The second label is that of the reflected displacement, up to sign.

If $`u-t_*`$ is off the eigenaxes, these pairs are supported on $O(n^{4/3})$ distinct vectors by the [shifted label bound](two-form-translation-overlaps.md#incidences-between-an-original-and-a-shifted-label). Their energy is $`\Omega_{\alpha,\eta}(n^{2/3}k^2)`$. On the other hand the entire difference energy of $P$ is $`O_\varepsilon(n^{7/3})`$, so each such $k$ is $`O_{\varepsilon,\alpha,\eta}(n^{5/6})`$.

The diagonal contribution to the mixed energy is at most $nk$, negligible compared to $n^{2/3}k^2$ for $`k\ge C_\eta\sqrt n`$. Summing the off-diagonal contributions for fixed $A$ and variable $`B=R^{\prime}_u`$ gives at most
```math
\sum_{d\ne0}r_{A-A}(d)\sum_u r_{R^{\prime}_u-R^{\prime}_u}(d)
\le\sum_{d\ne0}r(d)^3=O_\varepsilon(n^{8/3}).
```
Here $`p,p+d\in R^{\prime}_u`$ imply $`p,u-p-d\in S_d`$ and these two points determine $p,u$, so the inner sum is at most $r(d)^2$. Hence the sum of $k^2$ over these parameters is $`O_{\varepsilon,\alpha,\eta}(n^2)`$. Together with $`k=O_{\varepsilon,\alpha,\eta}(n^{5/6})`$, this bounds their cube contribution by $`O_{\varepsilon,\alpha,\eta}(n^{17/6})`$.

If $`u-t_*`$ is on an eigenaxis, it suffices to treat $k\ge n^{2/3}$. The three lines through $`t_*`$ have total occupancy at most $6n$, so smaller occupancies on those lines contribute $O(n^{7/3})$ in cubes. For $k\ge n^{2/3}$ take $M=\sqrt n$ in the eigenaxis calculation. The heavy groups have $O((J/M)((nk)^{2/3}+n))=o(nk)$ pairs uniformly. This leaves $`\Omega_{\alpha,\eta}(nk)`$ pairs on $O(n^{3/2})$ distinct vectors, giving energy $`\Omega_{\alpha,\eta}(n^{1/2}k^2)`$. Compare again with the total $`O_\varepsilon(n^{7/3})`$ to get $`k=O_{\varepsilon,\alpha,\eta}(n^{11/12})`$. The first moment $6n$ on the three lines makes the cube contribution $`O_{\varepsilon,\alpha,\eta}(n^{17/6})`$.

The remaining small balanced occupancies below $`C_\eta\sqrt n`$, in any direction, give at most $`O_{\varepsilon,\eta}(n^{17/6})`$ by the total second moment of inversion occupancies. Thus for fixed $\eta$ all noncentral nonscalar inversion matches account for $`O(\eta n^3)+O_{\varepsilon,\alpha,\eta}(n^{17/6})`$ ordered triangles. Since $\eta$ is arbitrary this is $`o_{\varepsilon,\alpha}(n^3)`$.

## The loss at the remaining center

In the triangle class argument use nonscalar ordered triangles with at most one zero edge. Under inversion at $`t_*`$, a matched triangle of this type belongs to a pair of distinct ordered triangles of the same type. At most $`s^3-s_1^3-s_2^3+O(n^2)`$ triangles are available for these pairs, because triples in either $`R_{t_*}\cap A_i`$ are scalar and the plane intersection contains at most two vertices. Discard one from each pair. The excess among the remaining triangles is $`o_{\varepsilon,\alpha}(n^3)`$, since nonzero translations have subcubic third moment and the other inversions have subcubic nonscalar contributions. Substituting into the triangle class inequality gives the stated estimate.
