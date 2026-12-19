# Optimal partitions at a first failure of the disk-cover bound

**Structural reduction for [Erdős 509](https://www.erdosproblems.com/509).** If the bound fails, there is a compact extremal set at the first failing component count. The square of its equilibrium Cauchy transform is rational with residues prescribed by the optimal disk covers. Every component has at least two poles. At least two different partitions must minimize the cover cost. The constraints hold for **every** simultaneous choice of supporting pairs or triples, with weights allowed to depend on that choice.

The reduction leaves open whether such a set exists. A [sharp finite inequality](FORCES.md) bounds the sum of the absolute residues from below. An integral identity identifies a remaining estimate involving the radii. [Target and sources](POWER-AUDIT.md) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/839)

## Compactness at fixed component count

Write $H(K)$ for the infimum of the total radii of finite closed disk covers of a compact plane set, and $c(K)$ for logarithmic capacity with the convention

```math
 \log c(K)=\sup_{\mu}\iint\log|z-w|\,d\mu(z)\,d\mu(w)
```

over probability measures on $K$. For a compact set with finitely many connected components, $H$ is the minimum over partitions of the components of the sum of the circumradii of the groups. Indeed two intersecting disks fit in one of radius at most the sum of theirs. After merging, assign each component to its single covering disk. Conversely use the minimum disks of the groups. Zero radii for singleton groups are allowed in computing the infimum.

A closed unit lemniscate of a monic nonconstant polynomial has capacity one and finitely many nondegenerate components. Each open sublevel component contains a zero by the minimum modulus principle. The closed set is the union of their closures by the open mapping theorem. Consequently failure of the closed finite-cover assertion would give a failure of $H(K)\le2c(K)$ for a compact $K$ with finitely many components.

Let $m$ be the least number of components for which this last bound fails. By the connected capacity bound $m\ge2$. Minimize $c(K)$ among compact sets with $H(K)=1$ and at most $m$ components. Along a minimizing sequence assume $c(K)\le(1-\epsilon)/2$ for fixed $\epsilon>0$. All $m$ components are needed. After deleting any one, the rest has covering cost at most $1-\epsilon$ by minimality of $m$ and monotonicity of capacity. Thus every individual component has circumradius between $\epsilon$ and one and capacity at least $\epsilon/2$.

The whole diameters are bounded. Otherwise two components would have distance $D$ tending to infinity along a subsequence. The average of their equilibrium probabilities gives

```math
 \log c(K)\ge \tfrac12\log(\epsilon/2)+\tfrac12\log D.
```

Translate into a fixed bounded region and take simultaneous Hausdorff limits of the components. Each limit is a nondegenerate continuum. The finite partition formula gives convergence of $H$, since circumradius is continuous and groups whose limiting sets meet can be merged at no extra cost. Capacity also converges by [Kalmykov and Kovalev, Theorem 3.4](https://arxiv.org/abs/2105.09771). Indeed these sets have a common uniform perfectness constant. From any point the distances to its own component contain $[0,\epsilon/2]$ by connectedness and the diameter lower bound. The uniform upper bound on the whole diameter now gives the annulus condition. Only continuity of capacity is used, as distinct from the statements about Green functions addressed in [the subsequent correction](https://arxiv.org/abs/2611.20215). Thus the limit $K$ is a minimizer, still with $m$ components, $H(K)=1$ and $c(K)<1/2$.

## A contact formula

Let $\mathcal P$ be all optimal partitions of this minimizer. For each group $D$ in each partition take the minimum enclosing disk of center $b_D$ and radius $r_D$. Choose two or three of its contact points $a$ and positive real weights $\alpha_{Da}$ satisfying

```math
 u_{Da}=(a-b_D)/r_D,\qquad
 \sum_a\alpha_{Da}=1,\qquad \sum_a\alpha_{Da}u_{Da}=0.
```

The center belongs to the convex hull of the contacts, since otherwise moving slightly toward that hull would reduce the radius. Use planar Carathéodory and drop zero weights.

Let $\mu$ be the equilibrium probability of $K$ and $`G(z)=\int (z-w)^{-1}\,d\mu(w)`$ off $K$. There are nonnegative weights $\lambda_P$ summing to one such that

```math
 G(z)^2=W(z):=
 \sum_{P\in\mathcal P}\lambda_P
 \sum_{D\in P}\sum_a \frac{\alpha_{Da}\overline{u_{Da}}}{z-a}
 \qquad (z\notin K).
```

Each disk contributes $`r_D/((z-a_1)(z-a_2))`$ for a diameter or

```math
 \frac{r_D(z-a_1-a_2-a_3+2b_D)}
 {(z-a_1)(z-a_2)(z-a_3)}
```

for a triangle, before weighting by $\lambda_P$. Indeed, the moments of orders zero through two of its complex residues are $0,r_D,2r_Db_D$. Compare the expansions at infinity. In particular $W(z)=z^{-2}+O(z^{-3})$.

**Proof.** For any complex-valued Lipschitz function $V$ on $K$, move $x$ to $x+tV(x)$ for small real $t$. The map is bi-Lipschitz and preserves the list of components. The derivative at zero of the logarithm of capacity equals

```math
 L(V)=\Re\iint\frac{V(x)-V(y)}{x-y}\,d\mu(x)\,d\mu(y).
```

Indeed the logarithmic kernel has this first variation with a uniform $O(t^2)$ remainder off the diagonal. Testing with $\mu$ and with the pulled-back maximizing probability $\mu_t$ bounds the derivative from both sides. The energies of $\mu_t$ on the original set tend to the maximum, since all finite energies change by $O(|t|)$. Upper semicontinuity of energy for weak convergence and uniqueness imply $\mu_t\to\mu$ weakly. The divided difference of $V$ is bounded and continuous off the diagonal, which has zero $\mu\otimes\mu$ mass because finite-energy measures have no atoms. Hence its integrals against the product measures converge.

For each optimal partition the chosen contacts bound its new cost below by $1+tA_P(V)$, where

```math
 A_P(V)=\Re\sum_{D\in P}\sum_a
          \alpha_{Da}\overline{u_{Da}} V(a).
```

Project each displaced contact relative to the new center onto its old radial unit vector and average. The center term cancels. Inactive partitions retain a strict gap for sufficiently small $t$. The ratio $c/H$ is minimized at $K$, so for $t>0$ tending to zero we obtain

```math
 L(V)\ge\min_{P\in\mathcal P} A_P(V).
```

Finite-dimensional separation gives $`L=\sum_P\lambda_P A_P`$. Indeed, an element outside the convex hull in the finite-dimensional span of these functionals could be strictly separated by evaluation at a Lipschitz function, with either sign available. The evaluations span the dual of that span since their common annihilator is zero. For fixed $z\notin K$ use $V(x)=1/(z-x)$ and $iV(x)$. Its divided difference factors into the two Cauchy kernels, proving the identity.

## Two poles on each component

The logarithmic potential of $\mu$ is $\log c(K)$ on the filled set and its excess is the Green function $g$ with pole at infinity in the unbounded complement. Here every boundary point is regular, since it belongs to a nondegenerate continuum in $K$. These are standard properties of planar logarithmic capacity, for example [Ransford, *Potential Theory in the Complex Plane*, Chapters 4 and 5](https://doi.org/10.1017/CBO9780511623776). The Cartesian complex gradient $g_x-i g_y$ equals $G$ off $K$.

The rational identity extends to every point off the union of the support of $\mu$ and the finite list of chosen contacts. Indeed modify the test $V(x)=1/(z-x)$ in a small neighborhood of $z$ missing both sets, obtaining a Lipschitz field without changing either side of the variation identity. An open subset of the interior of $K$ or a bounded complementary component would give $G=0$ on an open set, impossible for the nonzero rational function $W$. Thus $K$ has empty interior and connected complement.

For small $t>0$, the outer level $g=t$ consists of $m$ smooth Jordan curves, one around each component. To justify this, the rational formula gives only finitely many critical points off $K$. Choose $t$ below all positive critical values and so small that the sublevel lies in disjoint neighborhoods of the components. Every sublevel component meets $K$ by the minimum principle. No bounded hole is possible by the maximum principle. Compact regular levels are finite unions of smooth circles, giving the assertion.

Along one of these curves, traversed counterclockwise, $G$ has winding number $-1$ since it is the complex conjugate of the outward gradient vector. Thus $W$ has winding number $-2$. Take $t$ small enough to exclude all zeros of $W$ off $K$ from the sublevel. The argument principle yields

```math
 \#\{\text{poles of }W\text{ on }K_j\}
   =2+\#\{\text{zeros of }W\text{ on }K_j\}
```

for each component $K_j$, counted with multiplicities after cancellation of residues. In particular there are at least $2m$ distinct chosen contact points with nonzero net residue.

## Why different covers are necessary

Take an optimal partition $P$ with $k\ge2$ groups. Its disks have disjoint interiors. A strict overlap would allow two disks to be replaced by a single disk with strictly smaller total radius. Write $m_D=\mu(D)$ for each group's mass and let $V(x)=b_D$ throughout that group of components. This is Lipschitz on $K$ and $A_P(V)=0$.

For $x,y$ in distinct groups of centers $b,b'$,

```math
 |(x-y)-(b-b')|\le r+r'\le|b-b'|,
 \qquad
 \Re\frac{b-b'}{x-y}\ge\frac12.
```

The inequality is strict except possibly for a pair of contact points occupying prescribed opposite radial directions, a null set for the product of atomless probabilities. The components have positive equilibrium mass. In fact the flux around each of the small level curves above is positive and equals $2\pi$ times the enclosed mass. Hence

```math
 \sum_Q \lambda_Q A_Q(V)=L(V)>
       \tfrac12\Big(1-\sum_{D\in P}m_D^2\Big)>0.
```

In particular some positive-weight partition must have a supporting pair or triple using points from different groups of $P$. If every such support stayed in one group, its center term would cancel. This is stronger than requiring that the partition itself cross $P$.

A single positive-weight partition with several groups is therefore impossible. A single one with just one group is impossible too, since it would yield at most three poles for $m\ge2$. In the two-component case both partitions are necessary. Their costs coincide, so

```math
 \mathop{\mathrm{rad}} K
  =\mathop{\mathrm{rad}} K_1+\mathop{\mathrm{rad}} K_2=1.
```

Every selection of supports then gives a rational function with between four and nine poles, a double zero in the gap counted with multiplicity, and explicit disk residues as above. Indeed if there are $N$ poles the numerator has degree $N-2$, and the component count just proved puts exactly $N-4$ zeros on $K$. Both remaining zeros are at a single point since $W$ is a square off $K$.

## Additional restrictions

The $z^{-3}$ coefficient of the formula gives the equilibrium centroid as a convex combination of disk centers, with each disk weighted by its radius times the partition weight. A more local restriction holds for any proper subunion $A$ of components inside a disk about $b$ of radius $r$ when the rest lies at distance at least $s>r$ from $b$. Let $p=\mu(A)$. Moving $A$ by $V(x)=x-b$ and keeping the rest fixed gives

```math
 L(V)\le p-\frac{s-r}{s+r}p(1-p).
```

Indeed the interior pairs contribute $p^2$. For $x\in A$ and $y$ outside it use

```math
 2\Re\frac{x-b}{x-y}
 =1+\frac{|x-b|^2-|y-b|^2}{|x-y|^2}
 \le1-\frac{s-r}{s+r}.
```

If every positive-weight partition respects this split then $A_P(V)=H(A)$ for each of them. The groups covering $A$ already achieve its minimum since replacing their cover by a cheaper one would reduce the whole cost. Consequently $H(A)<p$. In particular, two parts that can each be enclosed in a disk missing the other cannot be separated in every positive-weight partition.

Finally the first failure cannot have central symmetry. If it did, place the symmetry center at zero and let $S$ be its image under squaring. A component fixed by the symmetry must contain zero. Indeed a full continuum missing zero admits a continuous argument on it, since a simple arc from zero to infinity in its open connected complement gives a cut for the logarithm. The difference between arguments at $-z$ and $z$ would be a constant odd multiple of $\pi$ on a fixed component, yet reversing the points negates it. Each component here is full since the complement of $K$ is connected and $K$ has empty interior. Thus at most one component is fixed, and $S$ has fewer than $m$ components. The monic polynomial inverse-image formula for capacity gives $c(S)=c(K)^2$. By minimality of $m$ and the [square-root cover inequality](POWER-MAPS.md),

```math
 1=H(K)^2\le2H(S)\le4c(S)=4c(K)^2<1,
```

a contradiction.

## A force bound and the remaining gap

Write $q_a$ for the residue of $W$ at each actual pole. The contact identity reads
$`L(V)=\Re\sum_a q_a V(a)`$. There is a necessary inequality of the opposite direction from a contact upper bound,

```math
 \frac1{2c(K)}\le \sum_a |q_a|
      \le \sum_P\lambda_P\,\#P ,
```

where $`\#P`$ counts the groups of $P$. In particular a failure requires total absolute residue strictly greater than one. The second bound is the triangle inequality. Every disk contributes one before weighting, **irrespective of its radius**. The normalization $`\sum_{D\in P}r_D=1`$ gives no upper bound of one on the sum of residue magnitudes. The distinction is essential.

For the first inequality we explain the passage from the [finite force estimate](FORCES.md) to this set. This passage also applies to other compact sets with the same regularity, rational square and first variation properties.

### Local form of the set

Near any point $b$ of $K$, let $k$ be two plus the order of $W$ there. In particular $k=1$ at a pole and $k=2$ at a regular nonzero point. In a conformal coordinate $\zeta$ centered at $b$,

```math
 W(z)\,dz^2=\big(d(\zeta^{k/2})\big)^2,\qquad
 g(z)=|\Re \zeta^{k/2}|.
```

Indeed a local primitive of $\sqrt W$ on a slit disk is, up to the additive constant, $`(z-b)^{k/2}`$ times a nonvanishing holomorphic function. Absorb its $`2/k`$ power into $\zeta$. Split a small coordinate disk into sectors between the $k$ rays where the indicated real part vanishes. Each sector maps by a choice of $`w=\pm\zeta^{k/2}`$ onto a right half-disk. Where $g>0$ its differential there is locally $`\pm d\Re w`$. On each vertical line segment in the half-disk the continuous function $g$ is therefore constant. A positive constant on part of a segment must extend to the entire segment. So $g$ depends only on $\Re w$, starts at zero at the origin, and is affine with slope $1$ or $-1$ on each interval of positivity. There cannot be an interval of positivity with two zero endpoints, or any open interval of zeros since $K$ has empty interior. Hence $g=\Re w$ in the sector. Continuity proves the formula also on the rays.

Thus poles are simple tips. Zeros on $K$ are junctions with finitely many regular analytic arms at distinct angles. Away from these finitely many points $K$ is locally a smooth analytic arc. At a junction $g$ is locally Lipschitz.

### Fekete points

For $n\ge2$ choose a tuple $x_1,\ldots,x_n$ maximizing the geometric mean pair distance $D$ on $K$. Use the forces $f_i$ and normalization $N$ from [the finite theorem](FORCES.md). The empirical probabilities tend weakly to $\mu$ and $D\to c(K)$. Indeed, averaging the logarithm of the product on independent samples from $\mu$ gives $\log D\ge\log c(K)$ at a maximum. Along any weakly convergent subsequence, truncating the logarithmic kernel below at a fixed level, including the diagonal and then removing the truncation bounds $\limsup\log D$ by the energy of the limit. Uniqueness gives both claims. Consequently for any Lipschitz field

```math
 \lim_{n\to\infty}\sum_i f_i V(x_i)
   =\iint\frac{V(x)-V(y)}{x-y}\,d\mu(x)\,d\mu(y)
   =\sum_a q_a V(a).
```

The first equality follows by grouping unordered pairs and using the same bounded divided difference as in the capacity variation. The second uses $V$ and $iV$. To pass to absolute values we must bound forces that might cancel in this weak limit.

### Smooth pieces and tips

On a compact subarc away from junctions choose a continuous unit normal $\eta$ coming from a regular parametrization. Include the endpoint when the chart contains a tip. For $x$ on this subarc the kernel $`B(x,y)=\Re(\eta(x)/(x-y))`$, $y\in K$, has a continuous extension across $x=y$. Indeed the first-order term of the chord in a smooth parametrization is tangential and the next term gives a continuous curvature limit. Choose the subarc inside its chart, so no other arc meets the diagonal there.

On the smooth interior, testing with normal fields $\eta$ times real smooth cutoffs gives

```math
 0=2\int \chi(x)\left(\int B(x,y)\,d\mu(y)\right)d\mu(x).
```

Here the support misses the tips and junctions. The identity follows by symmetry of the divided difference. Thus the continuous inner integral vanishes $\mu$-almost everywhere on the chart, including up to a tip since $\mu$ is atomless. Weak convergence of the empirical probabilities gives uniform convergence of the corresponding inner integrals on compact subarcs by continuity on a compact product. Removing the bounded diagonal term changes the averages by $O(1/n)$. With the normalization $1/N$ this proves that the sum of absolute normal components of the forces on each such subarc tends to zero. Explicitly, the normal component at $x_i$ is $`(n/N)(n^{-1}\sum_{j\ne i} B(x_i,x_j))`$, and the empirical mean of the absolute inner limit tends to zero after localization by a continuous cutoff.

At points in the smooth interior the tangential component vanishes exactly by maximality under motion along the arc. At a tip $a$ there is at most one tuple point equal to $a$. Choose a Lipschitz cutoff equal to one there and supported in the tip chart. The weak force identity and the vanishing sum for all other points in its support show that the force at the tip, taken as zero if absent, tends to $q_a$.

### Junctions

Near a junction $b$ there is a constant $\gamma>0$ such that a tuple point $x_i$ in a sufficiently small fixed neighborhood has distance at least $\gamma/n$ from every other tuple point. Indeed the fundamental interpolation polynomial

```math
 \ell_i(z)=\prod_{j\ne i}\frac{z-x_j}{x_i-x_j}
```

has modulus at most one on $K$ by maximality. Outside $K$ it satisfies $`|\ell_i|\le\exp((n-1)g)`$ by the maximum principle applied to $`\log|\ell_i|-(n-1)g`$ including the removable point at infinity. On a disk of radius $1/n$ around $x_i$ this gives a uniform bound since $g$ is Lipschitz there and $g(x_i)=0$. The Cauchy derivative estimate on the half-sized disk proves separation since the values at the tuple points are zero and one.

There are $O(n\delta+1)$ points within distance $\delta$ of $b$ by separation and the finitely many arms. For such a point other than $b$, only its normal component is needed. Points on the same local arm contribute a bounded kernel as above, and points outside the chart stay a fixed distance away. Their total contribution to the sum of the force magnitudes at the selected points is $O(\delta+1/n)$.

For distinct local arms, distances are bounded below by a positive constant times the sum of the distances to $b$, by the distinct angles. Order points on each arm by distance to $b$. The point of index $i$ has distance at least a constant times $(i-1)/n$, by the length bound on the arm inside a small disk and separation. Combining with separation for the first points, the inverse distance for a crossing pair of indices $i,j$ is at most $Cn/(i+j)$. Hence the normalized contribution is bounded by

```math
 \frac{C'}{n}\sum_{1\le i\le C'(n\delta+1)}
           \sum_{1\le j\le n}\frac1{i+j}.
```

Its upper limit as $n\to\infty$ is $`O(\delta\log(e/\delta))`$ for small $\delta$, by comparison with the integral of $`\log(1+1/t)`$ near zero. If $b$ itself is selected, all pairs involving it contribute $`O((1+\log n)/n)`$ by the same separation and counting bound.

Cover the remainder outside the junction neighborhoods by finitely many of the preceding smooth and tip charts. Let $n$ tend to infinity and then $\delta$ decrease to zero. We obtain $`\sum_i |f_i|\to\sum_a |q_a|`$. The finite inequality now gives the asserted lower bound.

## An exact integral criterion

Write $S_D$ for the rational contribution of one disk before multiplication by the partition weight. For a reference supporting diameter of that disk, with opposite endpoints $b_D\pm r_D e^{i\theta}$ and equal weights, put

```math
 T_D(z)=\frac{r_D}{(z-b_D)^2-r_D^2 e^{2i\theta}}.
```

Define the two nonnegative quantities

```math
 \delta_D=\frac1{2\pi r_D}\int_{\mathbb C}(|T_D|-|S_D|)\,dA,\qquad
 B=\frac1{2\pi}\int_{\mathbb C}
 \left(\sum_P\lambda_P\sum_{D\in P}|S_D|-|W|\right)dA .
```

Both integrands are integrable. The poles are at most simple and the terms of order $|z|^{-2}$ cancel at infinity. The triangle inequality gives $B\ge0$. For $\delta_D$, translate and scale to the unit disk. Each $S_D$ is then of the form in [the circular mean comparison](FORCES.md#4-a-circular-mean-comparison), by the balance condition. This proves $\delta_D\ge0$ after integration over circles, also showing independence of the reference direction. Scaling the slit integral there gives

```math
 \frac1{2\pi}\int_{|z|\lt R}|S_D|\,dA
 =r_D\big(\log(2R/r_D)-\delta_D\big)+o(1).
```

Translation by the fixed center changes the cutoff by at most its distance from zero, which contributes $o(1)$.

By the local form of $K$ proved above, $K$ has area zero. Elsewhere $|W|=|\nabla g|^2$. Every regular positive level carries total flux $2\pi$ by the behavior at infinity. Coarea gives $`\int_{0<g<t}|\nabla g|^2\,dA=2\pi t`$. Since $g(z)=\log|z|-\log c(K)+o(1)$ at infinity, comparison with the two nearby levels on either side of the circle yields

```math
 \frac1{2\pi}\int_{|z|\lt R}|W|\,dA
 =\log R-\log c(K)+o(1).
```

Subtracting and using $`\sum_{D\in P}r_D=1`$ for every optimal partition gives

```math
 \log(2c(K)) =
 B +\sum_P\lambda_P\sum_{D\in P}r_D\delta_D
    -\sum_P\lambda_P\sum_{D\in P}r_D\log(1/r_D).
```

Consequently a first failure would require the weighted entropy of the radii to exceed the sum of the losses in the separate circular comparisons and the cancellation between disks. The nonnegativity of those two terms alone does not exclude this.

## Scope of the argument

The rational square is a familiar feature of the [theory of critical measures](https://arxiv.org/abs/0902.0193). Here the active disk constraints give the residues, including the effect of ties among partitions. The contact equality is derived for arbitrary Lipschitz motions, so no unproved regularity of a minimizing set is needed. None of these constraints alone rules out the general nonsymmetric case.

**12 December 2026.** Written analysis and author checks only, without independent review or Lean. [Issue correction on the per-disk bound](https://github.com/1337isnot1337/solved-conjectures/issues/839#issuecomment-7649156142). The search for the finite inequality and its use in this problem included Vandermonde products, electrostatic forces, Fekete points and critical measures alongside the [target search](POWER-AUDIT.md). We found no resolution of the multi-disk estimate. The search does not establish priority.
