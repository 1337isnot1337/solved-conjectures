# Compositions of intermediate affine sign matches

Use the notation of the [coordinate-sign argument](two-form-sign-orbits.md). Let $P$ be $n$ points in convex position, with a fixed deficit $J\le(1-\varepsilon)n/2$ in the joint labels of the Euclidean form and a triaxial form. For a coordinate sign matrix $g$, let $`R_{g,t}`$ be the domain of the partial matching $p\mapsto gp+t$ into $P$, with occupancy $`r_g(t)`$.

Along a sequence of fixed-deficit configurations pass to a subsequence on which each maximal occupancy divided by $n$ converges. The signs with positive limiting maximal occupancy, together with the identity, form a subgroup of order at most four. For every pair of distinct signs outside this subgroup, a cubic total of common-domain triangle matches must come from domains of size at least $n^{1/3+1/225}$. For pairs whose product is in the subgroup, there must be linearly many compatible parameter pairs whose common domains each have size on the order of $n^{2/3}$.

## Rich parameters cannot have high additive energy

For a finite parameter family $D$, put
```math
 I_g(D)=\sum_{t\in D} r_g(t),\qquad W=D-D,\qquad B=n+n^{1/3}|W|.
```
There are at most $`O_\varepsilon(B)`$ ordered pairs of distinct points of $P$ with displacement in $W$, and the same with $g^{-1}W$. Indeed, each noneigenaxis displacement has occupancy $`O_\varepsilon(n^{1/3})`$ and the eigenaxis displacements together have first moment $O(n)$. [Translation moment and pointwise bound](two-form-translation-moment.md#return-the-global-moment-bound-to-a-single-shift), [eigenaxis bound](two-form-macroscopic-inversion.md#a-shifted-label-pair-on-an-eigenaxis).

Form a bipartite graph on two copies of $P$, putting an edge $p,q$ when $q-gp\in D$. For each source $p$, its ordered pairs of distinct neighbors have difference in $W$. The analogous claim for target $q$ uses $g^{-1}W$. Thus every graph degree is $`O_\varepsilon(\sqrt B)`$. Count the triples consisting of a source and an ordered pair of distinct neighbors. There are $`O_\varepsilon(B)`$ candidate ordered neighbor pairs in the target copy, and each pair has at most $`O_\varepsilon(\sqrt B)`$ common sources by the degree bound. On the other hand Cauchy–Schwarz on source degrees gives at least $`I_g(D)^2/n-I_g(D)`$ such triples. It follows that
```math
 I_g(D)\ll_\varepsilon n+n^{1/2}(n+n^{1/3}|D-D|)^{3/4}.
```

Let $T$ be a family of order $n$ with $`r_g(t)\ge a n^{2/3}`$ for all $t\in T$, where $a\gt0$ is fixed. Then its additive energy satisfies
```math
 E(T)=\sum_v r_{T-T}(v)^2=O_{\varepsilon,a}(n^{3-4/75}),
```
with the constants also depending on the two fixed size comparisons for $|T|$. To prove it write $E(T)=|T|^3/L$, with $L\ge1$. Schoen's quantitative Balog–Szemerédi–Gowers theorem gives $D\subset T$ with $d=|D|\gg L^{-1/2}n$ and $|D-D|\ll L^4d$. [Schoen, *Note on the Theorem of Balog, Szemerédi, and Gowers*](https://arxiv.org/abs/2308.10245).

Apply the graph bound and the assumed minimum occupancy to obtain
```math
 a d n^{2/3}\ll_\varepsilon n^{5/4}+n^{3/4}L^3d^{3/4}.
```
If the first term dominates, $d\ll n^{7/12}$, giving $L\gg n^{5/6}$. Otherwise $d\ll n^{1/3}L^{12}$, and $d\gg nL^{-1/2}$ gives $L\gg n^{4/75}$. This proves the energy bound. The same bound holds for an affine image of $T$ under a coordinate sign matrix, because additive energy is invariant under invertible affine maps.

For any two families $`T_g,T_h`$ of order $n$, with all occupancies bounded below by fixed multiples of $n^{2/3}$, and any family $U$ of size $O(n)$, it follows that
```math
 \bigl|\{(t,u)\in T_g\times T_h:u-hg^{-1}t\in U\}\bigr|
 \ll n^{2-2/75}.
```
Indeed, Cauchy–Schwarz bounds the square of the count by $|U|$ times the mixed energy of $`T_h`$ and $`hg^{-1}T_g`$. The mixed energy is at most the geometric mean of their individual energies, by Cauchy–Schwarz on difference counts. When $U$ is a singleton the simpler bound $O(n)$ holds directly.

## Retain only the parameters that can supply cubic triangle counts

Call a nonidentity sign macroscopic when its maximal occupancy has a positive limiting ratio to $n$. For each such sign retain only its large-overlap parameter. The [single-anchor result](two-form-sign-orbits.md#a-large-overlap-isolates-one-parameter-for-its-linear-part) makes the other nonscalar triangle matches subcubic. For every other sign keep the parameters with occupancies between $a n^{2/3}$ and $b n^{2/3}$, where $b$ is a sufficiently large fixed constant and $a$ is a sufficiently small fixed positive constant. The [second moment and upper tail](two-form-sign-orbits.md#the-alternate-scale-for-any-fixed-sign-matrix) bound the discarded matches by $`O_\varepsilon(a n^3)+o(n^3)`$. For each retained intermediate family $`T_g`$ the second moment gives $`|T_g|=O(n)`$, and the cubic match lower bound gives $`|T_g|=\Omega(n)`$ for small enough $a$.

Delete retained nonscalar triangles with any match via a discarded parameter. The deletion costs only $`O_\varepsilon(a n^3)+o(n^3)`$. Take $a$ small enough that the [ambient orbit argument](two-form-sign-orbits.md#at-most-two-orbits-per-joint-triangle-datum) still gives $`\Omega_\varepsilon(n^3)`$ ambient orbits with at least five sign slots. In each such orbit and for any two distinct nonidentity signs $g,h$, one coset of the four-element subgroup generated by $g,h$ has at least three slots. Translation of the triple of slots $I,g,h$ can realize any such three slots. Thus one can choose a source triangle with simultaneous matches via parameters $t,u$ of types $g,h$. The relative map between their image triangles has sign $hg^{-1}$ and parameter $u-hg^{-1}t$. Its parameter is retained too, by deletion of all the other matches.

If $g,h$ are macroscopic, their two parameters are fixed for the configuration. The source triangles from distinct ambient orbits are distinct, so the common domain must have $\Omega(n)$ vertices. The relative map therefore also has $\Omega(n)$ matched vertices. This proves that the macroscopic signs together with the identity form a subgroup. It cannot be the full group by the [cross-orbit bound](two-form-cross-sign-orbits.md#consequence-for-the-affine-sign-alternatives), so its order is at most four. At least four nonidentity sign types are consequently intermediate.

## Simultaneous matches must concentrate on the larger common domains

Take any two distinct intermediate signs $g,h$. For compatible parameters $t,u$, let $`m(t,u)=|R_{g,t}\cap R_{h,u}|`$. The representative triangles from the surviving ambient orbits give
```math
 \sum_{t,u:\ u-hg^{-1}t\text{ retained}}m(t,u)^3\gg n^3.
```
By the composition bound, at most $O(n^{2-2/75})$ parameter pairs are compatible. The pairs with $m(t,u)\le n^{1/3+1/225}$ contribute only $O(n^{3-1/75})$, proving the claimed concentration beyond the $n^{1/3}$ scale. If the product sign is macroscopic, the set of compatible pairs instead has size $O(n)$. Then occupancies $m(t,u)\le c n^{2/3}$ contribute only $O(c^3 n^3)$. Take $c$ sufficiently small. Since $m(t,u)\le b n^{2/3}$ from the intermediate range, the remaining cubic contribution requires $\Omega(n)$ compatible pairs with common domains at least $c n^{2/3}$.

For comparison, over all parameters $t,u$ one has
```math
 \sum_{t,u}m(t,u)(m(t,u)-1)
 =\sum_{d\ne0}r(d)r(gd)r(hd)=O_\varepsilon(n^{8/3}).
```
Two distinct common source vertices of difference $d$ determine a source edge and edges of differences $gd,hd$ in the two images. Conversely, such three directed edges determine the two affine parameters. Hölder and the translation moment bound give the estimate. This second moment alone does not bound the cubic weight of the unusually large domains required above. The general conjecture also lacks the triaxial form used here.
