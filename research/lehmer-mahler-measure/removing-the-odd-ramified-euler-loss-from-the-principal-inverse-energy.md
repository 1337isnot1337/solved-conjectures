# Removing the odd-ramified Euler loss from the principal inverse energy

Keep the finite-split quaternion, the even trace degree, the original principal period and the unramified dyadic hypotheses of (RC1). Write $`D=|\mathrm{disc}(F)|`$, $`d=[F:\mathbb Q]`$, $`R=N_F\mathfrak d_{E/F}`$ and $`c(1)`$ for the arithmetic unit-ideal density. Let $`z=\mathcal Tu_1`$ be the principal genus-mean form in the scalar probability norm, $`h=|C_E|`$, $`L=\log\beta`$, and $`C_{\rm vol}=\kappa_6\sigma^2 V_{\rm tgt}/(mV_{\rm src})`$. Then for all sufficiently large $`d`$ one has
```math
 \mathcal E_{\rm inv}=\frac{2hL^2}{C_{\rm vol}}
                     \langle\mathcal R^\dagger z,z\rangle
 \ \ge\ c\,16^d c(1)R^2
    \exp\left[-C\left(\log\zeta_F(2)+\sum_{v\mid2}q_v^{-1}\right)\right].
                                                                        \tag{OE1}
```
The constants are absolute. Each odd relatively ramified place now costs at most a factor $`\exp(C/q_v^2)`$, and those of residue size three modulo four admit an exact cancellation between two local cells. The proof filters the scalar automorphic form before taking its Fourier coefficient. Replacing the inverse by the reciprocal of its operator norm would discard that information. [Fractional cusp, scalar probability and inverse energy RC1–RC5](the-fractional-cusp-of-the-ramified-salem-period.md). [Principal geometric period lower bound SF9](the-full-signed-principal-period-at-growing-discriminant.md#lower-bound-from-the-same-principal-period).

On the **entire** plastic progression $`p\equiv59\bmod120`$, $`m=7+6p`$ of (AG4), for all sufficiently large primes $`p`$,
```math
 \inf_{s\ge1}B_s(g_*)\ \ge\ \mathcal E_{\rm inv}
 \gg 16^d c(1)R^2,\qquad
              \mathcal M(g_*)\ll\mathcal E_{\rm inv}.                  \tag{OE2}
```
Here $`B_s(g_*)`$ is the actual tube energy of the physical period-two minimizer and $`\mathcal M(g_*)`$ its signed arithmetic mass. The root discriminant may follow any course along this progression. The hypotheses in (SF12) still give the converse inequality with leading coefficient $`3/4`$. [Uniform Euler and dyadic sums on AG4](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md#uniform-global-comparison-on-the-plastic-progression). [Two tangent contributions and the relative arithmetic tail LP11](local-factors-and-angles-of-the-two-salem-projections.md).

## The first nonidentity Cartan shell

At an odd relatively ramified place put $`E_v=F_v(\theta)`$, $`\theta^2=\pi u`$ with $`u`$ a unit. Use the additive character of conductor $`O`$, and $`K=\mathrm{SL}_2(O)`$ of Haar mass one. Write $`\rho`$ for the binary Weil action, $`b`$ for the unit normalization of the seed $`\chi(\bar x)`$ on $`x+y\theta\in O_E`$, and $`u_B`$ for the unit split quaternion indicator. Here $`\chi`$ is the nontrivial quadratic character of the residue field $`k`$ of odd size $`q`$, extended by zero. For the spherical quaternion seed $`u_B`$ the coefficient on $`K m(\pi^j)K`$ is $`q^{-2j}`$. On the scalar side let $`\gamma P`$ be its binary compact Gram with $`P`$ an orthogonal projection and $`\gamma=2/(q^2-1)`$. Write $`A`$ for the local raw Rallis operator and $`X`$ for its first nonidentity shell divided by $`\gamma`$. Thus in the ordinary theta realization with inner product linear in the first variable the scalar kernel of $`X`$ is
```math
   \frac{q^{-2}}{\gamma}
      \mathbf1_{K m(\pi)K}(g)
      \overline{\langle\rho(g)b,b\rangle}.                             \tag{OE3}
```
On the conjugate scalar realization conjugate this kernel too. This convention makes a right-translated theta section correspond to the same translate of its finite Schwartz vector. [Conjugate-source convention CW3](cyclic-riesz-energy-frame.md). [Compact Gram SC7 and tree multiplier SC1–SC2](split-quaternion-comparison-with-the-binary-compact-gram.md).

One has $`X=PXP=X^*`$, $`\|X\|\le C/q`$, and
```math
  \left\|\gamma^{-1}A-P-X\right\|\le C/q^2,\qquad
 A^\dagger\succeq\gamma^{-1}(1-C'/q^2)(P-X/2)^2                      \tag{OE4}
```
for sufficiently large $`q`$. In fact each shell is the compression, after inserting the binary seed, of $`q^{-2j}D_{2j}`$ between the compact projections in the tensor of the tempered scalar representation with the binary Weil representation. The insertion followed by compact projection has squared norm $`\gamma`$ on $`P`$ and vanishes off $`P`$. The regular tree bound $`\|D_{2j}\|\le2(2j+1)q^j`$ of (SC2) proves the first estimate by summing $`j\ge2`$. On $`P`$ the positive inverse of $`P+X+O(q^{-2})`$ is $`P-X+O(q^{-2})`$, as is $`(P-X/2)^2`$. This last square is bounded below by a fixed multiple of $`P`$ for large $`q`$, giving the asserted order even when the error does not commute with $`X`$. The positive range is the full $`P`$ by (SC1).

In the fractional cusp of (RC3) evaluate the binary section at $`\pi^{-1}`$ after the ordinary Weyl element $`w`$, and the quaternion section at zero. The ratio of the retained coefficient for $`Xz`$ to the same coefficient for $`z`$ is exactly
```math
     \frac{q-1-\chi(-1)}{q^4}.                                        \tag{OE5}
```
An integral upper unipotent on the left only adds the phase of the prescribed total norm. Right integral uppers and diagonal units preserve the original seed line and commute with the filter on that line: conjugation by these elements preserves its matrix coefficient in (OE3). Integral Bruhat factorization therefore gives the same ratio on every selected open Weyl sheet. The calculation below also proves equality for the local coefficient functions before any other local factors are inserted.

Let $`W`$ be the span of $`\rho(K)b`$. The finite frame of (SC7) is $`\gamma P_W`$ in the binary space. Integrating (OE3) over a right $`K`$-coset first acts on the binary seed by the projector onto the translate of $`W`$; this follows by writing the integral as an average of rank-one operators on the orbit of $`b`$. Left multiplication by $`w`$ permutes the distance-two right cosets and replaces the input binary seed in this formula by $`b'=\rho(w)b`$. Up to a single scalar, $`b'`$ is $`\chi(\overline{\pi x})`$ on $`\pi x\in O^\times`$, $`\pi y\in O`$, and zero elsewhere. Thus the desired value is $`q^{-2}`$ times the sum of the values of $`P_{\rho(g)W}b'`$ at $`x+y\theta=\pi^{-1}`$, weighted by the quaternion constant at $`g`$, and divided by $`b'(\pi^{-1})`$. For
```math
 g=n(s)m(\pi^i),\qquad
 \begin{cases}
  i=-1,\quad s=0,
  \\ i=0,\quad s\in\pi^{-1}O/O,\ s\ne0,
  \\ i=1,\quad s\in O/\pi^2O ,
 \end{cases}
```
the constant is $`q^{-2i}`$. These are all $`q(q+1)`$ cosets: each displayed integral lattice has Cartan distance two, their Iwasawa representatives are distinct modulo right $`K`$, and their number is the sphere cardinality. The split determinant space has no diagonal Weil character and its phase at zero is one.

For the projection, the part of $`W`$ supported in $`O_E`$ is the space $`U`$ of functions of $`\bar x\in k`$ with Fourier transform supported on $`k^\times`$ and parity $`\chi(-1)`$. Indeed in $`I=K_0(\pi)`$ the lower unipotents of parameter $`\pi t`$ multiply the transform $`b'`$ by the residue phases in $`t(\overline{\pi x})^2`$. These span all functions of the nonzero squares. Integral upper and diagonal factors and the line fixer $`K_0(\pi^2)`$ give the entire $`I`$-span by the coset decomposition of (SC7). Fourier inversion gives exactly $`U`$. It is the whole odd subspace for odd parity, and the even subspace orthogonal to constants for even parity. The remaining span is generated by $`\rho(n(t)w)U`$, $`t\bmod\pi`$. These functions live on the outer shell $`\pi x\in O^\times,\ \pi y\in O`$, where they have the shape $`\psi(tN(x+y\theta))F(\overline{\pi x})`$. In particular the inner and outer spaces are orthogonal.

For $`i=-1`$, the dilated support cannot reach $`\pi^{-1}`$. For $`i=0`$ only the outer shell can contribute. Take the inner product there against one of its generators. After removing the phase of $`n(s)`$, the frequency of the quadratic phase is $`s+t`$, with valuation minus one up to sign. Translating the scalar variable $`x`$ by $`\pi O`$ preserves both residue functions, while the linear increment $`2(s+t)x\pi O`$ supplies a nontrivial character and the quadratic increment is integral. Its average vanishes. For $`i=1`$ put $`x+y\theta=\pi^{-1}(X+Y\theta)`$. The input on the inner lattice before projection is a common constant times
```math
 \chi(\bar X)\mathbf1_{O_E}(X+Y\theta)
                      \psi(-sN(X+Y\theta)/\pi^2).
```
The translation $`X\mapsto X+\pi O`$ kills its projection to $`U`$ unless $`s=\pi v`$. The remaining $`q`$ inputs depend only on $`\bar X`$. After undoing the phase, the ratio of the projected value at the test point to the original value there is one in odd parity, and in even parity it is
```math
  1-\psi_k(v)\,q^{-1}\sum_{a\in k^\times}\chi(a)\psi_k(-v a^2).
```
For the opposite Fourier convention conjugate the two characters. Summing over $`v`$ gives $`q`$ in odd parity and $`q-2`$ in even parity since $`a^2=1`$ has roots $`\pm1`$. The quaternion constant for these cosets is $`q^{-2}`$, and (OE3) supplies the second $`q^{-2}`$. This proves (OE5).

## Summing the inverse-weighted row

At a finite set of large odd ramified places use $`P-X/2`$ on the scalar form. All other factors of its norm are unchanged. The original synthesis is in $`P`$ at each of these places. This follows either from positivity and the support of the product Rallis operator or by integrating the original compact binary coefficient against the modular translates of its seed with spherical quaternion factor. Hence on the form the filter equals the identity minus half the first-shell convolution. The resulting form has a finite smooth level. Horizontal Parseval and finite-sheet averaging of (RC3) apply after common refinement. The filters at distinct places commute. Positive tensor order in (OE4) is valid block by block on the physical positive range, by the scalar range identification in (SC3).

No additional quaternion frequency enters at index one. In the fractional chart the finite Iwasawa elements above have diagonal $`t\pi^i`$ with $`t=\pi^{-1}`$ and $`i\le1`$. Their quaternion supports are integral before any upper phase, which does not change support. This holds on all open Weyl sheets by the upper and diagonal covariance just used. At the dyadics the original cutoff remains $`2M`$. Every nonzero quaternion norm would therefore belong to $`4O_F`$ and be totally positive, incompatible with the total index one and positive binary frequency. The norm-one torus is compact at the modified places, and commutes with each modular operator. At the other split places the integral norm-one coordinates remain units. Thus (OE5) applies to the single principal coset, including its original character; the coefficient on the tensor product of the selected sheets is the product of the stated local multipliers. [Horoball, periodicity and orbital normalization RC3–RC4](the-fractional-cusp-of-the-ramified-salem-period.md#a-fourier-row-on-the-open-weyl-cells).

Let $`x=q^{-1}`$. Relative to the ramification factor $`q^2`$ in (OE1), the local product used in this calculation is bounded below by
```math
  (1-C'x^2)\left(1-\frac{q-1-\chi(-1)}{2q^4}\right)^2
  \frac{(1-x^2)}{(1+x)(1-x)} .
```
Here the original fractional row has weight $`q^2/(1+x)`$ including the cell measure. The inverse scalar $`\gamma^{-1}=(q^2-1)/2`$ and the volume factor $`q^2/2`$ in (RC5) supply $`1-x^2`$ after normalization, while the **exact** unit density $`\rho_{\mathfrak m}=\prod_{w\mid\mathfrak m}(1-(Nw)^{-1})`$ in the volume numerator contributes $`1-x`$ in the denominator at this ramified place. This recovers the full local density with a loss of at most $`\exp(C/q^2)`$. For the finitely many *residue sizes* below the absolute threshold in (OE4), use (RC1)'s local lower factors. Their logarithmic costs are bounded by $`C/q^2`$ after increasing the absolute constant, regardless of the number of places. The sum of all $`q_v^{-2}`$ is at most $`\log\zeta_F(2)`$. The gamma cutoff, good spherical factors, dyadic branches and remaining Euler products are those of (RC1). This proves (OE1). The two-projection upper estimate in the proof of (RC2) depends on the odd primes only through $`R^2`$, and (AG8) bounds both quantities in the exponent of (OE1) on every field of the progression. This proves (OE2). [Unit density of the literal seed CT11](odd-twisted-km-period.md#3-finite-norms-and-conductor-budgets). [Exact density in the physical volume PN7](direct-probability-norm-budget.md).

The removed harmonic cost can be unbounded even on this progression. Prescribe $`3p+4\equiv\ell\bmod\ell^2`$ at each prime in an increasing initial segment of the rational primes $`\ell>7`$. All conditions give reduced residue classes compatible with (AG4) and the optional condition at seven. Dirichlet's theorem permits a diagonal sequence of increasing primes $`p`$. For each prescribed $`\ell`$, exactly one prime of norm $`\ell`$ occurs in the relative ramification, by the norm and parity argument of (LP11). Thus the sum of the reciprocals of the odd ramified residue sizes diverges along this sequence while (OE2) still has an absolute constant.

## Exact cancellation at residue size three modulo four

For $`q\equiv3\bmod4`$ the local positive spectrum and both scalar rows can be evaluated without the norm approximation. Let $`K'`$ be the compact obtained by conjugating $`K`$ by $`\mathrm{diag}(1,\pi)`$, so its matrices have entries of the shape $`\left(\begin{smallmatrix}a&b/\pi\\\pi c&d\end{smallmatrix}\right)`$ with $`a,b,c,d\in O`$. Its intersection with $`K`$ is $`I=K_0(\pi)`$ and it has the same Haar volume one, since the indices of $`I`$ in the two groups are both $`q+1`$. The $`K'`$-orbit of the binary seed is the finite odd Weil space of dimension $`r'=(q-1)/2`$. Indeed on functions of the scalar residue supported in $`O_E`$, its generators act by residue quadratic phases, unit dilations and the unitary Fourier transform on $`k`$ up to constant phases. The Weyl rescaling preserves the indicator in the radical coordinate by Fourier duality. Odd functions vanish at zero; upper characters separate every pair $`\{\pm a\}`$ on their odd lines, and the diagonal units act transitively on these lines. This gives irreducibility. Even the $`I`$-action is irreducible on this space: it contains the opposite unipotents with all residue parameters and the units, and Fourier conjugation gives the same argument. [Adjacent compact Weil model OR2](odd-ramified-ranks-of-the-minimizing-salem-period.md#a-finite-fourier-transform-that-preserves-the-integral-lattice-model).

Every vector in this $`K'`$-orbit is supported on $`O_E^\times`$. Cartan decomposition with respect to $`K'`$ therefore shows that the binary coefficient vanishes off $`K'`$: for $`j>0`$ the dilation $`m(\pi^j)`$ shifts the whole support to a disjoint valuation shell. The quaternion coefficient equals one on $`I`$ and $`q^{-2}`$ on $`K'\setminus I`$, which belongs to the first nonidentity $`K`$-Cartan shell. Let $`P'`$ be the projection for the compact coefficient of $`b`$ on $`K'`$, so its Gram there is $`P'/r'`$ by Schur orthogonality. Restriction to a subset $`I`$ in this last integral should be interpreted through its own compact projection. Explicitly, the normalized convolution on $`I`$ represents the evaluation projection for its irreducible span of dimension $`r'`$. The corresponding compact tensor invariant spaces are nested for $`I\subset K'`$, so their compressed positive Grams satisfy $`P'/r'\preceq (q+1)\gamma P=P/r'`$. Consequently
```math
  P'\preceq P,\qquad
  A=(1-q^{-2})\gamma P+q^{-2}P'/r'
    =\frac2{q^2}\left(P+\frac{P'}{q-1}\right).                         \tag{OE6}
```
This identity holds in every scalar block. The only possible positive eigenvalues are $`2/q^2`$ and $`2/(q(q-1))`$, with the second precisely on $`P'`$. The inverse square root on $`P`$ is $`(q/\sqrt2)(P-aP')`$, where $`a=1-\sqrt{1-1/q}`$.

To compute the two rows, decompose the convolution for $`P'`$ into right $`I`$-cosets of $`K'`$. On the binary factor each coset contributes exactly $`b/(q+1)`$ before the sheet acts: irreducibility under $`I`$ gives a normalized frame $`1/r'`$ on the entire odd space and each translate spans this same space. For the quaternion value at zero, the spherical section at a matrix with bottom row $`(c,d)`$ is $`\max(|c|,|d|)^{-2}`$. If $`k`$ belongs to the open Weyl cell, the bottom row of $`kg'`$ is primitive on $`g'\in I`$ and has norm $`q`$ on each of the other $`q`$ cosets. If $`k\in I`$, then $`kg'\in K'`$ and this row is of shape $`(\pi c',d')`$. Its norm is $`q^{-1}`$ on exactly one coset, selected by $`d'\equiv0\bmod\pi`$, and one on the other $`q`$ cosets. This counts the columns of the reduced matrix up to its right lower Borel, or equivalently follows by left permutation of the $`q+1`$ cosets from $`k=1`$. Thus the ratio of the projected to the original unit coefficient, as an equality of row functions, is $`1/q`$ on the open cell at $`t=\pi^{-1}`$, and $`q`$ on the integral cell at $`t=1`$. In the latter case every bottom row is integral, so the quaternion support after the finite action is contained in the original lattice. Both choices therefore keep the global frequency pure.

For each such place retain both cells using the corresponding two diagonal cusp ideals. Any two different choices have different effective ideals $`\mathfrak t^2(\eta)`$, with $`\eta=1`$ in their own charts. If the ordinary cusp classes agree, transferring both to one diagonal representative scales the rational frequencies by the inverse square of the same ideal change. They belong to distinct unit-square Fourier orbits, as an equality would force equality of those effective ideals. Contributions are additive by horizontal Parseval. The height integrals all contain the common cutoff with $`Y`$ in the rescaled unit coordinates above $`1/D`$, since $`N\mathfrak t\le1`$. Hence no factor depending on the number of subsets is paid when using this common lower gamma integral.

On the integral cell the binary squared unit mean, including its original Haar, is $`1/(q+1)`$ by (AG7). After applying the inverse square root the two amplitudes, relative to $`q/\sqrt2`$, are multiplied by $`1-ax`$ and $`1-a/x`$ respectively, where $`x=1/q`$. The integral cell has initial squared weight $`x^3`$ times that of the fractional one. The normalized sum, including the unit density and the two original Haar masses, is exactly
```math
       \frac{(1-ax)^2+x^3(1-a/x)^2}{1-x^2}=1,\qquad a^2-2a=-x.        \tag{OE7}
```
Thus primes of residue size three modulo four incur no Euler loss in the two-cell local contribution. The remaining dyadic and good-prime factors in (OE1), and a matching leading constant for the full inverse energy, are still undetermined. [Exact integral-cell unit average AG7](arithmetic-gaps-in-the-spectrum-of-coplanar-returns.md#the-odd-ramified-unit-row-in-the-automorphic-period).
