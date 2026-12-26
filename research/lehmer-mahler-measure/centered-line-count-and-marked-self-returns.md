# A signed comparison to Haar and the congruence condition for marked self-returns

Use the even-degree, finite-split Salem model at fixed measure ceiling $`B`$, with trace-field degree $`d`$, discriminant $`D`$ and $`d,D^{1/d}\to\infty`$. Let $`U`$ be the maximal normalized rational-line height on the adapted Hilbert modular quotient, $`C_w`$ the number of lines of height at least $`w`$, and $`\mu`$ Haar probability. Take $`e`$ to be the intensity of a unit joint input with squared output norm at least $`t^d`$ times the top squared norm, the genus-mean trace intensity, or the intensity of a unit mean input above the analogous threshold, for fixed $`0<t<1`$. Write $`\mathbb E_e f=\int fe\,d\mu/\int e\,d\mu`$. Put

```math
 u_0=(\pi/4)^d/D,\qquad u_1=D^{-3/4},\qquad
 S=C_{u_0}-\frac{u_1}{u_0}C_{u_1}.
```

Then the following is a signed comparison for the actual period energy:

```math
 \mathbb E_\mu S=0,\qquad
 0\le 1-\frac{\mathbb E_e S}{\mathbb E_e C_{u_0}}
                \le D^{-1/8+o(1)},\qquad
 \mathbb E_e S=D^{1/2+o(1)}.                                        \tag{CL1}
```

At any single threshold $`w=D^{-a}`$ with fixed $`0<a<1/2`$, there is also an absolute comparison

```math
 \mathbb E_e C_w-\mathbb E_\mu C_w=1+O(D^{a-1/2+o(1)}).             \tag{CL2}
```

CL1 cancels the unknown field-dependent residue. At the single covering threshold $`u_0`$, its sign relative to Haar remains undetermined.

## Counting at the second threshold

At every $`u_0\le w\le1`$, the smoothed horizontal mean in SPC3 is at most $`1+C_B^d/(w\sqrt D)`$. Indeed the maximal height satisfies $`U\ge u_0`$, and the extra factor $`(wU)^{-1/(2\log d)}`$ is at most $`C_B^d`$. The critical fluctuation in SPC4 has the factor $`w^{-1/2}`$ times the height bound in FRE1. Its remaining constants, including the Gaussian integral, are uniform in $`w`$. Applied at $`w=u_1`$ this gives

```math
 C_{u_1}\le
 \begin{cases}
 D^{3/8+o(1)},& U>1,
 \\ D^{5/8+o(1)},& U\le1 .
 \end{cases}
```

Here $`1+C_B^d/(u_1\sqrt D)=1+D^{1/4+o(1)}`$, and the shallow critical height factor is at most $`1+D^{1/4}`$. Moreover $`C_{u_1}=1`$ whenever $`U>D^{3/4}`$. The determinant inequality bounds the height of every other line by $`1/U<u_1`$. [Gaussian mean and fluctuation SPC2–SPC4](smoothed-pointwise-count-of-rational-lines.md). [Determinant formula CM3](cusp-multiplicity-on-the-period-energy.md#slopes-at-a-given-rational-line).

Under each specified energy probability, $`\Pr_e(U\le1)\le D^{-1/2+o(1)}`$ and $`\Pr_e(U\le D^{3/4})\le D^{-1/4+o(1)}`$. The lower-height tail estimate also holds with a closed endpoint: the pure gamma row bounds hold for a non-strict threshold, and the restriction estimate for the error applies to every measurable set. Equivalently the level sets of $`U`$ have Haar measure zero, since they are contained in a countable union of individual line-height level sets. Integrating over $`U\le1`$, $`1<U\le D^{3/4}`$ and $`U>D^{3/4}`$, respectively, gives

```math
  \mathbb E_e C_{u_1}\le D^{5/8-1/2+o(1)}
             +D^{3/8-1/4+o(1)}+1\le D^{1/8+o(1)}.                  \tag{CL3}
```

At the covering threshold the first moment is $`D^{1/2+o(1)}`$, while $`u_1/u_0=D^{1/4+o(1)}`$. This proves the energy estimate in CL1. On the Haar side $`\mathbb E_\mu C_w=K/w`$ exactly for all thresholds, with $`K=(2\pi)^d h_FR_F/(4D\zeta_F(2))>0`$. Thus the two Haar terms cancel exactly for each field. One consequence that involves only single-threshold means is

```math
 \max\left\{\frac{\mathbb E_e C_{u_0}}{\mathbb E_\mu C_{u_0}},
        \frac{\mathbb E_\mu C_{u_1}}{\mathbb E_e C_{u_1}}\right\}
       \ge D^{1/16-o(1)} .
```

Indeed the product of the two ratios is at least $`D^{1/8-o(1)}`$ by CL1. Their denominators are positive; for the second, the region $`U>D^{3/4}`$ already has energy probability tending to one. [Energy estimates (3)–(5) and (8)](global-period-energy-from-the-maximal-cusp-term.md). [Haar mean HC1](second-moment-for-coverage-by-the-adapted-cusps.md).

For a single mean input above its threshold one can replace $`u_1`$ by $`w=D^{-2/3}`$ and improve the relative error in CL1 to $`D^{-1/6+o(1)}`$. The domain $`1<U\le D^{2/3}`$ has energy probability at most $`D^{-1/3+o(1)}`$ and count at most $`D^{1/3+o(1)}`$. Below height one the stronger mean-input probability bound is $`D^{-1+o(1)}`$, while the count is at most $`D^{7/12+o(1)}`$. Above $`D^{2/3}`$ the count is one. Thus $`\mathbb E_e C_w\le D^{o(1)}`$, and $`(w/u_0)\mathbb E_e C_w\le D^{1/3+o(1)}`$. The Haar cancellation at this pair of thresholds is again exact.

For CL2, the count is one throughout $`U>D^a`$, and the exceptional region has energy probability at most $`D^{-1/2+o(1)}`$ by (5) with $`\epsilon=1-a`$. The angular packing bound gives $`C_w\le\pi/w`$ everywhere. Hence $`|\mathbb E_e C_w-1|\le D^{a-1/2+o(1)}`$. The Haar mean is at most the same error scale, since $`K\le D^{-1/2+o(1)}`$. [Angular packing WM8](weighted-moments-and-the-spherical-energy-projection.md#how-many-cusp-sectors-can-overlap). [Residue upper bound AH1](haar-mass-and-fourier-cost-of-lowering-the-adapted-cusp.md).

## What a marked return tests

Fix the Salem datum and a marked, oriented geodesic in a component of the five-dimensional orthogonal quotient. Let $`A`$ be one axis over that geodesic, $`\Gamma`$ the component group, and $`\Gamma_A`$ the stabilizer of the oriented axis. For an integral ideal $`\mathfrak n`$, take the congruence cover of PC1. In the lattice frame for this marked record its canonical elevation lies in the subgroup $`\Gamma_{\mathfrak n}`$ that fixes both the binary projector $`p`$ and its oriented determinant inclusion $`\iota`$ modulo $`\mathfrak n`$. The record stabilizer satisfies $`\Gamma_A\subseteq\Gamma_{\mathfrak n}`$. Thus its primitive period and oriented stabilizer order are preserved.

A self-return between distinct lifts of the oriented record is described by a double coset $`\Gamma_A\gamma\Gamma_A`$ whose ordered axes $`A,\gamma A`$ are distinct and admit a common perpendicular. Passing to this canonical elevation retains exactly the base double cosets satisfying

```math
 \gamma p\gamma^{-1}\equiv p,\qquad
 \gamma\iota\equiv\iota\pmod{\mathfrak n}.                           \tag{CL4}
```

Both conditions are constant on the double coset. If they hold, its stabilizer $`\Gamma_A\cap\gamma\Gamma_A\gamma^{-1}`$ and its perpendicular length are unchanged. If they fail, that coset is absent from the elevation's ordered self-returns. This follows directly by replacing $`\Gamma`$ with $`\Gamma_{\mathfrak n}`$ in the double coset description while using the same $`\Gamma_A`$. [Marked axis stabilizers JP2–JP4](joint-binary-quaternion-packet.md). [Canonical congruence elevations PC1](congruence-collars-preserving-the-marked-packet.md).

In contrast, the original period synthesis can be carried unchanged to this cover. Pull back the original theta kernel in its orthogonal variable, retain its original finite Schwartz vector and choose the canonical elevation for each marked record. For every value of the Hilbert modular variable the integral of this pullback along an elevated primitive geodesic equals the base integral: its projection has degree one, with the same arc length, orientation, and finite stabilizer normalization. The binary labels, quaternion record weights, original finite record phases and Hilbert probability measure are the same. Therefore the synthesis outputs for the original coefficient space and all their rational-line statistics, including CL1, are identical. This statement concerns the pullback kernel and precisely these marked elevations. The space of all elevations preserving the period can be larger. [Original coefficient space and record phases AC1–AC2](all-binary-genus-covariance.md#1-the-binary-hilbert-space-and-its-actual-phases). [Other primitive elevations](all-period-preserving-lifts-in-the-congruence-tower.md).

The two geometries already differ at an explicit scale. For any fixed $`\epsilon>0`$ put $`H=D^{3/2+\epsilon}`$. A proportion at least $`1-D^{-\epsilon+o(1)}`$ of the principal quaternion-record probability on the base has a self-return of one common exact length with $`\cosh\Delta\le H`$. Choose a level with $`N\mathfrak n>H`$. On the canonical packet upstairs, any two distinct lifted axes in a component satisfy $`\sinh\Delta\ge N\mathfrak n`$, so there are no such self-returns at this height. This comparison holds also when the level varies with the field, since PC1 gives the numerical bound at each ideal. The level-sensitive indicator CL4 is necessary to distinguish these actual marked counts using the old data. [Common self-return length URC2](self-return-count-from-spacelike-unit-reflections.md). [Separation in the cover PC1](congruence-collars-preserving-the-marked-packet.md).
