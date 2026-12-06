# One-root Gaussian comparison in every reciprocal signature

This supporting lemma supplies a concrete reverse comparison
for a specified one-root Gaussian below the already established
two-height threshold. Its translated-window lower bound holds without
that threshold. It does not prove an upper bound for the thickened
shell, and it does not identify this one-root operator with the full
Gaussian long-root block used in the split-signature upper estimate.

Use the field lattice, compact-holonomy Cartan probability $`\mu`$,
and global shell $`S_{r_d}`$ of the
[existing dynamics interface](cartan-dynamics-interface.md).
The input is any monic irreducible reciprocal unit polynomial of
degree $`2d\ge4`$ and logarithmic Mahler measure $`L>0`$.

## 1. An embedding-adapted root

Let the original signature be $`(p,q)`$, with
$`p+q=2d`$, $`p\ge q\ge1`$, and $`p-q=2h`$.
Use split coordinates

```math
 Q=X\cdot Z+|Y|^2,
 \qquad \zeta=(X-Z)/2,
 \quad X,Z\in\mathbb R^q,\ Y\in\mathbb R^{2h}.
 \tag{B1}
```

They are adapted to the individual field embeddings, rather than
to an arbitrary rotation of the compact positive subspace. At a
real expanding pair, the isotropic coordinates of a relative unit
have absolute values $`e^v,e^{-v}`$. At a complex expanding
quartet they are the two real coordinates of vectors of lengths
$`\sqrt2 e^v,\sqrt2 e^{-v}`$. Each of the two positive
coordinates at a compact trace embedding has absolute value at most
one. These estimates include all signs and phases.

The actual compact holonomy closure in $`\mu`$ rotates within
these field-embedding blocks, so it preserves these coordinate
bounds. An arbitrary compact-group rotation mixing all the compact
positive coordinates is not being averaged here.

If $`q\ge2`$, select any long root on two coordinates:

```math
 u_s:(Z_i,Z_j)\longmapsto(Z_i+sX_j,Z_j-sX_i),
 \qquad X,Y\text{ fixed}.
 \tag{B2}
```

Its inverse action on the negative normal coordinates adds
$`s(X_j,-X_i)/2`$. If $`q=1`$, then
$`h=d-1\ge1`$; select one compact positive coordinate
$`\eta`$ and the short root

```math
 u_s:(X,\eta,Z)\longmapsto
             (X,\eta+sX,Z-2s\eta-s^2X).
 \tag{B3}
```

Its inverse action changes $`\zeta`$ by
$`-s\eta+s^2X/2`$. These are respectively the expanding
roots of rates $`c_i+c_j`$ and $`c_1`$ from the
[split coordinate convention](root-unipotent-shell.md#1-coordinates-and-the-angular-kernel). Let $`s\sim N(0,1/d)`$ and define
$`\mathcal P_{\rm root}F(g)=\mathbb E_sF(g u_s)`$.

## 2. A uniform surviving window for each primitive translate

Let $`\nu^2=\sum\omega_i b_i^2`$ be the weighted
[logarithmic velocity](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test),
and let $`L_*`$ be the primitive
relative-unit period on the original logarithmic line. Select a
relative unit with logarithm $`jL_*b`$. At Cartan displacement
$`\Delta`$ from this position, the existing velocity estimate is

```math
 |\zeta|\le\sinh(\nu|\Delta|).
```

Set

```math
 w=\frac1{32\sqrt d\,\nu},
 \qquad
 p_0=\mathbb P\{|N(0,1)|\le1/32\}>0.
 \tag{B4}
```

For $`|\Delta|\le w`$ we have
$`|\zeta|\le1/(16\sqrt d)`$. Since each individual
rate is at most $`\nu`$, (B1) also gives

```math
 |X_i|\le\sqrt2\exp(1/(32\sqrt d))\lt2,
 \qquad |\eta|\le1.
```

On the Gaussian event $`|s|\le1/(32\sqrt d)`$, of probability
$`p_0`$, the long-root shift has norm at most
$`\sqrt2|s|<1/(16\sqrt d)`$. The short-root shift has
absolute value at most
$`|s|+s^2<1/(16\sqrt d)`$. Thus in both cases the
translated negative norm satisfies

```math
 R_{\rm after}\le\frac1{64d}
           \le\frac{r_d^2}{4},
 \qquad r_d=(8d+1)^{-1/2}.
 \tag{B5}
```

At this size the spherical kernel is at least $`1/12`$.
Indeed its squared argument is at most $`1/(4d)\le1/(2p)`$.
For a uniform sphere coordinate, the first two moments of
$`\theta_1^2`$ are $`1/p`$ and $`3/[p(p+2)]`$;
Paley--Zygmund gives probability at least
$`(p+2)/(12p)\ge1/12`$ above half its mean.

This estimate is pointwise in the phase of the unit and in the
actual compact holonomy. No rotational invariance of this
one-dimensional Gaussian is assumed or needed.

## 3. Summing the windows with their multiplicities

Write $`\omega`$ for the finite relative torsion order. There
are $`\omega`$ distinct relative units at each logarithmic
point $`jL_*b`$. The original period is $`L=mL_*`$ for an
integer $`m\ge1`$; the possible orientation period is
$`\varepsilon L`$, with $`\varepsilon\in\{1,2\}`$.
Keeping every overlapping window and every normal, nonnegative
integration gives

```math
 \int_0^{\varepsilon L}
       \sum_{j\in\mathbb Z}\mathbf{1}_{|t-jL_*|\le w}\,dt
                =\frac{\varepsilon L}{L_*}\,2w.
```

The shell's oriented factor is $`1/2`$. Applying (B5) to just
these relative units, while retaining all other integral normals
as nonnegative contributions, proves unconditionally

```math
 \mu(\mathcal P_{\rm root}S_{r_d})
       \ge\frac{\omega p_0}{384\sqrt d\,\nu L_*},
 \qquad
 \mu\!\left(\mathcal P_{\rm root}
          \frac{\sqrt d\,\nu}{\omega}S_{r_d}\right)
       \ge\frac{p_0}{384L_*}\ge\frac{p_0}{384L}.
 \tag{B6}
```

The orientation factor cancels in this exact window count. Windows
longer than the period are not collapsed to set-theoretic quotient
intersections. The full left side can initially be read as a
nonnegative extended integral.

## 4. A reverse comparison below the two-height threshold

Let $`\delta>0`$ be the absolute threshold in
[(A7)](transverse-unit-exclusion.md#an-absolute-exclusion-threshold). When
$`0<L<\delta`$, its transverse exclusion and matching
longitudinal upper estimate give

```math
 \mu(S_{r_d})\le
        \frac{\omega}{2\sqrt2\sqrt d\,\nu L_*}.
 \tag{B7}
```

Combining (B6) and (B7) yields the full-signature comparison

```math
 \boxed{\displaystyle
 \mu(\mathcal P_{\rm root}S_{r_d})
       \ge\frac{\sqrt2 p_0}{192}\,\mu(S_{r_d})}
       \qquad(0\lt L<\delta).
 \tag{B8}
```

There is no assumption that the whole relative-unit logarithm
lattice has rank one: only the contributing transverse kernel
cosets are excluded by the classical two-height application.
The unconditional (B6) already identifies a sufficient thickened
upper-count target in every reciprocal signature. Neither (B6)
nor (B8) gives that upper bound.

In particular the operator here uses one root and variance $`1/d`$.
It is different from the
full long-root Gaussian in the [summed upper estimate](root-unipotent-shell.md#4-a-summed-bound-in-the-split-case) for $`h=0`$. The comparison cannot be iterated after a
first unipotent displacement without proving new hypotheses for
the displaced measure. No stationarity, uniform injectivity radius,
or Mahler gap is asserted.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file proof, including
the embedding-block and holonomy bounds, both root shifts, the
spherical tail, overlapping-window multiplicities, torsion and
orientation factors, and the exact comparison constant. Both also
passed the final repository proof, dependency links and README
summary, including the different-operator and all-signature scope.
This is a symbolic
written estimate. No numerical test, Lean verification, uniform
thickened upper bound or Mahler gap is claimed.
