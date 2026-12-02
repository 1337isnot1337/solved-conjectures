# A thin integral trace-norm shell consists of relative units

**Supporting arithmetic refinement (2026-11-30).** Continue the
[single-shell construction](auxiliary-label-cancellation.md). It permits all
reciprocal signatures and uses every complex embedding with its
correct multiplicity. It makes no regulator or uniform-count claim.

## Arithmetic statement and the majorant conventions

Let $`P,E,F,\iota`$ and $`d\ge2`$ be as in
[(S1)](auxiliary-label-cancellation.md#minimal-even-index-padding-and-the-prescribed-slice).
In particular $`[E:F]=2`$, $`[F:\mathbb Q]=d`$, and
$`Q_E(x)=\mathop{\mathrm{Tr}}_{F/\mathbb Q}(x\iota(x))`$.
Let $`Z`$ be any point on the reciprocal Cartan path. For
$`x\in O_E`$ assume

```math
 Q_E(x)=d,\qquad Q_Z(x)\lt d+\frac14.
 \tag{U1}
```

Then

```math
 x\in O_E^\times,\qquad x\iota(x)=1.
 \tag{U2}
```

Two inequalities for this Cartan majorant are needed. Write
$`\eta=x\iota(x)`$. Over a real embedding of $`F`$ that splits
in $`E`$, with coordinates $`x_1,x_2`$ and reciprocal positive
weights $`a,a^{-1}`$, the majorant contribution is
$`(ax_1^2+a^{-1}x_2^2)/2\ge|x_1x_2|`$. Over a real embedding
that becomes complex in $`E`$, it is $`|z|^2=\eta_\sigma`$.
Over a conjugate pair of nonreal embeddings of $`F`$, $`E`$
has two complex coordinates $`z,w`$; the contribution is
$`a|z|^2+a^{-1}|w|^2\ge2|zw|`$. Therefore

```math
 Q_Z(x)\ge\sum_{\sigma:F\hookrightarrow\mathbb C}
                   |\sigma(\eta)|.
 \tag{U3}
```

The sum has $`d`$ terms; both members of every nonreal conjugate
pair are included. Also $`Q_Z`$ is one half the sum of the weighted
squared absolute values of the $`2d`$ embeddings of $`E`$, with
weight product $`1`$. Hence

```math
 Q_Z(x)\ge d\,|N_{E/\mathbb Q}x|^{1/d}.
 \tag{U4}
```

These formulas use conjugate embeddings, not a supposed complex
conjugation automorphism of $`E`$ or $`F`$. They use the same
embeddingwise [majorant convention as (G10)](genus-coefficient-bound.md#application-to-the-direct-input-and-the-remaining-pairing).

## The norm argument, including nonreal embeddings

The element $`x`$ is nonzero because $`Q_E(x)=d`$. If
$`|N_{E/\mathbb Q}x|\ge2`$, then (U4) gives

```math
 Q_Z(x)-d\ge d(2^{1/d}-1)\ge\log2>\frac14,
```

contradicting (U1). Thus $`x`$ is an algebraic unit. The algebraic
integer $`\eta`$ is a unit in $`O_F`$ and

```math
 \mathop{\mathrm{Tr}}_{F/\mathbb Q}\eta=d,
 \qquad \prod_\sigma|\sigma\eta|=1.
```

Set $`a_\sigma=|\sigma\eta|>0`$ and
$`\epsilon=\sum_\sigma a_\sigma-d`$. Then $`0\le\epsilon<1/4`$
by the real part of the trace and (U3). With
$`\phi(a)=a-1-\log a`$, the norm identity gives

```math
 \sum_\sigma\phi(a_\sigma)=\epsilon.
 \tag{U5}
```

Every summand is nonnegative. Moreover $`\phi(2)=1-\log2>1/4`$
(the strict trapezoidal bound for the integral of $`1/t`$ on
$`[1,2]`$ gives $`\log2<3/4`$), and $`\phi`$ is increasing on
$`[1,\infty)`$. Consequently $`a_\sigma<2`$ for every embedding.
Integration of $`\phi'(a)=(a-1)/a`$ gives

```math
 (a-1)^2\le4\phi(a)\qquad(0\lt a<2).
```

For a nonreal embedding put $`z=\sigma\eta`$; the same exact
identity as in the real case gives

```math
 |z-1|^2=(|z|-1)^2+2(|z|-\mathop{\mathrm{Re}}z).
```

Summing over all $`d`$ embeddings, using the trace $`d`$ and (U5), proves

```math
 \sum_\sigma|\sigma(\eta)-1|^2
 \le4\epsilon+2\epsilon
 =6\epsilon<\frac32.
 \tag{U6}
```

If $`\eta\ne1`$, then $`N_{F/\mathbb Q}(\eta-1)`$ is a nonzero
integer. AM–GM on the $`d`$ nonnegative squared absolute values
would instead give

```math
 \sum_\sigma|\sigma(\eta)-1|^2
 \ge d\,|N_{F/\mathbb Q}(\eta-1)|^{2/d}\ge d\ge2,
```

contradicting (U6). This proves (U2). No total-reality hypothesis
and no restriction on the number of expanding quartets is used.

## Exact relative-unit counting consequence

In [(S5)](auxiliary-label-cancellation.md#thin-chains-remove-every-correction)
choose the narrower longitudinal radius

```math
 r_d=(8d+1)^{-1/2},
 \qquad s_H=\frac{\sqrt{1-r_d^2}}{4\sqrt H}.
 \tag{U7}
```

The physical auxiliary-coordinate exclusion is unchanged. For any
nonzero spherical-tail summand in (S7), the exact geometric cutoff is

```math
 Q_Z(x)<\frac{1+r_d^2}{1-r_d^2}\,d=d+\frac14.
```

Thus every surviving integral norm-$`d`$ normal has relative norm
$`1`$. Conversely every relative norm-one unit already has
$`Q_E(x)=d`$. Writing

```math
 U^1_{E/F}=\{x\in O_E^\times:x\iota(x)=1\},
```

the exact normalized period is therefore

```math
 \mathcal B_{\rm units}
 =\frac1{2\mathcal L}\int_0^{\mathcal L}
     \sum_{x\in U^1_{E/F}}
       H_p\left(\sqrt{\frac{R_t(x)}{r_d^2(d+R_t(x))}}\right)dt,
 \qquad \mathcal L=\varepsilon\log M(P).
 \tag{U8}
```

The integrand is still uniformly finite on this compact period,
by $`Q_Z(x)<d+1/4`$ and lattice discreteness. Opposite vectors,
coincident cycles and translated-window multiplicities are counted
as in [(S7)](auxiliary-label-cancellation.md#exact-integral-shell-period-and-the-surviving-lower-bound),
including its factor $`1/2`$. The balanced translates remain
and yield

```math
 \mathcal B_{\rm units}
 \ge\frac{\mathop{\mathrm{artanh}}(r_d/\sqrt{2p})}
              {6\varepsilon\log M(P)}
 \ge\frac1{24\sqrt{d(8d+1)}\,\log M(P)}
 \ge\frac1{72d\,\log M(P)}.
 \tag{U9}
```

Here $`p\le2d`$ and $`\varepsilon\le2`$; the middle bound uses
$`\mathop{\mathrm{artanh}}(t)\ge t`$.
The new count has no nonunit elements, nonzero discriminant
components or genus coefficients. Its dependence on the spacing
of relative units has not been bounded. In particular (U8)–(U9) do
not supply a uniform regulator estimate or a Lehmer gap.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file argument,
including both nonreal trace embeddings, the integral norm step,
the elementary logarithmic inequality, the strict norm contradiction,
the exact radius, oriented count and lower-bound constants. Both
reviewers also passed the final repository proof, dependency links
and README summary. This is a symbolic written
argument, with no numerical test, Lean verification, uniform
relative-regulator estimate or Lehmer gap claimed.
