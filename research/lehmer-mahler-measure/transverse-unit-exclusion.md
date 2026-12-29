# A classical two-height bound excludes transverse unit returns

This supporting reduction applies the existing Amoroso–David height
theorem to the
[exact relative-unit kernel](relative-unit-logarithms.md#exact-kernel-and-unfolding).
Below an absolute threshold for logarithmic Mahler measure, every
contributing logarithm coset lies on the original logarithmic line.
Matching bounds then identify the normalized count with the inverse
primitive relative-unit period, up to absolute constants. No positive
uniform lower bound for that period is established here. There is no
assertion that the entire
relative-unit group has rank one, or that Lehmer's conjecture follows.

Keep the notation $`n=2d\ge4`$, $`E=\mathbb Q(\alpha)`$,
$`L=\log M(P)`$, and the relative-unit logarithm lattice
$`\Lambda\subset\mathbb R^{s+t}`$. Its weights are
$`\omega_i=1`$ for a real expanding pair and $`\omega_i=2`$
for a complex quartet. Thus $`q=\sum_i\omega_i\le d`$,
$`b=\lambda(\alpha)/L`$, and
$`\sum_i\omega_i b_i=1`$. Let $`\pi`$ be weighted orthogonal
projection onto $`b^\perp`$ and $`\Lambda_\perp=\pi(\Lambda)`$.

## The height of a contributing transverse unit

The kernel and its line integral are

```math
 K(v)=H_p\left(\sqrt{\frac{(8d+1)\mathcal R(v)}{d+\mathcal R(v)}}\right),
 \qquad \mathcal R(v)=\sum_i\omega_i\sinh^2 v_i,
 \qquad \mathcal J_b(z)=\int_{\mathbb R}K(z-Tb)\,dT.
 \tag{A1}
```

Suppose $`z\ne0`$ lies in $`\Lambda_\perp`$ and
$`\mathcal J_b(z)>0`$. At some $`T`$ one has
$`\mathcal R(z-Tb)<1/8`$. Since
$`|\sinh x|\ge|x|`$ and orthogonal projection decreases norm,

```math
 \|z\|_\omega<\frac1{2\sqrt2}.
 \tag{A2}
```

Choose a relative unit representing $`z`$ and multiply it by an
integer power of $`\alpha`$. Its logarithm can be arranged as

```math
 \lambda(\beta)=z+s b,\qquad |s|\le L/2.
 \tag{A3}
```

This subtracts integer multiples of $`Lb`$ without changing the
projection. The units $`\alpha,\beta`$ are multiplicatively
independent: projecting the logarithm of a relation forces the
$`\beta`$ exponent to be zero, after which non-torsion of
$`\alpha`$ forces the other exponent to vanish.

Their heights, computed over the common field $`E`$, satisfy

```math
 n h(\alpha)=L,\qquad
 n h(\beta)=\sum_i\omega_i|\lambda_i(\beta)|
       <\frac{\sqrt q}{2\sqrt2}+\frac L2.
 \tag{A4}
```

All compact embeddings have modulus $`1`$; real pairs and complex
quartets give exactly the weights above. Weighted Cauchy–Schwarz,
(A2), and $`\sum_i\omega_i b_i=1`$ give the upper bound.
This remains valid if $`\beta`$ generates a proper subfield.

[Amoroso–David (1999), Theorem 1.6, printed page 148](https://iris.unito.it/retrieve/handle/2318/1944852/1212098/Lehmerndim-reprint.pdf)
gives, for independent $`\alpha,\beta`$ and
$`N=[\mathbb Q(\alpha,\beta):\mathbb Q]`$,
$`h(\alpha)h(\beta)\ge c_{\rm AD}/(N(\log(3N))^{212})`$,
where $`c_{\rm AD}>0`$ is absolute. Here $`N=n`$, because
$`\alpha`$ generates $`E`$ and $`\beta\in E`$. Consequently

```math
 L\left(\frac{\sqrt q}{2\sqrt2}+\frac L2\right)
       >\frac{c_{\rm AD}n}{(\log(3n))^{212}}.
 \tag{A5}
```

The exponent is $`2\kappa(2)=212`$, with
$`\kappa(j)=(j+1)((j+1)!)^j-j`$. This is the same classical
product-height dependency used in the
[earlier core filter](bounded-compatible-mark-gap.md#a-classical-two-height-filter-on-the-least-degree-core);
it is not a new height estimate.

## An absolute exclusion threshold

If $`L\le1`$, then $`q\le n/2`$ and $`n\ge4`$ imply

```math
 \frac{\sqrt q}{2\sqrt2}+\frac L2
       \le\frac{\sqrt n}{4}+\frac12\le\frac{\sqrt n}{2}.
```

A nonzero contributing transverse coset would therefore force

```math
 L>\frac{2c_{\rm AD}\sqrt n}{(\log(3n))^{212}}
   \ge\frac{2c_{\rm AD}}{\sqrt3}
           \left(\frac{\exp(1)}{424}\right)^{212}.
 \tag{A6}
```

For the last step set $`x=\log(3n)`$. The minimum of
$`\exp(x/2)/x^{212}`$ for $`x>0`$ occurs at $`x=424`$.
Thus define

```math
 \delta=\min\left\{1,
       \frac{2c_{\rm AD}}{\sqrt3}
             \left(\frac{\exp(1)}{424}\right)^{212}\right\}>0.
 \tag{A7}
```

If $`0<L<\delta`$, then $`\mathcal J_b(z)=0`$ for every
nonzero point of $`\Lambda_\perp`$. The exact unfolded count
therefore reduces to

```math
 \mathcal B_{\rm units}
       =\frac{\omega}{2L_*}\mathcal J_b(0),
 \tag{A8}
```

where $`\omega`$ is the relative torsion order and $`L_*`$ the
primitive logarithmic period on this line. No least-degree,
signature or proper-subfield hypothesis is needed for the exclusion.
Other relative units still exist when their rank exceeds one; their
transverse logarithms lie outside this local kernel's support.

For a hypothetical input chosen first by least degree below a fixed
threshold and then by least Mahler measure in that degree, one also
has $`L_*=L`$. The second minimum exists by bounded integral
coefficients. If $`a=m a_*`$ with $`m>1`$, choose a relative
unit $`\epsilon`$ with logarithm $`a_*`$. It is non-torsion,
and $`n h(\epsilon)=L/m`$. Its degree is at most $`n`$, so
its Mahler measure is at most $`\exp(L/m)<M(P)`$, contradicting
one of the two minimizing choices. Its minimal polynomial is also
reciprocal: $`\iota`$ restricts to the nontrivial inversion
automorphism on $`\mathbb Q(\epsilon)`$. This argument supplies
no positive lower bound for $`L`$.

## Matching longitudinal kernel bounds

Use the velocity $`\nu^2=\sum_i\omega_i b_i^2`$ from
[(N1)](relative-unit-logarithms.md#velocity-normalization-and-the-prime-root-test).
On the support $`\mathcal R(Tb)\le1/8`$, the squared argument
of $`H_p`$ in (A1) satisfies

```math
 \frac{(8d+1)\mathcal R(Tb)}{d+\mathcal R(Tb)}
       \ge8\mathcal R(Tb)\ge8\nu^2T^2.
 \tag{A9}
```

The first inequality is exactly $`\mathcal R\le1/8`$; the
second uses $`|\sinh(Tb_i)|\ge|Tb_i|`$. Monotonicity of
$`H_p`$, extended by zero above $`1`$, gives

```math
 \mathcal J_b(0)
   \le\int_{\mathbb R}H_p(\sqrt8\,\nu|T|)\,dT
   =\frac{\mathbb E|\theta_1|}{\sqrt2\,\nu}
   \le\frac1{\sqrt{2p}\,\nu}
   \le\frac1{\sqrt{2d}\,\nu}.
 \tag{A10}
```

Here $`\theta`$ is uniform on the unit sphere in $`\mathbb R^p`$,
so $`\mathbb E|\theta_1|\le\sqrt{\mathbb E\theta_1^2}=1/\sqrt p`$,
and $`p\ge d`$. The equality is the tail-integral formula.

Conversely, the balanced window has half-width
$`\mathop{\mathrm{arsinh}}(r_d/2)/\nu`$ and
$`H_p\ge1/12`$ there. Hence

```math
 \mathcal J_b(0)
 \ge\frac{\mathop{\mathrm{arsinh}}(r_d/2)}{6\nu}
 \ge\frac1{36\sqrt d\,\nu},
 \qquad
 \mathop{\mathrm{arsinh}}(r_d/2)
 \ge\frac1{\sqrt{32d+5}}\ge\frac1{6\sqrt d}.
```

Below (A7), these estimates give

```math
 \frac1{72L_*}
  \le\frac{\sqrt d\,\nu}{\omega}\mathcal B_{\rm units}
  \le\frac1{2\sqrt2\,L_*}.
 \tag{A11}
```

The period $`L_*`$ belongs to the relative-unit logarithm lattice;
it is not identified with the primitive closed-geodesic period in
the full orthogonal quotient. Dividing by $`\omega`$ removes the
exact finite torsion multiplicity. Up to the absolute constants in
(A11), the remaining local upper-count question is precisely the
primitive relative-unit spacing. Neither the classical height
theorem nor these matching kernel bounds control that spacing.

## Review and verification

**Written review (2026-11-30).** The coordinating and independent
mathematical reviewers passed the complete off-file exclusion and
matching kernel bounds. Both inspected the original Amoroso–David
Theorem 1.6 on printed page 148, and checked the common field degree,
independence, complex-place multiplicities, absolute minimum,
primitive-unit scope and both kernel constants. Both reviewers also
passed the final repository proof, dependency links, README summary
and the explicit absence of a period lower bound. This is a symbolic
written reduction using a classical dependency; no numerical test, Lean
verification, uniform relative-unit spacing or Mahler gap is claimed.
