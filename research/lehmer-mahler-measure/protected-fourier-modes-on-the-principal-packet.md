# Protected Fourier modes on the principal binary packet

**Research continuation, 1 December 2026.** Use the even-degree,
finite-split quaternion source, the principal binary class, and the
adapted cusp of [EC2–EC3](covariance-outside-the-unit-return-sector.md#a-cusp-at-the-adapted-compact-level).
Summing all Fourier modes that still see only the auxiliary constant
term improves the unit-mode lower estimate by at most
$`2\zeta_F(2)^4/\zeta_F(4)`$. This remains true for the larger protected
window supplied by the geometric selection in
[GC1–GC4](geometric-collars-on-the-principal-binary-packet.md).
The entire protected restriction has rank one on the retained
principal binary slice. Section 5 computes the unit-frequency Gram
over every binary class and bounds the full protected operator on
those classes at the same discriminant scale.

This is an obstruction to this particular coefficient amplification.
It does not bound the remaining Fourier modes, other rational cusps,
or the full principal-slice covariance.

## 1. The actual slice and the enlarged window

Write $`D=D_F`$, $`d=[F:\mathbb Q]`$, $`r=D^{1/d}`$,
$`h=|C_E|`$, and $`L=\log\beta`$. Put
$`\pi_i=(m_Hw_i)^{-1}`$ for the auxiliary class probabilities.
For a set $`\mathscr A`$ of auxiliary records let
$`q=\sum_{i\in\mathscr A}\pi_i`$ and identify its principal binary
coefficient slice with $`\ell^2(\mathscr A,\pi)`$. A vector $`v`$
there gives the literal scalar product

```math
 g_v=\frac{H_{\rm pr}}{\sqrt h}
             \sum_{i\in\mathscr A}\pi_i v_i\Theta_i,\qquad
 \ell(v)=\sum_{i\in\mathscr A}\pi_i v_i.
 \tag{PF1}
```

The fixed principal coefficient-line phase has unit modulus and can
be absorbed once into this identification. Each $`\Theta_i`$ has
constant coefficient one and other indices $`4\nu`$, where
$`\nu=N_B(b)\in O_F^+`$ for $`0\ne b\in M_i`$.
The binary indices are totally positive integral norms.
For positive tuples, norm superadditivity gives

```math
 N(\alpha+4\nu)^{1/d}\ge N(\alpha)^{1/d}+4N(\nu)^{1/d}.
 \tag{PF2}
```

It follows that either of the following unit-square-invariant
windows is protected:

- For the full auxiliary packet, $`N\eta<5^d`$.
- If every $`M_i`$, $`i\in\mathscr A`$, has no nonzero vector
  with $`NN_B(b)\le X`$, where $`X\ge1`$, then
  $`N\eta\le(1+4X^{1/d})^d`$.

In the second case the inequality in PF2 is strictly larger than
$`1+4X^{1/d}`$ for every nonconstant auxiliary contribution.
Thus, for either window $`\mathscr W`$ and every one of its indices,

```math
 a_\eta(g_v)=\frac{\ell(v)}{\sqrt h}\,a_\eta(H_{\rm pr}).
 \tag{PF3}
```

No positivity of the nonconstant coefficients or of $`v_i`$ is used.
The second window grows with the geometric cutoff, but its coefficient
dependence is still only the single functional $`\ell`$.

## 2. At most two unit ambiguities per principal ideal

Let
$`U_E=O_F^{\times,+}\cap N_{E/F}(O_E^\times)`$ and
$`g_E=[U_E:O_F^{\times2}]\le2`$, as proved in
[US3a](unit-representing-packet-mass.md#1-the-actual-packet-and-the-binary-unit-classes).
For completeness, if an $`O_E`$-unit $`u`$ has positive norm,
then $`u/\bar u=\beta^j`$. The parity of $`j`$ depends only on
$`Nu`$ modulo squares of base units. If $`j`$ is even,
$`u\beta^{-j/2}`$ is an $`O_F`$-unit, so $`Nu`$ is its square.
This proves the bound two.

Fix an integral ideal $`\mathfrak n\subset O_F`$. There are at most
$`\tau_F(\mathfrak n)`$ integral $`O_E`$-ideals of relative norm
$`\mathfrak n`$: locally there are $`k+1`$ at a split prime of
exponent $`k`$, and at most one at a nonsplit prime.
For a principal such ideal $`\mathfrak I=(x)`$ admitting a generator
of positive relative norm, its positive generator norms form a
single coset of $`U_E`$. Consequently they occupy at most $`g_E`$
classes modulo $`O_F^{\times2}`$.

For a fixed positive generator $`\eta`$ of $`\mathfrak n`$, let
$`m_\eta`$ count the eligible principal ideals with a generator of
relative norm $`\eta`$. Write $`N_{\mathfrak n}`$ for their number
before fixing $`\eta`$. Then

```math
 \max_\eta m_\eta\le N_{\mathfrak n}\le\tau_F(\mathfrak n),
 \qquad
 \sum_{\substack{[\eta]\bmod O_F^{\times2}\\(\eta)=\mathfrak n}}
 m_\eta\le g_E N_{\mathfrak n}.
 \tag{PF4}
```

For a fixed ideal and exact norm, the generators differ by
$`\pm\beta^j`$. The literal odd source has at most two primitive
$`\beta`$-orbits, each of absolute coefficient $`1/L`$.
Cutoffs or phases can only decrease the resulting absolute bound.
This is the coefficient convention in
[AW5](all-binary-genus-covariance.md#10-all-binary-coefficients-in-the-unchanged-norm-window).
It follows from PF4 that

```math
 \begin{aligned}
 \sum_{\substack{[\eta]\bmod O_F^{\times2}\\(\eta)=\mathfrak n}}
       |a_\eta(H_{\rm pr})|^2
 &\le \frac4{L^2}\sum_\eta m_\eta^2
 \le \frac{4g_E}{L^2}\tau_F(\mathfrak n)^2 .
 \end{aligned}
 \tag{PF5}
```

The argument counts ideals before applying the unit ambiguity.
Replacing it by the number of all positive base-unit square classes
would introduce the unnecessary factor $`2^{d-1}`$.
PF5 also holds for any one fixed binary ideal class, by applying the
same argument to $`(x)I_a^{-1}`$; this does not allow summing the
bound over binary classes without accounting for their number and
correlations.

## 3. The exact rank-one restriction and its mass

Let $`\kappa'`$ be the finite compact mass in EC2 and set

```math
 \begin{gathered}
 V_{\rm src}=D^{3/2}\zeta_F(2)/\pi^d,
 \\ J_d(t)=\int_{\substack{y_j>0\\\prod_j y_j>t^d}}
             e^{-4\pi\sum_j y_j}\prod_j y_j\,dy_1\cdots dy_d,
 \\ B_{\rm ad}=\frac{2\kappa'\pi^d}{LD^2\zeta_F(2)}J_d(1/r).
 \end{gathered}
 \tag{PF6}
```

Let $`R_{\mathscr W}`$ take a product on this slice to precisely its
window Fourier terms in the disjoint region $`\prod y_j>1/D`$,
with the original scalar probability measure. Horizontal Fourier
projection is contractive, since the window is unit-square invariant.
The translations have covolume $`1/\sqrt D`$ and the effective
finite-patch factor is $`\kappa'/(2V_{\rm src})`$.
Unfolding the unit squares and then setting
$`t_j=\sigma_j(\eta)y_j`$ gives the nonnegative scalar

```math
 B_{\mathscr W}=
 \frac{\kappa'L}{2V_{\rm src}\sqrt D}
 \sum_{\substack{\eta\in\mathscr W\\\bmod O_F^{\times2}}}
 |a_\eta(H_{\rm pr})|^2 N(\eta)^{-2}
       J_d\big((N(\eta)/D)^{1/d}\big).
 \tag{PF7}
```

For $`q>0`$ put $`u_{\mathscr A}=1_{\mathscr A}/\sqrt q`$.
PF3 proves the exact identity on the retained coefficient slice:

```math
 hL(R_{\mathscr W}\mathcal T)^*(R_{\mathscr W}\mathcal T)
       =q B_{\mathscr W}P_{u_{\mathscr A}},
 \qquad
 B_{\rm ad}\le B_{\mathscr W}
 \le g_E\frac{\zeta_F(2)^4}{\zeta_F(4)} B_{\rm ad}.
 \tag{PF8}
```

The lower bound uses only the unit-square orbit, whose literal
coefficient is $`2/L`$. For the upper bound,
$`N(\eta)\ge1`$ implies that the $`J_d`$ factor in PF7 is at most
$`J_d(1/r)`$. Apply PF5, enlarge the ideal set to all integral
ideals, and use the absolutely convergent Euler identity

```math
 \sum_{\mathfrak n}\frac{\tau_F(\mathfrak n)^2}{N(\mathfrak n)^2}
                  =\frac{\zeta_F(2)^4}{\zeta_F(4)}.
 \tag{PF9}
```

This proves PF8 independently of the size of the protected window.
If $`q=0`$, the slice and its restriction are zero.

On any bounded-Salem-measure sequence with $`d\to\infty`$,
the saved sparse Euler estimate makes PF9 $`\exp(o_B(d))`$.
Also $`r\ge58`$ eventually and

```math
 (4\pi)^{-2d}\big(1-(4\pi/r)^d\big)
       \le J_d(1/r)\le(4\pi)^{-2d}.
```

Therefore the unique positive eigenvalue in PF8 has the scale

```math
 qB_{\mathscr W}
       =\frac{q\kappa'}{LD^2}(16\pi)^{-d}\exp(o_B(d)),
 \qquad(q>0).
 \tag{PF10}
```

The factor $`q`$ is retained exactly, even if it varies with the field.
For GC's selection, $`q=1-p_X`$. Enlarging the protected frequency
window with $`X=D^{3/4-\delta}`$ still leaves PF10 unchanged.
In particular it recovers no positive power of $`D`$ from this
principal adapted-cusp test.

## 4. Scope for multiple tests

Any test factoring through this protected restriction and contractive
in its literal cusp metric has $`hL`$ times its squared operator norm
at most $`qB_{\mathscr W}`$ in PF8.
Listing more unit-square representatives changes no functional, and
listing the same physical cusp in different rational diagonal
coordinates changes no integral. The covariance of that coordinate
change, including its width and weight-three coefficient factors,
is recorded in [PD9](projected-cusp-coefficients-and-petersson-diagonal.md#4-level-refinement-and-rational-cusp-coordinates).
Overlapping copies cannot be added as disjoint norm contributions.

Genuinely distinct cusps can have different transformed finite vectors,
widths and coefficient Grams. PF8 imposes no upper bound on their
total contribution. Nor does it bound product modes where a nonconstant
auxiliary term contributes. A gain from those terms, a source-specific
global coefficient norm, or a comparison between distinct cusps
requires further input. The large geometric collar in GC and the
smallness of the protected restriction are compatible: they concern
different parts of the unchanged construction.

## 5. Joint bound over every binary class

Choose the same auxiliary set $`\mathscr A`$ of mass $`q>0`$ for every binary class. Use either window of Section 1 under its stated hypotheses. After multiplying by the fixed unit class phases and passing from the binary probability norm to Euclidean class coordinates, the coefficient at $`\eta`$ is

```math
 \frac1{\sqrt h}\sum_a a_\eta(H_a)(Jv)_a,\qquad
 (Jv)_a=\sum_{i\in\mathscr A}\pi_i v_{a,i},\qquad JJ^*=qI.             \tag{PF11}
```

For each integral ideal $`\mathfrak n`$ form the matrix $`M_{\mathfrak n}=(a_\eta(H_a))_{[\eta],a}`$, with one row per positive generator modulo base-unit squares. A missing generator gives no row. Fix the same representative of each row across columns. With $`\tau=\tau_F(\mathfrak n)`$, the absolute row sums are at most $`2\tau/L`$ and the absolute column sums at most $`2g_E\tau/L`$. For a row, the integral ideal $`(x)I_a^{-1}`$ determines its class when $`Nx=\eta`$. Indeed two such presentations have ratio a rational norm-one element and define the same torus class. Across all columns there are at most $`\tau`$ distinct ideals, each giving at most two orbits. For a column, once the integral ideal is fixed, any generators of its product with $`I_a`$ having positive norm differ by a unit of positive norm. They occur in at most $`g_E`$ rows, by PF4. Cauchy–Schwarz with these absolute row and column sums gives

```math
 \|M_{\mathfrak n}\|^2\le 4g_E\tau_F(\mathfrak n)^2/L^2 .             \tag{PF12}
```

This estimate permits coherent inputs in every binary class. It is unaffected by deleting rows to respect a window. In PF7 the remaining weight of each row depends only on $`N\mathfrak n`$. Multiplying its positive Gram on both sides by $`J^*,J`$, and using PF9, bounds the norm of the entire normalized window Gram by $`qg_E B_{\rm ad}\zeta_F(2)^4/\zeta_F(4)`$. [Assignment of an ideal at a fixed generator, AW5](all-binary-genus-covariance.md#10-all-binary-coefficients-in-the-unchanged-norm-window).

The Gram of just the unit-ideal rows can be computed exactly. Write $`U=O_F^{\times,+}\cap N_{E/F}(E^\times)`$ and let $`C_U\subset C_E`$ be the embedded group $`U/U_E`$ of US3. A represented positive unit $`\eta`$ occurs in exactly one binary class, with one integral ideal, the unit ideal. Each of the two generator orbits has absolute contribution $`1/L`$ because its finite vector is a unit at every place and all the cutoff characters there have modulus one. Negating the vector changes both the primary linear factor and the finite sign, so these two terms add. For each class in $`C_U`$ its represented positive units occupy exactly $`g_E`$ rows. The columns of the unit-ideal matrix consequently have disjoint supports, and its Gram is $`(4g_E/L^2)P_{C_U}`$. [Positive unit classes US3](unit-representing-packet-mass.md#1-the-actual-packet-and-the-binary-unit-classes). [Actual unit cutoffs and orbit signs CT7–8, TK6–7](odd-twisted-km-period.md).

Let $`\mathcal G_{\mathscr W}`$ denote $`hL`$ times the input Gram of this Fourier restriction on the full retained binary and quaternion domain. Write $`P_{U,\mathscr A}`$ for the projection onto unit-representing binary coordinates, constant on each retained auxiliary fiber, in the coordinates of PF11. Its rank is $`[U:U_E]`$. Since each unit row uses the same integral $`J_d(1/r)`$, the unit-ideal Gram and the top window mass satisfy

```math
 \mathcal G_{(1)}=qg_E B_{\rm ad}P_{U,\mathscr A},\qquad
 qg_E B_{\rm ad}\le\|\mathcal G_{\mathscr W}\|
 \le qg_E B_{\rm ad}\frac{\zeta_F(2)^4}{\zeta_F(4)}.                \tag{PF13}
```

Thus even optimizing the protected modes over all binary inputs retains the $`D^{-2}`$ scale of PF10. On GC's retained auxiliary set, all binary classes in $`C_U`$ represent a totally positive unit, of absolute field norm one. The extension of GC1 with $`Y=1`$ therefore gives disjoint open collars on the union of these classes, including across different classes in the same component. Their unit-frequency Gram already attains the top protected norm up to a factor $`\exp(o_B(d))`$. This comparison applies on the adapted cusp and places no upper bound on mixed frequencies or on the total norm on other cusps.

## Written-proof status

The author derived and read the complete argument, reopening the
actual adapted-cusp normalization EC2–EC4, the ideal-orbit coefficient
argument AW5–AW7, the norm-unit parity bound US3a, and the selected
principal packet GC1–GC5. The argument is a deduction from those
saved source conventions; it imports no new external theorem.
The coordinating reader independently verified PF1–PF10 at SHA-256
a5b59ef8d129e5fd884d3a44af3b22dd341b77927a84ae32f9ae8cdacd0e7416.
A second reader checked the added PF11–PF13 at SHA-256
2669c012dfd5ac10fbe693afe8d0ffd9f8a217d9dd79c5bc2d61e203b41545d7,
including the class-matrix bound, unit-orbit signs, projection rank
and simultaneous collars for the unit-representing binary classes.
