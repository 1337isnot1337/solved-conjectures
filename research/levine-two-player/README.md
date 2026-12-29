# Two specified cells in the two-player Levine hat game

**Source update, 29 December 2026.** [Yanis Boudali, Theorem 1.1](https://doi.org/10.5281/zenodo.25138845) gives a further argument for the upper bound. [Tokengrinder’s Lean theorem](https://github.com/tokengr1nder/LevineHatGame/blob/7a205a532cf9a87c9a0a246ca40f207ed6e4af27/Hat720/Result.lean#L40-L46) gives the bound for almost everywhere measurable rules, measurable rules attaining it and equality of the finite supremum and the infinite value $`7/20`$. We matched the challenge and solution files to the [19 December Palomar entry](https://data.palomar-registry.org/entries/PALOMAR-2026-12-19-000278-v1.json) without rebuilding. The earlier Guo–Pei–Zhang claim is discussed below.

[Research issue 1764](https://github.com/1337isnot1337/solved-conjectures/issues/1764)
tracks the two-player problem. This archive contains partial structural
results. [Guo, Pei and Zhang report the unrestricted bound](SOURCES.md#prior-resolution-report).
We do not use their proof or claim priority. The arguments here have
author checks only, without independent review or Lean verification.

The [one-cell reduction](OPPOSITE.md) gives another restriction on
a smallest counterexample. It covers a prescribed preimage and either
a concentrated opposite cell or one with a rank-one coefficient matrix.
The [three-column argument](THREE.md) removes those conditions when at most
three visible tail positions have nonzero coefficients on that cell.
Its Harris inequality estimate for the equal-sign cell allows arbitrarily
many tail positions.

## Problem and result

Alice has a sequence $`X`$ of independent fair signs. Bob has an independent
copy $`Y`$. Alice observes $`Y`$ and selects $`f(Y)`$ from her own positions.
Bob observes $`X`$ and selects $`g(X)`$ from his. They win when both selected
signs are $`+1`$. Use arbitrary measurable selectors, which need not agree.
Write

```math
 S(f,g)=\mathbb E X_{f(Y)}Y_{g(X)},\qquad
 S(f)=\sup_g S(f,g),\qquad
 s_m=\sup_{|\mathrm{range}(f)|\le m}S(f).
```

We ignore null sets. Each selected sign has mean zero, so the success
probability is $`(1+S(f,g))/4`$. [Buhler et al., Conjecture 2](https://arxiv.org/pdf/1407.4711#page=9)
asks whether the supremum is $`7/20`$, or equivalently whether every
$`s_m\le 2/5`$. Indeed truncating Alice's output to a sufficiently large finite
set changes the signed score by at most twice the discarded probability.
For fixed $`f`$ the best response has value

```math
 S(f)=\mathbb E_X\sup_j \mathbb E_Y X_{f(Y)}Y_j .
```

Finite initial maxima suffice by bounded convergence. This uses the
first-degree pairing of [Heilman and Tamuz](https://arxiv.org/abs/2503.09042).

Relabel physical positions in each stack separately. Split Bob's visible
sequence into four events, each of probability $`1/4`$,

```math
 A=\{Y_1=+,Y_2=-\},\quad B=\{Y_2=+,Y_3=-\},\quad
 C=\{Y_3=+,Y_1=-\},\quad M=\{Y_1=Y_2=Y_3\}.
```

For a rule with outputs in $`[m]`$, $`m\ge3`$, set

```math
 e=\Pr\big((A\cap\{f\ne1\})\cup(B\cap\{f\ne2\})\cup
 ((C\cup M)\cap\{f\in\{1,2\}\})\big).
```

**Theorem.** Among selectors with $`e=0`$, the exact signed supremum is

```math
 \frac38+\frac{s_{m-2}}{16}.
```

For $`e\le 1/1920`$, if $`s_{m-2}\le 2/5`$ then $`S(f)\le 2/5`$.

Thus a counterexample with the fewest possible outputs for Alice must
have $`e>1/1920`$ for every such choice of positions. One output gives
score zero. With two outputs the best response has score at most $`1/4`$.
Indeed the coefficients are $`(X_1-X_2)\mathbb E[1_{\{f=1\}}Y_j]`$ and
the difference between any two of the expectations is bounded above by
$`\mathbb E(Y_j-Y_l)_+\le1/2`$.

The hypotheses concern two individual preimages. There is no assumption
on how Alice uses the third mixed cell $`C`$ or how either player continues
on a monochromatic triple. In particular, arbitrarily splitting $`C`$
among many remaining labels is allowed. For the relation to previously
known three-cell estimates see [the source notes](SOURCES.md).

## Best response with two exact cells

Assume $`e=0`$. Fix $`x=(X_3,\ldots,X_m)`$ and write $`\mathbb E_C,\mathbb E_M`$
for conditional expectations over Bob's hats. On $`M`$ let $`T=Y_1`$. Define

```math
 D=\mathbb E_C x_f,\qquad d=|D|,\qquad
 h_j=\mathbb E_C x_fY_j,\qquad k_j=\mathbb E_M x_f(Y_j-T)
 \quad (j\ge4),
```
```math
 K=\max(0,\sup_{j\ge4}k_j),\qquad
 w=\sup_{j\ge4}(h_j+k_j),\qquad
 c_i=\mathbb E_Y[1_{C\cup M}x_fY_i].
```

The symbol $`x_f`$ is used only on events where $`f\ge3`$.
Write $`r=(c_1+c_3)/2`$. We have $`c_3-c_1=D/2`$,
$`|c_2-c_i|\le1/4`$ for $`i=1,3`$ and
$`\sup_{j\ge4} c_j=r+w/4`$. The first three response coefficients are

```math
 X_1/4+c_1,\qquad (-X_1+X_2)/4+c_2,\qquad -X_2/4+c_3 .
```

For $`(-,+)`$ the middle coefficient wins outright or ties, since
$`c_j-c_2\le\mathbb E[1_{C\cup M}|Y_j-Y_2|]=1/2`$ for $`j\ge4`$.
For $`(+,+),(-,-),(+,-)`$ the best of the three is respectively
$`1/4+c_1,1/4+c_3,1/4+r+d/4`$. Comparing each of these with the
remaining coefficients, averaging over the four sign pairs and using
$`\mathbb E_x c_i=0`$ gives the identity

```math
 S(f)=\frac5{16}+\frac1{16}\mathbb E_x\Phi,\qquad
 \Phi=d+2(w-1-d)_+ +(w-1+d)_+ .
 \tag{1}
```

Since $`Y_j`$ is unbiased on $`C`$, $`|h_j|\le 1-d`$. On $`M`$ any two
distinct signs among $`T,Y_4,Y_5,\ldots`$ have mean absolute difference
one. Consequently

```math
 w\le1-d+K,\qquad K(x)+K(-x)\le1,\qquad
 \mathbb E K=S(f_M)\le s_{m-2}.
```

Here $`f_M`$ uses the independent signs $`T,Y_4,Y_5,\ldots`$. Subtracting
the coefficient for $`T`$ from every response has zero cost after averaging
over $`x`$. This explains the equality for $`\mathbb E K`$.

Thus $`\Phi\le d+K+2(K-2d)_+`$. Pair $`x`$ with $`-x`$. The sum of the two
positive parts $`(K-2d)_+`$ is at most $`(1-2d)_+`$. Since
$`d+(1-2d)_+=1-\min(d,1-d)`$, we get

```math
 S(f)\le\frac38+\frac{S(f_M)-\eta}{16},\qquad
 \eta=\mathbb E\min(d,1-d).
 \tag{2}
```

Taking $`f=3`$ throughout $`C`$ gives $`d=1`$, $`h_j=0`$ and
$`\Phi=1+K`$. Any rule with at most $`m-2`$ outputs can be used on $`M`$,
even reusing label 3. This proves sharpness. The same identity also
recovers the lower bound $`2/5`$ for the unrestricted supremum by iteration.

## Two large labels on the third cell

We continue with exact cells. Put $`\lambda_i=\Pr_C(f=i)`$, so
$`D=\sum_i\lambda_i X_i`$. Assume $`s_{m-2}\le2/5`$. Suppose two
distinct labels $`a,b`$ have $`|\lambda_i-1/2|\le1/60`$ for $`i=a,b`$.
We will prove

```math
 \mathbb E\Phi\le\frac{11}8+\frac\eta2.
 \tag{3}
```

In particular a balanced split into two labels costs at least $`1/640`$
in signed score, although it has $`\eta=0`$.

Let $`q=1-\lambda_a-\lambda_b`$. Condition on the signs at these two
labels agreeing or differing, each with probability $`1/2`$. With agreement,
$`d\ge1-2q>1/2`$, $`\mathbb E[d\mid\mathrm{agree}]=1-q`$ and
$`\Phi\le d+K`$. Also $`\mathbb E[K\mid\mathrm{agree}]\le2/5`$ by merging
the two labels in the smaller game. With disagreement,
$`d\le|\lambda_a-\lambda_b|+q\le1/30`$. In particular

```math
 2\eta=q+\mathbb E[d\mid\mathrm{differ}].
 \tag{4}
```

For a pair $`x,-x`$ the width of the $`h_j`$ is at most one by the absolute
difference bound on $`C`$. The same holds for $`k_j`$ on $`M`$, hence
$`w(x)+w(-x)\le2`$. If $`u\ge d`$ and both values of $`w`$ are at most
$`1+u`$, the increasing convex function of $`w`$ in (1) gives

```math
 \Phi(x)+\Phi(-x)\le 3u+d .
 \tag{5}
```

Indeed enlarge the arguments until their sum is two, then the maximum
is at $`1+u,1-u`$.

On disagreement orient the pair by $`x_a=+, x_b=-`$. Put
$`z=1_{\{f=a\}}-1_{\{f=b\}}`$, $`\mu_j=\mathbb E_C zY_j`$ for $`j\ge4`$
and $`L=\sup_j|\mu_j|`$. Then $`|h_j(x)-\mu_j|\le q`$ and
$`L\le1-|\lambda_a-\lambda_b|`$, since
$`|\mathbb E_C z\pm\mathbb E_C zY_j|\le1`$.
If $`L\le1/2`$ take $`u=1/2+q`$ in (5). Otherwise name $`a,b`$ so that
$`\mu_l=L`$ for some $`l`$. Such an index exists by Bessel's inequality.
Every other $`|\mu_j|\le1-L`$ by $`\mathbb E_C |Y_j\pm Y_l|=1`$.
Consequently we may take

```math
 u=q+\max(1-L,L+k_l(x)-1)
 \le q+\frac12+(L-1/2)k_l(x).
```

Indeed this $`u`$ is at least $`q+|\lambda_a-\lambda_b|\ge d`$. It covers
index $`l`$ on $`x`$, while on $`-x`$ that index gives excess over one at
most $`q-L`$. The other indices have excess at most $`q+1-L`$ on either
input. The upper bound on $`u`$ is the chord on $`[-1,1]`$.

For $`L>1/2`$ put

```math
 \beta=\mathbb E[k_l\mid X_a=+,X_b=-]=\mathbb E_M z(Y_l-T).
```

Use $`\beta=0`$ when $`L\le1/2`$. Averaging (5) now gives

```math
 \mathbb E[\Phi\mid\mathrm{differ}]\le
 \frac32 q+\frac34(1+\max(0,\beta))+
 \frac12\mathbb E[d\mid\mathrm{differ}].
```

To see the cost of a large $`\beta`$, observe for $`L>1/2`$ that
$`\Pr_M(Y_l\ne T,\ f\notin\{a,b\})\le(1-\beta)/2`$ by bounding the
integrand defining $`\beta`$ above by two on its support. On agreement
force the merged output on the whole branch $`Y_l\ne T`$. The signed score
of the smaller game changes by at most $`1-\beta`$. All response coefficients
on the forced branch vanish by symmetry. The other branch identifies
$`Y_l=T`$ and gives a valid smaller game of weight $`1/2`$. Thus in both
cases $`\mathbb E[K\mid\mathrm{agree}]\le\min(2/5,6/5-\beta)`$.

Combining these estimates with (4),

```math
 \mathbb E\Phi
 \le\frac{1+\min(2/5,6/5-\beta)}2+
 \frac38(1+\max(0,\beta))+\frac\eta2
 \le\frac{11}8+\frac\eta2 .
```

The bound peaks at $`\beta=4/5`$. This proves (3).

## Stability under editing the two cells

Assume $`s_{m-2}\le2/5`$, $`e\le1/1920`$ and $`S(f)>2/5`$.
Force outputs 1 and 2 on $`A,B`$ respectively and replace either of
these outputs elsewhere by 3. The edited rule $`F`$ has two exact cells
and $`S(F)>2/5-2e`$. Apply (1) and (2) to $`F`$, with all parameters
below computed for this rule. Then

```math
 \mathbb E\Phi>7/5-32e,\qquad \eta<32e\le1/60.
 \tag{6}
```

Changing one sign $`X_i`$ changes $`D`$ by $`\pm2\lambda_i`$. The mean
distance from $`D`$ to $`\{-1,0,1\}`$ is $`\eta`$, both before and after
this change. Taking the difference of nearest points and applying
the triangle inequality gives

```math
 \mathrm{dist}(\lambda_i,\{0,1/2,1\})\le\eta.
```

Call weights at most $`\eta`$ small and those within $`\eta`$ of $`1/2`$
medium.

* **All small.** We have $`\mathbb E d\le\sqrt{\eta}`$ by summing
  variances. Let $`H=\sup_{j\ge4}|h_j|`$. For each label of weight
  $`\lambda_i>0`$ the vector $`v_i=(\mathbb E_C[1_{\{F=i\}}Y_j])_{j\ge4}`$
  has squared norm at most $`2\lambda_i^2\log(1/\lambda_i)`$. Indeed
  every finite unit linear combination $`Z`$ of these independent signs
  satisfies $`\mathbb E_C\exp(tZ)\le\exp(t^2/2)`$. Jensen on $`F=i`$
  gives $`\mathbb E_C[Z\mid F=i]\le t/2+\log(1/\lambda_i)/t`$ for $`t>0`$.
  Optimize and take the supremum over unit vectors. Orthogonality of
  the $`X_i`$ now yields
  $`\mathbb E H^2\le\sum_i\|v_i\|^2\le 2\log(60)/60`$ since
  $`t\log(1/t)`$ is increasing up to $`1/60`$. But $`w\le1+H`$ gives
  $`\Phi\le2d+3H`$. Therefore $`\mathbb E\Phi<2(0.13)+3(0.37)=1.37`$,
  contradicting (6). Here $`\log(60)<4.1`$ by the exponential series.
* **One medium and all others small.** The contribution of all small
  weights to $`D`$ has mean absolute value at most $`\sqrt{\eta}`$.
  Thus $`\eta=1/2-\mathbb E|d-1/2|\ge1/2-\eta-\sqrt{\eta}`$, impossible.
* **Two medium.** By (3) and (6),
  $`7/5-32e<11/8+\eta/2<11/8+16e`$. This requires $`e>1/1920`$.
  Three medium weights would already exceed unit mass.

It remains to treat a weight $`\lambda_i\ge1-\eta`$. Here the **original**
$`f`$ differs from the three prescribed outputs $`1,2,i`$ on the mixed
cells $`A,B,C`$ on total probability $`b\le e+\eta/4<1/16`$. We give
the short version of the cyclic repair argument from
[Section 8.3 of the December report](https://hexagonmath.org/pdf/2612.00497v1).
Its stronger radius is unnecessary here.

Rename label $`i`$ as 3. Repair $`f`$ on the mixed cells, keeping its
original rule on $`M`$, to give $`f_0`$. For any opponent $`g`$, let $`g_0`$
on mixed $`X`$ choose the unique $`j`$ with $`X_j=+,X_{j-1}=-`$ cyclically
among the first three. Retain $`g`$ on monochromatic triples and let
$`a=\Pr(g\ne g_0)`$.

Against $`g_0`$, at each mixed $`Y`$ the three head scores from mixed $`X`$
alone are $`(Y_i-Y_{i+1})/4`$ with indices read cyclically, and tail
scores from this rectangle are zero. The prescribed choice wins by
at least $`1/2`$. On monochromatic $`X`$ the three head scores are equal,
and the difference from any tail is bounded by
$`\mathbb E[1_{\{X_1=X_2=X_3\}}|X_1-X_j|]=1/4`$ for $`j\ge4`$.
The same reasoning in reverse applies to $`g_0`$ against $`f_0`$.
Each unilateral error therefore costs at least $`1/4`$. The mixed
difference of the four payoffs is bounded by four in absolute value
and vanishes unless both players err, events depending on separate
stacks. Hence

```math
 S(f,g)\le S(f_0,g_0)-(a+b)/4+4ab\le S(f_0,g_0).
```

The mixed by mixed rectangle contributes $`3/8`$, the two cross
rectangles contribute zero by sign symmetry, and the remaining rectangle
has weight $`1/16`$. There both triples collapse to single fair signs,
reducing the available outputs of Alice by two, even if she reuses
head labels. Thus $`S(f_0,g_0)\le3/8+s_{m-2}/16\le2/5`$.
This rules out the last case and proves the theorem.

## Reproduction

Run `python3 -I -O -B check_cells.py` in this directory.
[The program](check_cells.py) compares the best-response formula with
direct maximization on small tables, checks the loss inequalities and
tests the rational constants. The proof above handles unbounded inputs.
