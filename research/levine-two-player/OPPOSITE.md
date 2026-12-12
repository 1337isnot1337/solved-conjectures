# One exact preimage and a concentrated opposite cell

Use the [signed score and notation](README.md). Fix $`m\ge3`$.
Suppose the preimage of label 1 is exactly $`\{Y_1=+,Y_2=-\}`$
up to a null set. Denote the opposite sign pattern by $`B`$ and the event
$`Y_1=Y_2`$ by $`M`$. Only the first preimage is fixed. All remaining
labels may be used on either $`B`$ or $`M`$.

**Theorem.** If two labels together receive at least $`17/20`$ of the
conditional mass on $`B`$, then

```math
 S(f)\le \max\left\{\frac3{10}+\frac{s_{m-1}}4,
                       \frac38+\frac{s_{m-2}}{16}\right\}.
 \tag{1}
```

If the matrix $`(\mathbb E_B[1_{\{f=i\}}Y_j])_{i\ge2,j\ge3}`$
has rank at most one then $`S(f)\le3/8+s_{m-2}/16`$, sharp as a
supremum. This includes all rules using just two labels on $`B`$.
The rank condition concerns only degree one and allows arbitrarily
many labels.

In either case, a score strictly above $`2/5`$ implies a strict
counterexample with fewer outputs. The unrestricted
[two-player question](https://github.com/1337isnot1337/solved-conjectures/issues/1764)
remains open. This argument uses the same [primary question and prior work](SOURCES.md)
as the two-cell result. There is no independent review or Lean verification.

## A bound separating the two restrictions

Fix $`x=(X_2,\ldots,X_m)`$. On $`M`$ put $`T=Y_1`$. Write

```math
 D=\mathbb E_B x_f,\quad d=|D|,\qquad
 h_j=\mathbb E_B x_fY_j,\qquad
 k_j=\mathbb E_M x_f(Y_j-T)\quad(j\ge3).
```

Define $`K=\max(0,\sup_j k_j)`$ and $`U=\sup_j(|h_j+k_j|-1)_+`$,
with the suprema over the tail. We claim

```math
 S(f)\le \frac14+\frac14\left(\mathbb E K+\frac12\mathbb E U\right).
 \tag{2}
```

Subtract the common term $`\mathbb E_M x_fT/2`$ from every response.
It averages to zero over $`x`$. Multiply the remaining coefficients by
four. The two head scores become $`\pm(X_1-D)`$ and the best tail score
has supremum $`w=\sup_j(h_j+2k_j)`$. Averaging over $`X_1`$ yields

```math
 S(f)=\frac14+\frac14\mathbb E
 \max\{0,(w-1+d)/2,w-1\}.
```

The second term inside the maximum is at most $`K`$ since
$`|h_j|\le1-d`$. The third is at most $`K+\sup_j(h_j+k_j-1)_+`$.
The widths of the $`h_j`$ and of the $`k_j`$ are each at most one by
the mean absolute differences of the signs. Thus at most one of $`x,-x`$
has a positive excess $`\sup_j(h_j+k_j-1)_+`$, and the sum of the two
excesses equals $`U`$. This proves (2).

## Identifying two outputs

Let $`a,b`$ be distinct labels other than 1. Write $`s=s_{m-2}`$.
Use $`+`$ as a subscript for the conditional mean when $`X_a=X_b`$ and
$`-`$ when $`X_a\ne X_b`$. Then

```math
 \mathbb E K\le s_{m-1},\quad
 \mathbb E_- K\le1/2,\quad \mathbb E_+ K\le s,\quad s\le1/2 .
```

Indeed $`K(x)+K(-x)\le1`$ by including $`T`$ with the tail signs in the
width bound. The same argument bounds every signed game by $`1/2`$.
The restriction to $`M`$ is a game on the fair signs $`T,Y_3,\ldots`$
with at most $`m-1`$ labels. Agreement identifies $`a,b`$, leaving at most
$`m-2`$ labels. As in the two-cell proof, subtracting the coefficient
of $`T`$ leaves the mean best response unchanged.

Choose any tail index $`l`$ and put

```math
 \beta=\mathbb E[k_l\mid X_a=+,X_b=-]
 =\mathbb E_M[(1_{\{f=a\}}-1_{\{f=b\}})(Y_l-T)] .
```

We also have

```math
 \mathbb E_+ K\le s/2+(1-\beta)/2 .
 \tag{3}
```

On $`M`$ force the merged label on $`Y_l\ne T`$. Each affected input
changes the signed payoff against any fixed response by at most one
**on average over the secret signs**. The old and new labels, when
different after merging, correspond to independent fair signs, whose
mean absolute difference is one. The altered mass relative to $`M`$
is at most $`(1-\beta)/2`$ since only inputs with $`Y_l\ne T`$ and label
in $`\{a,b\}`$ can contribute to $`\beta`$, with value at most two.
On the forced branch every response coefficient vanishes by symmetry.
The branch $`Y_l=T`$ identifies two visible signs and gives an ordinary
smaller game with weight $`1/2`$. This proves (3).

## How much can the opposite cell add?

Write $`q=\Pr_B(f\notin\{a,b\})`$. For a suitable choice of $`l`$ and
orientation of $`a,b`$, we have

```math
 2\mathbb E U\le\max(1/2+2q,\beta).
 \tag{4}
```

On agreement, subtracting the common sign $`X_a`$ inside $`h_j`$ shows that
$`U\le\sup_j |h_j|\le\mathbb E_B |x_f-X_a|`$ because $`|k_j|\le1`$.
Thus $`\mathbb E_+ U\le q`$.

On disagreement, use $`U(x)=U(-x)`$ to fix $`X_a=+,X_b=-`$. Then

```math
 h_j=\mu_j+Z_j,\qquad
 \mu_j=\mathbb E_B[(1_{\{f=a\}}-1_{\{f=b\}})Y_j],\qquad
 Z_j=\sum_{i\notin\{1,a,b\}}X_i\mathbb E_B[1_{\{f=i\}}Y_j].
```

Let $`L=\sup_j|\mu_j|`$. We have $`|Z_j|\le q`$ and $`L\le1-q`$.
If $`L\le1/2`$ then $`U\le1/2+q`$ and (4) holds for any $`l`$.
Otherwise choose $`l`$ and orient $`a,b`$ so $`\mu_l=L`$, possible by
Bessel's inequality. All other $`|\mu_j|\le1-L`$ since
$`\mathbb E_B|Y_j\pm Y_l|=1`$.

For this orientation $`k_l=\beta+W`$ where $`W`$ is a linear combination
of the remaining independent signs with $`|W|\le1-\beta`$.
Indeed $`|k_l|\le1`$ and $`W`$ takes opposite values under sign reversal.
The other indices, and the negative direction at $`l`$, give excess at
most $`1-L+q`$. Thus

```math
 U\le\max(1-L+q,L+\beta-1+Z_l+W).
```

The last random term $`Z_l+W`$ is centered and bounded in absolute value
by $`q+1-\beta`$. For this convex maximum its expectation is bounded by
the average at the two endpoints. At the upper endpoint the maximum
is $`L+q`$. Hence

```math
 \mathbb E_- U\le
 \frac{L+q+\max(1-L+q,L+2\beta-2-q)}2
 =\max(1/2+q,L+\beta-1)
 \le\max(1/2+q,\beta-q).
```

Adding the agreement bound proves (4).

If $`\beta\ge1/2+2q`$, use (3) and (4) to get

```math
 \mathbb E K+\frac12\mathbb E U
 \le \frac14+\frac s4+\frac{1-\beta}4+\frac\beta4
 =\frac12+\frac s4.
```

Otherwise $`\mathbb E K+\mathbb E U/2\le s_{m-1}+1/8+q/2`$,
at most $`s_{m-1}+1/5`$ if $`q\le3/20`$. Substitution into (2)
proves (1). When $`q=0`$ this second case also gives the sharper
bound since $`\mathbb E K\le1/4+s/2`$ and
$`3/8+s/2\le1/2+s/4`$ for $`s\le1/2`$.

## The rank-one case

The upper bound (2) depends on the opposite cell only via $`h`$, and
its right side is convex in $`h`$ for fixed behavior on $`M`$. Thus the
sharper bound just proved for two labels extends to any convex
combination of their degree-one matrices, even with different pairs.

For rank one write $`\mathbb E_B[1_{\{f=i\}}Y_j]=u_i v_j`$ with
$`\sum_i |u_i|=1`$. Since the column sums vanish, the positive and
negative parts of $`u`$ each have mass $`1/2`$. Take the sign function
$`z=\mathrm{sign}(u_f)`$ with zeros replaced by plus signs. Then
$`\mathbb E_B zY_j=v_j`$. Draw $`a`$ according to twice the positive
part and $`b`$ according to twice the negative part. For each fixed pair
use $`a`$ on $`z=+`$ and $`b`$ on $`z=-`$. The average of these two-label
matrices is the given matrix. Rank zero is covered by a constant
opposite-cell rule. This proves the claimed upper bound.

For sharpness take the [two-cell construction](README.md) with a
constant third cell. On the opposite cell here it selects label 2
or 3 according to $`Y_3`$, and on the monochromatic triple it may play
any game with $`m-2`$ labels. It approaches the sharper upper bound.

The [exact checker](check_opposite.py) tests the head maximization,
the estimates on each pair of labels and the sharp construction on
small inputs. Run `python3 -I -O -B check_opposite.py`. These tests
are author checks of the argument.
