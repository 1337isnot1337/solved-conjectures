# A sharp local penalty for scores above one half

This note continues the [Erdős–Faudree–Ordman ratio problem](https://github.com/1337isnot1337/solved-conjectures/issues/990).
It proves an inequality on each clique of the [profile dual](REDUCTION.md).
It does not assume that the graph of positive scores is bipartite.
The step of combining different cliques matters for the full problem.

## The local inequality

Let $Y$ be a real symmetric matrix on a finite set of types. Assume that the
sum of the pair scores on **any list of two, three or four types**, allowing
repetitions, is at most one. In using this lemma we restrict to types
forming a clique, so all such profiles are available. Put

```math
 N_{ij}=(-y_{ij})_+,\qquad W_{ij}=(2y_{ij}-1)_+ .
```

We also assume $`y_{ii}\le 0`$ as in the unbounded program. Then for every
nonnegative vector $x$,

```math
 x^T N x\ \ge\ \sqrt{2}\,x^T W x. \tag{1}
```

Equality with nonzero right side occurs on two types with penalties one
and two, reward one and masses in ratio $`\sqrt{2}:1`$.
These scores are feasible at every profile size by the
[lower certificate](REDUCTION.md#an-exact-lower-certificate).

### Choice of a vertex

Suppose (1) fails. Maximize the difference of the right and left sides
on the probability simplex and restrict to the positive support. The
partial derivatives there are equal and their average under the maximizing
vector is twice the positive maximum. Thus with

```math
 d_j=(Wx)_j,\qquad n_j=(Nx)_j,\qquad L=\sqrt{2},
```

we have $`n_j\lt Ld_j`$ at every remaining type. Choose $i$ with minimum
$d_i$ and rescale all masses to make $d_i=1$. Write

```math
 J=\{j:W_{ij}\gt0\},\qquad
 s_j=W_{ij}\quad(j\in J),\qquad
 r=\sum_{j\in J}x_j\ge1 .
```

Here $`\sum_{j\in J}x_js_j=1`$ and $`0\lt s_j\le1`$.
The three-type condition gives $`N_{jk}\ge(s_j+s_k)/2`$ on $`J^2`$.
Define $`u_j=Ld_j`$ and

```math
 R_j=u_j-\frac{1+r s_j}{2}
 \ \gt\ \sum_{k\in J} x_k \left(N_{jk}-\frac{s_j+s_k}{2}\right)\ge0 .
 \tag{2}
```

For $j\in J$ and any type $a$ with $`W_{ja}\gt0`$,
the same three-type condition gives

```math
 N_{ia}\ge(s_j+W_{ja})/2\ge (1+s_j)W_{ja}/2 .
```

The last bound also holds if $`W_{ja}=0`$. Summing over $a$ and using
$`n_i\lt L`$ gives

```math
 L\le u_j\lt\frac4{1+s_j}. \tag{3}
```

### Charging the additional penalties

Fix $a$ and put $`H=N_{ia}`$ and $`q_j=W_{ja}`$.
On $J$ set $`h_j=(1-H+q_j)_+`$ if $`q_j\gt0`$ and $`h_j=0`$ otherwise.
If $`h_j,h_k\gt0`$, the four positions $i,a,j,k$ yield

```math
 N_{jk}-\frac{s_j+s_k}{2}
 \ \ge\ 1-H+\frac{q_j+q_k}{2}=\frac{h_j+h_k}{2}.
```

Indeed the four pairs between the first two positions and the last two
have scores $`(1+s_j)/2,(1+s_k)/2,(1+q_j)/2,(1+q_k)/2`$.
All diagonal repetitions in this argument refer to distinct positions.

It follows that

```math
 \sum_{j\in J}\frac{x_j h_j}{R_j}\le 1. \tag{4}
```

To see this, let $B$ be the matrix in parentheses in (2) and put
$`b_j=h_j/R_j`$. By symmetry and $`2b_jb_k\le b_j^2+b_k^2`$,

```math
 \left(\sum_j x_j h_j b_j\right)\left(\sum_k x_k b_k\right)
 \le \sum_{j,k}x_jx_k B_{jk} b_j b_k
 \le \sum_j x_j R_j b_j^2
 =\sum_j x_j h_j b_j .
```

Cancel the nonzero factor when any $h_j$ is positive.

For $`0\lt s\le1`$ put $`v(s)=\min(1+s,2/3+2s)`$.
We claim that

```math
 H h_j\ge v(s_j)(q_j-H/2). \tag{5}
```

Only $`q_j\gt H/2`$ needs proof. Then $`0\lt H\lt2`$ and
$`q_j\le\min(1,2H-s_j)`$ by the three-type bound.
The ratio $`H(1-H+q)/(q-H/2)`$ is decreasing in $q$ on that interval.
At $q=1$ it is $2H$, sufficient if $`2H\ge1+s_j`$.
Otherwise take $`q=2H-s_j`$ and abbreviate $`s=s_j`$.
After clearing the positive denominator the difference is

```math
 H(1+H-s)-v(s)(3H/2-s)
 =
 \begin{cases}
 (H-2s)^2+2s(1/3-s),&s\le1/3,\\
 (H-(1+s)/2)(H-2s),&s\ge1/3 .
 \end{cases}
```

Both expressions are nonnegative in their ranges. This proves (5).

Multiply (4) by $H$, use (5), and sum against $x_a$ over all $a$.
The result is $`\sum_{j\in J} x_j v(s_j)(d_j-n_i/2)/R_j\le n_i`$.
Using $`n_i\lt L`$ and multiplying by $L$ now gives

```math
 \sum_{j\in J} x_j v(s_j)\frac{u_j-1}{R_j}\lt 2. \tag{6}
```

### A lower bound when the neighborhood is concentrated

We will need one more restriction in a small range of (3). If
$`r\le51/50`$ and $`s_j\ge22/25`$, then $`u_j\ge3/2`$.

Indeed let $`k\in J`$ satisfy $`s_k\ge1/2`$. Then
$`B_{jk}\ge 2-L`$. Otherwise, for each type $a$ with both
$`q_j,q_k\gt0`$, the four-type inequality gives

```math
 H\ge 1+(q_j+q_k)/2-B_{jk}\ge (q_j+q_k)/L ,
```

using $`q_j+q_k\le2`$. If only one is positive, the three-type
bound gives the same result since $`3/4\ge1/L`$.
Summing would give $`n_i\ge(d_j+d_k)/L\ge L`$, impossible.

The total mass in $J$ with $`s_k\lt1/2`$ is at most $`2(r-1)`$
by summing the deficits $`1-s_k`$. Hence (2) gives

```math
 u_j\ge \frac{47}{50}+\frac{49}{50}(2-\sqrt{2})\gt \frac32 .
 \tag{7}
```

### The final scalar comparison

Abbreviate $`s=s_j,u=u_j,R=R_j`$ and put $`b=1-rs`$.
When $`r\ge5/4`$ we have $`v(s)(u-1)\ge 2sR`$.
Indeed the difference is $`(v(s)-2s)(u-1)-sb`$.
For $`s\le1/3`$ use $`sb\le s(1-s)\le2/9`$ and
$`u-1\gt2/5`$. For $`s\ge1/3`$ the difference is at least
$`(1-s)(\sqrt2-1)-s(1-5s/4)`$, a quadratic with positive
leading coefficient and negative discriminant.

When $`1\le r\le5/4`$ we claim
$`v(s)(u-1)\ge (2s-b)R`$. The difference is

```math
 D=(v(s)-2s+b)(u-1)-(s-b/2)b .
```

* If $`s\le1/3`$, then $`b\ge0`$ and $`u-1\gt s`$, so $`D\ge0`$.
* Otherwise set $`w=1-s`$, so $`v(s)-2s=w`$. If $`b=-c\lt0`$,
  we have $`0\lt c\le1/4`$. For $`c\le w`$ the assertion follows
  directly. For $`c\gt w`$ use $`u-1\le1+2w/(1+s)`$ from (3) to get
  $`D\ge w(1-c-2c/(1+s))+c^2/2\ge0`$.
* It remains to take $`0\le b\le w`$. If $`u\ge3/2`$ then
  $`D\ge(w+b)/2-b\ge0`$. Otherwise write $`\delta=207/500\lt \sqrt2-1`$.
  We have $`D\ge\delta w+(\delta-1+w)b+b^2/2`$.
  This is nonnegative for $`w\ge1-2\delta`$ by $`b\le w`$.
  For smaller $w$ this last quadratic is decreasing in $b$ throughout
  $`[0,w]`$, since $`\delta-1+2(1-2\delta)\lt0`$.
  If $`w\ge3/25`$, substituting $b=w$ gives
  $`w(2\delta-1+3w/2)\ge0`$.
  For $`w\lt3/25`$ we must have $`r\gt51/50`$ by (7).
  Substitute the upper bound $`b\le(51w-1)/50`$ instead.
  The result is

```math
 \frac{7701}{5000}w^2-\frac{5603}{25000}w+\frac{149}{12500}\gt0 ,
```

since its discriminant is $`-14504351/625000000`$.

Divide the appropriate comparison by $R$ and sum with weights $x_j$.
The sum of $`x_j(1-rs_j)`$ over $J$ vanishes, so either comparison
gives a lower bound of two in (6). This contradiction proves (1).

## Scope

The result gives the sharp coefficient for the excess over one half
on a single clique. A proof for a union of cliques must account for
multiple uses of the same negative pair. This is a written research
argument for [issue #990](https://github.com/1337isnot1337/solved-conjectures/issues/990)
by Cinna Davis and GPT-6.3 Astra. No independent review or Lean verification
is claimed.
