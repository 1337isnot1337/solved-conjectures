# Selecting rows with a prescribed number of extras

We extend the [one-extra-row argument](nested.md#intersection-with-an-extra-row)
to several extra rows. The proof tracks the largest number of columns
omitted by a row and uses reciprocal degrees, following the Frankl–Katona argument in
[Bradač, Bucić and Sudakov, Proposition 6](https://people.math.ethz.ch/~sudakovb/sunflowers-turan-number.pdf#page=7).

Consider $`N`$ indexed subsets of an $`h`$-element set. We call these
subsets rows and the elements columns. Rows may repeat. A success at
shift $`d`$ with $`q`$ extras consists of $`p\ge1`$ distinct row indices
whose intersection has size $`p-d`$, together with $`q`$ distinct further
row indices whose rows each contain that intersection.

**Theorem.** Let $`q\ge1`$ and
$`d\ge\min(2q+1,\lceil35q/19\rceil+3)`$. If
$`N\ge h+d+q-1`$ and there is no success, then $`N=h+d+q-1`$ and
every row is full. Conversely full rows at this size fail, since they
need $`h+d`$ selected indices and $`q`$ extras. The bound on the shift
is a sufficient condition. For example it allows $`d=38`$ for $`q=19`$.

## Restrictions and the initial shift

Write $`D_x`$ for the number of rows containing column $`x`$. Fix a row of size $`k`$. Two restrictions preserve failure with the same number of extras.

* For $`d\ge2`$, intersect every other row with the fixed row. A selection at shift $`d-1`$ on those $`k`$ columns would work at shift $`d`$ on adding the fixed row.
* For $`x`$ in the fixed row, take just the $`D_x-1`$ other rows through $`x`$ and restrict to the fixed row minus $`x`$. The shift stays $`d`$. Adding the fixed row restores exactly $`x`$ to the intersection, and all the extra rows contain $`x`$.

At shift one failure implies $`N\le\max(q,(q+1)h)`$. Indeed if $`N\gt q`$ then all rows are nonempty, which settles the case $`h=0`$. Inducting on $`h`$, the second restriction gives

```math
 D_x\le1+\max(q,(q+1)(k-1))\le(q+1)k
```

for every incidence. Give each incidence in column $`x`$ weight $`1/D_x`$. Each row contributes at least $`1/(q+1)`$ and each column at most one.

## Two restrictions and a ratio

Throughout the proof let $`j=d-1`$ and $`C=q+j`$. Consider a failure
with at least $`h+C`$ rows and some nonfull row. Define

```math
 e=N-h,\qquad E=e-C\ge0,\qquad
 s=\max_i(h-|R_i|),\qquad
 \lambda=\frac eh,\qquad x=\frac{e+E/s}{h}.
```

Here $`h\ge s\ge1`$. We bound $`1+x`$ by induction on $`j`$.
At $`j=0`$ the [shift-one bound](#restrictions-and-the-initial-shift)
$`N\le(q+1)h`$ gives $`1+x\le 2q+1`$.

Let $`j\ge1`$. To prove a bound $`1+x\le T`$ at this shift, choose a
counterexample with the fewest columns. All $`d`$ rows meet for every
choice of $`d`$ indices, since otherwise they already give success.
Here $`N\ge d+q`$.

Fix a row of size $`k=h-t`$ and a column there of degree $`D`$.
Take the other $`D-1`$ rows through that column and restrict them to
the fixed row minus the column. A success on the $`k-1`$ columns
would lift on restoring the fixed row and column. Suppose

```math
 D\ge k+C,\qquad D\ge kN/h.
```

The new excess $`e'=D-k`$ is at least $`C`$ and at least $`e k/h`$.
If the restriction has a nonfull row, its maximum number of omissions
is at most $`s`$. Its ratio $`x'`$ satisfies

```math
 (k-1)x'\ge e'+\frac{e'-C}{s}
 \ge kx-\frac{Ct}{sh}
 \ge (k-1)x,
```

since $`t\le s`$ and $`x\ge C/h`$. This would contradict minimality.
Thus all restricted rows are full and $`D=k+C`$. This includes $`k=1`$,
when there are no columns left.

It follows that every row through this column contains the fixed row.
Each column of the fixed row therefore has degree at least $`D`$ and
the same argument applies to it. All these columns have the same
incident rows. Every pair of rows meets, so every row contains the
fixed row and $`N=D=k+C`$. That forces $`k=h`$ and all rows full,
a contradiction.

In particular there is no column common to every row, by taking any
nonfull row in the preceding argument. Hence every row has size at
least $`d`$. Otherwise one could intersect it with one row missing each
of its columns and pad to $`d`$ rows to obtain an empty intersection.

Give an incidence in a column of degree $`D`$ weight $`1/D`$.
Some row of size $`k=h-t`$ has total weight at most $`h/N`$,
so some column there has degree at least $`kN/h`$.
By the preceding argument this degree is at most $`k+C-1`$.
Consequently

```math
 \lambda k\le C-1,\qquad
 E+1\le \lambda s,\qquad
 h(E+1)\le s(C+E),\qquad h\ge s+j+1. \tag{1}
```

In particular $`\lambda\le(C-1)/(j+1)`$ and $`h\le sC`$.

Now fix a row with exactly $`s`$ omissions. Intersect all other rows
with it. This gives a failure at shift $`d-1`$ on $`h-s`$ columns.
The new excess over the threshold is $`E+s\gt 0`$, so some restricted
row is nonfull. Its maximum omissions are again at most $`s`$.
Writing $`y`$ for its ratio gives

```math
 (h-s)y\ge e+s-1+\frac{E+s}{s}=hx+s.
```

Thus if $`1+y\le T_-`$ is the bound at the previous shift,

```math
 1+x\le T_-(1-s/h)\le T_-\frac{C-1}{C+E}. \tag{2}
```

The first inequality uses the term $`E/s`$ in the ratio. It accounts for
the loss of the one row just removed.

## Rows omitting at most one column

For $`j\ge1`$ and $`s=1`$, put $`u=\lfloor(h+d)/2\rfloor`$. If at most $`u`$ distinct
columns are omitted, take one row omitting each such column.
If there are $`m`$ such columns, this can be padded to $`h+d-m`$
selected rows with $`q`$ extras, since $`1\le m\le u`$ and $`N\ge h+C`$.

Otherwise keep all full rows and all rows omitting one of the $`u`$
most frequently omitted columns. At least $`Nu/h`$ indices remain.
Among them choose one index for each of these $`u`$ omissions.
Since $`u\le h+d-u`$, failure requires that fewer than
$`h+d-u+q`$ indices remain. Thus

```math
 Nu/h\le h+C-u,\qquad
 (2h+e)(h+j)\le 2h(h+C),\qquad
 ej\le(q-j-E)h. \tag{3}
```

In particular $`q\gt j+E`$, and
$`xj\le (1+E/e)(q-j-E)\le q-j`$.

## Starting a reciprocal product

For $`q\ge12`$ put $`m=\lfloor q/3\rfloor`$.

First observe that every failure with $`N=h+q+j+E`$, $`E\ge b+2`$
and $`2q+3b\le6j+3E+4`$, where $`b=0`$ or $`2`$, has
$`h\ge2j+1+b/2`$. Indeed, at $`j=0`$ the shift-one bound gives $`h\ge2`$.
If some row omits at least two columns, restrict to it. The excess
increases by at least two, so induction on $`j`$ applies. Otherwise
some row omits exactly one column as $`E\gt 0`$. Put $`B=q-j-E`$.
Equation (3) gives $`(q+j+E)j\le Bh`$ and

```math
 q+j+E-2B=3j+3E-q\ge(3E+3b-4)/2>0.
```

Hence $`h\gt 2j`$. For $`b=2`$ the last lower bound is at least $`E+2`$
and $`B\lt 2j+E\le(E+2)j`$, giving $`h\gt 2j+1`$.

Consequently, for $`j\ge m`$ and $`s\ge2`$, first restricting to a row
with $`s`$ omissions gives

```math
 h\ge2j+s-1,\qquad h\ge2j+s\quad\text{if }E\ge2. \tag{4}
```

Indeed the restricted system has excess $`E+s`$, and $`q\le3j+2`$
permits $`b=0`$, or $`b=2`$ when $`E\ge2`$.

Put $`w=1+1/x`$. For $`s=1`$ equation (3) gives $`(q-j)w\ge q`$.
As before, when bounding $`w`$ below we may choose a counterexample
on the fewest columns and use (1)–(2). For $`s\ge2`$ and $`q\le3j`$ we
have $`E\le2s-2`$. This is immediate for $`E\le1`$. Otherwise (1) and
(4) give $`2j(E+1)\le s(C-1)\lt 4js`$.

At $`j=m`$ we claim $`w\ge q/(q-m)`$, or equivalently $`jx\le q-j`$.
It remains to treat $`s\ge2`$. Write $`q=3j+a`$, $`0\le a\le2`$. For
$`E\le1`$ we have $`hx\le4j+a+2`$ and $`h\ge2j+1`$, which suffice.
For $`E\ge2`$ use $`h\ge2j+s`$. If $`a=0`$ the preceding estimate on
$`E`$ gives $`hx\le4j+2s`$. If $`a\ge1`$, then $`2j(E+1)\le s(4j+a-1)`$,
so

```math
 2js\,hx\le 2js(4j+a)+(s+1)(s(4j+a-1)-2j)
 \le 2s(2j+a)(2j+s).
```

In the last step the difference is
$`2js(a-1)+2j+s^2(a+1)-s(a-1)\ge0`$.

## Two telescoping products

For $`j\gt m`$ and $`s\ge2`$, equation (2) gives

```math
 w\ge \left(1+\frac{s}{hx}\right)(1+1/y).
```

Since $`E\le2s-2`$, we have $`hx/s\le C/s+2-2/s^2\le(C+3)/2`$.
If we already know $`x\le1`$, then $`E\le s-2`$ by
$`h(E+1)\le se\le sh-E`$. In that case
$`hx/s\le C/s+(s-2)(s+1)/s^2\le C/2`$.

Let $`P_a(j)=(q+j+a+1)(q+j+a+2)`$. The above lower bounds multiply
the preceding estimate by at least $`P_a(j)/P_a(j-1)`$ with $`a=3`$
and $`a=0`$ respectively. At $`s=1`$ the estimate $`(q-j)w\ge q`$
suffices in both cases, since $`(q-j+1)/(q-j)\ge(C+2)/C`$ for
$`m\lt j\lt q`$, and $`s=1`$ is impossible at $`j=q`$.

Thus for $`m\le j\le q`$ induction gives

```math
 w\ge A(j):=\frac{q P_3(j)}{(q-m)P_3(m)}.
```

Now $`A(2m+1)\ge2`$, so $`x\le1`$ for $`j\gt 2m`$ in this range.
Starting at $`2m`$ we may therefore use the second product to get at $`j=q`$

```math
 w\ge A(2m)\frac{P_0(q)}{P_0(2m)}
 \ge \max\left(3,\frac{54q+38}{16q+38}\right).
```

For the three numerical comparisons, clear positive denominators and
write $`m=4+z`$, $`q=3m+a`$, $`a=0,1,2`$. Each polynomial difference has
nonnegative coefficients in $`z`$. These expansions are verified in
[StarSharpPair.lean](StarSharpPair.lean).

This gives $`(q+j)(1+x)\le\min(3q,54q/19+2)`$ at $`j=q`$ and hence for
all larger $`j`$ by (2). Since $`x\gt 0`$, failure is impossible at the
stated shifts.

## The eleven small parameters

At $`1\le q\le11`$ use a short [integer certificate](StarSharpTable.lean).
It stores 48 successive lower bounds on $`1000w`$ in all. The initial
bound at $`j=0`$ is $`T=1000+\lfloor500/q\rfloor`$ by the shift-one estimate.
Suppose $`1000(1+1/y)\ge T`$ at the preceding shift. To certify
$`1000w\ge U`$ put $`X=s(C+E)+E=shx`$. Equations (1) and (2) give

```math
 (j+1)(E+1)\le s(C-1),\qquad T(X+s^2)\le1000(sh+X).
```

Each list specifies a positive integer $`k`$.

* For $`s\ge k`$ put $`A=(j+1)C+(k+1)(C-1)`$. The first inequality
  gives $`k(j+1)X\le As^2`$. Thus the comparison
  $`UA\le T(A+k(j+1))`$ suffices.
* For $`1\le s\lt k`$ and $`0\le E\lt \lfloor s(C-1)/(j+1)\rfloor`$,
  a violation and (1) require $`h\le H`$, where

```math
 H=\min\left(\left\lfloor\frac{(U-1000)X-1}{1000s}\right\rfloor,
              \left\lfloor\frac{s(C+E)}{E+1}\right\rfloor\right).
```

At $`h=H`$ check that at least one of $`h\ge s+j+1`$, the second
inequality above, or (3) when $`s=1`$, fails. The same exclusion
applies at smaller $`h`$. For (3) this uses $`q\gt j+E`$, necessary for
that inequality to hold at any positive width.

Each list ends at an index $`j\le2q`$ with $`(q+j)U\le3q(U-1000)`$,
so $`(q+j)(1+x)\le3q`$. This propagates by (2) to give a contradiction
at $`j\ge2q`$. The [Lean proof](StarSharpFinite.lean) verifies the
implications, with all the comparisons evaluated by the kernel.
The optional [generator](rebuild_table.py) recomputes the entries from
the same inequalities by testing the least permissible width.

The statements [improved_rows and improved_rigidity](StarExtraSharp.lean)
give the theorem, with the simpler sufficient condition
$`d\ge2q+1`$ in `sharp_rows` and `sharp_rigidity`.
