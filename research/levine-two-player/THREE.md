# One preimage with three relevant tail positions

Use the notation of [the opposite-cell estimate](OPPOSITE.md).
For $`m\ge3`$ possible outputs assume that label 1 has preimage
$`\{Y_1=+,Y_2=-\}`$ up to null sets. Write $`B`$ for the opposite
pattern and $`M`$ for the event that the first two signs agree.
We remove all requirements on the output masses and on the rank of the
coefficient matrix in a case concerning only the visible positions.
The opposite-cell rule may observe infinitely many hats. The restriction
to the equal-sign inputs $`M`$ is arbitrary among the remaining labels.

**Theorem.** Suppose the matrix
$`(\mathbb E_B[1_{\{f=i\}}Y_j])_{i\ge2,j\ge3}`$ has at most three
nonzero columns. Then

```math
 S(f)\le\max\left\{\frac3{10}+\frac{s_{m-1}}4,
                    \frac38+\frac{s_{m-2}}{16}\right\}.
```

Consequently such a rule cannot be a smallest counterexample to the
[unrestricted conjecture](https://github.com/1337isnot1337/solved-conjectures/issues/1764).
The count of columns is only for the opposite cell. A general selector
need not have any exact preimage of the stipulated form.

## Reduction to three visible signs

Choose three tail indices covering the nonzero columns. Terms at other
indices cannot contribute to $`U`$ in (2) of the opposite-cell note
because $`h_j=0`$ and $`|k_j|\le1`$. Condition the opposite-cell selector
on those three signs. Its degree-one matrix is a convex combination of
the matrices of deterministic rules on the eight inputs. Indeed one
may independently draw an output on each input according to its
conditional law. Every resulting table ignores all other signs and
the mean matrix agrees in all columns.

Keep the restriction on $`M`$ fixed. The right side of (2) is convex
in the opposite-cell matrix. The estimates proving (1) there bound
this very right side, so tables whose two largest classes together
occupy at least seven inputs are covered. For every remaining table
we show the stronger inequality

```math
 \mathbb E U\le3/8 .
 \tag{1}
```

This suffices because $`\mathbb E K\le s_{m-1}`$ and $`3/16\lt1/5`$.
By the triangle inequality, with both suprema over the entire tail,

```math
 U\le(\sup_j|h_j|-1/2)_++(\sup_j|k_j|-1/2)_+.
 \tag{2}
```

For each table the first supremum reduces to a maximum over the
three chosen indices. The second may still involve infinitely many.

## The opposite-cell term is at most 1/8 in expectation

Color the cube of eight inputs by the table labels and let $`n`$ be
the number of colors used. Each color receives an independent fair
sign. We are in the case where each two colors cover at most six
vertices, so $`n\ge3`$.

If $`n=3`$, each mass $`p_i`$ is between $`1/4`$ and $`1/2`$. When color $`i`$
alone has a different sign, all $`|h_j|\le2p_i`$. This happens with
probability $`1/4`$ for each $`i`$. Constant signs give zero. Thus the
expectation is at most $`\sum_i(2p_i-1/2)/4=1/8`$.

For $`n\ge4`$ a positive contribution requires the induced signs on the
cube to match a coordinate or its negative with at most one error.
Such a coordinate and orientation are unique since two distinct words
among these six have Hamming distance at least four. The contributions
with zero and one errors are $`1/2`$ and $`1/4`$ respectively.

Call a coordinate exact if each color lies in a single half for it.
Let $`a`$ be the number of exact coordinates and $`r`$ the number of
singleton colors. For each exact coordinate, one orientation gives
one perfect assignment and $`r`$ assignments at distance one. On any
other coordinate, distance one requires exactly one split color, with
a single vertex in its smaller part. This gives at most one assignment
per orientation unless that color has size two, when it gives two.
Let $`b`$ count the distance-one assignments over nonexact coordinates
for their positive orientations. By sign symmetry the expectation is

```math
 \frac{a(2+r)+b}{2^{n+1}} .
```

We verify $`a(2+r)+b\le2^{n-2}`$.

* For $`n=6,7`$ we have $`a\le2`$, $`r\le n-1`$ and $`b\le2(3-a)`$.
  For $`n=8`$ the numerator is 30.
* For $`n=5`$ and $`a=2`$, the four joint classes have two vertices each,
  and just one is subdivided. So $`r=2`$ and $`b=0`$. If $`a=1`$ and
  $`r\ge3`$, some color has at least three vertices. This color is
  split by both other coordinates, so each contributes at most one
  to $`b`$. The case of four singletons leaves a whole half as one
  color and gives $`b=0`$. All other cases follow from $`b\le2(3-a)`$.
* Suppose $`n=4`$. With two exact coordinates the four classes are
  pairs and give $`b=0`$. With no exact coordinate, at most one can
  contribute two to $`b`$ if a color has size at least three, as such a
  color cannot be constant on two coordinates. When all classes are
  pairs the number of split pairs on any coordinate is even, giving
  $`b=0`$. Finally let exactly one coordinate be exact. A whole half of
  one color gives $`r=2,b=0`$. Otherwise each half splits into sizes
  $`3+1`$ or $`2+2`$. Two halves of the first kind have $`r=2,b=0`$,
  and two of the second kind consist only of pairs. With one of each
  kind $`r=1`$. The triple splits on each remaining coordinate, so a
  distance-one match needs both pairs constant there. This is possible
  on at most one remaining coordinate, giving $`b\le1`$.

## The equal-sign term is at most 1/4 in expectation

This estimate works for **any number of tail positions**. In fact,
for any selector $`F`$ with finitely many labels on independent fair
visible signs $`T,Y_j`$
define $`k_j=\mathbb E[x_F(Y_j-T)]`$ over the visible stack. Write

```math
 p_j(x)=\mathbb E[x_F\mid T=-,Y_j=+],\qquad
 n_j(x)=-\mathbb E[x_F\mid T=+,Y_j=-].
```

Then $`k_j=(p_j+n_j)/2`$. Set $`P=\max(0,\sup_j p_j)`$ and
$`N=\max(0,\sup_j n_j)`$. Each $`p_j`$ is a convex combination of the
secret signs, so $`P`$ is increasing and $`N`$ is decreasing. Both are
between zero and one. Also

```math
 |p_j(x)-p_l(x)|\le\mathbb E[|Y_j-Y_l|\mid T=-]\le1.
```

The width stays at most one after including zero, hence
$`P(x)+P(-x)\le1`$. Likewise $`N(x)+N(-x)\le1`$.
By sign symmetry $`\mathbb E P,\mathbb E N\le1/2`$.

The elementary Harris inequality gives $`\mathbb E PN\le\mathbb E P\,\mathbb E N`$.
For completeness, condition on one secret sign. The conditional covariance
is nonpositive by induction on the other signs. The covariance of the
conditional means is nonpositive since the means change in opposite
directions. This induction only uses the finitely many secret signs.
Since $`(1-P)(1-N)\ge0`$, we obtain

```math
 \mathbb E\sup_j(k_j-1/2)_+
 \le \tfrac12\mathbb E(P+N-1)_+
 \le \tfrac12\mathbb E PN
 \le \tfrac18 .
```

Changing $`x`$ to $`-x`$ covers the negative direction, giving the
claimed bound $`1/4`$ for the absolute excess. Applying this with the
restriction to $`M`$ proves (1) by (2).

Consequently, even with infinitely many nonzero columns, the theorem's
upper bound follows if the opposite-cell rule satisfies the single
inequality $`\mathbb E(\sup_j|h_j|-1/2)_+\le3/20`$. Indeed (2) then gives
$`\mathbb E U\le2/5`$ directly. The count of three columns above is a
sufficient structural condition for the theorem, via the reduction to
tables, and is unnecessary for this last criterion.

## Checks and scope

Run `python3 -I -O -B check_three.py` in this directory.
[The program](check_three.py) checks the opposite-cell estimate for
all partitions of eight inputs. The written proof does not depend on
exhaustive computation. See the [source comparison](SOURCES.md).
This is author-checked partial work without independent review or Lean.
