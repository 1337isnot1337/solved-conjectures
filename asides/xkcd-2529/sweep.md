# Counting perfect lines at spacings three and four

[Back to the question](README.md) · [Perfect lines](perfect.md) · [Lean verification](verification.md)

An eight-step detour explains why this case takes work. After the first marble, walk right twice, up twice, left twice, down once and right once. Relative to that first marble, the three marks are $`(0,0),(2,2),(1,1)`$. They lie on the same diagonal. The last marble is **between** the first two. Four straight steps from the left give a valid prefix to this example.

Write $`G_N(z)=\sum_{j\ge0} H_N(j+2)z^j`$. The two [series identities](../../lean/Conjectures/Asides/Xkcd2529Series.lean) are

```math
G_3(z)=2\frac{114+42z}{1-2z-z^2}+4\frac{138}{1-3z},
```

```math
G_4(z)=2\frac{774-218z+16z^2}{1-6z+z^2}+2\frac{A(z)}{B(z)}+4\frac{516}{1-4z},
```

where

```math
\begin{aligned}
A(z)&=1152-1944z+612z^2+328z^3-68z^4-112z^5+56z^6,
\\ B(z)&=1-10z+16z^2-2z^3-11z^4+8z^5-2z^6.
\end{aligned}
```

For example, the first four coefficients of $`G_4`$ are $`5916,36260,240500,1690452`$. The third agrees with the separate [16-step calculation](counting.md). Each fraction is the contribution of one direction. The multiplier counts the orientations up to reversing the line.

| Spacing | Representative direction | Directions | States in the proof | Lean certificate |
| ---: | --- | ---: | ---: | --- |
| 3 | $`(1,0)`$ | 2 | 28 | [Axial](../../lean/Conjectures/Asides/Xkcd2529A3.lean) |
| 3 | $`(2,1)`$ | 4 | 7 | [Oblique](../../lean/Conjectures/Asides/Xkcd2529B3.lean) |
| 4 | $`(2,0)`$ | 2 | 88 | [Axial](../../lean/Conjectures/Asides/Xkcd2529C4.lean) |
| 4 | $`(1,1)`$ | 2 | 339 | [Diagonal](../../lean/Conjectures/Asides/Xkcd2529D4.lean) |
| 4 | $`(3,1)`$ | 4 | 8 | [Oblique](../../lean/Conjectures/Asides/Xkcd2529E4.lean) |

## Cut at the first marble in spatial order

Take one of the [allowed directions](../../lean/Conjectures/Asides/Xkcd2529Ranks.lean) $`v`$. Translate so the leftmost mark along $`v`$ is at $`p_0=0`$. Every other mark is $`p_i=iv`$ for a positive integer $`i`$. A jump between distinct marks changes the index by at most three. To see this, list the possible displacements in $`N`$ steps, keeping the parity of the sum of the coordinates. The last displacement between marks picks out a unique direction from the list.

Assign each finite set of visited vertices a monomial. Multiply two such monomials by taking their union if disjoint and returning zero if they intersect. Add with multiplicities. This is the [footprint arithmetic](../../lean/Conjectures/Asides/Xkcd2529Tiles.lean) used below.

- A mark at rank $`i`$ contributes $`W_i`$, its vertex monomial times $`z`$.
- An edge $`E_{ij}`$ sums the monomials of the internal vertices of all self-avoiding $`N`$-step walks from $`p_i`$ to $`p_j`$. [Reversal](../../lean/Conjectures/Asides/Xkcd2529Ink.lean) gives $`E_{ij}=E_{ji}`$.
- At the first mark in time attach $`S_i`$, the sum over all backward prefixes of length $`N`$, omitting the attachment site. At the last mark attach $`T_i=1`$.

Let $`F_U(i,e)`$ count an arm starting at rank $`i`$, with subsequent ranks in $`U`$ and terminal weight $`e`$. Its [recursion](../../lean/Conjectures/Asides/Xkcd2529Resolvent.lean) is

```math
F_U(i,e)=W_i\left(e_i+\sum_{j\in U}E_{ij}F_U(j,e)\right).
```

Each step contributes a power of $`z`$, so the coefficients are determined successively. When $`U`$ omits rank zero, put $`R_e=e_0+\sum_{j\in U}E_{0j}F_U(j,e)`$. The series of walks that use zero and otherwise stay in $`U`$ is

```math
W_0 R_S R_T.
```

The cut separates the arm going back to the original start from the arm going on to the final mark. Their weights include neither copy of the shared vertex. The factor $`W_0`$ puts it back once. The arm with the prefix fixes the time order.

Lean proves this product by [eliminating one available rank](../../lean/Conjectures/Asides/Xkcd2529Eliminate.lean). Cutting at the last marking interval identifies the series before elimination with [actual grid walks](../../lean/Conjectures/Asides/Xkcd2529Placed.lean). The difference between allowing ranks $`0,\ldots,r`$ and $`1,\ldots,r`$ then counts exactly the placements with minimum zero. Every admissible walk has [one such placement](../../lean/Conjectures/Asides/Xkcd2529Normalize.lean) for $`r\ge6(K-1)`$. The [direction count](../../lean/Conjectures/Asides/Xkcd2529Extreme.lean) uses this identity.

## Advance the minimum rank

Use relative indices starting at the current minimum allowed rank. Let $`A_e`$ and $`J_e`$ denote arms starting at zero and one. Let $`L`$ be the series of arms from zero to one, with no prefix. Put $`D=A_S J_T+A_T J_S`$. Primes advance the allowed minimum by one rank per prime. In the following equations $`W_i,E_{ij},e_i`$ always use the old coordinates.

```math
\begin{aligned}
R_e &= e_0+E_{01} A'_e+E_{02} J'_e+E_{03} A'''_e,
\\ A_e &= W_0R_e,
\\ L &= W_0(E_{01}W_1+E_{02}L'),
\\ J_e &= A'_e+L e_0+W_0W_1 E_{01}E_{02} A''_e,
\\ D &= W_0(S_0 A'_T+A'_S+E_{02}D').
\end{aligned}
```

For instance an arm starting at one can avoid zero, finish at zero, or go through zero. In the last case zero needs two neighbors. A jump by three would run straight through one and two, so the arm must go from one to zero to two. This explains the last term of $`J_e`$. Products that revisit a site vanish. In $`R_S R_T`$, the only surviving terms where both arms take an edge are $`E_{01}E_{02}D'`$. Lean derives the [one-arm](../../lean/Conjectures/Asides/Xkcd2529EdgeCases.lean) and [two-arm](../../lean/Conjectures/Asides/Xkcd2529Pairs.lean) identities and checks the resulting [list of transitions](../../lean/Conjectures/Asides/Xkcd2529Motor.lean).

## Why a finite table proves an infinite identity

Each state consists of a remaining arm problem and a mask of earlier visits. Orient the axes so the direction has nonnegative coordinates. All local pieces start within four grid steps of every vertex they use. Encode a relative site $`(a,b)`$ by bit $`76+10a+9b`$. A collision of codes between an old local site and a translated future one would need a change of at least nine in the decreasing coordinate. That coordinate can decrease by at most eight. This is the [no-aliasing proof](../../lean/Conjectures/Asides/Xkcd2529Labelling.lean).

Advance by shifting the bits. Keep the sites required by local pieces or by any successor. The [mask checks](../../lean/Conjectures/Asides/Xkcd2529Data.lean) verify both inclusions, and the [invariant](../../lean/Conjectures/Asides/Xkcd2529Cover.lean) proves that all subsequent collision tests give the correct answer.

For each direction class the table proposes a numerator for every state, all with the same denominator $`Q`$ and $`Q(0)=1`$. The stop state has numerator $`Q`$. For each remaining state the [checker](../../lean/Conjectures/Asides/Xkcd2529Checker.lean) adds the proposed successor numerators multiplied by the power of $`z`$ for the marks just consumed. Every valid choice of physical pieces contributes once. A missing successor fails the check.

For coefficient $`k`$ each transition decreases $`2k+\delta`$, where $`\delta=1`$ for a $`J`$ state and zero otherwise. Thus the [row identities](../../lean/Conjectures/Asides/Xkcd2529TransferRows.lean) imply the [series identity](../../lean/Conjectures/Asides/Xkcd2529Success.lean) for every coefficient by induction. Remove the one-mark term $`c_N z`$, divide by $`z^2`$ and [sum over directions](../../lean/Conjectures/Asides/Xkcd2529Rational.lean).

## Growth rates

At spacing three the oblique term grows like $`3^j`$. The axial coefficients satisfy $`u_{j+2}=2u_{j+1}+u_j`$, so $`u_j\le114\cdot3^j`$. Thus [the third rate](../../lean/Conjectures/Asides/Xkcd2529Compare.lean) is $`\lambda_3=3`$.

At spacing four let $`d_j`$ be the coefficient of $`A/B`$. The [recurrence](../../lean/Conjectures/Asides/Xkcd2529Coefficients.lean) for $`j\ge1`$ is

```math
d_{j+6}=10d_{j+5}-16d_{j+4}+2d_{j+3}+11d_{j+2}-8d_{j+1}+2d_j.
```

The first seven terms are $`1152,9576,77940,628816,5072876,40919592,330070628`$. Induction gives $`d_{j+1}\ge7d_j`$. For any real root $`x\ge8`$ of

```math
x^6-10x^5+16x^4-2x^3-11x^2+8x-2=0,
```

put $`w_4=x-10`$, $`w_3=xw_4+16`$, $`w_2=xw_3-2`$, $`w_1=xw_2-11`$ and $`w_0=xw_1+8`$. Then $`xw_0=2`$. Reading backwards gives $`|w_i|\le3`$. The [linear combination](../../lean/Conjectures/Asides/Xkcd2529Dominant.lean)

```math
s_j=d_{j+5}+\sum_{i=0}^4 w_i d_{j+i}
```

satisfies $`s_{j+1}=x s_j`$ for $`j\ge1`$. The factor-seven bound puts $`s_j`$ between half and twice $`d_{j+5}`$. The other directions grow at most like $`6^j`$. Hence every such root equals $`\lambda_4`$. The polynomial changes sign at the endpoints below, which [Lean checks exactly](../../lean/Conjectures/Asides/Xkcd2529RateFour.lean).

```math
8.066306486245609470\lt\lambda_4\lt8.066306486245609471.
```
