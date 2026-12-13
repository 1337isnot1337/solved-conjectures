# A family beyond the marking condition

The marking condition in [Theorem 2](walks.md) is a real restriction,
even for strictly positive simple spectra. Here is one obstruction
for each odd integer $`g\ge5`$. These matrices still obey the proposed
index bound.

Take a directed cycle on $`0,\ldots,g-1`$ in the indicated order, with
unit weights except on its last arc. Let the weight on
$`g-1\to0`$ be $`c`$. Add a directed path of unit arcs
```math
g-2\ \longrightarrow\ y_1\ \longrightarrow\ \cdots
\ \longrightarrow\ y_{g-1}.
```
At $`y_i`$ add a loop of weight $`i`$ and an arc to vertex zero of
weight $`w_i`$. The order is $`2g-1`$. The graph is strongly connected.
Every nonloop simple cycle passes through the entire chain
$`0,\ldots,g-2`$ and has length at least $`g`$. The initial marks are
exactly the $`y_i`$. Each remaining cycle needs at least $`g-1`$
unmarked vertices, so no further vertex can be marked.

## The weights

Set
```math
Q_j(z)=\prod_{i=j+1}^{g-1}(z-i),\quad
q=Q_0(0)=(g-1)!,\quad c=g!\epsilon^g,\quad
H(z)=q\frac{z^g-\prod_{i=1}^g(z-i\epsilon)-c}{z}.
```
Because $`g`$ is odd, the numerator vanishes at zero. Expand the
polynomial of degree at most $`g-2`$ uniquely as
```math
H(z)=\sum_{j=1}^{g-1}w_j Q_j(z).
```
Every $`w_j`$ is positive for sufficiently small $`\epsilon>0`$.
Indeed, $`H/\epsilon`$ tends coefficientwise to
$`q\binom{g+1}{2}z^{g-2}`$. The Newton coefficients of $`z^{g-2}`$
for the ordered nodes $`g-1,g-2,\ldots,1`$ are positive. To see this
directly, start with $`Q_{g-1}=1`$ and multiply by $`z`$ successively
using $`zQ_j=Q_{j-1}+jQ_j`$ for $`j\ge2`$. After $`g-2`$
multiplications every basis polynomial has a strictly positive
coefficient. The change of basis is fixed, so positivity persists.
Rational $`\epsilon`$ gives rational weights.

The characteristic polynomial is
```math
P(z)=(z^g-c)Q_0(z)-zH(z).
```
The nonloop simple cycles all intersect, so a determinant term uses
at most one. A cycle returning from $`y_j`$ leaves vertex $`g-1`$
unused and contributes $`-w_j z Q_j(z)`$ including all choices on the
remaining loop vertices. The original cycle contributes $`-cQ_0(z)`$.

As $`\epsilon`$ tends to zero, $`P(z)`$ tends to $`z^g Q_0(z)`$.
There is a root near each of the $`g-1`$ simple positive roots of
$`Q_0`$ by the opposite signs at nearby endpoints. Furthermore
```math
\epsilon^{-g}P(\epsilon t)
=(t^g-g!)\big(Q_0(\epsilon t)-q\big)
   +q\prod_{i=1}^g(t-i).
```
At the endpoints $`i\pm1/3`$, for each $`1\le i\le g`$, the limiting
polynomial takes opposite nonzero signs. For small positive $`\epsilon`$
this gives $`g`$ further distinct positive roots. The total equals the
degree, so the spectrum is simple and strictly positive.

## Index

Every cycle vertex can reach $`y_1`$ within $`g`$ steps and every loop
vertex can do so within $`g`$ steps by first going to zero if needed.
From $`y_1`$ every vertex lies within $`g`$ steps. Loop padding therefore
gives index at most $`2g`$. A positive-length closed walk at $`g-1`$
must first go to zero and finally take the entire chain from zero to
$`g-1`$ after its last visit to zero. Its length is either $`g`$ or
at least $`2g`$ since a positive return to zero costs at least $`g`$.
Thus the index is exactly $`2g`$, below $`3g-3`$.

[Exact checks](check_walks.py) include instances of this construction.
