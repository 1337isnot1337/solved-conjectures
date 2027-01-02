# Path annihilator faces and a factor of nine

**Scope, November 29, 2026.** The six-port calculation below gives a
positive decomposition for the tensors annihilated by a four-vertex
path. It implies an exact factor of nine in a one-zero-flow count in a
hypothetical smallest counterexample. The corresponding seven-port
calculation shows precisely why partition-space integrality alone does
not increase that factor to 27. This does not prove the 5-flow conjecture.
Priority for these supporting observations has not been established.

## Conventions and the finite linear certificates

For nonzero boundary values over $`\mathbb F_5`$ with total sum zero,
write $`\chi_{B_1|\cdots|B_r}`$ for the indicator that the sum on every
block vanishes. Let $`W_n`$ be the real span of these functions, with
singleton blocks omitted. A graph extension-count tensor belongs to
$`W_n`$ and is nonnegative and integer-valued.

These are invariant tensors in the $`n`$th power of the four-dimensional
standard representation of $`S_5`$. Indeed, Fourier transforming the
five-color equality tensor on each block and restricting each leg to
nonzero frequencies gives a nonzero scalar multiple of $`\chi_\pi`$.
The character of that standard representation is the number of fixed
colors minus one. Averaging its $`n`$th power over $`S_5`$ gives the bound

```math
\dim W_n\le
\frac{4^n+10\cdot2^n+20+44(-1)^n}{120}.
```

For $`n=6,7`$ the bounds are 40 and 147. The
[exact checker](GRAPHIC-PATH-FACE.py) obtains matching lower ranks modulo
1009, and hence equality over the rationals and reals. It also checks the
restriction ranks used below. Reduction modulo a prime can only decrease
the rank of an integer matrix, so each such computation is a valid lower
rank certificate. The upper ranks follow from the displayed bound and
the explicit independent functions in the respective kernels.

## The six-port face

Number the boundary ports of a four-vertex path by placing $`0,1`$ at
its first vertex, $`2`$ at the second, $`3`$ at the third, and $`4,5`$
at the last. Set

```math
D_L=\chi_{01|2345},\qquad
D_R=\chi_{0123|45},\qquad
E=\chi_{012|345},\qquad
U=\chi_{01|23|45}.
```

Its extension tensor is the indicator

```math
T=S_6-D_L-D_R-E+U.
```

This is because its three internal edge values are, up to signs, the
partial sums on $`01`$, $`012`$, and $`45`$. The intersections of the
middle zero-sum condition with either end condition are empty; the
intersection of the two end conditions is $`U`$.

**Linear-face lemma.** Every $`X\in W_6`$ vanishing wherever $`T>0`$
has a unique expression

```math
\begin{aligned}
X={}&hD_L+fD_R+gE+eU
\\ &+a\chi_{01|34|25}+b\chi_{01|24|35}
\\ &+c\chi_{12|03|45}+d\chi_{02|13|45}.
\end{aligned}
```

The eight displayed functions vanish on the support of $`T`$. The
restriction of the 41 partition columns to that support has rank 32,
verified modulo 1009. Since $`\dim W_6=40`$, the annihilator space has
dimension at most eight. The displayed eight functions are independent:
their evaluation matrix has an eight-row minor of determinant $`-1`$.
This proves the lemma. It also proves that all eight coefficients are
integers whenever $`X`$ is integer-valued; no choice of a partition-space
quotient or division by three is involved.
For the coefficient needed below, integrality also follows directly
from $`g=X(1,1,3,1,1,3)`$: at this boundary $`E=1`$, whereas
$`D_L=D_R=0`$.

For the same coefficient order, nonnegativity is equivalent to

```math
\begin{gathered}
g\ge0,\qquad
h,\ h+a,\ h+b,\ h+a+b\ge0,
\\ f,\ f+c,\ f+d,\ f+c+d\ge0,
\\ h+f+e+\min(0,a,b)+\min(0,c,d)\ge0.
\end{gathered}
```

To see this, the support of $`E`$ is disjoint from both $`D_L`$ and
$`D_R`$, and $`X=g`$ there. On $`D_L\setminus D_R`$ the four possible
values are $`h,h+a,h+b,h+a+b`$; the right side is analogous. On the
intersection write the boundary as
$`(x,-x,y,-y,z,-z)`$. Its value is

```math
h+f+e+a\mathbf1[z=y]+b\mathbf1[z=-y]
        +c\mathbf1[y=x]+d\mathbf1[y=-x].
```

The three possibilities for each indicator pair occur independently,
giving the last inequality. All listed value types occur over
$`\mathbb F_5`$; the checker independently verifies their enumeration.

**Positive decomposition.** Every nonnegative tensor in this face can
be written

```math
X=gE+D_L A+D_R B,
```

where $`g\ge0`$, $`A`$ is a nonnegative invariant four-port tensor on
ports $`2,3,4,5`$, and $`B`$ is one on ports $`0,1,2,3`$. Here multiplication
means the product on the disjoint boundary blocks. If $`X`$ is
integer-valued, $`g,A,B`$ can all have integer partition coefficients.

For a proof choose
$`e_A=-h-\min(0,a,b)`$ and $`e_B=e-e_A`$, and set

```math
\begin{aligned}
A&=hS_4+a\chi_{34|25}+b\chi_{24|35}+e_A\chi_{23|45},
\\ B&=fS_4+c\chi_{12|03}+d\chi_{02|13}+e_B\chi_{01|23}.
\end{aligned}
```

The four-port inequalities in [ARITHMETIC-CHANNELS.md](ARITHMETIC-CHANNELS.md)
make $`A`$ nonnegative. They make $`B`$ nonnegative exactly when
$`e_B\ge-f-\min(0,c,d)`$, which is the last six-port inequality above.
The coefficients of $`U`$ add to $`e`$, proving the decomposition.
This does not assert that $`A`$ or $`B`$ is itself graph-realizable.

## Consequence for a hypothetical counterexample

Suppose a cubic graph $`G`$ has no nowhere-zero 5-flow but has a flow
whose unique zero is on an edge $`vw`$. Delete $`v,w`$, exposing four
ports, paired according to their former endpoint. The outside tensor
$`H`$ is nonzero, and its pairing with the two-vertex cap
$`S_4-D_i`$ is zero. The four-port classification therefore gives

```math
H=c_{vw}D_i,\qquad c_{vw}>0.
```

Assume $`vw`$ is the middle edge of an induced four-vertex path
$`u-v-w-x`$. Delete all four path vertices and call its six-port
outside tensor $`X`$. Nonnegativity and the absence of a 5-flow imply
$`X T=0`$ pointwise. Apply the linear-face lemma and reattach the two
end vertices $`u,x`$.

Every term containing $`D_L`$ or $`D_R`$ disappears: at the corresponding
reattached vertex it would force its remaining boundary edge to be zero.
The term $`gE`$ survives. At each end there are exactly three nonzero
ordered pairs with a specified nonzero sum, so

```math
c_{vw}=9g\in9\mathbb Z_{>0}.
```

Equivalently, the number of flows whose unique zero is $`vw`$ equals
$`16c_{vw}`$ and is divisible by 144.

This applies to every edge of a hypothetical smallest cubic
counterexample. Such a graph has the required induced paths by the
[known girth and connectivity bounds](README.md#target-and-sources).
A one-zero flow is obtained by deleting the edge and
suppressing its endpoints: 3-edge-connectivity preserves bridgelessness,
and minimality supplies a nowhere-zero flow on the smaller graph.

## Two-defect counts along short paths

Let $`G`$ be a loopless cubic graph with no nowhere-zero 5-flow. Fix
reference edge directions, and let $`N_{xy}`$ count assignments of
nonzero $`\mathbb F_5`$ values to every edge that conserve flow at
every vertex other than the distinct vertices $`x,y`$. Both remaining
divergences must be nonzero: their sum is zero, and if either vanished
the assignment would be a nowhere-zero flow of $`G`$. The count is
symmetric in $`x,y`$ and independent of the reference directions.

**Length two.** For every induced path $`u-v-w`$,

```math
N_{uw}=\frac34\bigl(N_{uv}+N_{vw}\bigr).
```

To prove this, delete the three path vertices, placing ports $`0,1`$
at $`u`$, port $`2`$ at $`v`$, and ports $`3,4`$ at $`w`$.
Write $`D_L=\chi_{01|234}`$ and $`D_R=\chi_{012|34}`$.
The path tensor is $`S_5-D_L-D_R`$: its two internal values must
be nonzero, and the two excluded supports are disjoint because their
intersection would force port $`2`$ to be zero. The nonnegative
outside tensor $`X`$ annihilates this path tensor. The
[five-port zero-pairing classification](FIVE-PORT-NONVANISHING.md#complete-classification-of-zero-pairings)
therefore gives

```math
X=\alpha D_L+\beta D_R,\qquad \alpha,\beta\ge0.
```

This also covers $`X=0`$ by taking both coefficients zero. Each
$`D`$ has $`4\cdot12=48`$ boundary states. On $`D_L`$,
conservation at $`w`$ fixes its adjacent path edge to a nonzero
value, while the other path edge has four choices; $`D_R`$ gives
no such assignment. The symmetric statement holds at $`u`$.
Conserving only at $`v`$ gives three choices for the two nonzero
path-edge values, since the prescribed value at port $`2`$ is
nonzero. Consequently

```math
N_{uv}=192\alpha,\qquad N_{vw}=192\beta,\qquad
N_{uw}=144(\alpha+\beta),
```

which proves the identity. Equivalently, the fixed nonzero charge
counts $`C_{xy}=N_{xy}/4`$ satisfy
$`4C_{uw}=3(C_{uv}+C_{vw})`$; scaling all edge values proves that
these are integers.

**Length three.** For every induced path $`v_0-v_1-v_2-v_3`$,
write $`N_{ij}=N_{v_i v_j}`$. Then

```math
N_{03}\ge\frac12(N_{01}+N_{23})+\frac9{16}N_{12}.
```

Use the six-port ordering and coefficients $`h,f,g,e,a,b,c,d`$
from the linear-face lemma above. Directly imposing conservation
at the two nondefect vertices gives

```math
\begin{aligned}
N_{01}&=576h+192(a+b),
\\ N_{12}&=576g,
\\ N_{23}&=576f+192(c+d),
\\ N_{03}&=480(h+f)+324g+192e+144(a+b+c+d).
\end{aligned}
```

For the last equality, orient the path forward. Conservation at
$`v_1,v_2`$ makes its three edge values
$`t,t-x_2,t-x_2-x_3`$. There are exactly
$`2+\mathbf1[x_2+x_3=0]`$ choices with all three values nonzero.
Thus the last row is obtained by summing
$`X(x)(2+\mathbf1[x_2+x_3=0])`$ over the nonzero balanced boundary
vectors. The preceding three rows follow in the same way by fixing
the conserved end edges; these counts include the zero outside tensor.

Put $`m_L=\min(0,a,b)`$ and $`m_R=\min(0,c,d)`$. Subtracting
the claimed lower bound from $`N_{03}`$ gives

```math
\begin{aligned}
48\bigl[4(h+f+e)+a+b+c+d\bigr]
&\ge48\bigl[(a+b-4m_L)+(c+d-4m_R)\bigr]
\\ &\ge0,
\end{aligned}
```

by the saved nonnegativity inequalities for the six-port face.
Unlike the length-two identity, the length-three expression contains
the coefficient $`e`$ of $`U=\chi_{01|23|45}`$, which does not
occur in any of the three adjacent-pair counts. The result therefore
does not supply a closed recurrence, a maximum principle, or a bound
on the size of a counterexample. Controlling that additional channel
using graph realizability remains necessary.

## Every cubic defect admits a legal branching move

Let $`G`$ be a loopless cubic multigraph with fixed reference
directions, and let $`f\in(\mathbb F_5^\times)^{E(G)}`$ be an
assignment that may have nonzero vertex divergences. At a vertex
$`v`$ with charge $`c\ne0`$, write its three outward values as
$`f_1,f_2,f_3`$, so $`f_1+f_2+f_3=c`$.
At most one of these values equals $`3c`$: two such values would
force the third to be zero. Choose two incidences whose values
are not $`3c`$, and add $`2c`$ to both outward values.
The two changed values remain nonzero, and the new charge at
$`v`$ is $`c+4c=0`$. If the other endpoints are $`u,w`$,
their charges each gain $`-2c=3c`$. Thus the operation replaces
one charge by two charges as follows:

```math
c\quad\longmapsto\quad(3c,3c).
```

Existing charges at the receiving vertices add to these increments,
so the same move permits fusion and cancellation. Parallel selected
edges are allowed: if $`u=w`$, that vertex gains $`6c=c`$.
All other divergences and all other edge values stay unchanged.

This covers every local defect state. After scaling $`c`$ to one,
the nonzero triples of sum one are precisely the permutations of

```math
(2,2,2),\qquad (1,1,4),\qquad (3,4,4),\qquad (1,2,3).
```

Their respective multiplicities are $`1,3,3,6`$, giving thirteen
states. The branching argument does not require the triple to be
uniform.

There is also an exact linear form of the move. Let $`B`$ be the
incidence matrix with outgoing sign positive, let $`B_v`$ be its
row at $`v`$, and let $`d\in\mathbb F_5^{E(G)}`$ have the
signed value one outward from $`v`$ on the two chosen edges and
zero elsewhere. Then $`B_vd=2`$, and the update is

```math
f'=Tf,\qquad T=I+2dB_v,\qquad T^2=T.
```

Its kernel is the line spanned by $`d`$, its image is
$`\ker B_v`$, and it fixes the entire cycle space
$`\mathcal C=\ker B`$ pointwise. If $`P`$ is a product of
such updates and $`W=P(\mathbb F_5^{E(G)})`$, then
$`\mathcal C\subseteq W`$. Appending $`T`$ lowers the rank
of $`P`$ by one exactly when $`d\in W`$; otherwise the rank
is unchanged. This follows by restricting $`T`$ to $`W`$ and
using its one-dimensional kernel. At a currently conserved
vertex all three pair choices leave the actual assignment unchanged,
although their actions on $`W`$ can differ.

Consequently a sequence that keeps every edge nonzero and reduces
$`W`$ to $`\mathcal C`$ would produce a nowhere-zero flow.
The local lemma supplies a move at every defect, but does not
prove such a rank reduction, termination, or global nonvanishing.

## Seven ports: integral coefficients, but no further forced factor

For a five-vertex path place ports $`0,1`$ at its first vertex,
$`2,3,4`$ at the next three vertices, and $`5,6`$ at its last vertex.
Its support requires the four partial sums on the first
$`2,3,4,5`$ ports to be nonzero.

The subspace of $`W_7`$ vanishing on this support has dimension 27.
A basis consists of the 27 partition indicators whose blocks respect
at least one of those four cuts: no block crosses that cut. The
restriction matrix has rank 120 modulo 1009, and the full rank is 147.
The 27 basis columns have a 27-row evaluation minor of determinant
$`-1`$. Consequently every integer-valued tensor in this annihilator
space has integral coefficients in this basis. The additional
seven-port relations introduce no denominator-three issue in this face.

Nevertheless, the positive basis tensor

```math
X=\chi_{012|35|46}
```

already prevents an inference of divisibility by 27. Reattach the first
vertex and the last two vertices, leaving the second and third vertices
deleted. For resulting four-port values $`(s_0,s_1,s_2,s_3)`$, its
constraints force $`s_0+s_1=s_2+s_3=0`$. The first reattached vertex
has three choices. On the right, one free nonzero value is forbidden
from equaling $`s_2`$, again leaving three choices. Thus the resulting
four-port tensor is exactly $`9D_{01|23}`$.

This witness is graph-realizable by a disconnected fragment: one
three-terminal vertex and two paired strands. Closing it with the path
produces a six-vertex cubic multigraph with a bridge at the cut
$`012|3456`$. Each shore consists of a triangle with one edge doubled,
and has 12 nowhere-zero flows when the bridge value is zero. The unique
zero-flow count on that bridge is therefore $`12^2=144`$, confirming
that the coefficient nine is sharp without bridgelessness. It does not model
the connected outside fragment of a smallest counterexample. It shows
that the integer annihilator identities and nonnegativity, by themselves,
cannot iterate the factor of nine to 27. A stronger argument must use
the connected graph realization to control the refined cut channels.

The outside of this five-vertex path is indeed connected in a smallest
counterexample. Otherwise its seven boundary edges and
3-edge-connectivity force one outside component to have a three-edge
boundary. The other shore contains the path and the remaining outside
components, so is connected, has more than one vertex, and is cyclic
by the cubic degree count. Cyclic 6-edge-connectivity then forces the
three-boundary component to be a tree, hence a single vertex. Its three
neighbors on the path create a cycle of length at most six, contradicting
the known girth bound.

## Verification and review target

```sh
python3 research/tutte-five-flow-conjecture/GRAPHIC-PATH-FACE.py
```

The script checks the rank certificates, both unimodular minors, all
six-port value types, and the two endpoint-contraction identities using
integer arithmetic. The review target is the six-port positive
decomposition, its $`9\mid c_{vw}`$ consequence, and the exact
seven-port obstruction to further divisibility. No universal graph
nonvanishing theorem is claimed.

**Review receipt.** The coordinating agent independently checked the
linear dimension bound, positive completion, endpoint contractions and
seven-port witness on November 29, 2026, and ran the exact checker
successfully. A second agent independently checked the support and value
classes, all four-port inequalities in the positive completion, both
integrality arguments, endpoint contractions, seven-port witness and
connected-complement argument, and also ran the exact checker
successfully on the same date. Neither review establishes priority or
a universal nonvanishing theorem.

**Two-defect review, November 29, 2026.** The coordinating agent and
the independent three-flow agent reviewed the saved short-path
subsection, including the zero outside tensor, all coefficient counts,
the inequality and its scope. The coordinating agent also independently
enumerated the nonzero boundary and internal path-edge values and
confirmed the displayed coefficient vectors. This was a supplementary
finite cross-check of the written counting proof; no new checker or
verification of global nonvanishing is claimed.

**Branching review, November 29, 2026.** The coordinating agent and
the independent three-flow agent reviewed the saved branching
subsection. Both checked the thirteen states, the universally legal
pair choice, fusion and parallel-edge accounting, and the projection,
kernel and rank-drop identities. No numerical test was needed or
run for this symbolic lemma; global termination remains unproved.
