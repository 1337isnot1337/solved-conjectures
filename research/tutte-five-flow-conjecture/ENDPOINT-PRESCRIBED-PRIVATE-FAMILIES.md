# Endpoint-prescribed private families and distributed disagreement

**Reviewed structural research, December 1, 2026.** In the original
smallest cubic nonflow, both endpoint currents of each private
zero-edge witness can be prescribed independently. One can then
normalize every pair pencil while retaining all those prescriptions.
This permits a common unsigned incidence matrix in the physical
star part of the family. For every private reference, the remaining
nonincident disagreement matrix has rank at least $`n/2`$.

The result strengthens the [global private-family construction](GLOBAL-PRIVATE-FLOW-FAMILY.md)
and complements the [homogeneous-row forest and rank bounds](HOMOGENEOUS-PRIVATE-ROW-FOREST.md).
It supplies neither an upper disagreement rank nor a reduction to a
bounded ordinary graph. The designated-pair and allocation minima
are not transferred to the endpoint-prescribed domain.

## 1. Actual private witnesses and their reference kernel

Use the original connected simple cubic source and the
[actual deletion and suppression return](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover).
For every physical edge $`a`$, let $`\Omega_a`$ be the nonempty
finite set of conserved $`\mathbb F_5`$ flows with exact zero set
$`\{a\}`$. The original three-edge connectivity implies that
$`G-a`$ is connected. Write $`n=|V(G)|`$ and $`m=|E(G)|`$.

Fix orientations on every physical edge and choose one
$`f_a\in\Omega_a`$ for every $`a`$. Let $`A`$ be the
$`m\times m`$ matrix with column $`a`$ equal to $`f_a`$, and put

```math
 W=\mathop{\rm span}\{f_a:a\in E(G)\},\qquad
 r=\dim W\le m-n+1=n/2+1.
```

At each vertex $`v`$, let $`P_v`$ be the two-dimensional plane
of outward triples with sum zero. Fix a nonzero alternating
bilinear form $`\det_v`$ on $`P_v`$. For a private reference
$`\phi=f_e`$, its row $`\phi(v)`$ is nonzero at every vertex,
including both endpoints of $`e`$. Define

```math
 L_\phi:W\longrightarrow\mathbb F_5^{V(G)},\qquad
 L_\phi(x)_v=\det_v\bigl(\phi(v),x(v)\bigr).
 \tag{RD1}
```

Its kernel is exactly $`\mathop{\rm span}\{\phi\}`$. Local
vanishing says $`x(v)=t_v\phi(v)`$ for a unique scalar $`t_v`$.
On every edge $`a\ne e`$, the nonzero current $`\phi(a)`$
makes the two endpoint equations give $`t_u=t_v`$. Connectedness
of $`G-e`$ makes all these scalars equal. The endpoint row
equations also give $`x(e)=0`$. Thus $`x=t\phi`$ on every
physical edge, and the reverse inclusion follows from alternation.
Consequently

```math
 \dim\ker L_\phi=1,\qquad
 \mathop{\rm rank}L_\phi=r-1.
 \tag{RD2}
```

Since $`A`$ maps its coordinate space onto $`W`$, the matrix
$`T_e=L_\phi A`$ has rank exactly $`r-1`$. No independence of
the chosen private witnesses, or equality of $`W`$ with the full
cycle space, is assumed.

## 2. Separate the physical star from nonincident disagreements

Write $`T_e=S_e+E_e`$, where $`S_e(v,a)=T_e(v,a)`$ when
$`a`$ is incident with $`v`$, and is zero otherwise. The matrix
$`E_e`$ retains precisely the nonincident positions. Column $`e`$
is zero in all three matrices.

Every incidence of $`a\ne e`$ is nonzero in $`S_e`$. If $`v`$
does not meet $`e`$, its reference row has no zero coordinate,
whereas $`f_a(v)`$ has exactly its $`a`$-coordinate zero. If
$`v`$ meets $`e`$, the two rows have different zero coordinates.
They are not proportional in either case. Hence $`S_e`$ has
exactly the two-ended physical incidence support of $`G-e`$,
with nonzero coefficients.

A row relation $`c^T S_e=0`$ satisfies

```math
 c_uS_e(u,a)+c_vS_e(v,a)=0\qquad(a=uv\ne e).
```

Connectedness determines all coefficients from one root value,
so

```math
 \mathop{\rm rank}S_e\ge n-1.
 \tag{RD3}
```

Using $`S_e=T_e-E_e`$ and RD2 gives

```math
 \mathop{\rm rank}E_e\ge n-r\ge n/2-1.
 \tag{RD4}
```

For $`a`$ not incident with $`v`$, the entry $`E_e(v,a)`$ is
nonzero exactly when the complete rows $`\phi(v)`$ and $`f_a(v)`$
are not proportional. At an endpoint of $`e`$, every nonincident
private flow has a nonzero entry in the $`e`$-coordinate and is
correctly counted as a disagreement. No zero endpoint is discarded
or assigned a fictitious minority type.

A nonzero maximal minor gives a matching in the support of $`E_e`$:
at least $`n-r`$ distinct physical vertices can be paired with
distinct private-edge indices, each nonincident and disagreeing
with the reference there. This is a matrix-support matching,
not a matching of physical edges of $`G`$. If vertex set $`U`$
and index set $`F`$ cover every such disagreement, splitting the
matrix into its rows in $`U`$ and its remaining columns in $`F`$
gives

```math
 |U|+|F|\ge n-r.
 \tag{RD5}
```

Deleting $`s`$ specified columns and $`t`$ specified rows leaves
rank at least $`n-r-s-t`$. These are deletions of matrix data;
no corresponding graph deletion is asserted to preserve the source.

## 3. One common incidence matrix for all references

At an incidence $`(v,a)`$, the nonzero row $`f_a(v)`$ spans the
kernel of the outward $`a`$-coordinate on $`P_v`$. Thus the two
linear forms $`\det_v(x,f_a(v))`$ and $`x_a`$ have the same
kernel. After absorbing the fixed outward-versus-global sign,
there is a unique nonzero coefficient $`\gamma_{v,a}`$ such that

```math
 \det_v\bigl(x(v),f_a(v)\bigr)=\gamma_{v,a}x(a)
```

for every conserved $`x`$, where $`x(a)`$ is its global edge
coordinate. Let $`\Gamma`$ have these coefficients at physical
incidences and zero elsewhere. For any conserved reference $`x`$,
define $`T_x(v,a)=\det_v(x(v),f_a(v))`$ and separate incident
and nonincident positions as before. Then

```math
 S_x=\Gamma\mathop{\rm diag}(x),\qquad T_x=S_x+E_x.
 \tag{RD6}
```

The matrix $`\Gamma`$ is fixed for the whole family. Rescaling
$`f_a`$ rescales its entire column; rescaling $`\det_v`$
rescales its entire row. For an arbitrary existing family,
$`\Gamma`$ need not be diagonally equivalent to an ordinary
signed incidence matrix: its cycle consistency equations may fail,
and its row rank can then be $`n`$ rather than $`n-1`$.
Also, $`E_x`$ is not asserted to be a cycle-space matrix.

## 4. The actual four-port tensor prescribes both endpoint scalars

Fix a physical edge $`e=uv`$. Its four other neighbors are
distinct. Delete $`u,v`$, retaining four ports, with ports
$`1,2`$ at the former neighbors of $`u`$ and $`3,4`$ at those
of $`v`$. Require every retained internal and port current to be
nonzero. Direct port values into this outside fragment.

The [saved pure four-port response](PLATEAU-COMPONENTS.md#alternative-cubic-splittings-give-exact-five-snarks)
is the actual extension-count tensor

```math
 X_e=c_eD_1,\qquad c_e>0,\qquad
 D_1=\mathbf1[x_1+x_2=0]\mathbf1[x_3+x_4=0].
 \tag{EP1}
```

Its source argument can be restated directly. Restricting an actual
private $`f_e`$ proves $`X_e\ne0`$. The original two-vertex
closure has tensor $`S-D_1`$, where $`S`$ is the total-sum-zero
indicator. Its contraction with $`X_e`$ is zero because $`G`$
has no NZ5 flow. The [four-port classification](ARITHMETIC-CHANNELS.md#complete-classification-of-nonnegative-orthogonal-pairs)
therefore gives EP1. Equivalently, a supported boundary with
$`x_1+x_2\ne0`$ would extend across $`e`$ with nonzero current;
the integral four-port span turns support contained in $`D_1`$
into exactly a positive multiple of $`D_1`$.

For any two prescribed nonzero conserved endpoint rows with
$`e`$-coordinate zero, write their nonzero transit currents as
$`x,y`$. Their outside tuple is $`(x,-x,y,-y)`$, up to the
fixed port signs and ordering. EP1 supplies $`c_e`$ actual
extensions. Restoring $`u,v`$ and setting $`e`$ to zero gives
a private flow with precisely those endpoint rows. Both scalars
are prescribed, not merely their projective classes. Denote this
nonempty finite set by $`\Omega_e[p_e,q_e]`$.

Now prescribe arbitrary $`\gamma_{v,a}\in\mathbb F_5^\times`$
at every physical incidence, in global edge coordinates. Let
$`\epsilon_{v,a}\in\{1,-1\}`$ be its outward sign. There is a
unique nonzero zero-$`a`$ row $`t_{v,a}\in P_v`$ satisfying

```math
 \det_v(x,t_{v,a})=\gamma_{v,a}\epsilon_{v,a}x_a
 \qquad(x\in P_v).
 \tag{EP2}
```

Here $`x_a`$ is the outward coordinate, so
$`\epsilon_{v,a}x_a`$ is the global one. The determinant identifies
$`P_v`$ with its dual; the coordinate functional has exactly the
zero-$`a`$ line as kernel. Its representing vector is nonzero
on that line and has two nonzero opposite transit entries.

Apply EP1 independently for each edge $`a`$, prescribing
$`t_{u,a},t_{v,a}`$. This gives a nonempty product of actual
private-flow choices, all with the prescribed common matrix

```math
 S_x=\Gamma\mathop{\rm diag}(x).
 \tag{EP3}
```

This chooses new physical witnesses. It does not balance a
previously fixed family by an algebraic change of its entries.

## 5. Simultaneous pencil normalization preserves the prescriptions

Within this restricted finite product maximize

```math
 \mathcal S=\sum_{a\lt b}M(f_a,f_b),
 \tag{EP4}
```

where $`M`$ counts complete proportional rows. Fix $`a\ne b`$
and $`s\in\mathbb F_5^\times`$. The support of
$`h=f_a-sf_b`$ contains $`a,b`$ in one main component: otherwise
the [literal GF2 copy](GLOBAL-PRIVATE-FLOW-FAMILY.md#2-the-two-private-zeros-lie-in-one-support-component)
removes the only zero and gives an NZ5 flow on $`G`$.

Any other nontrivial component $`C`$ avoids all endpoints of
$`a,b`$. Make the two separate candidates $`f_a\gets sf_b`$
on $`C`$, or $`f_b\gets s^{-1}f_a`$ on $`C`$, respectively,
including every original internal edge with $`h=0`$. Boundary
currents agree and copied currents are nonzero. Both candidates
retain their literal private zeros and all prescribed endpoint
rows, because those endpoints lie outside $`C`$.

For every third private witness, the two agreement changes cancel,
including at its zero endpoints. Their total objective changes sum
to twice the number of nonproportional reference rows in $`C`$.
A literal boundary vertex has an $`h=0`$ incidence and an
$`h\ne0`$ incidence, with both old rows nonzero, so is counted.
This positive sum contradicts the restricted maximum. Hence, for
the same endpoint-prescribed family, simultaneously

```math
 \begin{gathered}
 \mathop{\rm supp}(f_a-sf_b)\text{ has exactly one nontrivial component},
 \\ \text{it contains }a,b\text{ and is bridgeless}
 \qquad(a\ne b,\ s\ne0).
 \end{gathered}
 \tag{EP5}
```

Bridgelessness follows by summing conservation across a putative
support bridge. Isolated vertices remain allowed. The same proof
works for positive factor weights $`w_aw_b`$: dividing the two
candidate changes by $`w_a,w_b`$ cancels every third witness and
leaves $`(w_a+w_b)`$ times the same positive vertex count. This
does not give the unrestricted PA designated-pair maximum, whose
domain does not fix the endpoint rows.

## 6. Signed and unsigned choices, and the stronger rank bound

Choosing $`\gamma_{v,a}=\epsilon_{v,a}`$ makes $`\Gamma`$ the
ordinary signed incidence matrix $`B`$. The same family has both
$`S_x=B\mathop{\rm diag}(x)`$ and the complete EP5 conclusion.

Alternatively choose $`\gamma_{v,a}=1`$ at every incidence.
The matrix $`\Gamma`$ is then the unsigned incidence matrix.
The source $`G`$ is nonbipartite: a cubic bipartite graph splits
into three perfect matchings by Hall's theorem and therefore has
an NZ5 flow. For example, orient the cycles in two overlapping
unions of two matchings and add their circulations with weights
$`1,2`$; the shared matching has values $`\pm1\pm2\ne0`$.

Also $`G-e`$ is nonbipartite for every $`e`$. A bipartition
$`U,V`$ would satisfy

```math
 3(|U|-|V|)=k_U-k_V,\qquad k_U+k_V=2,
```

where $`k_U,k_V`$ count its two degree-two endpoints. The right
side lies in $`\{-2,0,2\}`$, so is zero. The endpoints lie on
opposite sides, and restoring $`e`$ would make $`G`$ bipartite.

A row relation in the unsigned incidence matrix of connected
$`G-e`$ satisfies $`c_u+c_v=0`$ along every edge. An odd cycle
forces zero in $`\mathbb F_5`$, and connectedness propagates it.
Thus its rank is $`n`$. Scaling the nonzero reference columns does
not change rank, so $`\mathop{\rm rank}S_e=n`$. RD2 now yields,
for every private reference of this same normalized family,

```math
 \mathop{\rm rank}E_e\ge n-r+1\ge n/2.
 \tag{EP6}
```

The support matching, row/column-cover and deletion consequences
of Section 2 hold with the lower bound $`n-r+1`$ in place of
$`n-r`$. They remain statements about matrix support.

The unsigned choice also fixes a local symmetry of the literal
family matrix. For distinct physical edges $`a,b`$ meeting at
$`v`$, EP2 gives
$`\det_v(f_b(v),f_a(v))=f_b(a)=A_{a,b}`$ in global coordinates.
Alternation gives

```math
 A_{a,b}=-A_{b,a}\qquad\text{whenever }a,b\text{ meet}.
 \tag{EP7}
```

Only adjacent physical edges are covered. No global skew symmetry,
or preservation of $`BA=0`$ by an arbitrary symmetrization, follows.

## 7. Scope and written-proof review

The new combination is independent prescription of both physical
endpoint scalars, simultaneous GF normalization inside that domain,
and a chosen common incidence matrix with the sharper distributed
disagreement bound. The pure four-port tensor itself was already
proved in the linked source. Neither incidence choice supplies an
upper disagreement rank, a zero-repair exchange, or an order bound.
The ordinary private span still satisfies $`r\le n/2+1`$.

The author derived and read the complete RD1–RD6 proof at SHA-256
`d28def553ef852c3cd6bc501c0705c1bdab1590dffe701d86b4b8e66f3d6fcd2`
and EP1–EP7 proof at SHA-256
`b490fb165cce5a1305af503d79fc529a64707bdc6183a6769f636d7a0533ad83`.
The coordinating and three-flow reviewers independently read both
entire off-file proofs and passed. The coordinating EP review
reopened the literal pure-face source and GF1–GF6, using its prior
four-port classification review. The three-flow EP review reopened
the full integral four-port classification, pure-face paragraph,
actual deletion return, GF1–GF6 and RD1–RD6. Both checked endpoint
scalars and signs, the restricted copy domain, unsigned rank and
the precise local antisymmetry scope.

The author read the entire saved proof and README navigation diff.
Scoped Markdown, repair idempotence, all six local proof targets,
inline delimiters, control bytes, EOF and whitespace checks passed.
The coordinating and three-flow reviewers each read the entire saved
proof and README navigation diff and passed. The three-flow reviewer
also verified both physical hashes and all six actual proof targets.
No numerical experiment, external theorem beyond the linked source
and elementary linear algebra, or Lean formalization is claimed.
