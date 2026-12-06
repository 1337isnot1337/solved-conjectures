# Alternating completion and physical disjoint-cycle generators

**Reviewed partial research, December 1, 2026.** A globally alternating
matrix in the actual cycle space supplies compatible nonzero local
endpoint rows for an actual private-flow family. Its entries at
adjacent physical edges are nonzero. Every alternating variation preserving them is a
linear combination of wedges of vertex-disjoint physical cycles.
The coefficient-field transfer is proved over the integral cycle
lattice, and the original graph satisfies the precise connectivity
hypothesis of the published generator theorem.

This determines the full affine space of permitted skew variations.
Choosing a point with every disjoint-edge entry nonzero remains open.
Neither that choice nor a subsequent original-graph return or finite
core is inferred from generation.

Use the [original cubic source and its connectivity/girth scope](README.md#target-and-sources),
the [actual endpoint-prescribed private families](ENDPOINT-PRESCRIBED-PRIVATE-FAMILIES.md),
and their [global component-copy normalization](GLOBAL-PRIVATE-FLOW-FAMILY.md).
The [homogeneous-row forest and rank theorem](HOMOGENEOUS-PRIVATE-ROW-FOREST.md)
concerns the actual private-family matrix; no rank comparison with
the new alternating matrix is assumed here.

## 1. Physical theta subgraphs control every local relation

Let G be the original connected, simple, three-edge-connected cubic
graph. Fix orientations of its m edges, write n for its vertex count,
and let B be the signed incidence matrix. Put

```math
C=\ker(B:\mathbb F_5^E\longrightarrow\mathbb F_5^V).
```

At each vertex choose a nonzero alternating determinant on its
two-dimensional plane of outward conserved triples. Restriction to
the full cycle space gives

```math
\omega_v(x,y)=\det_v(x(v),y(v)),\qquad x,y\in C.\tag{AC1}
```

The space of relations among these n forms has dimension at most
one. Any nonzero relation has every coefficient nonzero.

Indeed, fix an original edge a=uv. Every cut of G loses at most one
edge on deleting a, so G-a is two-edge-connected. There are two
edge-disjoint u-to-v paths in G-a. Take them simple. They are also
internally vertex-disjoint: an internal common vertex would require
four distinct incident path edges, contrary to cubic degree.

The paths and a form a literal theta. Take unit conserved cycle
flows x and y on a together with the respective paths. These cycles
share precisely a and its endpoints. Their local determinant is zero
at every other vertex and nonzero at u and v. A relation among the
forms therefore implies

```math
\sum_v\lambda_v\omega_v=0
\quad\Longrightarrow\quad
d_u\lambda_u+d_v\lambda_v=0,\qquad d_u,d_v\ne0.\tag{AC2}
```

Every edge supplies such an equation. Connectedness makes one root
coefficient determine the entire relation; a zero coefficient forces
all of them to vanish. The constants may depend on the chosen theta.
No compatibility between different theta choices is needed for this
dimension bound.

## 2. An alternating matrix with nonzero adjacent entries

Consider the evaluation map

```math
Q:\bigwedge^2 C\longrightarrow\mathbb F_5^V,
\qquad Q(z)_v=\omega_v(z).\tag{AC3}
```

Its image annihilates exactly the relation space of Section 1. If
there is no relation, choose any all-nonzero target vector kappa.
If there is one, its coefficients lambda are all nonzero. Choose
nonzero kappa satisfying the single equation below: after fixing all
but two coordinates arbitrarily nonzero, choose the penultimate
nonzero coordinate to avoid the one value forcing the last to zero.
There are at least three choices over the field of order five. The
source has at least two vertices. Thus in either case an actual
bivector z exists with

```math
\sum_v\lambda_v\kappa_v=0\quad\text{when a relation exists},
\qquad \omega_v(z)=\kappa_v\ne0\quad\text{for every }v.\tag{AC4}
```

Write z as a sum of wedges of elements of C, and set

```math
z=\sum_i x_i\wedge y_i,
\qquad K=\sum_i(x_i y_i^{\mathsf T}-y_i x_i^{\mathsf T}).\tag{AC5}
```

This matrix depends only on z. It is globally skew-symmetric, has
zero diagonal, and satisfies BK=0. Each column is a literal conserved
flow on G.

If distinct edges a,b meet at v, their coordinate wedge on the
outward conserved plane is a nonzero multiple of the chosen local
determinant. The third coordinate is minus the other two, so the
three coordinate-pair wedges differ only by sign and the fixed
global orientation factors. Evaluating z therefore gives

```math
K_{a,b}\ne0\qquad\text{whenever distinct }a,b\text{ share a vertex}.
\tag{AC6}
```

Column a consequently has nonzero opposite transit currents at both
endpoints of a, in addition to its zero on a. It may still vanish on
disjoint edges. This construction uses the full cycle space; taking
the skew part of an existing private-family matrix would not in
general preserve conservation.

For each a, prescribe the two endpoint rows of column a of K.
The literal pure four-port response supplies an actual private flow
with exactly those rows, by the endpoint-prescription theorem linked
above. The choices are independent for the different private edges.
Maximize the global family score inside this endpoint-prescribed
finite product. Its component copies preserve every prescription.
The resulting actual family matrix A and the alternating K satisfy

```math
\begin{gathered}
BA=BK=0,\qquad \mathop{\rm diag}A=\mathop{\rm diag}K=0,
\\ A_{b,a}=K_{b,a}\quad\text{for adjacent physical edges }a,b,
\\ A_{b,a}\ne0\quad\text{for all }b\ne a.
\end{gathered}\tag{AC7}
```

Every projective pencil of two columns of A has one nontrivial
connected bridgeless support component. The spans of A and K may
differ. Agreement of their adjacent entries neither bounds the rank
of A by that of K nor makes A globally skew-symmetric. No unrestricted
designated-pair maximum or GI allocation objective is transferred.

## 3. The integral local determinant map

Now use the original source's cyclic six-edge-connectivity and girth
at least eleven. Fix canonical integral local determinants by ordering
the three outward incidences and taking the determinant of the first
two coordinates. Let

```math
C_{\mathbb Z}=\ker(B:\mathbb Z^E\longrightarrow\mathbb Z^V).
```

The quotient by this lattice is the free group im B, so the lattice
is a direct summand. A fundamental-cycle basis proves

```math
C_{\mathbb Z}\otimes\mathbb F_5=C.\tag{KC1}
```

Define the integral map

```math
Q_{\mathbb Z}:\bigwedge^2 C_{\mathbb Z}\longrightarrow\mathbb Z^V,
\qquad Q_{\mathbb Z}(x\wedge y)_v=\det_v(x(v),y(v)).\tag{KC2}
```

Changing an ordering changes only the corresponding row sign.
Arbitrary nonzero determinant scales over the field likewise leave
the reduced kernel unchanged, so this choice retains every affine
variation considered in Section 2.

The exterior square is precisely the lattice of integral
skew-symmetric edge matrices with conserved rows and columns, under
the map in AC5. For the reverse inclusion, extend a basis of the
direct summand to an integral basis of the entire edge lattice. A
skew matrix with columns in the cycle summand then has zero blocks
outside its tensor square, and is an alternating matrix on that
summand. Cubic conservation makes every adjacent pair-coordinate
determinant equal, up to sign, to the chosen local determinant. Hence

```math
\ker Q_{\mathbb Z}
=\{K:K^{\mathsf T}=-K,\ BK=0,
\ K_{a,b}=0\text{ for adjacent edge pairs}\}.\tag{KC3}
```

The same identification holds over the field of order five. The
diagonal vanishes automatically in both coefficient systems.

## 4. A literal nonplanar subdivision proves the reduction at five

We prove the stronger integral image assertion

```math
2\mathbb Z^V\subseteq\mathop{\rm im}Q_{\mathbb Z}.\tag{KC4}
```

First G is nonplanar. In a planar cubic source Euler's identity gives
f=n/2+2 faces and 2m=3n. Facial boundary lengths are at least eleven,
which would give 3n at least 11(n/2+2), impossible. Kuratowski's
theorem supplies a subdivision of K5 or K3,3. Cubic degree excludes
the degree-four branch vertices of the former. Thus there is a
physical subdivision of K3,3.

Orient the underlying K3,3 from its three left vertices to its three
right vertices. Four integral cycle coordinates give the table

```math
\begin{pmatrix}
a&b&-a-b
\\ c&d&-c-d
\\ -a-c&-b-d&a+b+c+d
\end{pmatrix}.
```

Lift these currents along the actual subdivision paths and put zero
on every other edge of G. At an internal subdivision vertex the
restrictions all lie on one transit line, so its local determinant
vanishes. Outside the subdivision all rows vanish. At its six branch
vertices, the local forms, up to row signs, are

```math
\begin{gathered}
a\wedge b,\qquad c\wedge d,
\qquad a\wedge b+a\wedge d-b\wedge c+c\wedge d,
\\ a\wedge c,\qquad b\wedge d,
\qquad a\wedge c+a\wedge d+b\wedge c+b\wedge d.
\end{gathered}
```

The first, second, fourth and fifth are four coordinate forms.
Subtracting them from the other two leaves the sum and difference
of the remaining two coordinates. The six-by-six integral matrix
has determinant plus or minus two. Its image contains twice every
coordinate unit at these six vertices, with every other vertex
coordinate zero.

For any physical edge uv, the theta from Section 1 gives an integral
unit-cycle wedge whose local values are each plus or minus one at
u,v and zero elsewhere. Once twice the unit at u belongs to the
image, twice this theta vector supplies twice the unit at v.
Connectedness propagates the subdivision calculation to all vertices,
proving KC4.

Let a reduced bivector lie in the kernel over the field of order
five, and choose an integral lift z. Its image is 5y for integral y.
KC4 provides an integral bivector with image 2y. The following exact
calculation corrects the lift without changing its reduction:

```math
\begin{gathered}
Q_{\mathbb Z}z=5y,\qquad Q_{\mathbb Z}w_2=2y,
\\ w=z-2w_2,\qquad Q_{\mathbb Z}w=y,
\\ z_0=z-5w,\qquad Q_{\mathbb Z}z_0=0,\qquad z_0\equiv z\pmod5.
\end{gathered}\tag{KC5}
```

Thus the integral kernel surjects onto the reduced kernel. An
arbitrary integral kernel need not commute with coefficient reduction;
the factor-two image calculation proves the assertion needed here.
It also makes Q onto over the field of order five. In this stronger
source the possible relation of Section 1 is absent, and

```math
\dim\ker Q=\binom{m-n+1}{2}-n=\frac{n(n-6)}8.
```

## 5. The original graph satisfies the exact separation hypothesis

Use the definitions of van der Holst, Norine and Thomas in
[On 2-cycles of graphs, arXiv:1711.04232v5, December 5, 2022](https://arxiv.org/pdf/1711.04232v5),
Sections 1 and 3. A separation partitions the edge set between two
subgraphs whose union is G; its order is their number of common
vertices. An arc of a Kuratowski subdivision joins branch vertices
and has degree-two internal vertices. A separation of order at most
three divides two such subdivisions when one side meets at most
three arcs of one subdivision and the other side meets at most three
arcs of the other, allowing the two subdivisions to be interchanged.
Kuratowski-connectivity excludes such a dividing separation.

Every separation of order at most three in the actual G has a forest
side. Write S for the common vertices and X,Y for the respective
exclusive vertex sets. No edge joins X to Y, and

```math
|\delta_G(X)|+|\delta_G(Y)|\le3|S|\le9.
```

If both induced exclusive shores contained cycles, cyclic six
connectivity would make both cuts at least six, a contradiction.
Suppose G[X] is a forest. When X is nonempty, cubic degree counting
gives

```math
|\delta_G(X)|=|X|+2\mathop{\rm comp}(G[X]),\qquad |X|\le7.
```

That side has at most ten vertices including S, and is a forest by
girth eleven. If X is empty it has at most three vertices, with the
same conclusion. The argument is symmetric for Y.

Let the first side be this forest. If the second side met at most
three arcs of any Kuratowski subdivision, remove the corresponding
at most three edges of its underlying K5 or K3,3. Their cycle ranks
are six and four, respectively, so a cycle remains. Its untouched
arcs all lie in the forest side, a contradiction. Thus this separation
cannot divide two Kuratowski subdivisions. This proves the precise
Kuratowski-connectivity required by the primary theorem.

## 6. Every permitted variation comes from disjoint physical cycles

Theorem 1.5 of the cited v5 paper states that integral skew 2-cycles
on a Kuratowski-connected graph are generated by skew cycle-pair
2-cycles. The paper explicitly uses *disjoint* to mean vertex-disjoint.
Its 2-cycles vanish on adjacent edge pairs and are circulations in
either edge coordinate. Thus KC3 identifies its integral skew space
with the exact kernel used here.

Section 5 verifies the graph hypothesis. KC5 lifts every reduced
kernel element to that integral space. Apply the published theorem
to the lift and reduce the resulting integer combination. This gives

```math
\ker Q=\mathop{\rm span}_{\mathbb F_5}
\{\chi_C\wedge\chi_D:C,D\text{ are vertex-disjoint physical cycles}\}.
\tag{KC6}
```

Here each cycle is oriented and its unit circulation uses the fixed
global edge coordinates. No symmetric Kuratowski generator is inserted
in the skew space, and no finite-field lifting claim is implicit.

Fix a local target vector kappa and one alternating completion K0.
All alternating completions with the same local values are exactly

```math
K=K_0+\sum_i t_i
(\chi_{C_i}\chi_{D_i}^{\mathsf T}-\chi_{D_i}\chi_{C_i}^{\mathsf T}),
\qquad t_i\in\mathbb F_5.\tag{KC7}
```

Each pair consists of vertex-disjoint cycles; different pairs may
overlap arbitrarily. Each summand preserves conservation and every
adjacent-edge entry, and changes only cross entries between its two
physical cycles. The remaining condition is the simultaneous system

```math
K_0(a,b)+\sum_i t_i
[\chi_{C_i}(a)\chi_{D_i}(b)-\chi_{D_i}(a)\chi_{C_i}(b)]\ne0
\qquad(a\ne b).\tag{KC8}
```

These summands generate an affine variation space. They are not
independently legal moves preserving every previously nonzero entry.
Generation proves neither feasibility of KC8 nor a sequence of
individual zero-avoiding changes. Even a completed nonzero skew
family would require a further physical argument to give the desired
original-graph return or finite-core bound.

## Written-proof review and remaining scope

The author, coordinating reviewer and independent three-flow reviewer
each read the entire AC1–AC7 proof at SHA-256
`d2f8eaf2e51d3de88369aee271bcb4727fa167027ac47941c284949dae4e8a2e`
and passed. Their reviews checked the actual theta paths, local
relation and image arguments, the exterior-square matrix and the
endpoint-prescribed family, keeping A and K distinct.

All three also read the complete KC1–KC8 continuation at SHA-256
`21ad811f2cd92f2639a49cb0ccd8e2ea766197cd9b0ff909c1bb6dfae1f9e2bc`
and passed. They checked the six integral subdivision forms, image
index, explicit reduction at five, every separation bound and the
affine generator conclusion. Each actually read the primary v5
definitions and Theorem 1.5. The author and three-flow reviewer also
read the concluding Section 14 skew statements. These are precise
source-statement and applicability reviews, not independent audits
of the entire external 28-page proof. The published generator theorem
is used with its original attribution.

This integration retains both complete arguments with mathematical
typesetting and durable links. The author read the entire saved proof
and README navigation diff and checked the local targets and scoped
Markdown. The coordinating and three-flow reviewers each read the entire
saved proof and README diff and passed. The three-flow reviewer also
verified both physical hashes and all four local proof targets. The
coordinating review requested the lead's explicit qualification that
the variations are alternating; that wording is now present in both
the proof and navigation. No numerical experiment or Lean formalization
is claimed. Simultaneous disjoint-entry nonvanishing, its physical
flow consequence and an original-order bound remain open.
