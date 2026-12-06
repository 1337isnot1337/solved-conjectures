# Global middle reversal and whole-star rank obstructions

**Reviewed partial research, December 1, 2026.** At the middle-first
minimum, a binary modulo-three reversal using even one complete
triple terminal strictly shrinks the middle. This holds on the entire
middle with all seven owners, without a monochromatic-core or rooted
support premise. A spanning-forest argument gives an exact boundary,
owner and cycle-rank inequality; certified larger edge pools strengthen it.

The full negative family and every physical port are retained. The
complementary path formulation treats majority owners as fixed sources
and minority owners as fixed sinks. No sufficiently dense nonzero pool,
whole-triple selection or original graph-order bound is proved.

## 1. The full physical boundary and arbitrary binary reversals

Use the [original conditional seven-owner source](SEVEN-OWNER-BOUNDARY-RESPONSE.md#1-exact-source-data),
its absent $`\beta_M`$ and the [full weak class and middle-first minimum](MIDDLE-FIRST-RETAINED-TRANSFER.md#1-the-same-finite-weak-class-with-a-different-primary-objective).
The [upstream source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain. Put $`S=A,U=V\setminus A`$ and choose A at the lexicographic minimum
$`(|Z|,\Psi)`$. Its old negative-family extremes are R,W,C,Z. Choose any
$`p\in R,q\in C`$ and an actual D with $`d_D=d_A+\mathbf1_p-\mathbf1_q`$,
using the [TI2 prescribed-error argument](TIGHT-MIDDLE-ISLAND-REVERSAL.md#1-the-same-minimum-class-and-the-exact-boundary-hypothesis). R is p-reachable,
C is q-ancestral, and both induced paths stay in their respective cores.
Every negative shore is D-closed, contains p and avoids q.

Let X be any nonempty subset of Z whose entire physical boundary lies
in R union C. Owners in X are allowed. In particular $`X=Z`$ is allowed
whenever Z is nonempty. For each touched terminal v put $`t_v=e(v,X)`$.
The unchanged extremal inequalities give $`1\le t_v\le3`$. R terminals are
unselected; C terminals are selected. Their old boundary directions
are $`X\to R`$ and $`C\to X`$. A triple terminal $`t_v=3`$ has no other exterior core
incidence, avoids M on the R side and avoids N on the C side.

Call $`t_v=1`$ or $`2`$ mandatory and $`t_v=3`$ triple. A whole-star reversal must
leave every mandatory incidence untouched and must use either all
three or none of each triple terminal's edges. All edges remain actual
$`\Gamma`$ edges. Distinct ports at the same X vertex retain their physical
multiplicity. No induced-core monochromaticity is assumed. (AR1)

Choose any set F of internal physical edges of $`\Gamma[X]`$, keeping their
old D directions. It is a permitted pool, not a graph deletion. Give
an arc $`x\to y`$ its column $`e_x-e_y\in\mathbf F_3^X`$. A triple terminal v has column

```math
b_v=\begin{cases}
\displaystyle\sum_{vx\in E(\{v\},X)}e_x,&v\in R,
\\ \displaystyle-\sum_{vx\in E(\{v\},X)}e_x,&v\in C.
\end{cases}\tag{AR2}
```

These are the X divergences of its three actual boundary edges. Each
column has total coordinate sum zero modulo three. Let J consist of any
binary subset of F together with any binary subset of the triple
stars. Then its column sum vanishes exactly when the integer physical
divergence $`\mathop{\rm div}_J(x)`$ is divisible by three at every x in X.

At X no error occurs. The complete old (out,in) table is

```math
\begin{array}{c|ccc}
&\text{ordinary}&M\text{ owner}&N\text{ owner}\\\hline
S&(4,1)&(4,0)&(3,1)
\\ U&(1,4)&(1,3)&(0,4)
\end{array}
```

Thus divisibility by three forces $`\mathop{\rm div}_J\in\{0,3\}`$ at S and $`\{0,-3\}`$ at U.
There are no omitted degree-four cases. A used R star has divergence
-3 at its terminal; a used C star has divergence $`+3`$ there, even when
that terminal is p or q. Reverse all J edges and select the vertices
with divergence $`-3`$, deselect those with divergence $`+3`$. All other colors
are unchanged. If $`A_1`$ and $`D_1`$ are the resulting partition and orientation,
integer divergence summation proves equal numbers of selections and
deselections, and

```math
|A_1|=|A|,\qquad d_{D_1}=d_{A_1}+\mathbf1_p-\mathbf1_q.\tag{AR3}
```

Indeed reversing J changes outdegree by $`-\mathop{\rm div}_J`$. Owner corrections
and both original unit errors remain literal. Hence $`A_1`$ is weak. A
$`D_1`$ path $`p\to q`$ would repair the errors and realize missing $`\beta_M`$, so
there is no such path. No rootedness of J has been assumed.

## 2. The entire new negative family

Let $`\mathcal B_0`$ be the old negative shores disjoint from X. Its intersection
is R and its union W minus X: both R and W minus X are old closed
shores. Every old negative splits uniquely as

```math
\mathcal B(A)=\{B\cup T:B\in\mathcal B_0,\ T\subseteq X,\ \mathop{\rm out}_{D[X]}(T)=0\}.\tag{AR4}
```

The full-boundary hypothesis is essential here. Only R or C can touch
X from outside; R is included and C excluded in every old negative.
For $`X=Z`$ one has $`\mathcal B_0=\{R\}`$, with no leftover middle factor.

Let P,Q be the used triple terminals in R,C. Set $`H=D_1[X]`$, let $`X_P`$
and $`X_Q`$ be their actual endpoint sets in X, and put

```math
L=\mathop{\rm reach}_H(X_P),\qquad J_0=\mathop{\rm anc}_H(X_Q).\tag{AR5}
```

All induced R and C orientations are unchanged. Consequently every
new negative contains old R and avoids old C. Its outside part lies
in $`\mathcal B_0`$. Used P edges impose $`X_P`$ inclusion, used Q edges impose $`X_Q`$
exclusion, and untouched ports impose neither additional condition.
It follows that the complete family is

```math
\mathcal B(A_1)=\{B\cup T:B\in\mathcal B_0,\ T\subseteq X,\ \mathop{\rm out}_H(T)=0,\ X_P\subseteq T,\ T\cap X_Q=\varnothing\}.
```

L and $`J_0`$ are disjoint, for an intersection would give a $`p\to q`$ repair.
The minimal permitted T is L and maximal permitted T is X minus $`J_0`$.
Therefore

```math
R_1=R\cup L,\quad C_1=C\cup J_0,\quad W_1=W\setminus J_0,\quad Z_1=Z\setminus(L\cup J_0).\tag{AR6}
```

If even one triple star was used, one seed set is nonempty and $`|Z_1|`$
is strictly smaller. This contradicts the primary objective.

**Global binary response (AR7).** For every permitted internal pool F, every
binary null subset of the columns AR2 has all triple-star bits zero.
This holds with all owners, and for the entire middle.

When no star is used, AR6 gives the same R,C,Z. Such a null subset
can still have both selected +3 and unselected -3 vertices. It can
therefore change A inside X. It is not necessarily an integer
Eulerian support. A determinant counting directed-cycle unions is
not the general star-free coefficient. No strict $`\Psi`$ improvement
of such a support is inferred.

## 3. The complementary path formulation with all owners

The full-X flip imposes an additional restriction on the reversal.
Let $`z_v=1`$ mean retain all three edges at a triple terminal, and $`z_v=0`$
mean reverse them. All mandatory edges are retained. Define the literal retained counts $`c_z(x)`$ from C and $`r_z(x)`$
toward R by summing every retained physical incidence at x. Put
$`M_T=|M\cap T|,\ N_T=|N\cap T|`$ and

```math
\lambda_X(T)=\rho_A(T)-e(T,R)=\mathop{\rm out}_{D[X]}(T)\ge0.
```

A retained physical K supports the full-X flip precisely when

```math
\mathop{\rm div}_K(x)=\mathbf1_M(x)-\mathbf1_N(x)\quad(x\in X).\tag{AR8}
```

Full reversal changes the outdegree to $`\deg(x)-d_A(x)`$. Restoring K
adds $`\mathop{\rm div}_K(x)`$. The flipped demand is $`5-2\mathbf1_N(x)-d_A(x)`$, so AR8 is
exact at ordinary and both owner types.

Integral max-flow gives the exact criterion

```math
\begin{gathered}
c_z(X)+M_X=r_z(X)+N_X,
\\ c_z(T)+M_T-r_z(T)-N_T\le\lambda_X(T)\quad(T\subseteq X).
\end{gathered}\tag{AR9}
```

Use internal D arcs of capacity one, source capacities $`c_z(x)+\mathbf1_M(x)`$,
and sink capacities $`r_z(x)+\mathbf1_N(x)`$. Every literal retained boundary
edge is reinserted. Put $`C_{\rm tot}=c_z(X)+M_X=r_z(X)+N_X`$.
The cut with source side $`\{s\}\cup T`$ has capacity

```math
c_z(X\setminus T)+M_{X\setminus T}
+\lambda_X(T)+r_z(T)+N_T.
```

This is at least $`C_{\rm tot}`$ precisely when AR9 holds.
Integral max-flow saturates every source and sink arc and uses each
internal physical edge zero or one times. The reinserted boundary
edges then give exactly AR8. Conversely summing AR8 over T gives
AR9. This includes zero total flow and coincident physical ports.

The physical profiles force K to be one-in/one-out or unused at an
ordinary vertex, exactly one-out/zero-in at every M owner, and exactly
one-in/zero-out at every N owner. For example an unselected M has
only one old outgoing edge, whereas a selected M has no old incoming
edge; both enforce the asserted pure-source profile. The N cases are
dual. Thus removing internal cycles leaves vertex-disjoint paths
inside X, starting at retained C ports or the distinct M owners and
ending at retained R ports or the distinct N owners. There are at
most seven extra fixed owner endpoints. A direct owner-to-owner edge
is allowed; owners are never interior relays. Shared core terminals
are allowed, shared internal vertices are not.

Write $`b_C=e(X,C),\ b_R=e(X,R)`$. Exact degree summation gives

```math
b_C-b_R=3(|U\cap X|-|S\cap X|)-M_X+N_X.
```

AR9 and the omitted triple counts give $`|U\cap X|-|S\cap X|=|Q|-|P|`$. The full-X flip therefore has the same cardinality and
errors. Its family is exactly AR6, so a feasible choice omitting a
triple contradicts the minimum. This extends the owner-free retained-path criterion. It still does not assert such a choice exists.

## 4. A whole-star inequality from a literal spanning forest

Let $`n_X=|X|`$ and let c be the number of connected components of
$`\Gamma[X]`$. Take a physical spanning forest F, oriented as in D, so
$`|F|=n_X-c`$. Let t be the number of triple terminals. On quotienting
$`\mathbf F_3^X`$ by the internal forest incidence span, record each star's total
signed port count in each of the c components, modulo three. Let $`r_c`$ be
the rank of these actual c-coordinate columns. Repeated incidences
are counted; a star can touch several components. Their total sum is
zero, so $`r_c\le c-1`$. The full column span W has dimension

```math
r=n_X-c+r_c.\tag{AR10}
```

Here is the complete algebraic forcing step. In $`\mathbf F_3[W]`$ let I be the
augmentation ideal. A basis identifies the algebra with
$`\mathbf F_3[u_1,\ldots,u_r]/(u_1^3,\ldots,u_r^3)`$, so $`I^{2r+1}=0`$. Every factor
$`1-X^a`$ is in I. If $`|F|+t>2r`$, their product over all columns vanishes.
Its identity coefficient is the signed sum of all binary null
subsets. If no star were used, forest incidence independence forces
the empty subset, contributing one. By AR7 all null subsets must be
star-free, so the identity coefficient would be one, a contradiction.
Hence at the actual minimum

```math
t\le n_X-c+2r_c.\tag{AR11}
```

This uses actual support rank, not the rank of a moment or of a
compressed graph. It also handles a zero actual $`\mathbf F_3^X`$ star column: its singleton is
already a forbidden null subset. A zero component-quotient column
alone is not such a singleton witness. No graph is replaced.

Let $`h=e(X)-n_X+c`$ be the total internal cycle rank, $`o=M_X+N_X`$, and let
$`b_{\rm low}`$ be the number of mandatory physical boundary incidences (one
or two for each nontriple terminal). The exact degree ledger is

```math
3t+b_{\rm low}=5n_X-o-2e(X)=3n_X+2c-2h-o.
```

Consequently AR11 gives the global interface inequality

```math
b_{\rm low}+o+2h\ge5c-6r_c.\tag{AR12}
```

For a connected island $`r_c=0`$, so $`b_{\rm low}+o+2h\ge5`$. In particular an
owner-free connected tree with at most four mandatory incidences,
or an owner-free unicyclic island with at most two, is excluded at
this minimum regardless of its size or the orientation of any
individual retained transfer. These are consequences of the single
rank inequality, not separately assumed path-extension theorems.

The argument does not bound $`n_X`$: long trees with sufficient mandatory
boundary, large cycle rank, and component-coupling rank all remain.
For $`X=Z`$ it is one literal global certificate, retaining every boundary
port and all seven owners. It supplies no bound on the number of
mandatory terminals, and no general binary rounding theorem.

## 5. The exact signed coefficient and its forcing consequence

Keep X, its c connected components, its t triple terminals, and the
actual component-star rank $`r_c`$ of AR. Choose any spanning connected
pool F within every component of $`\Gamma[X]`$. Thus its incidence span
has dimension $`n_X-c`$. Write $`a_e=e_{\rm tail}-e_{\rm head}`$ over $`\mathbf F_3`$ and

```math
P_F=\prod_{e\in F}(1-X^{a_e})\in\mathbf F_3[W],\qquad
S_F=[X^0]P_F,\qquad
W=\langle a_e:e\in F\rangle+\langle b_v:v\text{ triple}\rangle.\tag{NP1}
```

The coefficient $`S_F`$ is the signed count modulo three of binary null
subsets of F. In a general pool these include mixed +3/-3 vertex
divergences. They need not be directed Eulerian subgraphs.

If $`S_F`$ is nonzero, AR7 and the expansion of
$`P_F\prod_v(1-X^{b_v})`$ show that its identity coefficient is exactly
$`S_F`$: a term involving even one star would be a forbidden binary null
subset. The augmentation nilpotence proof of AR therefore gives

```math
|F|+t\le2(n_X-c+r_c).\tag{NP2}
```

No sign or count of an excluded star term is needed. The columns of
all unchanged physical edges and the actual component rank are kept.
Writing $`h_F=|F|-n_X+c`$ and using the full induced graph cycle rank
$`h=e(X)-n_X+c`$, owner count o and mandatory incidence count $`b_{\rm low}`$ gives

```math
t+h_F\le n_X-c+2r_c,\qquad b_{\rm low}+o+2h-3h_F\ge5c-6r_c.\tag{NP3}
```

The cycle credit uses $`h_F`$ of the actual certified pool; h remains the
cycle rank of the full induced graph. Omitted edges were not deleted
from $`\Gamma`$, from its degree ledger, or from the physical return.

## 6. A complete nonzero-pool construction on a cactus

Suppose F is a physical spanning cactus: each block is an edge or a
simple cycle, so each edge belongs to at most one cycle. Orient it
as in D. Assume no cycle of F is both directed and odd.

The incidence kernel over $`\mathbf F_3`$ has the signed fundamental cycle vectors
as a basis, one for each cactus cycle; their edge supports are disjoint.
For completeness, a spanning forest is obtained by omitting one edge
from each cycle. Each omitted edge is in exactly its own cycle, so
the standard fundamental-cycle elimination proves both spanning and
independence. Bridges have coefficient zero in every kernel vector.

A binary kernel vector on an individual cycle is nonzero only if the
cycle is directed in D. Indeed its coordinates equal one scalar times
the signed cyclic traversal vector. If both +1 and -1 traversal signs
occur, neither nonzero scalar in $`\mathbf F_3`$ makes all those entries lie in
$`\{0,1\}`$. If all signs agree, there is precisely one nonzero binary
choice, using every edge of the cycle. Edge-disjoint supports make
these choices independent. Thus

```math
S_F=\prod_{\substack{C\subseteq F\\C\text{ directed cycle}}}(1+(-1)^{|C|})=2^{d_{\rm even}}\ne0\quad\text{in }\mathbf F_3.\tag{NP4}
```

Actual old vertex profiles also prohibit two directed cycles sharing
a vertex: that would require two used incoming and two used outgoing
edges where $`\min(\deg_D^-,\deg_D^+)\le1`$. This physical guard
is consistent with the cycle-space calculation; no fictitious shared
path routing is introduced.

Starting with any spanning physical cactus, omit one edge from each
of its directed odd cycles. The pool remains spanning and connected
on each old component, and satisfies NP4. If the initial cactus has
$`h_c`$ cycles and $`d_{\rm odd}`$ directed odd cycles, it certifies
$`h_F=h_c-d_{\rm odd}`$ in NP3. In particular, if $`\Gamma[X]`$ itself is a cactus,

```math
b_{\rm low}+o-h+3d_{\rm odd}\ge5c-6r_c.\tag{NP5}
```

All lengths and port orders are retained. This can strengthen AR12
but does not force a cactus spanning a large fraction of all cycles,
and supplies no graph-order bound.

## 7. Why changing the internal orientation alone does not fix zero

For any edge column a,

```math
1-X^{-a}=-X^{-a}(1-X^a).
```

If D' reverses a subset J of the same pool F, then exactly

```math
P_{F,D'}=(-1)^{|J|}X^{-\sum_{e\in J}a_e}P_{F,D}.\tag{NP6}
```

Whenever J has zero $`\mathbf F_3`$ divergence, the monomial is one. Thus $`S_F`$ changes
only by a sign. In particular its vanishing is invariant under every
source-preserving reorientation supported in F, including internal
A-changing moves with mixed +3/-3 vertices.

For $`F=E(X)`$, any two admissible internal orientations with the same
literal boundary directions and original modulo-three demands differ in such
a subset. This includes changing A inside X while the outside response
stays fixed: every allowed demand differs by a multiple of three. Therefore
choosing a better $`\Psi`$ minimizer within this fixed boundary response
cannot turn its zero $`S_F`$ into a nonzero $`S_F`$. Changing the pool, boundary
response, or coefficient construction is a separate mathematical step.

## 8. The top coefficient and the exact unresolved target

For connected X put $`r=n_X-1`$. Suppose F is a spanning physical pool
with $`|F|=2r`$. In the truncated augmentation algebra
$`\mathbf F_3[u_1,\ldots,u_r]/(u_i^3)`$, every term of degree greater than $`2r`$ vanishes.
For each factor only its linear part contributes to the degree $`2r`$
product. Choose a root vertex and the basis $`e_v-e_{v_0}`$ for $`v\ne v_0`$;
set $`u_{v_0}=0`$. Up to the irrelevant overall sign, $`P_F`$ is

```math
\alpha_F=\left[\prod_{v\ne v_0}u_v^2\right]\prod_{xy\in F}(u_x-u_y),\qquad
P_F=\pm\alpha_F\prod_{v\ne v_0}u_v^2,\qquad u_{v_0}=0.\tag{NP7}
```

The identity coefficient of the last product is one, because
$`u_v^2=(X^{e_v-e_{v_0}}-1)^2`$ has constant coefficient one. Hence $`S_F`$
is precisely the displayed graph-polynomial coefficient modulo three,
up to sign. It is independent of edge orientation up to sign.
If nonzero, NP2 forbids even one triple terminal.

A direct finite-field formula for this coefficient is
$`(-1)^r`$ times the sum of that graph polynomial over all assignments
$`u_v`$ in $`\mathbf F_3`$, $`u_{v_0}=0`$. Indeed $`\sum_{a\in\mathbf F_3}a^k`$ is zero unless k is positive
and even, when it is minus one; at total degree $`2r`$ this leaves exactly exponent two
at every variable. Thus only proper three-colorings contribute, with their
actual signed edge-product weights. Nonzero rational/integer
Alon–Tarsi coefficients need not survive reduction modulo three.

These observations do not assert existence of a spanning 2r-edge
pool with nonzero coefficient in the actual middle. The physical
source, not degree alone, must supply that missing existence step.

## Written-proof review and remaining scope

The author wrote and read the complete AR1–AR12 proof. The coordinating
and five-flow reviewers independently read the entire draft and passed
its owner profiles, every new negative shore, exact owner-endpoint
max-flow construction, forest independence and physical degree ledger.
The five-flow reviewer checked it against the just-reviewed MF/WP
interface. The coordinating review used the current MF/TI interface;
it did not claim a fresh full reread of every older UB dependency.
The sole subsequent precision distinguishes a zero actual star column
from a zero component-quotient column. The held AR draft has SHA-256
`9a04a182b46e48cbf38153bdfffcd0058e9f546d9adf0b745c41a2b6be91ce24`.

The author, coordinating reviewer and five-flow reviewer each read
and passed the complete NP1–NP7 continuation at SHA-256
`562ef2bac0b935b44aa8272525283cf068435dc12111618a025eecd6e38e7f38`.
The five-flow reviewer checked the whole-star coefficient, cactus
cycle-space calculation, full degree ledger, reorientation identity
and top coefficient, retaining the exact boundary-response scope.
The author, coordinating reviewer and five-flow reviewer each read the
complete saved proof and the full README navigation diff and passed them.
The final change records those completed reviews only. The mathematical
arguments are included here; no external Alon–Tarsi existence theorem, numerical experiment,
ordinary graph replacement or Lean formalization is claimed.
A sufficiently dense certified physical pool and the original-order
bound remain open.
