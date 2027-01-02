# Anchored private and complete-pair responses

**Reviewed partial research, December 1, 2026.** Fix an actual weak orientation in the conditional seven-owner source. One common exact-edge agreement maximum makes all private-witness differences binary-indecomposable while leaving that orientation and its whole negative family unchanged. The resulting binary pools have signed zero-response coefficient one on every physical restriction. A separate common maximum includes one guaranteed response sign for every vertex pair.

The complete pair endpoint matrix has rank $`n-1`$, and every private edge has two actual fillings in the original weak class. These are exact response statements; neither useful pool density, a simultaneous whole-terminal return nor an original graph-order bound is proved.

Use the [actual fully critical source](GAMMA-BOUNDARY-RIGIDITY.md#1-exact-source-measure-and-the-proper-cap-alternative), the [orientation demands](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness), the [middle-first optimization class](MIDDLE-FIRST-RETAINED-TRANSFER.md#1-the-same-finite-weak-class-with-a-different-primary-objective), and [prescribed-error capacity argument](TIGHT-MIDDLE-ISLAND-REVERSAL.md#1-the-same-minimum-class-and-the-exact-boundary-hypothesis). All [upstream H/R/P/T and retained (0,7) gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain. The actual simple graph $`\Gamma`$ has five degree-four majority owners M, two degree-four minority owners N, and degree five elsewhere; its absent boundary is $`\beta=\beta_M`$.

All vector equations are over $`\mathbb F_3`$ unless integer divergence is expressly stated. The physical incidence matrix B has tail entry $`+1`$ and head entry $`-1`$. Copying coordinates means copying actual current values without scaling. A formal comparison graph is never asserted to be critical or admissible for an original minimum.

The [pair-supported restriction continuation](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md#9-the-pair-enlarged-source-and-its-literal-sign-choices) uses a different pair family: adjacent-pair responses there are tied to private witnesses. Its full criticality conclusion is not combined silently with the independently optimized pairwise atomicity in Sections 6–8 below.

## 1. Every physical edge has an affine private witness

For each edge e=uv, put

```math
\Omega_e=\{\phi\in\mathbb F_3^E:B\phi=\beta,\ \phi(e)=0,\ \phi(a)\ne0\text{ for every }a\ne e\}.\tag{AP1}
```

This set is finite and nonempty. Indeed full boundary criticality
makes $`\Gamma/e`$ flowable for the pushed-forward boundary. Lift the
nowhere-zero quotient values to all physical edges other than e.
After separating u and v, their residuals are opposite. A unique value
on e cancels them. If this value were nonzero, it would give the missing
nowhere-zero $`\beta`$-flow on $`\Gamma`$. Hence it is zero. Simplicity ensures
that e is the only deleted internal edge of this two-vertex bag.

This is the exact private-witness consequence of the actual source.
The prescribed boundary is generally nonzero at owners. Differences
of any two such witnesses nevertheless have ZERO divergence at every
vertex, including all owners.

For a circulation $`\delta`$, call J a binary null subset if J is a subset
of supp($`\delta`$) and

```math
B(\delta\mathbf1_J)=0.\tag{AP2}
```

The coefficients are the actual $`\delta(a)`$, not arbitrary nonzero
replacement values. Call $`\delta`$ binary-indecomposable when its only
binary null subsets are empty and its full support.

If $`\delta=\phi_e-\phi_f`$ and J is binary null, copying $`\phi_f`$ into $`\phi_e`$
on J preserves $`B\phi=\beta`$; copying in the opposite direction also
preserves that affine boundary. If J contains exactly one of e,f,
one of these copies repairs the only private zero without creating
another. It would be a nowhere-zero $`\beta`$-flow. Therefore such J
cannot occur. This fact does not need an optimization.               AP3

## 2. One global exact-edge score controls every private pair

Choose one $`\phi_e`$ in $`\Omega_e`$ for every physical edge e, maximizing

```math
S(\{\phi_e\})=\sum_{e\lt f}\sum_{a\in E}\mathbf1_{\phi_e(a)=\phi_f(a)}.\tag{AP4}
```

Zero coordinates are included. This is a finite nonempty choice. It
uses exact values rather than projective row agreement, which would
not be the same objective in this affine problem.

For distinct e,f suppose $`\delta=\phi_e-\phi_f`$ has a nonempty binary null
subset J avoiding e and f. Form two SEPARATE competitors:

 (i) copy $`\phi_f`$ into $`\phi_e`$ on J, with all other witnesses fixed;
 (ii) copy $`\phi_e`$ into $`\phi_f`$ on J, with all other witnesses fixed.

Both copied witnesses retain their own unique zero, and every copied
nonzero coordinate remains nonzero. They are valid members of their
original Omega sets. At each a in J, the unordered pair of old values
is just exchanged between the two competitors. Consequently the sum
of their score changes against any third witness is zero. Their
mutual-pair agreement increases by $`|J|`$ in each competitor, because
$`\delta`$ is nonzero at every a in J. All other terms stay fixed. Thus

```math
\Delta S_{\rm i}+\Delta S_{\rm ii}=2|J|>0.\tag{AP5}
```

At a maximum each summand must be nonpositive, a contradiction.
A proper null subset containing both e and f has a nonempty null
complement avoiding both, so it is excluded as well. AP3 excludes
exactly-one subsets. Hence EVERY pair difference in the SAME family
is binary-indecomposable. This proof uses neither an ordinary flow
scaling nor a homogeneous boundary assumption.

This common maximum need not minimize the middle of any weak set.
No such objective preservation is inferred from AP4.

## 3. Anchor the family to an arbitrary fixed weak orientation

Now fix an actual weak set A and ANY prescribed-error orientation D
with p in R(A), q in C(A),

```math
d_D=d_A+\mathbf1_p-\mathbf1_q,\qquad d_A=1+3\mathbf1_A-\mathbf1_N.\tag{AP6}
```

In particular A may be the current lexicographic minimum of
$`(|Z|,\Psi)`$ from MIDDLE-FIRST-RETAINED-TRANSFER. Nothing below changes A,
p, q, D, its full negative family or either objective. The availability
of D for arbitrary p,q is the actual TI2/MF2 capacity statement.

Orient every physical edge as in D, so its old current is 1. The
actual owner degree table gives

```math
B\mathbf1_E=\beta-\mathbf1_p+\mathbf1_q.
```

Adjoin a single FORMAL edge $`e_*`$ directed q to p, whose incidence
column is $`a_*=\mathbf1_q-\mathbf1_p`$. If pq was already an edge, the formal coordinate
is still separately labelled. This graph is only an algebraic
comparison space: it is not asserted to be simple, critical or
admissible for any source minimum.

Let B_* be its incidence matrix and $`\beta_*=\beta+a_*`$. Define

```math
\phi_*=(\mathbf1_E,0),\qquad\psi_f^*=(\psi_f,1),\quad\psi_f\in\Omega_f.\tag{AP7}
```

Both have boundary $`\beta_*`$. The reference $`\phi_*`$ is kept FIXED. Each
$`\psi_f^*`$ has its only zero on physical edge f. There is no $`\beta_*`$-flow
with every coordinate nonzero AND $`e_*`$=1: deleting that coordinate
would give the forbidden nowhere-zero $`\beta`$-flow on $`\Gamma`$. We make
NO claim excluding $`\beta_*`$-flows with $`e_*`$=2.                         AP8

Choose the private witnesses first to maximize

```math
T=\sum_f\sum_{a\in E\cup\{e_*\}}\mathbf1_{\psi_f^*(a)=\phi_*(a)}.
```

Since each choice occurs in a separate summand, every $`\psi_f`$ is a
closest witness to this same fixed reference. Among all such primary
maximizers, maximize the secondary sum S of exact-edge agreements
between the distinct $`\psi_f^*`$. These are finite choices; this new
selection is among private witnesses only, not among weak sets.     AP9

## 4. All reference differences and all mutual differences are atomic

Fix f and put $`\delta_f=\psi_f^*-\phi_*`$. It is a circulation, with $`e_*`$,f
both in its support. Consider any nonempty proper binary null subset J.

If J avoids $`e_*`$,f, copy $`\phi_*`$ into $`\psi_f^*`$ on J. This preserves $`\beta_*`$,
retains $`e_*`$=1 and the unique zero f, and strictly increases T by $`|J|`$.
The physical restriction therefore remains in $`\Omega_f`$, contradicting
the primary choice.

If J contains $`e_*`$ but not f, copy $`\psi_f^*`$ into $`\phi_*`$ on J. This
repairs its zero $`e_*`$, leaves every physical coordinate nonzero and
gives $`e_*`$=1. AP8 forbids the result. It is immaterial that the
reference is fixed for optimization: this is an existence
contradiction, not an allowed competing reference.

If J contains f but not $`e_*`$, copy $`\phi_*`$ into $`\psi_f^*`$ on J. Again all
coordinates are nonzero and $`e_*`$=1, contradicting AP8. If J contains
both marked coordinates, its nonempty complement is null and avoids
both. Thus every $`\delta_f`$ is binary-indecomposable.                 AP10

Now take two distinct physical indices f,g. Their difference
$`\psi_f^*-\psi_g^*`$ has zero formal coordinate. AP3 still rules out a null
subset containing exactly one of f,g, directly on $`\Gamma`$. For a
nonempty null subset J avoiding both, use the two opposite copies
from Section 2. Each remains an allowed private-witness competitor.
At every copied coordinate their primary agreement changes with the
FIXED $`\phi_*`$ sum to zero. Each primary change is nonpositive by the
maximum of T, so BOTH are exactly zero. The two competitors are
therefore still primary maximizers. Their secondary changes sum to
 $`2|J|>0`$ by the same coordinate cancellation as AP5, impossible.
A proper subset containing both reduces to its complement.

Consequently ALL pair differences among

```math
\{\phi_*\}\cup\{\psi_f^*:f\in E\}
```

are binary-indecomposable, in one simultaneously chosen family
anchored at the exact fixed D.                                    AP11

## 5. Literal nonzero pools in the original middle orientation

For a physical edge a different from f, $`\psi_f(a)`$ is 1 or -1. Hence

```math
\delta_f(a)=\begin{cases}0,&\psi_f(a)=1,\\1,&\psi_f(a)=-1.\end{cases}
```

The two exceptional coefficients are $`\delta_f(f)`$=-1 and
 $`\delta_f(e_*)=1`$. Define the physical pool

```math
F_f=\mathop{\rm supp}(\delta_f)\setminus\{e_*,f\}\subseteq E(\Gamma)\setminus\{f\}.
```

All its coefficients are therefore exactly the original D unit
currents. Its complete endpoint equation is

```math
\sum_{a\in F_f}a_a=a_f-a_*.\tag{AP12}
```

Any nonempty binary null subset of $`F_f`$ would be a proper nonempty
binary null subset of $`\delta_f`$, contrary to AP10. Thus for EVERY
subset X of original vertices, including any middle island, the pool

```math
F_{f,X}=F_f\cap E(X)
```

has only the empty binary null subset in the actual $`\mathbb F_3^X`$ incidence
space. Extending such a vector by zero outside X verifies this
restriction assertion. In particular its exact signed zero-response is

```math
[1]\prod_{a\in F_{f,X}}(1-X^{a_a})=1\quad\text{in }\mathbb F_3.\tag{AP13}
```

Every physical edge not selected for the pool remains unused but
present in $`\Gamma`$. No boundary incidence is suppressed. The formal
comparison edge and the physical private edge f are NEVER used as
edges of this pool.

The nonvanishing is source-specific and holds at the unchanged
middle-first D. It is stronger than mere acyclicity; undirected
cycles or overlapping cycles may remain. Any actual pool rank or
whole-terminal-column rank must still be computed from its literal
incidence columns before applying the saved AR/NP forcing criterion.
There is no lower bound here for $`|F_{f,X}|`$, its spanning coverage,
or its excess over twice that total rank.

For clarity, the graph supporting $`\delta_f`$ is connected and bridgeless:
a support component is a binary null subset, and a bridge with
nonzero circulation value contradicts divergence summation on one
side. It contains $`e_*`$ and f. Removing $`e_*`$ leaves a connected physical
support, and then removing f leaves at most two components when all
its support vertices, including isolated ones, are retained. This
connectivity concerns $`F_f`$ on its OWN support, not the restriction
$`F_{f,X}`$; that restriction may have arbitrarily many components.

Orient nonzero $`\delta_f`$ values as unit currents. If its support has a
directed cycle, that cycle is a binary null subset and hence is its
whole support. Otherwise the support orientation is a DAG. The DAG
alternative can still contain source/sink divergences +3/-3 and
arbitrarily many vertices. Connected cubic bipartite graphs oriented
from one part to the other already give arbitrarily large binary-
indecomposable circulations: a selected nonempty null subset must
use all three edges at each touched vertex, and connectedness forces
all edges. Indecomposability alone is therefore not a finite-core
bound; the common witnesses, the actual boundary and useful pool
density remain essential in any further forcing argument.

## 6. Every pair has an actual nonzero error response

Keep the same fixed weak set A, actual D and poles as in AP6. Orient all physical edges as D, put $`a_f=B e_f`$ and $`a_*=e_q-e_p`$, so $`B\mathbf1=\beta+a_*`$.

For an unordered NONADJACENT pair {u,v}, identify u and v. Full boundary
criticality supplies a nowhere-zero quotient flow. All original physical
edges remain separately labelled, including any parallel edges created
by the identification. Lifting their values gives a physical assignment
$`\eta`$ with no zero and boundary $`\beta+t(e_u-e_v)`$ for some t in $`\mathbb F_3`$. Residuals
sum to zero because the quotient boundary is the pushed-forward $`\beta`$.
The value t cannot be zero, since $`\beta`$ is absent. Choose either actual
response so obtained and an oriented formal pair h with incidence $`a_h`$
such that

```math
B\eta=\beta-a_h.\tag{CP1}
```

Only ONE sign is guaranteed by this contraction argument. Let $`\Omega_h`$
be the nonempty finite set of all nowhere-zero physical assignments
with precisely this boundary. It is not assumed to contain responses
of the opposite sign.

For a PHYSICAL edge f=u v, the AP private witness $`\psi_f`$ with $`\beta`$
boundary and unique zero f gives both signs: filling f with either
nonzero value changes its boundary to $`\beta+a_f`$ or $`\beta-a_f`$. Therefore,
if desired, CP1 may include both oriented pair labels for each physical
edge. Different labels remain separate even if their endpoints coincide
with other labels or with the reference formal edge.

In particular the set of included pair labels can cover every unordered
vertex pair, with at least one orientation per pair. Nothing below needs
one common contraction or a simultaneous choice of quotient flows.     CP2

## 7. One common extremum for all pair and private-edge responses

Adjoin the reference coordinate $`e_*`$ of incidence $`a_*`$, and one separately
labelled formal coordinate for every chosen pair h. The common boundary
in this comparison space is $`\beta_*=\beta+a_*`$. Define three kinds of rows:

```math
\begin{aligned}\text{reference: }&\phi_*=(\mathbf1_E;\ 0\text{ on all formal coordinates}),\\\text{private }f:\quad&\xi_f=(\psi_f;\ e_*=1,\ 0\text{ on all pair coordinates}),\\\text{pair }h:\quad&\xi_h=(\eta_h;\ e_*=1,\ h=1,\ 0\text{ on other pair coordinates}).\end{aligned}
```

Here $`\psi_f`$ belongs to AP's $`\Omega_f`$ and $`\eta_h`$ belongs to $`\Omega_h`$. Every
row has boundary $`\beta_*`$. The common source prohibition is EXACTLY:

```math
\text{No row with all physical coordinates nonzero, }e_*=1,\text{ and all pair coordinates zero has boundary }\beta_*.\tag{CP3}
```

Indeed its physical restriction would be a nowhere-zero $`\beta`$-flow.
No prohibition is assumed for another formal-coordinate pattern.

Keep $`\phi_*`$ fixed. First maximize total exact-coordinate agreement of
all other rows with $`\phi_*`$. Each row's formal pattern is fixed, so this
chooses a closest physical response independently in its actual source
class. Among primary maxima maximize the total exact-coordinate
agreement over unordered pairs of the other rows. These are finite
choices. Neither A nor D nor its complete negative family or objective
is changed.                                                     CP4

Every difference of distinct rows has two distinguished coordinates:

```math
\begin{array}{c|c}\text{row types}&\text{distinguished coordinates}\\\hline\text{reference/private}&e_*,f\\\text{reference/pair}&e_*,h\\\text{private/private}&f,g\\\text{private/pair}&f,h\\\text{pair/pair}&h,k\end{array}
```

The difference is nonzero at both distinguished coordinates. Apart
from these, every differing coordinate is physical and both values
are nonzero. In particular an unmentioned formal zero is never copied
as a physical value.

Each difference is a circulation. Let J be a binary null subset of its
ACTUAL nonzero coefficients. A subset containing exactly one of its two
distinguished coordinates is impossible by CP3. For completeness:

* Reference/pair: if J contains $`e_*`$ alone, copy the pair row into the
  reference on J; if it contains h alone, copy the reference into the
  pair row. Either gives the forbidden CP3 pattern.
* Private/pair: if J contains f alone, copy the pair row into the
  private row; if it contains h alone, copy the private row into the
  pair row. Again all physical coordinates become nonzero and all
  pair coordinates are zero, with $`e_*`$=1.
* Pair/pair: if J contains h alone, copy row k into row h; if it contains
  k alone, copy row h into row k. The sole active pair coordinate is
  removed without introducing the other.
* Reference/private and private/private are exactly AP3/AP10; the
  repairing copy leaves $`e_*`$=1 and every pair coordinate zero.

If J is nonempty and avoids both distinguished coordinates, copying
reference values into a nonreference row strictly improves its primary
agreement when one row is the reference. For two nonreference rows,
the TWO SEPARATE opposite copies preserve each original source class.
Their primary agreement changes sum to zero coordinatewise, and each
is nonpositive at a maximum; hence each is zero. Both remain primary
maximizers. Their secondary changes against every third row cancel,
whereas their mutual agreement increases by $`|J|`$ in each competitor.
The total secondary gain $`2|J|`$ is impossible. A proper null subset
containing both marks has a nonempty null complement avoiding both.
Consequently ALL row differences in this common family are binary-
indecomposable, including across the different pair response classes. CP5

## 8. Actual pools and the larger endpoint matrix

For a pair row $`\eta_h`$, let $`x_h`$ be the binary indicator of physical
coordinates at which $`\eta_h`$ differs from the D current one. Its physical
current is $`1+x_h`$ over $`\mathbb F_3`$. CP1 gives

```math
Bx_h=-a_*-a_h.\tag{CP6}
```

The difference $`\xi_h-\phi_*`$ has precisely these physical coefficients one
and formal coefficients one at $`e_*`$ and h. Therefore any nonempty binary
null subset of its physical pool would contradict CP5. Every physical
restriction $`F_h\cap E(X)`$ remains binary-null-free in $`\mathbb F_3^X`$, by
extension by zero outside X, and its signed zero-response coefficient
is exactly one. All unused physical edges and all boundary ports remain.
No formal edge is inserted into such a pool.

Writing C for the matrix of chosen pair incidence columns, and $`X_{\rm pair}`$
for the physical binary pool columns, the exact common relation is

```math
BX_{\rm pair}=-a_*\mathbf1^{\mathsf T}-C.\tag{CP7}
```

This accompanies AP's $`B(I-X_{\rm private})=a_*\mathbf1^{\mathsf T}`$; it is not a claim that
pool unions are null-free. Pair restrictions may lose connectivity
and rank, just as the AP edge-private restrictions may.

If the pair labels cover every unordered pair and $`|V|\ge4`$, the endpoint
columns on the right of CP7 span the whole sum-zero vertex space. To
see this, a functional annihilating all $`a_*+a_h`$ has the same value
$`c=-\ell(a_*)`$ on every included $`a_h`$. If c=0, all vertex values of $`\ell`$
are equal. If $`c\ne0`$, no two vertex values may be equal, since every
pair occurs, impossible for at least four vertices over $`\mathbb F_3`$. Thus the
only annihilating functionals are constants. This proves rank $`n-1`$
for the endpoint matrix, NOT a useful lower bound for any single
pool's edge count or an upper bound for a combined terminal rank.    CP8

## 9. Each private edge produces two actual weak sets

There is also an exact interface from AP's private rows back to the
same full weak class, without transferring the private-row objective.
Orient the nonzero values of a private $`\psi_f`$ as unit currents on
$`\Gamma-f`$, and let f have endpoints u,v. An ordinary or M endpoint
has outdegree two in this private orientation; an N endpoint has
outdegree one. This follows respectively from degree four and boundary zero,
degree three and boundary $`1`$, and degree three and boundary $`-1`$.

Fill f in the direction u to v. At u the new outdegree is three for an
ordinary/M vertex and two for an N vertex. This is $`d_{A_f}(u)-1`$ with
u selected. At v the new outdegree is two for ordinary/M and one for N,
which is $`d_{A_f}(v)+1`$ with v unselected. At every other vertex the
nonzero $`\beta`$ assignment has one of the original permitted outdegrees:
ordinary/M $`1`$ or $`4`$; N $`0`$ or $`3`$. Thus it uniquely defines a colour there.
Summing outdegrees gives the original bisection cardinality, and

```math
d_{D_f}=d_{A_f}+\mathbf1_v-\mathbf1_u.\tag{CP9}
```

This is an actual prescribed-error orientation. For every shore Y,
its outgoing edge count is $`\rho_{A_f}(Y)+\mathbf1_{v\in Y}-\mathbf1_{u\in Y}`$;
nonnegativity proves $`\rho_{A_f}\ge-1`$. The absent $`\beta`$ ensures that the
negative family is nonempty (otherwise the actual capacity criterion
would orient with $`d_{A_f}`$ and give $`\beta`$). Hence $`A_f`$ is a member of the
same full weak class used by the middle-first optimization.

The opposite filling changes no other colour and interchanges the
endpoint colours and the two error roles. Both completions therefore
have middle order at least the global minimum fixed in AP6. This is
not a comparison of their secondary $`\Psi`$ values unless their middle
orders also attain that minimum.                                  CP10

Let H be the single private orientation on $`\Gamma-f`$. It has NO directed
u-to-v path and NO directed v-to-u path. Otherwise change every path
current one to $`-1`$ and give f the unit current on the closing direction.
The changes form a circulation over $`\mathbb F_3`$, since $`-1-1=1`$; all resulting
physical currents are nonzero and retain $`\beta`$, a contradiction.

It follows that the two completions' exact core pairs, computed in
this SAME H, are

```math
\begin{aligned}u\to v:\quad &(R_f,C_f)=(\mathop{\rm Reach}_H(v),\mathop{\rm Anc}_H(u)),\\v\to u:\quad &(R_f^-,C_f^-)=(\mathop{\rm Reach}_H(u),\mathop{\rm Anc}_H(v)).\end{aligned}\tag{CP11}
```

The filled edge cannot enter any of these reachability calculations
without a forbidden H path between its endpoints. As usual the two
sets in each displayed pair are disjoint. In particular both exact
middle inequalities are simultaneously available, with every owner
and all unused physical incidences retained. They do not yet control
the overlap of the four sets or imply a smaller middle.

## 10. A simultaneous affine-selection obstruction, still unforced

For the AP edge-private family, write $`x_f=\mathbf1_{F_f}`$ and
$`\psi_f=\mathbf1+x_f-e_f`$ over $`\mathbb F_3`$. If I is any subset of physical private indices
with $`|I|\equiv1\pmod3`$, then $`h_I=\sum_{f\in I}\psi_f`$ has boundary $`\beta`$. Put
$`k_a=\sum_{f\in I}x_f(a)`$, reduced modulo3 when used below. Its coordinate
is $`k_a`$ for a in I and $`1+k_a`$ for a outside I. Therefore absence of $`\beta`$
forces

```math
\exists a\in I:\ k_a=0,\qquad\text{or}\qquad\exists a\notin I:\ k_a=2.\tag{CP12}
```

This records ALL actual simultaneous pool collisions. For example an
index set of size $`1\pmod3`$ with each internal row count one or two and every
external row count zero or one would repair $`\beta`$, but no such set is forced
by the present argument. In particular a formal dependency cycle
cannot be used without its external row multiplicities.

The new source information is the common complete-pair response
family and its exact interface with the full weak class. The missing
step remains a quantitative simultaneous selection/return theorem;
CP8 and CP12 are not finite-core or graph-order estimates.

## Written-proof review and remaining scope

The complete AP1–13 and CP1–12 arguments were derived and read by the author, then independently read and passed in full by the coordinating reviewer and the five-flow reviewer. Their actual source reads covered Gamma full criticality/private witnesses, UB orientation conventions and the MF/TI weak-class capacity interface. The author, coordinating reviewer and five-flow reviewer each completed the full saved proof read; both independent reviewers also read the complete navigation diff and passed the exact integrated package. The source drafts are held at AP `ea7535f4e9d6e4cad62757ed27feb2ca60331440016435c98d5dc81c054ca637` and CP `56902570927ddedb3c9d05af6ebeac11fa8cac8710681ed6f84ec93fb4a9f9fd`.

The claims concern exact physical responses at a fixed actual orientation. No external existence theorem for a dense pool is invoked, no numerical experiment is theorem evidence, and no finite-core or original-order bound is claimed.
