# A connected return core and the entire original negative family

**Reviewed partial research, December 1, 2026.** The two original pair
references returned by the selected-transfer construction differ by
reversing one connected physical core. Their shared negative shores
must avoid that entire core or contain it, according to the pole sign.
An exact reachability test decides whether the shared family is empty;
otherwise a complete closed-set product describes it.

The two integral interpolations have exactly this shared negative
family, but generally introduce defects at every changed selected
vertex. No original weak-set realization or minimum descent is inferred.
The common exterior contribution and the core-order question remain.

Use the full [original pair-row return](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#11-exact-cancellation-for-each-sign-of-the-unchanged-port),
its [original selected-set and objective comparison](INTERNAL-RELEASE-AND-SELECTED-TRANSFER.md#13-exact-joint-original-objective-and-the-remaining-exterior-term),
and the [owner and weak-class ledger](ORIGINAL-MINIMUM-AND-TWO-STATE-COMPRESSION.md#1-the-global-lift-and-every-poleowner-case).
Every shore, path, edge and residual below belongs to the original graph.
No reduced-graph minimum or inherited owner pattern is substituted.

## 1. The two actual original orientations

The original graph $`G`$ has degree five at ordinary vertices and
degree four at the five $`M`$ and two $`N`$ owners. Put
$`b_v=1-\mathbf1_N(v)`$. For a selected indicator $`a`$, write

```math
d_a(v)=b_v+3a(v),\qquad \rho_a(Y)=d_a(Y)-e_G(Y),\qquad
\beta=\mathbf1_M-\mathbf1_N.
```

A corrected orientation with positive pole $`p`$ and negative pole
$`q`$ has outdegree $`d_a+e_p-e_q`$. Its full negative family is

```math
\begin{aligned}
\mathcal B(a)&=\{Y:\rho_a(Y)=-1\}
\\&=\{Y:Y\text{ is outgoing-closed},\ p\in Y,\ q\notin Y\}.
\end{aligned}\tag{CF1}
```

Every other residual is nonnegative. The family is nonempty because
an orientation with outdegree $`d_a`$ would be a forbidden
$`\beta`$-flow. Its intersection is $`R=\mathop{\mathrm{Reach}}(p)`$,
and the complement of its union is $`C=\mathop{\mathrm{Anc}}(q)`$.
These are original reachability sets, including owners, fixed
incidences and every vertex previously omitted in a comparison model.

The JR return gives actual orientations $`D_0,D_1`$ with

```math
a^{(0)}=a_{\rm old}+\sigma,\qquad
a^{(1)}=a_{\rm old}+\sigma+\tau,\qquad
\tau=\mathbf1_Q-\mathbf1_P,\qquad |P|=|Q|\ge1.
\tag{CF2}
```

Here $`\sigma`$ is supported on the singleton shore $`S`$,
$`\tau`$ on its opposite shore, and
$`\sigma(S)=\tau(V)=0`$. Their entire common exterior is literal.
There is a connected nonempty original physical edge support $`F`$
such that $`D_1`$ is obtained by reversing precisely $`F`$ in $`D_0`$.
Put $`K=V(F)`$ and $`W=P\cup Q`$. Then $`W\subseteq K`$.
The distinct vertices $`p_0\in P`$ and $`q_0\in Q`$ lie in $`K`$,
and the common pole $`b_3`$ differs from both. The pole pairs are

```math
\begin{array}{c|cc}
 &D_0:(p,q)&D_1:(p,q)\\\hline
c=+1&(b_3,p_0)&(b_3,q_0)
\\ c=-1&(q_0,b_3)&(p_0,b_3)
\end{array}\tag{CF3}
```

The vertex $`b_3`$ can belong to $`K`$. Empty complementary port
paths and all allowed port coincidences remain those of JR.
The support $`F`$ need not be induced. Every unchanged edge inside
$`K`$ or crossing its boundary remains present.

Write $`\mathcal B_i=\mathcal B(a^{(i)})`$,
$`R_i=\bigcap\mathcal B_i`$ and
$`C_i=V\setminus\bigcup\mathcal B_i`$. For every original shore,

```math
\rho_1(Y)-\rho_0(Y)=3\tau(Y).\tag{CF4}
```

## 2. Exact common and exclusive negative families

If $`Y\in\mathcal B_0\cap\mathcal B_1`$, it is outgoing-closed
in both orientations. A physical $`F`$-edge crossing $`Y`$ would
be outgoing in exactly one of them, impossible. Since $`F`$ is
connected, $`Y`$ either contains all $`K`$ or avoids all $`K`$.
For $`c=+1`$ it avoids $`p_0,q_0`$, so it avoids $`K`$.
For $`c=-1`$ it contains $`p_0,q_0`$, so it contains $`K`$.
Therefore

```math
\begin{aligned}
c=+1:\quad \mathcal B_0\cap\mathcal B_1
 &=\{Y\in\mathcal B_0:Y\cap W=\varnothing\}
 =\{Y\in\mathcal B_1:Y\cap W=\varnothing\},
\\c=-1:\quad \mathcal B_0\cap\mathcal B_1
 &=\{Y\in\mathcal B_0:W\subseteq Y\}
 =\{Y\in\mathcal B_1:W\subseteq Y\}.
\end{aligned}\tag{CF5}
```

For the converses, the respective $`W`$ condition gives
$`\tau(Y)=0`$, and CF4 transfers residual $`-1`$ to the other
row. Thus both directions concern the complete families. The same
formulas hold with $`W`$ replaced by $`K`$.

Within either negative family, common negativity is equivalent to
$`\tau(Y)=0`$ directly by CF4. Since both rows are weak,

```math
\begin{aligned}
\tau(Y)&\ge1&&\text{for }Y\in\mathcal B_0\setminus\mathcal B_1,
\\ \tau(Y)&\le-1&&\text{for }Y\in\mathcal B_1\setminus\mathcal B_0,
\\ \tau(Y)&=0&&\text{for }Y\in\mathcal B_0\cap\mathcal B_1.
\end{aligned}\tag{CF6}
```

If $`b_3\in K`$, the families are disjoint: in the positive case
a common shore would contain $`b_3`$ but avoid $`K`$, and in the
negative case it would avoid $`b_3`$ but contain $`K`$.

## 3. Reachability and the complete common-family product

Let $`A_K`$ consist of vertices with a directed path to some vertex
of $`K`$, and let $`R_K`$ consist of vertices reachable from some
vertex of $`K`$. These sets are identical for $`D_0,D_1`$.
For $`A_K`$, trim a path at its first entry into $`K`$: the retained
prefix uses only unchanged edges. For $`R_K`$, keep the suffix
after its last exit from $`K`$. Include length-zero paths, so both
sets contain all $`K`$. This retains every unchanged physical cut
edge and makes no assertion about individual paths inside $`K`$.
**CF7**

For $`c=+1`$, the common family is nonempty exactly when

```math
b_3\notin A_K.\tag{CF8}
```

Necessity follows because a common shore contains $`b_3`$, is
closed, and avoids $`K`$. Conversely, if $`b_3`$ cannot reach
$`K`$, its reachable set uses only unchanged edges. Thus
$`R_0=R_1=:R`$ and $`R\cap A_K=\varnothing`$.
The set $`R`$ itself is negative for both rows. Put
$`M=V\setminus(R\cup A_K)`$. The entire common family is

```math
\begin{aligned}
\mathcal B_0\cap\mathcal B_1
 &=\{R\cup T:T\subseteq M\text{ is outgoing-closed in }D_0[M]\}
\\&=\{R\cup T:T\subseteq M\text{ is outgoing-closed in }D_1[M]\}.
\end{aligned}\tag{CF9}
```

Indeed, $`R`$ is outgoing-closed, $`A_K`$ is incoming-closed,
and the orientations agree on $`M`$. Every displayed union is
therefore closed and avoids $`K`$. Conversely, every common shore
contains $`R`$, avoids $`A_K`$, and intersects $`M`$ in a closed
subset of its induced orientation. The intersection of the common
family is $`R`$; the complement of its union is $`A_K`$.

For $`c=-1`$, the dual test is $`b_3\notin R_K`$. When it
holds, $`C_0=C_1=:C`$ and $`C\cap R_K=\varnothing`$.
With $`M=V\setminus(R_K\cup C)`$,

```math
\mathcal B_0\cap\mathcal B_1
 =\{R_K\cup T:T\subseteq M\text{ is outgoing-closed in }D_0[M]\}.
\tag{CF10}
```

Here $`C`$ is incoming-closed and $`R_K`$ is outgoing-closed.
A common shore contains the forward closure of $`K`$ and avoids
every ancestor of $`b_3`$. Conversely, the displayed unions are
closed and contain $`K`$. This proves the test and the enumeration.

The products quantify what a hypothetical realization of only the
common family would improve. In the positive case
$`C_i\subseteq A_K`$; in the negative case $`R_i\subseteq R_K`$.
Consequently, for $`i=0,1`$,

```math
\begin{aligned}
c=+1:&\quad |Z_i|=|M|+|A_K\setminus C_i|,
\\ c=-1:&\quad |Z_i|=|M|+|R_K\setminus R_i|.
\end{aligned}\tag{CF11}
```

These products do not construct an original selected set whose full
negative family is the common family. That realization is an additional
requirement before applying the middle counts to the original minimum.

## 4. Integral interpolation and its exact boundary cost

For $`t\in[0,1]`$ put
$`a_t=(1-t)a^{(0)}+ta^{(1)}`$,
$`d_t=b+3a_t`$ and $`\rho_t(Y)=d_t(Y)-e_G(Y)`$.
These are formal demands; $`a_t`$ is generally not a selected
indicator. At $`t=1/3,2/3`$, the demands are integral. Their full
negative family is exactly $`\mathcal B_0\cap\mathcal B_1`$,
and all their other residuals are nonnegative.

If both endpoint residuals are nonnegative, so is their interpolation.
If both equal $`-1`$, CF4 gives $`\tau(Y)=0`$ and the residual
stays $`-1`$. If only one equals $`-1`$, CF4 and integrality force
the other to be at least two. Their convex combinations at
$`1/3,2/3`$ are nonnegative. These cases exhaust the weak rows.
**CF12**

If the common family is empty, the integral demands
$`d_{1/3}=d_0+\tau`$ and $`d_{2/3}=d_0+2\tau`$ satisfy
$`d_t(Y)\ge e_G(Y)`$ for every original shore, and
$`\sum_vd_t(v)=|E(G)|`$. The integral orientation criterion
gives actual orientations with these outdegrees. To see the criterion,
assign each physical edge's unit to one endpoint; its bipartite
integral assignment cuts are exactly $`d_t(Y)\ge e_G(Y)`$.
Singleton and complement cuts also give
$`0\le d_t(v)\le\deg_G(v)`$.

The two original modular boundaries are respectively

```math
\beta-\tau,\qquad \beta+\tau.\tag{CF13}
```

Indeed, $`2b-\deg_G=\beta`$ modulo three, including both owner
types. Adding $`\tau`$ or $`2\tau`$ to $`d_0`$ changes current
boundary by $`2\tau`$ or $`4\tau`$. These orientations generally
have defects at all vertices of $`P\cup Q`$. They are not
$`\beta`$-flows and are not asserted to lie in the original
two-pole weak class. No selected-indicator rounding has occurred.

## 5. Original objective and review scope

The common singleton exterior $`\sigma`$ in CF2 remains. The exact
JR energy sum still contains $`2D_E(\sigma)`$, the actual core term
$`D_E(\tau)`$, and every original $`S`$-to-$`B`$ cross term.
CF4 compares the two returned rows. Comparison with $`a_{\rm old}`$
still contains $`3\sigma(Y)`$ on every shore. Neither the strict
exclusive-family transfers nor the exact common-family product proves
a decrease of the original minimum. No bound on the number or weight
of common closed sets, on $`|K|`$, or on original graph order follows.

The author and coordinating and five-flow reviewers read the complete
CF1–13 scratch proof at
`53d324d6bdd314ef218aa7bfa615cf5a0e97954791ca2b08b52d16d35badbed9`.
The reviews use their completed IR/DT/JR original physical-return and
LG owner/reachability audits. They checked both pole signs, every
original shore, the connected-support dichotomy, exact closure products
and the interpolation's literal modular boundary. No new external
theorem, numerical proof or formal verification is claimed.

The author, coordinating and five-flow reviewers read the complete saved
conversion and both navigation diffs. The saved proof retains the passed
scratch argument and its original-graph scope. No full conjecture proof
or formal verification is claimed.
