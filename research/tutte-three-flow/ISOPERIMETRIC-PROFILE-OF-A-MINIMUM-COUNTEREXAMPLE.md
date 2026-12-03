# An isoperimetric finite-core criterion for the original three-flow source

**Reviewed partial theorem, December 1, 2026.** Let
$`G`$ be a globally vertex-minimum four-edge-connected graph without a
nowhere-zero $`\mathbb F_3`$-flow. Graphs are finite loopless multigraphs;
parallel edges remain distinct. This is the
[original zero-boundary source](README.md#target-and-sources), not a
conditional seven-owner graph. The same theorem holds for a vertex-minimum
counterexample within the four-edge-connected five-regular multigraphs,
because the replacements below preserve every retained vertex's degree.

Put $`n=|V(G)|`$ and
$`b_G(s)=\min_{|U|=s}|\delta_G(U)|`$. For integers $`p,w\ge1`$, define
```math
 m_p=\frac{2^p+2(-1)^p}{6},\qquad
 C_4(p)=5^{\,2^{p-1}-1},\qquad
 L_3(w)=\sum_{p=1}^{w}C_4(p)2^{m_p}.
```
Then
```math
 \boxed{\big|\{s:1\le s\lt n,\ b_G(s)\le w\}\big|\le L_3(w).}
                                                               \tag{OI1}
```
In particular, a universal bound $`w`$ on the isoperimetric peak
$`\max_{1\le s<n}b_G(s)`$ of the chosen class of minimum
counterexamples would imply $`n\le L_3(w)+1`$. The witnessing shores
need not be nested or mutually disjoint. No such peak bound is proved.

## 1. A finite signature preserving four-edge connectivity

For each nonempty proper shore $`U`$, label its $`p=|\delta_G(U)|`$
ports by $`[p]`$ in any fixed order. Several ports may have the same
endpoint. For $`Z\subseteq U`$, let $`T_U(Z)\subseteq[p]`$ consist
of exactly the ports whose endpoints belong to $`Z`$, and write
$`d_U(Z)=|E_G(Z,U\setminus Z)|`$. Set
```math
 \kappa_U(T)=
 \begin{cases}
 \min\{4,\min_{Z\subseteq U:\,T_U(Z)=T}d_U(Z)\},
       &\text{if such }Z\text{ exists},
 \\4,&\text{otherwise}.
 \end{cases}                                                   \tag{OI2}
```
This retains coincident-port constraints: it does not allow the ports
at one vertex to be selected independently. Complementing $`Z`$ gives
$`\kappa_U(T)=\kappa_U([p]\setminus T)`$. Also
$`\kappa_U(\varnothing)=\kappa_U([p])=0`$. There are therefore
at most $`C_4(p)`$ possible signatures: the
$`2^{p-1}-1`$ nontrivial complementary pairs each have at most five
values.

**Connectivity replacement.** Let $`A,B`$ be two such shores of the
same arity, with their ports identified by their labels. If
```math
 \kappa_A(T)\ge\kappa_B(T)\qquad(T\subseteq[p]),                 \tag{OI3}
```
replace $`B`$ by a fresh copy of $`G[A]`$, joining its ports to
the former exterior ends of the corresponding ports of $`B`$.
The resulting graph $`G'`$ is four-edge-connected. Its vertex count
is $`n-|B|+|A|`$, and each vertex keeps its original physical degree.
Overlapping or disconnected $`A,B`$ cause no problem: the inserted
copy and the retained exterior are disjoint vertex sets.

To prove connectivity, write $`C=V(G)\setminus B`$. Suppose a
nonempty proper shore of $`G'`$ has the form $`Z_A\cup W`$,
with $`Z_A\subseteq A`$, $`W\subseteq C`$, and cut size at most
three. Let $`T=T_A(Z_A)`$, and let $`J`$ be the labels whose
exterior endpoints belong to $`W`$. Its exact cut size is
```math
 d_A(Z_A)+d_C(W)+|T\mathbin{\triangle}J|\le3.                   \tag{OI4}
```
In particular $`\kappa_A(T)\le d_A(Z_A)\le3`$.
If $`\varnothing\ne T\ne[p]`$, OI3 supplies a genuine
$`Z_B\subseteq B`$ with this port set and
$`d_B(Z_B)=\kappa_B(T)\le d_A(Z_A)`$. Both $`Z_B`$ and its
complement in $`B`$ are nonempty. The original shore $`Z_B\cup W`$
is consequently nonempty and proper, and OI4 gives its cut size at
most three, a contradiction. The value four used for infeasibility
cannot arise in this argument.

If $`T=\varnothing`$, choose $`Z_B=\varnothing`$. For
$`W\ne\varnothing`$ the same argument applies to the original
proper shore $`W`$. If $`W=\varnothing`$, the nonempty $`Z_A`$
has no ports and $`d_A(Z_A)\le3`$. Its corresponding vertex set in
the original shore $`A`$ itself has original cut size at most three,
again a contradiction. If $`T=[p]`$, choose $`Z_B=B`$.
The only potentially trivial original shore is then $`B\cup W=V(G)`$.
In that case $`A\setminus Z_A`$ is nonempty, has no ports, and has
original cut size at most three. This excludes the final case and
proves OI3's replacement assertion.

## 2. Boundary supports and arbitrary-shore splicing

Let $`P_U`$ be the projective support of nowhere-zero
$`\mathbb F_3`$ port tuples extending over $`G[U]`$: all internal
edges must also be nonzero, and every vertex has divergence zero.
Ports are oriented outward. Let $`Q_U`$ be the exterior support,
with its outward tuple negated and expressed in the same port order.
Projectivizing identifies a tuple with its negative. Since a whole
local flow may be negated, intersection of these projective supports
is exactly the condition for gluing. In particular
$`P_U\cap Q_U=\varnothing`$ for the actual counterexample.

The replacement above has no three-flow whenever
$`P_A\subseteq P_B`$: a flow on it would give a member of
$`P_A\cap Q_B\subseteq P_B\cap Q_B`$. Thus OI3 together with
this support inclusion gives a direct smaller-counterexample
replacement if $`|A|<|B|`$.

For counting, choose one shore of each vertex count under consideration.
Within one fixed arity and signature, list the chosen shores by strictly
increasing size as $`U_1,\ldots,U_r`$. OI3 and global vertex
minimality give
```math
 P_{U_i}\cap Q_{U_j}\ne\varnothing\quad(i\lt j),\qquad
 P_{U_j}\cap Q_{U_j}=\varnothing.                              \tag{OI5}
```
Indeed the fresh copy of $`U_i`$ glued to the exterior of $`U_j`$
is four-edge-connected, strictly smaller and in the same degree class
when that restriction is imposed. It must have a three-flow.
Consequently the supports $`P_{U_i}`$ are all distinct.

Every port tuple sums to zero. If $`t_p`$ counts ordered nonzero
$`\mathbb F_3`$ tuples with sum zero, then
$`t_1=0`$ and $`t_{p+1}=2^p-t_p`$. The last coordinate exists
uniquely exactly when the first $`p`$ coordinates have nonzero sum.
Solving the recurrence and dividing by the free two-element scalar
action gives $`t_p/2=m_p`$. There are at most $`2^{m_p}`$
near supports for each signature. Summing over arities and signatures
proves OI1. Four-edge connectivity excludes arity zero for every
chosen nonempty proper shore.

## 3. A sharper signature count and the exact finite-core condition

The displayed count can be reduced without any further hypothesis.
For nonempty proper $`T`$, a realizing $`Z\subseteq U`$ and its
complement in $`U`$ are both nonempty. Their original cuts have sizes
$`d_U(Z)+|T|`$ and $`d_U(Z)+p-|T|`$, respectively. Therefore
```math
 \kappa_U(T)\ge\max\{0,4-\min(|T|,p-|T|)\}.                  \tag{OI6}
```
This remains true when $`T`$ is infeasible. Thus $`C_4(p)`$ in
OI1 may be replaced by
```math
 \prod_{\{T,[p]\setminus T\}:\,\varnothing\ne T\ne[p]}
       \bigl(1+\min\{4,|T|,p-|T|\}\bigr),
```
with one factor per unordered complementary pair. The coarser OI1
already supplies an explicit finite bound.

The finite connectivity signature supplies an arbitrary-arity version
of the method in the earlier
[four- and five-port support replacement](TENSOR-SECTIONS.md#support-replacement-across-four--and-five-edge-cuts).
Its parallel
[five-flow isoperimetric criterion](https://github.com/sashakolpakov/solved-conjectures/blob/542c01ffc72dc21647b5cc29c031dec10e9bc6ce/research/tutte-five-flow-conjecture/ISOPERIMETRIC-PROFILE-OF-A-MINIMUM-COUNTEREXAMPLE.md)
uses a fixed six-flow histogram to preserve bridgelessness instead.
Here no auxiliary flow theorem is needed to preserve connectivity.

For the original three-flow conjecture, what remains is a uniform peak
bound for a hypothetical minimum counterexample, followed by exclusion
of the resulting finite range. The proof does not give that bound,
an unconditional finite list, or a census. Nor does it claim that an
individual replacement preserves isoperimetric peak: OI1 is applied
directly to the globally minimum original counterexample. No
seven-owner reduction, inherited weak minimum or marked reconstruction
assumption enters the proof.

## Review status

The coordinating researcher proposed the connectivity signature and
arbitrary-shore counting argument. The author wrote the full proof,
including infeasible port sets, coincident endpoints and the two cases
where a reconstructed original cut could be trivial. The author read
the entire saved proof and the complete navigation addition. An independent reader checked the full proof at SHA-256
8206db61578f078177ad5d508a0524e41a7d94d161d2b57f90c143bdfaffeb0e,
including both trivial-cut exceptions and the sharper count in OI6.
The coordinating reader also checked the proof and the port conventions.
No computation, formal verification or external-source proof audit is
claimed for this note.
