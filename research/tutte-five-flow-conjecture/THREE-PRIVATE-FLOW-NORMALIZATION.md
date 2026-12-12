# Three independent private flows with simultaneous pencil normalization

**Reviewed structural research, 2026-12-01.** In the original smallest
cubic nonflow, there are three independent private flows with
pairwise disjoint single zero edges such that all fifteen projective
states on their three coordinate pencils have connected bridgeless
physical support. One global pair maximum and one third-flow minimum
suffice. The remaining sixteen projective states, an original-graph
return and a finite-core bound remain open.

The [global private-flow family](GLOBAL-PRIVATE-FLOW-FAMILY.md) uses a
separate all-pair objective to choose one witness for every physical
edge with all pairwise pencils simultaneously normalized. It does
not transfer this note's designated-pair maximum or triple independence.

Use the source in [ZT's actual deletion guards](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards)
and [its private witnesses](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover).
Thus $`G`$ is the original smallest simple cubic bridgeless
nonflow, is three-edge-connected, has girth at least eleven, and
has no nowhere-zero $`\mathbb F_5`$ circulation. Every physical
edge $`a`$ has a nonempty finite set $`\Omega_a`$ of conserved
currents whose exact zero set is $`\{a\}`$. Fix one orientation
of every original edge throughout. No preservation of the separate
[GI12 primary objective](GLOBAL-NEGATIVE-INTERFACE-FOREST.md#8-the-flexible-graph-is-a-forest-at-a-joint-minimum)
is asserted.

Write $`n=|V(G)|`$. Two local current rows are called proportional
only when both have all three entries nonzero and one is a nonzero
scalar multiple of the other, with the same outward incidence signs.
Let $`M(\alpha,\beta)`$ count the vertices with proportional rows.

## 1. The actual three-port marginal and a global maximum

Fix an edge $`a`$ and a vertex $`v`$ not incident with $`a`$.
Delete $`v`$ from $`G-a`$, retaining its three named physical
incident edges as ports. The number of nowhere-zero internal flows
with a prescribed nonzero outward row $`x=(x_1,x_2,x_3)`$ at
$`v`$ is a constant $`c_v`$ on $`x_1+x_2+x_3=0`$, and zero
otherwise.

Here is the literal partition argument, including possible degree-two
vertices or disconnected remaining graphs. Impose nonzero on every
internal edge by inclusion-exclusion. For any selected zero-edge set,
the other internal edges are unrestricted $`\mathbb F_5`$ variables.
On each connected component, conservation is soluble exactly when
the sum of its signed port currents is zero. When soluble its number
of solutions is the appropriate power of five, independent of the
port values: solve along a spanning tree, leaving one free variable
per cycle. Components with no ports contribute the same scalar rule.
Thus the boundary count is an integer linear combination of partition
tensors on the three named ports. On nonzero port assignments every
partition with a singleton block vanishes. The sole surviving
partition is the single three-element block. This proves the constant
count; the global sign change between outward currents at $`v`$
and the opposite port currents does not change the zero-sum condition.
A flow in $`\Omega_a`$ exists, so its row at $`v`$ shows
$`c_v>0`$. This is the same physical contraction and partition
calculation as [ARITHMETIC-CHANNELS](ARITHMETIC-CHANNELS.md#the-integral-four-boundary-lattice).

Every nonzero conserved cubic $`\mathbb F_5`$ row has the form
$`(z,z,-2z)`$, up to ordering, with $`z\ne0`$. Three distinct
elements of $`\mathbb F_5^\times`$ cannot sum to zero: their sum
is the negative of the omitted nonzero element. Three equal nonzero
entries also cannot sum to zero. There are therefore twelve rows,
comprising three minority-port types and four scalar multiples of
each type. Uniformly sampling $`\Omega_a`$ gives each of those
twelve rows probability $`1/12`$ at $`v`$.

Choose disjoint physical edges $`e,f`$ and actual
$`\phi\in\Omega_e`$, $`\psi\in\Omega_f`$ to maximize
$`M(\phi,\psi)`$ globally over all such choices. This finite
nonempty domain exists; a cubic graph of the stated girth has
disjoint edges. Fixing any disjoint $`e,f`$ and any $`\psi`$,
the marginal gives probability $`1/3`$ of proportionality at
each vertex away from their four endpoints. At those endpoints
proportionality is impossible because exactly one row has a zero.
Consequently a global maximizer satisfies

```math
             m_0:=M(\phi,\psi)\ge\left\lceil\frac{n-4}{3}\right\rceil.
 \tag{PA1}
```

This is an exact average over actual private flows, not a choice of
independent local rows. The global maximum may change $`e,f`$;
they need not be the old reversed pole edges.

Put $`M=\{v:\phi\text{ and }\psi\text{ have proportional rows at }v\}`$
and $`T=V(G)\setminus M`$. The four endpoints of $`e,f`$
lie in $`T`$. For $`r\in\mathbb F_5^\times`$ put
$`E_r=\{a:\psi(a)=r\phi(a)\}`$. The edges $`e,f`$ lie
in none of these sets. The
[saved CP normalization](COUPLED-PRIVATE-FLOW-SUPPORTS.md#3-one-finite-objective-normalizes-all-four-ratios)
applies to this global maximizer, since it is also a maximizer with
$`e,f,\psi`$ fixed. Thus all six projective members of
$`\mathop{\rm span}\{\phi,\psi\}`$ have connected bridgeless
physical support after isolated vertices are deleted. In particular,
$`G-E_r`$ has one component containing edges and containing
$`e,f`$; its other components are isolated $`r`$-monochromatic
vertices. Every $`E_r`$ is nonempty.

## 2. A zero edge that keeps the third flow independent

At most ten original edges meet the four endpoints of $`e,f`$:
the degree sum there is twelve and $`e,f`$ are two internal
edges. At most four more edges belong to singleton $`E_r`$
classes. Choose a physical edge $`g`$ outside this union. Such
an edge exists: $`n`$ is even, a cycle has length at least eleven,
so $`n\ge12`$ and $`|E(G)|=3n/2\ge18>14`$. In particular
$`e,f,g`$ are pairwise vertex-disjoint, and $`g`$ belongs to
some $`E_r`$ of size at least two.

Let $`L_0=\mathop{\rm span}\{\phi,\psi\}`$. A nonzero
vector of $`L_0`$ vanishing on $`g`$ must be a scalar multiple
of $`\psi-r\phi`$. Its exact zero set is $`E_r`$, not
$`\{g\}`$. Hence

```math
                         \Omega_g\cap L_0=\varnothing.
 \tag{PA2}
```

Every $`g`$-private flow is therefore independent of $`\phi,\psi`$,
including every one produced by a later physical patch. No optimization
on a nonlinear exclusion $`\Omega_g\setminus L_0`$ is needed.
There are at least $`|E(G)|-14`$ possible choices by this count,
but it supplies no graph-order bound.

## 3. Paid agreement with the fixed reference flows

For any $`\chi\in\Omega_g`$ define

```math
 \begin{aligned}
 P&=\{v\in M:\chi\text{ is not proportional to }\phi\text{ at }v\},
 \\ A&=\{v\in T:\chi\text{ is proportional to }\phi\text{ at }v\},
 \\ B&=\{v\in T:\chi\text{ is proportional to }\psi\text{ at }v\},
 \\ U&=T\setminus(A\cup B).
 \end{aligned}
```

At a vertex of $`M`$, $`\chi`$ is proportional to $`\phi`$
if and only if it is proportional to $`\psi`$. The sets $`A,B`$
are disjoint. Away from all zero endpoints this follows because
two nonproportional nonzero rows cannot both be proportional to
$`\chi`$. At an $`e`$ endpoint $`\chi`$ cannot match
$`\phi`$; at an $`f`$ endpoint it cannot match $`\psi`$.
At a $`g`$ endpoint $`\chi`$ has a zero and matches neither.
Thus a $`g`$ endpoint in $`M`$ belongs to $`P`$, and a
$`g`$ endpoint in $`T`$ belongs to $`U`$. No finite ratio
or nonzero minority-port type is assigned to such a zero row.

These literal definitions give

```math
 \begin{aligned}
 M(\chi,\phi)&=m_0-|P|+|A|,
 \\ M(\chi,\psi)&=m_0-|P|+|B|.
 \end{aligned}
 \tag{PA3}
```

Each pair belongs to the global domain of Section 1 because
$`g`$ is disjoint from $`e,f`$. Global maximality gives

```math
                    |A|\le|P|,\quad |B|\le|P|,
                    \quad |A|+|B|\le2|P|.
 \tag{PA4}
```

Define the paid uncovered objective

```math
 \begin{aligned}
 D(\chi)&=2|P|+|U|
 \\ &=2m_0+|T|-M(\chi,\phi)-M(\chi,\psi)\ge|T|.
 \end{aligned}
 \tag{PA5}
```

Old proportional vertices lost by $`\chi`$ have cost two,
and uncovered old transition vertices have cost one. PA4 does
not assert that these costs are small. Expectations alone reproduce
an agreement bound of the same scale as PA1; no strict improvement
follows from that averaging calculation alone.

## 4. The uncovered interior is physically bipartite

Let $`Z`$ be the six distinct endpoints of $`e,f,g`$ and
put $`R=U\setminus Z`$. At every $`v\in R`$, all three
current rows are nonzero and their minority-port types are pairwise
distinct. Indeed $`\chi`$ matches neither reference, and the
references have distinct types at an old $`T`$ vertex. There
are exactly three types, so each incidence is the minority port
of precisely one row. If their repeated values are $`a,b,c`$,
the outward product on each physical incidence at $`v`$ is

```math
                         t_v=(-2)abc\in\mathbb F_5^\times.
 \tag{PA6}
```

On an edge $`vw`$ with both endpoints in $`R`$, all three
incidence signs reverse, so $`t_w=-t_v`$. Since $`t_v\ne0`$
and the characteristic is not two, each component of $`G[R]`$
is bipartite, with labels alternating between a fixed $`t`$
and $`-t`$. Every physical boundary incidence at $`v`$ retains
its literal product $`t_v`$; none is suppressed or replaced.
The elementary count is

```math
                         |R|\ge|T|-2|P|-6.
 \tag{PA7}
```

The right side need not be positive. This concerns the actual
uncovered induced graph and all its boundary ports; it does not
provide a bounded representative for its boundary tensor.

## 5. Paid localization and the reverse reference copy

Choose $`\chi`$ in the finite nonempty $`\Omega_g`$ to
minimize $`D(\chi)`$. No secondary objective is imposed.
Keep $`\phi,\psi`$ fixed for this minimization. PA2 holds
throughout the entire domain.

For $`\eta\in\{\phi,\psi\}`$ and $`s\in\mathbb F_5^\times`$
define the agreement edge set
$`A_s(\chi,\eta)=\{a:\chi(a)=s\eta(a)\}`$.
The distinct private zero edges $`g`$ and $`\mathop{\rm zero}(\eta)`$
are absent from $`A_s`$. They lie in the same component
$`C_{\rm main}`$ of $`G-A_s`$. Otherwise copy $`s\eta`$
inside the component containing $`g`$ and leave $`\chi`$
elsewhere. Every boundary edge belongs to $`A_s`$ and has the
same physical current from both rows. At a vertex in the copied
component the whole row becomes $`s\eta`$; outside it the
row is unchanged. The two separated zeros are both removed,
giving an original-graph nowhere-zero circulation, a contradiction.
Both endpoints of each private-zero edge lie in its component,
since that physical edge belongs to $`G-A_s`$.

For any other component $`C`$, the same copy leaves precisely
$`g`$ zero. It copies all edges with both endpoints in $`C`$,
including agreement edges internal to $`C`$, and leaves every
boundary edge unchanged. Both private-zero edges and all their
endpoints are outside $`C`$.

At each vertex of $`C`$, copying $`\eta`$ achieves the maximum
local reference score: two matches on old $`M`$ and one on
old $`T`$. Before the copy, the score is two or zero on $`M`$,
and one or zero on $`T`$. Therefore

```math
           D(\chi^C)-D(\chi)=-2|P\cap C|-|U\cap C|.
```

Minimality gives, simultaneously for both references and all ratios,

```math
 C\cap(P\cup U)=\varnothing
       \quad\text{for every off-main component }C.
 \tag{PA8}
```

Now take $`\eta=\psi`$ and define the reverse reference copy

```math
 \psi_C(a)=
 \begin{cases}
 \chi(a)/s,&\text{both endpoints of }a\text{ lie in }C,
 \\ \psi(a),&\text{otherwise}.
 \end{cases}
```

Boundary edges already satisfy $`\psi=\chi/s`$. Thus every
complete row in $`C`$ becomes $`\chi/s`$ and all outside
rows remain unchanged. The old zero $`f`$ is outside $`C`$
and remains zero. The only zero $`g`$ of $`\chi`$ is also
outside, so every copied edge is nonzero. Hence
$`\psi_C\in\Omega_f`$. The pair $`(\phi,\psi_C)`$ is
an admissible candidate for the original global pair maximum,
with the same disjoint zeros $`e,f`$. Its independence from
$`\chi`$ is not needed.

Its exact agreement change is

```math
                         M(\phi,\psi_C)-m_0=|A\cap C|.
 \tag{PA9}
```

Every old $`M`$ vertex in $`C`$ is outside $`P`$, so
$`\chi`$ is already proportional to $`\phi`$ and retains
the old match. Every $`A`$ vertex gains the match. At a
$`B`$ vertex, replacing $`\psi`$ by $`\chi/s`$ leaves
its local proportionality class unchanged, hence still distinct
from that of $`\phi`$. There are no $`U`$ vertices in
$`C`$. This exhausts $`C`$, and every outside row is unchanged.
An endpoint of $`e`$ in $`C`$ cannot belong to $`M`$ or
$`A`$, since $`\phi`$ has a zero there. PA8 puts it in $`B`$,
and the same unchanged-class argument applies. The endpoints of
$`f,g`$ lie outside $`C`$.

Suppose $`C`$ has an edge of $`G-A_s`$. It is connected
and has at least two vertices. Since $`C_{\rm main}`$ contains
$`f,g`$, $`C`$ is proper. Connectedness of $`G`$ supplies
a boundary edge whose endpoint $`v\in C`$ also has an incident
$`G-A_s`$ edge. At $`v`$, $`\chi,\psi`$ are nonzero
on all three incidences. Their ratio is $`s`$ on the boundary
current and differs from $`s`$ on the internal nonagreement
edge. Thus their complete rows are not proportional. PA8 excludes
$`P,U`$; old $`M\setminus P`$ and $`B`$ would make
$`\chi`$ proportional to $`\psi`$. Therefore $`v\in A`$.
In particular it is not an endpoint of $`e`$. PA9 now strictly
exceeds the global maximum, a contradiction.

Interchanging $`\phi,\psi`$ gives the same argument. For an
off-main component of $`G-A_s(\chi,\phi)`$, copy $`\phi`$
toward $`\chi/s`$. The exact gain is $`|B\cap C|`$ and
a boundary endpoint belongs to $`B`$. Both copies contradict
the same original global maximum. We conclude

```math
 \begin{gathered}
 \text{For }\eta\in\{\phi,\psi\}\text{ and }s\in\mathbb F_5^\times,
 \ G-A_s(\chi,\eta)\text{ has exactly one edge-containing component,}
 \\ \text{containing both private zero edges. All other components
 are isolated vertices.}
 \end{gathered}
 \tag{PA10}
```

The old $`\phi,\psi`$ pencil is normalized by CP and global
maximality. Thus the same independent triple has connected
bridgeless physical support for every nonzero member of each of
its three two-dimensional coordinate pencils. Isolated vertices
are removed from this support convention. Bridgelessness follows
by summing conservation over a bridge shore: its sole nonzero
crossing current cannot sum to zero. The three private axes have
supports $`G-e,G-f,G-g`$.

## 6. The agreement bound and fifteen controlled states

Put $`\delta_\phi=m_0-M(\chi,\phi)=|P|-|A|`$ and
$`\delta_\psi=m_0-M(\chi,\psi)=|P|-|B|`$. Both are
nonnegative integers by PA4. Uniform $`\chi\in\Omega_g`$
has expected $`M(\chi,\phi)`$ and $`M(\chi,\psi)`$
each exactly $`(n-4)/3`$: the actual three-port marginal applies
separately because $`g`$ is disjoint from $`e,f`$. No
independence of the counts or of different vertices is used.
Minimizing $`D`$ maximizes their sum, whose integral maximum
is at least the ceiling of its mean. Hence

```math
 \delta_\phi+\delta_\psi
                \le2m_0-\left\lceil\frac{2(n-4)}3\right\rceil.
 \tag{PA11}
```

This is compatible with PA10 but is not needed to normalize the
third pencil. The agreement excess on the right has no established
upper bound independent of $`n`$; neither $`P`$ nor $`U`$
is bounded here.

The three-dimensional span has 31 projective states over
$`\mathbb F_5`$. Its three coordinate projective lines each
have six states, meet pairwise in the three distinct private axes,
and have no triple intersection. Their union therefore has

```math
                              3\cdot6-3=15\text{ states}.
 \tag{PA12}
```

All fifteen have connected bridgeless physical support by PA10
and CP. The remaining sixteen have all three coefficients nonzero.
Their support connectivity, a simultaneous improving patch or
an original smaller-graph return is not asserted. A finite
projective palette is not a bound on a physical core.

## 7. Exact scope and the next forcing question

This proof uses the actual smallest cubic nonflow, its physical
private-flow deletion return, the three-port partition tensor,
a global private-pair maximum and one finite third-flow minimum.
Every zero edge, original vertex equation and boundary incidence
is retained. The endpoint arguments distinguish a zero on one
edge from a zero row; no endpoint gains are inferred from a
global linear combination of private flows.

The reverse reference copy eliminates the third-pencil component
alternative of the earlier paid-agreement workpad by testing the
original global maximum. It needs no secondary objective or
quantitative agreement-excess hypothesis.

The remaining task is to use the simultaneous connected-support
constraints in the cographic representation to force an improving
physical operation, an actual separating cut or a smaller original
graph. The complete old GI12 negative family has not been compared
with these choices. No bound on $`P,U`$, a separator, original
graph order or finite irreducible cores follows from this note.

## Written-proof review

The author assembled and read the complete combined PA1–PA12
proof. The coordinating and three-flow reviewers independently
read all of its 316 lines at SHA-256
`3be0d711a7cc18140f452e3696913a02362fdfb6eae221f654f40d17e571f22b`
and passed. Their actual dependency reads included the complete
CP proof, ZT's deletion and private-witness passages, and the
arithmetic-channel partition argument. The original nonsingleton
exclusion and all zero-endpoint guards remain; no withdrawn
singleton-gain claim is used. The author, coordinating reviewer and
three-flow reviewer each read the entire saved proof and both
navigation diffs and passed. Scoped Markdown, all five local proof
targets, control-byte, EOF and whitespace checks passed. No numerical
test, new external theorem or Lean formalization is claimed.
