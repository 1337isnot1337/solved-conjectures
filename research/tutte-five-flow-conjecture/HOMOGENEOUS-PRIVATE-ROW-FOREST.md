# Homogeneous private rows form a forest

**Reviewed structural research, 2026-12-01.** Choose one actual
private flow for every edge of the original smallest cubic nonflow.
Vertices where all the chosen nonzero local rows have one common
minority type induce a forest. Their number is at most the rank
of the actual private-flow matrix, hence at most $`n/2+1`$.
At least $`n/2-1`$ vertices therefore have multiple minority types.
These conclusions hold for any full private family, including the
[globally normalized family](GLOBAL-PRIVATE-FLOW-FAMILY.md).
They do not bound the mixed region from above or give a finite core.

## 1. Actual private witnesses and the cycle gains

Use the [original simple cubic source](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards)
and its [literal private-edge witnesses](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover).
For every physical edge $`a`$, choose $`f_a\in\Omega_a`$,
whose exact zero set is $`\{a\}`$. Fix orientations of the
original edges. Write $`n=|V(G)|`$ and $`m=3n/2`$. The source
is connected and has girth at least eleven, so it is triangle-free
and $`n\ge12`$.

Call a vertex $`v`$ homogeneous if all the $`m-3`$ family rows
indexed by edges not incident with $`v`$ are proportional.
They have three nonzero entries. Equivalently, exactly one of the
[three minority counts](GLOBAL-PRIVATE-FLOW-FAMILY.md#4-the-simultaneous-conclusion-and-exact-local-score)
$`k_j(v)`$ is positive. Let $`H`$ be the homogeneous vertices
and $`B=V(G)\setminus H`$. Put $`g=|H|`$ and $`b=|B|`$.
At each $`v\in H`$, choose a representative $`R_v`$ of the
common nonzero conserved row. Its nonzero scalar is irrelevant.

Suppose $`C=(v_0,\ldots,v_{\ell-1})`$ is an induced cycle
in $`G[H]`$. It is also induced in $`G`$. Let $`a_i`$ be
the third physical edge at $`v_i`$; each has exactly one endpoint
on $`C`$. Their exterior endpoints may coincide, but the edges
and private witnesses remain distinct. Orient $`C`$ cyclically
and put

```math
 q_i=-\frac{R_{v_i}(\mathrm{next})}{R_{v_i}(\mathrm{prev})}.
```

A nonzero conserved cubic $`\mathbb F_5`$ row has repeated value
$`t`$ and minority $`-2t`$. Thus $`q_i\in\{2,3,4\}`$,
and in particular $`q_i\ne1`$. For any actual current nonzero
on every edge of $`C`$, the product of its corresponding outward
ratios is one: each edge value occurs at its two endpoints with
opposite outward signs.

The actual private flow $`f_{a_i}`$ has exactly one exceptional
row on $`C`$, at $`v_i`$. At every other cycle vertex its row
is on the common line. At $`v_i`$ the third current is zero,
so the two cycle currents are opposite and its ratio is one.
Consequently

```math
 \prod_{j\ne i}q_j=1\quad\text{for every }i.
```

Writing $`Q_C=\prod_iq_i`$ gives $`Q_C=q_i`$ for every $`i`$.
All gains equal one $`q\in\{2,3,4\}`$, and

```math
 q^{\ell-1}=1,\qquad \prod_iq_i=q\ne1.
 \tag{HF1}
```

No independent local flow choices were made. A different actual
indexed private witness supplies each one-exception equation.

## 2. The cycle would be a physical vertex cover

There can be no original edge $`a`$ with both endpoints outside
$`C`$. Its private flow $`f_a`$ would have all its cycle rows
on the common lines and would be nonzero on every cycle edge.
Its ratio product would equal $`q\ne1`$, contradicting the
actual current cancellation. Thus

```math
 E\bigl(G[V(G)\setminus V(C)]\bigr)=\varnothing.
 \tag{HF2}
```

This covers all original vertices, homogeneous or not. Since
$`C`$ is induced, every edge of $`G`$ is either a cycle edge
or one of its third edges. No exterior incidence has been discarded.

## 3. Consecutive private witnesses force an impossible tiny support

Write $`e_i`$ for the cycle edge from $`v_i`$ to $`v_{i+1}`$,
with indices modulo $`\ell`$. Reorient these edges cyclically
for this calculation, and orient every third edge outward from
$`C`$. All currents can then be returned to the fixed reference
orientations.

For each $`t`$, rescale the actual $`f_{a_t}`$ so its current
on $`e_t`$ is one. Denote the resulting cycle and third-edge
currents by $`x_i^{(t)}`$ and $`y_i^{(t)}`$. At every
$`v_i\ne v_t`$, the common ratio gives
$`x_i^{(t)}=q x_{i-1}^{(t)}`$. At $`v_t`$, its private zero
gives $`x_t^{(t)}=x_{t-1}^{(t)}=1`$. Therefore the complete
cycle and cut currents are

```math
 \begin{gathered}
 x_{t+r}^{(t)}=q^r\quad(0\le r\le\ell-1),\qquad y_t^{(t)}=0,
 \\ y_{t+r}^{(t)}=(1-q)q^{r-1}\quad(1\le r\le\ell-1).
 \end{gathered}
 \tag{HF3}
```

The final value is consistent because $`q^{\ell-1}=1`$.
Each rescaling is legitimate: all cycle currents are nonzero
and the literal private zero is unchanged.

Take consecutive indices $`t,t+1`$ and form the conserved current
$`h=f_{a_t}-qf_{a_{t+1}}`$, using these normalized actual flows.
HF3 gives

```math
 \begin{gathered}
 h(e_t)=1-q,\qquad h(e_i)=0\quad(i\ne t),
 \\ h(a_t)=q-1,\qquad h(a_{t+1})=1-q,
 \\ h(a_i)=0\quad(i\notin\{t,t+1\}).
 \end{gathered}
 \tag{HF4}
```

For $`i\ne t`$ the cycle formulas agree after multiplying the
second flow by $`q`$; at $`i=t`$ their values are $`1,q`$.
The third-edge differences also follow from
$`y_i=x_{i-1}-x_i`$. All three displayed surviving currents are
nonzero because $`q\ne1`$.

HF2 says these exhaust every original edge. The support of $`h`$
therefore consists of exactly $`e_t,a_t,a_{t+1}`$. The two
third edges are distinct because $`C`$ is induced. If their
outside endpoints differ, each has a single nonzero incident
support edge, violating conservation. If they coincide, the three
physical edges form a triangle, excluded by the source. Either
case is impossible. This is a literal circulation on $`G`$,
not a response-equivalent smaller representative.

Every cycle of $`G[H]`$ contains an induced cycle, by taking
a shortest one. We have proved

```math
                         G[H]\text{ is a forest}.
 \tag{HF5}
```

Let $`c`$ count the components of this forest, including isolated
vertices, and set $`c=0`$ if $`H`$ is empty. Its exact physical
boundary count is

```math
 \begin{gathered}
 e(G[H])=g-c,\qquad
 |\delta_G(H)|=3g-2e(G[H])=g+2c\le3b,
 \\                         4b\ge n+2c.
 \end{gathered}
 \tag{HF6}
```

Every boundary edge uses an incidence at $`B`$, including repeated
attachments to one such vertex. This bounds the forest by its
actual exterior incidences, without bounding $`b`$ from above.

## 4. Actual star rows bound the homogeneous region by family rank

Let $`A`$ be the $`m\times m`$ matrix over $`\mathbb F_5`$
whose column $`a`$ is the chosen $`f_a`$ in the fixed edge
orientations, and put $`r=\mathop{\rm rank}(A)`$. Its diagonal
is zero and every off-diagonal entry is nonzero. Every column lies
in the original cycle space, so

```math
                    r\le m-n+1=\frac n2+1.
 \tag{RK1}
```

At homogeneous $`v`$, let $`L_v`$ be the common row line in
the two-dimensional plane
$`P_v=\{x\in\mathbb F_5^3:\sum_i x_i=0\}`$.
Choose a nonzero linear functional $`\ell_v`$ on $`P_v`$
with kernel $`L_v`$, extend it to $`\mathbb F_5^3`$, and
apply it to the complete outward row of every column $`f_a`$.
The resulting row vector $`\tau_v`$ belongs to the row space
of $`A`$: it is an actual linear combination of the three
edge rows, with their outward signs retained. This is the precise
row-space construction used below.                         (RK2)

If $`a`$ is not incident with $`v`$, homogeneity gives
$`\tau_v(a)=0`$. If $`a`$ is incident, $`f_a(v)`$ has
exactly that coordinate zero and its other two coordinates
nonzero and opposite. It cannot belong to $`L_v`$, whose
nonzero members have all three entries nonzero. Hence

```math
 \mathop{\rm supp}(\tau_v)
   =\{\text{the three original edge indices incident with }v\},
 \qquad \tau_v(a)\ne0\text{ on all three}.
 \tag{RK3}
```

No symmetry of $`A`$, scalar-field extension or independent local
row choice is assumed. These are physical column indices, not
arbitrary cycle-space coordinates.

If $`B`$ is nonempty, the rows $`\{\tau_v:v\in H\}`$
are linearly independent. In a relation
$`\sum_{v\in H}c_v\tau_v=0`$, each component of $`G[H]`$
has an edge $`vw`$ to $`B`$, by connectedness of $`G`$.
Its column equation is $`c_v\tau_v(vw)=0`$, so $`c_v=0`$.
For any edge $`vu`$ inside that component, the equation then
forces $`c_u=0`$. Propagation proves every coefficient zero;
isolated homogeneous vertices are covered by the boundary step.
Thus

```math
                         g\le r\quad\text{if }B\ne\varnothing.
 \tag{RK4}
```

The all-homogeneous case is also impossible by a rank argument
independent of HF5. A relation among all $`n`$ star rows is
determined by its coefficient at one root: each nonzero two-ended
column equation propagates the next coefficient through connected
$`G`$. The relation space has dimension at most one. RK1–RK2
would therefore give $`n-1\le r\le n/2+1`$, or $`n\le4`$,
contrary to the source. Hence $`B\ne\varnothing`$ and

```math
 |H|\le r\le\frac n2+1,\qquad
 |B|=n-|H|\ge n-r\ge\frac n2-1.
 \tag{RK5}
```

The chosen zero at each physical edge supplied every nonzero star
entry in RK3. This is not a generic rank bound for arbitrary
zero-diagonal matrices over a fixed field.

## 5. Exact scope and written-proof review

The homogeneous region is a forest with the physical boundary
identity HF6, and the actual private-flow matrix gives RK5.
These theorems require no maximizing objective, so they apply to
any full family, including the globally normalized one. They
neither bound the matrix rank or $`|B|`$ from above nor construct
a majority flow, an ordinary smaller nonflow or a finite core.
No GI12 minimum or stronger designated-pair objective is transferred.

The author derived and read the complete HF1–HF6 and RK1–RK5
proofs. The coordinating and three-flow reviewers independently
read both entire drafts and passed, at SHA-256
`91a7749b15e94ee09716d7ba0d3971a8dad42df5ec44d26a52ba27af12083db0`
and
`e0a5c3d53736565c4a0862af6afddb2e4099d7031068473accf100109839176c`.
The three-flow reviewer reopened the saved GF source and row
classification and ZT's deletion and private-witness passages.
The coordinating reviews used that already reviewed physical source.
Both checked the exact consecutive-witness currents, every physical
exterior edge, star-row supports and the all-homogeneous exception.
The author read the entire combined saved proof and both navigation
diffs. Scoped Markdown, repair idempotence, all four proof targets,
inline delimiters, control bytes, EOF and whitespace checks passed.
The coordinating and three-flow reviewers each read the entire saved
proof and both navigation diffs and passed. The three-flow reviewer
also verified all three exact file hashes and four local targets.
No new external theorem, numerical test or Lean formalization is claimed.
