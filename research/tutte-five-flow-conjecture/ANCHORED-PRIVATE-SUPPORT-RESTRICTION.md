# Anchored private supports and a physical four-chain deletion

**Reviewed partial research, December 1, 2026.** The initial source is
an actual corrected allocation on the original simple cubic minimum
counterexample G, with two distinct poles p,q. The statements below
also survive restriction to a smaller INDUCED graph with a changed
affine boundary. They do not assert that this new boundary is zero,
that the induced graph is an admissible ordinary minimal counterexample,
or that the remaining graph has bounded order.

## 1. The literal source and its reusable affine form

Use the [actual corrected-allocation source](WEIGHTED-MIDDLE-POOL-RETURN.md#1-the-new-source-and-its-literal-boundary-profile).
Fix orientations of all original physical edges, and write B for the
tail-minus-head incidence matrix over $`\mathbb F_5`$. An allocation with edge sums
three gives the current $`j_e=2x(\mathrm{tail},e)-3`$. Its four possible values are
all nonzero in $`\mathbb F_5`$. The corrected totals $`d_A+\mathbf1_p-\mathbf1_q`$ therefore give

```math
Bj=2(e_p-e_q).\tag{APC1}
```

The [actual deletion guards](FULL-FOUR-PORT-RESPONSE.md#1-actual-source-and-deletion-guards)
and [every-edge private witness](FULL-FOUR-PORT-RESPONSE.md#5-every-physical-edge-is-essential-in-some-mixed-ratio-cover)
supply for EVERY physical edge f a flow $`\phi_f`$ with
boundary zero and unique zero f. Keep the original incidences and
independent labels of all these witnesses.

For clarity the subsequent argument is proved in the reusable form:
$`\Gamma`$ is a connected simple subcubic graph with at least three vertices;
p,q are distinct retained vertices; b is an arbitrary $`\mathbb F_5`$ boundary;
j is nowhere zero with $`Bj=b+c(e_p-e_q)`$, where $`c\ne0`$; and for each edge f
there is a $`\phi_f`$ with $`B\phi_f=b`$ and unique zero f. A nowhere-zero b-flow
is absent. Initially $`\Gamma`$=G, b=0 and c=2. No optimization of these
witnesses is required in this note.

Define $`X_f`$ by $`X_f(f)=0`$ and $`X_f(a)=\phi_f(a)-j_a`$ for $`a\ne f`$. Then

```math
BX_f=j_fa_f-c(e_p-e_q),\qquad \phi_f=j+X_f-j_fe_f.\tag{APC2}
```

where $`a_f`$ is the physical incidence column. Let U be the spanning
subgraph consisting of those a for which $`X_f(a)\ne0`$ for at least one f.
Thus every edge outside U has $`\phi_f(a)=j_a`$ for all $`f\ne a`$; its own private
witness still has value zero there. Such an edge is NOT deleted from
$`\Gamma`$, from APC2, or from any physical cut equation.

## 2. The common used support is connected and bridgeless

Project APC2 onto the component quotient of U. Its left side vanishes.
If U has any edge f, its projected $`a_f`$ vanishes, so the projected pole
column $`c(e_p-e_q)`$ vanishes. Then every original $`a_f`$ projects to zero.
Connectedness of $`\Gamma`$ implies that U has just one component.

If U has no edge, APC2 says that all nonzero $`j_fa_f`$ equal the same pole
column. Simplicity would force every physical edge to have endpoints
p,q, allowing at most one edge. This contradicts connectedness and
at least three vertices. Consequently U is connected.                 APC3

For a shore T put $`t=c(e_p-e_q)(T)`$, and put $`\sigma_a=a_a(T)`$ for each
physical crossing edge. Suppose $`\delta_U(T)`$ is a single edge e. For the
private index e, APC2 and $`X_e(e)=0`$ give $`t=j_e\sigma_e`$. For any private
index f INTERNAL to either shore, APC2 then forces

```math
X_f(e)=-j_e.
```

This makes $`\phi_f(e)=0`$ even though $`f\ne e`$, a contradiction. At least one
internal physical edge exists: the two bridge shores are U-connected
and the graph has at least three vertices. Thus U has no bridge.      APC4

Every vertex has U-degree at least two. Since $`\Gamma`$ is subcubic, the
unused physical edges $`E(\Gamma)\setminus E(U)`$ form a matching. This includes
all their original endpoint and boundary data; it is not a suppression
or a free replacement of those edges.

## 3. Every nonpole degree-two chain has at most four edges

A chain is a simple U-path $`e_1,\ldots,e_k`$ whose internal vertices have
U-degree two and avoid p,q. Orient the path from its first endpoint to
its last; let $`\alpha_i`$ be the signed reference current j on $`e_i`$ in this
path orientation. Every $`\alpha_i`$ belongs to $`\mathbb F_5^*`$.

Fix the private index $`f=e_i`$. At every internal chain vertex, every
incident edge outside the chain lies outside U and is different from f.
Its $`\phi_f`$ current equals j. Also $`B(\phi_f-j)=-c(e_p-e_q)`$, so the
difference has zero divergence at this vertex, including when the
vertex is incident to f. Therefore its signed current is constant
along the WHOLE chain. At f that constant is $`-\alpha_i`$. Hence

```math
\phi_{e_i}(e_l)=\alpha_l-\alpha_i.\tag{APC5}
```

in the path orientation, for every l. Since the only private zero is
$`e_i`$, $`\alpha_l\ne\alpha_i`$ whenever $`l\ne i`$. The $`\alpha_i`$ are pairwise distinct;
in particular

```math
k\le4.\tag{APC6}
```

This proof also allows an internal vertex of physical $`\Gamma`$-degree two:
there is then no unused third edge, and the same difference equation
applies. It does not use a zero ordinary boundary b at such a vertex.

For a private index f not among the chain edges, all its chain values
are nonzero. If in addition f is not incident to an internal chain
vertex, the same constant-difference argument applies. For a FOUR-edge
chain its four $`\alpha_i`$ exhaust $`\mathbb F_5^*`$. The only constant t for which
$`\alpha_i+t\ne0`$ for all four i is t=0. Thus

On a four-edge chain P, whenever f is neither a chain edge nor incident
to an internal chain vertex,

```math
\left.\phi_f\right|_{E(P)}=\left.j\right|_{E(P)}.\tag{APC7}
```

An unused edge f incident to a chain interior is an explicit exception:
its own private zero changes that third incidence, so it is NOT covered
by APC7. This guard is essential for the induced deletion below.

## 4. Simultaneous deletion of all four-chain interiors

Assume $`\Gamma`$ has girth at least eleven, as the initial physical graph
and every induced restriction do. Put $`H_0=\{p,q\}\cup\{v:\deg_U(v)=3\}`$.
The maximal chains obtained by removing $`H_0`$ cover E(U), are internally
vertex-disjoint, and end at $`H_0`$. A component of $`U-H_0`$ cannot be a closed
cycle, since U is connected and $`H_0`$ contains p,q. An edge-loop chain at
one $`H_0`$ vertex would be a physical cycle of length at most four:
APC5 uses only the internal vertices, so its propagation proof also
applies with the $`H_0`$ vertex as both endpoints. This contradicts girth.
Thus the chain endpoints are distinct. In the special case that U itself is a
cycle, its two p-to-q chains each have length at most four, giving a
cycle of length at most eight; that case is likewise impossible.        APC8

Let D be the union of interiors of all maximal four-edge chains, and
put $`H=V(\Gamma)\setminus D`$. The poles lie in H. We first prove $`U[H]`$ connected.

Take a four-chain P with endpoints s,t and two distinct chain-edge
private indices a,b. Formula APC5 says that $`\phi_a-\phi_b`$ is a nonzero
constant along all of P. Every unused physical edge agrees in these
two witnesses, since neither a nor b is unused. On every OTHER maximal
four-chain P', both private indices are disjoint from its interior:
maximal chains share only endpoints, and a,b belong to P. Therefore
APC7 makes $`\phi_a=\phi_b=j`$ on P'.

The difference $`\phi_a-\phi_b`$ is a literal circulation on $`\Gamma`$. Its
support is bridgeless: a bridge of the support would have a nonzero
sole crossing current on one shore, contrary to the shore sum. Its
support includes all of P. An edge of P lies on a support cycle; at
every internal vertex of P, only the two P edges can be in the support.
Thus that cycle uses all of P and supplies an s-to-t return path which
avoids P's interior. It also avoids every other four-chain interior,
since the difference vanishes on those chains and on all unused edges.
The return path is therefore a path in $`U[H]`$. Every deleted chain has
such a replacement path inside the SAME $`U[H]`$. Replacing these segments
in old U-walks proves $`U[H]`$ connected.                                  APC9

For every retained private index f in $`E(\Gamma[H])`$, no edge f is incident
to D. APC7 shows that $`\phi_f=j`$ on every deleted chain. Every other edge
incident to D is unused, and f is different from it; it also has value
j. Consequently every retained witness fixes j on ALL original edges
outside $`E(\Gamma[H])`$, including matching edges joining different deleted
chains or joining D to H. No such attachment is forgotten.

For v in H define the new boundary

```math
b_H(v)=b(v)-\sum_{a\in\delta_\Gamma(H,D)}B_{v,a}j_a.\tag{APC10}
```

Restriction of every retained $`\phi_f`$ gives a $`b_H`$-private witness on
$`\Gamma[H]`$, with unique zero f. The restricted reference satisfies

```math
B_Hj_H=b_H+c(e_p-e_q).
```

Conversely a nowhere-zero $`b_H`$ assignment on $`\Gamma[H]`$ extends by the
literal j currents on every omitted original edge. At a deleted vertex,
$`Bj=b`$ because the poles were retained. At a retained vertex, APC10 gives
the prescribed b. Thus it yields a nowhere-zero b assignment on $`\Gamma`$,
which is absent. More precisely, restriction and extension are inverse
between $`b_H`$ assignments and b assignments agreeing with j on all omitted
edges. No arbitrary old assignment is required to satisfy that exterior
condition. The return uses the new AFFINE boundary, not boundary zero. APC11

## 5. Iteration and exact limits

The induced graph $`\Gamma[H]`$ is connected by APC9, simple, subcubic and of
at least the old girth. Its boundary can spread to arbitrarily many
vertices. If it has at least three vertices, the retained witnesses and
reference satisfy precisely the reusable hypotheses of Section1.
The common used support must be RECOMPUTED using only retained private
indices; it is not asserted to equal $`U[H]`$. APC3--4 apply to that new
support. Whenever it again has a maximal four-chain, repeat APC9--11.
Each nonempty round removes vertices, so the process terminates.
The possible graph with at most two retained vertices is a separate
terminal case, not silently covered by APC3's contradiction.

At a nontrivial terminal state every nonpole degree-two chain in its
recomputed common support has at most THREE edges. All boundary vectors,
private indices and fixed-current attachment data are retained through
the actual compositions. The number of degree-three support vertices
and the number of these remaining chains are not bounded here.          APC12

In the unique-negative-shore setting one can additionally normalize the
initial family at a chosen physical boundary edge $`e=pq`$. With its poles
there, the actual allocation has boundary incidences 0/3, so removing
its nonzero current $`j_e`$ leaves a genuine private flow $`\phi_e`$. For every
$`f\ne e`$, scale a private zero-boundary flow so $`\phi_f(e)=j_e`$. This makes
e unused in U from the outset. This normalization is made ONLY in the
initial zero-boundary graph; arbitrary scalar rescaling is not licensed
for the later affine boundaries $`b_H`$.

The result is a physical boundary-problem reduction with a literal
lifting rule. It gives no preservation of the old weak-set optimum,
no zero-middle exchange, no bound on the terminal graph order, and no
ordinary-graph minimum contradiction. In particular the remaining
three-edge chains still have coupled physical attachments and cannot
be replaced by independent binary ports.

The [pair-supported continuation](PAIR-SUPPORTED-CRITICAL-RESTRICTION.md)
constructs every nonzero pair-error response in the original graph and
adds these witnesses to the common support. The same induced deletion
then preserves full vertex-identification criticality of its actual
pushed boundary, while retaining the order and objective limitations above.

## Written-proof review and remaining scope

The author derived and read the complete APC1–12 proof. The coordinating
reviewer and the three-flow reviewer independently read the entire held
draft and passed its mathematical argument, including the actual
FULL-FOUR-PORT-RESPONSE deletion/private-witness source, the unused-index
exception and the complete affine lifting rule. The reviewed source hash
is `35b7eae1dfe4087385c6653776228f437c0b6b37d9ca73e5dcbc0e452a56dbbf`.
The author, coordinating reviewer and three-flow reviewer have each read
the complete saved proof and navigation diff; all passed. No numerical test,
formal verification, external publication or finite-core theorem is claimed.
