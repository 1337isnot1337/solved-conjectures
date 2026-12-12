# An exact orientation-free criterion for a directed relay packet

For fixed balanced support sets, an exact family of Hall inequalities is equivalent to a physical directed relay packet. It eliminates the choice of orientation, retaining every boundary incidence and excluding the negative error vertex from the packet. Choosing the support sets remains unresolved; no repairing packet or order bound is inferred.

Keep the [actual seven-owner source and full weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness), with graph $`\Gamma`$ and missing boundary $`\beta`$. The potential is the directed exchange's full-class $`\Psi`$, not TM's different monochromatic-edge minimum. The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain.

## 1. Fixed data and the criterion

Fix a weak set $`A`$, write $`S=A`$ and $`U=V\setminus A`$, and suppose its extremal negative
core $`R`$ is contained in $`U`$. Let $`C`$ be its extremal exterior and $`O=V\setminus R`$.
Fix $`p`$ in $`R`$ and $`q`$ in $`C`$. An orientation $`D`$ with

```math
d_D=d_A+\mathbf1_p-\mathbf1_q
```

exists for every such pair: start with the [saved unit-defect orientation](DIRECTED-EXCESS-CORE-EXCHANGE.md#1-an-actual-orientation-for-every-weak-set), reverse a path
from its positive pole to $`p`$ inside $`R`$ and a path from $`q`$ to its negative
pole inside $`C`$. These disjoint paths transfer only the two errors.
Every negative shore is $`D`$-outclosed, so every physical edge of $`\delta(R)`$
is directed from $`O`$ into $`R`$.

Choose nonempty $`P`$ contained in $`R`$ such that every $`v`$ in $`P`$ has exactly three
physical incidences to $`O`$. Choose $`Q`$ contained in $`S\setminus R`$ with $`|Q|=|P|=k`$.
No exclusion of $`q`$ from $`Q`$ is assumed at this stage. All edges, including
those not eventually used by a packet, are counted physically. Put

```math
b(v)=d_A(v)-\mathbf1_{v=q}-e(v,R),\qquad
c_P(v)=b(v)+e(v,P)\quad(v\in O).
\tag{OF1}
```

The original orientation restricted to $`O`$ has outdegree $`b`$. In particular
$`b(v)`$ is a nonnegative integer and $`b(O)=e(O)`$. Also

```math
c_P(O)=e(O)+3k.
\tag{OF2}
```

The exact criterion is the following family of inequalities, including
empty and full $`X`$:

```math
3|Q\cap X|\le
\rho_A(R\cup X)+1-\mathbf1_{q\in X}+e(P,X)
\qquad(X\subseteq O).
\tag{OF3}
```

The following three statements are equivalent:

1. OF3 holds for every $`X`$ contained in $`O`$.
2. There is an orientation $`D_1`$ that agrees with $`D`$ on $`\Gamma[R]`$, reverses
   exactly the boundary edges incident with $`P`$, leaves all other edges of
   $`\delta(R)`$ unchanged, and has exact outdegree
   $`d_A+3\mathbf1_P-3\mathbf1_Q+\mathbf1_p-\mathbf1_q`$.
3. Some orientation with the old exact outdegrees has a DR packet with
   support sets $`P,Q`$: its $`P`$ stars use all three exterior incidences,
   its $`Q`$ divergences are three, and its other nonisolated vertices are
   neutral relays outside $`R\cup Q\cup\{q\}`$.

The implication from 1 to 3 will actually construct a packet in the
original arbitrarily chosen $`D`$ above. Thus the criterion is independent
of which old exact orientation was selected.

## 2. All outside demands and the exact Hall inequalities

After the prescribed boundary reversal, an outside vertex $`v`$ loses
$`e(v,P)`$ outgoing boundary incidences. To have the target in statement 2,
its internal outdegree in $`\Gamma[O]`$ must therefore be

```math
b_1(v)=b(v)+e(v,P)-3\mathbf1_Q(v)=c_P(v)-3\mathbf1_Q(v).
\tag{OF4}
```

Their sum is $`e(O)`$. At an inside vertex in $`P`$, its internal orientation
stays unchanged and all three exterior incidences become outgoing,
giving exactly the required increase three. At an inside vertex outside
$`P`$, nothing changes. These assertions also hold if $`p`$ belongs to $`P`$.

For any $`X`$ contained in $`O`$, using $`\rho_A(R)=-1`$ and the disjoint union identity
for $`R`$ and $`X`$ gives

```math
\begin{aligned}
b_1(X)-e(X)
&=\rho_A(X)-e(R,X)-\mathbf1_{q\in X}
                  +e(P,X)-3|Q\cap X|
\\ &=\rho_A(R\cup X)+1-\mathbf1_{q\in X}
                  +e(P,X)-3|Q\cap X|.
\end{aligned}
\tag{OF5}
```

Thus OF3 is precisely the induced-edge capacity criterion for an
orientation of $`\Gamma[O]`$ with outdegrees $`b_1`$. It includes all singleton
sets, and hence implies $`b_1(v)\ge0`$. Applying it to $`O\setminus\{v\}`$, with total $`e(O)`$,
also gives $`b_1(v)\le\deg_{\Gamma[O]}(v)`$. No negative or oversized endpoint
demand is silently admitted.

For completeness, make one node for every physical edge of $`\Gamma[O]`$
and $`b_1(v)`$ available slots at $`v`$. Match every edge node to an incident
vertex slot. Hall is equivalent to $`e(X)\le b_1(X)`$ for all vertex sets $`X`$:
every family of edge nodes has its edges contained in the induced graph
on its endpoint set. Total capacity $`e(O)`$ makes the matching use all
slots. Orient each edge away from its matched endpoint. This proves
1 implies 2, including integrality; necessity follows by counting
outgoing edges of an induced shore. Hence 1 and 2 are equivalent.

## 3. Recover a physical DR packet and exclude the old negative pole

Suppose statement 2 holds. Among its possible outside orientations $`D_1`$,
choose one minimizing disagreements with $`D`$. Let $`J`$ be the physical set of
all reversed edges, oriented as in $`D`$. Its inside $`R`$ edges are empty; its
boundary edges are exactly the full three-incidence stars at $`P`$. Put
$`A_1=(A\setminus Q)\cup P`$. Then

```math
d_{D_1}=d_{A_1}+\mathbf1_p-\mathbf1_q,\qquad
\mathop{\mathrm{div}}_{D|J}=-3\mathbf1_P+3\mathbf1_Q.
\tag{OF6}
```

The displayed orientation proves $`\rho_{A_1}(X)\ge-1`$ for every shore and
$`|A_1|=|A|`$, so $`A_1`$ is a member of the full weak class. In particular there
is no directed $`p`$-to-$`q`$ path in $`D_1`$: reversing one would realize the missing
$`\beta`$ boundary.

There is no $`D`$-directed cycle in $`J`$. Such a cycle cannot meet $`R`$, whose
$`J`$ incidences all point inward and end at $`P`$. A cycle in $`O`$ is directed
oppositely in $`D_1`$; reversing it preserves all exact $`D_1`$ outdegrees and all
fixed boundary incidences, while strictly decreasing disagreement.

All old $`R`$ vertices are still reachable from $`p`$ in $`D_1`$, because $`D_1[R]=D[R]`$.
Let $`Y`$ be the set of nonisolated $`J`$ vertices unreachable from $`p`$ in $`D_1`$.
It contains no $`P`$ vertex. No $`D_1|J`$ edge enters $`Y`$ from outside, so no $`D|J`$
edge leaves $`Y`$. Consequently

```math
3|Q\cap Y|=\mathop{\mathrm{out}}_{D|J}(Y)
              -\mathop{\mathrm{in}}_{D|J}(Y)\le0.
\tag{OF7}
```

There is no $`Q`$ vertex in $`Y`$, and equality forces no $`J`$ edge into or out of $`Y`$.
The finite subgraph $`J[Y]`$ has zero divergence at every vertex. If it had
an edge, following outgoing edges after entering a vertex would produce
a directed cycle. Acyclicity therefore makes $`J[Y]`$ edgeless, contrary to
the definition of $`Y`$. Thus $`Y`$ is empty.

Every nonisolated $`J`$ vertex is $`p`$-reachable in $`D_1`$. Since $`q`$ is not $`p`$-reachable,
$`q`$ is not a $`J`$ vertex. This also proves $`q`$ is not in $`Q`$, rather than assuming
that exclusion in OF3.

Every remaining $`J`$ vertex outside $`P\cup Q`$ is now outside $`R`$ and avoids
both error positions. It has divergence zero. Selected vertices have
indegree in $`D`$ at most one; unselected vertices have outdegree at most one.
Its positive $`J`$ degree is therefore exactly two, with one incoming and
one outgoing incidence. These are precisely the [physical neutral relays](DIRECTED-EXCESS-CORE-EXCHANGE.md#5-the-physical-relay-patch).
All physical incidences outside $`J`$ remain in $`\Gamma`$. This proves 2 implies 3.

Conversely, reverse a DR packet satisfying statement 3. Its $`P`$ stars are
all the physical boundary incidences at $`P`$ because there are exactly three
of them. No other packet edge touches $`R`$. The new orientation has precisely
statement 2's fixed boundary and target degrees. If the old orientation
used in statement 3 differs from the initially fixed $`D`$ on $`\Gamma[R]`$, replace
this internal orientation by $`D[R]`$. Every old exact orientation directs all
of $`\delta(R)`$ inward and has the same prescribed internal outdegrees on $`R`$;
the replacement therefore preserves every new full outdegree and boundary
incidence. It now satisfies statement 2 literally. Restricting it to $`O`$
gives OF4 and hence OF3. This completes both directions.

At a minimum of $`\Psi`$, the [relay potential decrease](DIRECTED-EXCESS-CORE-EXCHANGE.md#7-physical-energy-and-the-cost-of-retaining-the-relays) excludes statement 3. Therefore
for every such balanced nonempty $`P,Q`$ there is an actual outside shore $`X`$
with

```math
3|Q\cap X|\ge
\rho_A(R\cup X)+2-\mathbf1_{q\in X}+e(P,X).
\tag{OF8}
```

This is a global cut certificate for each fixed choice, not a common
certificate for all choices of $`P,Q`$.

## 4. The remaining selection problem is whole triples

For fixed $`P`$, give $`v`$ in $`O`$ exactly $`c_P(v)`$ labelled slots. Consider the
transversal matroid whose independent slot sets can be matched into
distinct physical edges of $`\Gamma[O]`$, with adjacency determined by
incidence at $`v`$. Its rank is $`e(O)`$, because the old $`b`$-orientation supplies
such a matching. By OF2 its dual has rank $`3k`$.

At a selected candidate $`v`$ with $`c_P(v)\ge3`$ choose three distinguished
slots as its group $`G_v`$. Slots at one vertex have identical adjacency, so
this choice is immaterial. There are no candidate groups at other
vertices. Then OF3 for a $`k`$-element $`Q`$ is equivalent to the dual having
the basis that is the union of the groups $`G_v`$, $`v`$ in $`Q`$. Indeed deleting
those groups leaves exactly $`b_1(v)`$ slots at each vertex, and its complement
is a basis of the original transversal matroid exactly when all physical
edges can be matched to those remaining slots.

This is a whole-three-slot selection condition. It is not reduced here
to ordinary maximum flow, ordinary matroid intersection, or a claim that
every dual basis can be partitioned into the designated groups. If OF3
fails for every $`Q`$, the obstructing shore from OF8 may depend on $`Q`$.
No uniform size bound or forced admissible choice is obtained.

Finally, contracting $`R`$ in the [original boundary-critical graph](GAMMA-BOUNDARY-RIGIDITY.md#3-every-original-bag-credit-must-be-zero) does not
directly provide the boundary pattern used above. The old all-inward
orientation has total divergence $`\beta(R)-1`$ modulo three. Reversing a
boundary edge changes it by two. A flow of the $`\beta`$-quotient must
therefore have an outward-boundary count congruent to two modulo three,
relative to the all-inward pattern. The same-error DR patterns reverse
$`3k`$ incidences and remain in the zero residue class instead. Individual
owners and every physical boundary edge must be retained in any argument
bridging this endpoint debt.

The [collective component selection](COLLECTIVE-EXCESS-COMPONENT-CONGRUENCES.md) gives at most seven exceptional vertices and eight eligible paths inside a monochromatic unselected core. With at least thirty-two eligible vertices, it chooses balanced support sets satisfying every outside-component total and avoiding the negative pole. Singleton and proper-shore Hall inequalities remain to be proved.

A [selected-relay rank condition](SELECTED-RELAY-RANK-AUGMENTATION.md) instead constructs a complete physical packet and hence all OF3 inequalities when its strict threshold holds. Predecessor basins supply three selected-to-core arms at all but at most three eligible vertices; a signed even-cycle calculation excludes purely neutral witnesses. At a potential minimum the exact component-rank inequality must hold for every such arm system. A violation of that inequality, and an order bound, remain unforced.

## Written-proof review

The coordinating and independent five-flow reviewers read the complete actual OF1–OF8 proof and its saved UB/DJ/DR dependencies. Both passed the prescribed-pole transfer, outside demand and Hall identities, physical disagreement-cycle removal, negative-pole exclusion, converse with the fixed internal orientation, whole-three-slot basis equivalence and quotient charge distinction. The author and both reviewers then completed actual saved-file and navigation reads and passed the final package. No numerical test, formal verification, packet-existence or order conclusion is claimed.
