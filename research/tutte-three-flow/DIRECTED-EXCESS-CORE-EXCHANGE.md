# Directed excess-core exchanges with physical relays and quintic merges

Reversing an actual directed patch extends the [cubic exchange](EXCESS-CORE-CUBIC-EXCHANGE.md) to selected trees and unicyclic pieces, and then to neutral directed paths of either colour. Both orientation errors remain fixed. The entire negative family is filtered exactly and the potential strictly decreases. Every unused physical incidence remains, including branches attached to neutral paths. A rooted extension also permits ordinary unselected quintic vertices using all five incidences as four-in, one-out merges.

The argument does not force a patch, bound the original graph or suppress a physical path. The [original conditional source gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates) remain.

## 1. An actual orientation for every weak set

Use the [saved graph, missing boundary and weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness), with residuals

```math
 d_A(v)=1+3\mathbf1_A(v)-\mathbf1_N(v),\qquad
 \rho_A(X)=d_A(X)-e(X)\ge-1,\qquad \rho_A(V)=0.
 \tag{DJ1}
```

Write $`S=A`$, $`U=V\setminus A`$ and let $`\mathcal B,R,W,C,Z`$ have their saved meanings. There is a negative shore for every $`A\in\mathcal U`$.

Fix any $`p\in R`$. Increase its target capacity by one. Every induced-edge Hall inequality now holds: a previously negative shore contains $`p`$, and every other shore already had nonnegative residual. Match all physical edges to endpoints with these integer capacities, as in [UB2](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness). Their total is $`|E|+1`$, so exactly one vertex $`q`$ has one unused capacity. Orient each edge away from its matched endpoint. This gives

```math
 d_D=d_A+\mathbf1_p-\mathbf1_q,\qquad
 \rho_A(X)=\mathop{\mathrm{out}}_D(X)-\mathbf1_{p\in X}+\mathbf1_{q\in X}.
 \tag{DJ2}
```

The vertices $`p,q`$ are distinct, since otherwise $`D`$ would realize the missing boundary. For every old negative shore $`B`$, DJ2 forces

```math
 p\in B,\quad q\notin B,\quad \mathop{\mathrm{out}}_D(B)=0.
```

Thus $`q\in C`$. Conversely these three conditions characterize the negative shores.

It follows that $`R`$ is exactly the set reachable from $`p`$ in $`D`$. Indeed every negative shore is closed and contains $`p`$; the reachable set itself is closed, avoids $`q`$, and hence is negative. Similarly $`C`$ is the set from which $`q`$ is reachable. No prescribed choice of $`q`$ is asserted.

## 2. The directed patch and its exact response

Suppose $`R\subseteq U`$. Choose nonempty sets

```math
 P\subseteq R,\qquad Q\subseteq S\setminus R,\qquad |P|=|Q|=k.
```

Let $`J`$ be a physical subgraph with vertex set $`P\cup Q`$ such that:

* every vertex of $`P`$ has exactly three incident $`J`$ edges, all joining it to $`Q`$;
* edges inside $`Q`$ are allowed;
* every vertex of $`Q`$ has divergence three in the orientation of $`J`$ inherited from $`D`$.

These three incidences are automatically directed from $`Q`$ into $`P`$, because $`R`$ is closed in $`D`$. The divergence convention is outgoing minus incoming edges. In particular,

```math
 \mathop{\mathrm{div}}_{D|J}(v)=-3\quad(v\in P),\qquad
 \mathop{\mathrm{div}}_{D|J}(v)=3\quad(v\in Q).
 \tag{DJ3}
```

There are no $`P`$--$`P`$ edges in $`J`$. All incidences and divergences are physical, not an abstract quotient.

Reverse every edge of $`J`$ to obtain $`D'`$, and put $`A'=(A\setminus Q)\cup P`$. Reversing a subgraph changes a vertex's outdegree by minus its old divergence there. Hence

```math
 d_{D'}=d_D+3\mathbf1_P-3\mathbf1_Q
       =d_{A'}+\mathbf1_p-\mathbf1_q.
 \tag{DJ4}
```

The two error positions are unchanged. DJ2 with $`D'`$ proves $`\rho_{A'}(X)\ge-1`$ for every shore, so $`A'\in\mathcal U`$. Its negative family is nonempty by the missing-boundary assumption.

All edges of $`D[R]`$ were untouched, so every old vertex of $`R`$ is still reachable from $`p`$. Every vertex of $`Q`$ is also reachable. Otherwise let $`Y`$ be the nonempty set of unreachable vertices of $`Q`$. All $`J`$ vertices outside $`Y`$ are reachable, including all of $`P`$. No $`D'|J`$ edge enters $`Y`$ from outside. Therefore no old $`D|J`$ edge leaves $`Y`$, contrary to

```math
 3|Y|=\sum_{v\in Y}\mathop{\mathrm{div}}_{D|J}(v)
      =\mathop{\mathrm{out}}_{D|J}(Y)-\mathop{\mathrm{in}}_{D|J}(Y)\le0.
```

Thus each new negative shore contains $`R\cup Q`$.

For such a shore, all of $`P,Q`$ lie inside, so its demand sum changes by zero. It is therefore old negative. Conversely, an old negative shore contains all of $`P`$ and changes residual by $`3(k-|B\cap Q|)`$. We obtain the exact equality

```math
 \mathcal B(A')=\{B\in\mathcal B(A):Q\subseteq B\}.
 \tag{DJ5}
```

In particular $`Q\subseteq W`$, since this family is nonempty, and

```math
 R'\supseteq R\cup Q,\qquad W'\subseteq W,\qquad
 C'\supseteq C,\qquad |Z'|\le |Z|-k.
 \tag{DJ6}
```

This argument does not assume $`Q\subseteq W`$ in advance. If a proposed patch included $`q`$, DJ4 and the reachability argument would instead contradict the missing-boundary assumption, so no such patch exists in the source.

## 3. Exact potential decrease, with all internal edges retained

Retain the full-class potential from ECX:

```math
 m(A)=\#\{\text{monochromatic physical edges}\},\qquad
 q(A)=|M\cap S|+|N\cap U|,\qquad
 E=m+q,\qquad \Psi=E+2|Z|.
 \tag{DJ7}
```

Here the pole $`q`$ in DJ2 and the function $`q(A)`$ are different objects.

Write $`d_m(v)`$ for the number of same-colour neighbours before the flip. [Minimality of the old negative shore](UNIT-DEFECT-BOUNDARY-BISECTION.md#2-extremal-negative-shores-and-their-boundary-colours) gives

```math
 \deg_R(v)\ge2-\mathbf1_N(v)\quad(v\in P).
```

The three $`J`$ incidences leave $`R`$, so

```math
 \deg_R(v)\le\deg_\Gamma(v)-3
            =2-\mathbf1_M(v)-\mathbf1_N(v).
```

Consequently $`M\cap P=\varnothing`$, equality holds at every vertex, and the $`J`$ incidences exhaust all edges from $`P`$ to outside $`R`$. In particular

```math
 d_m(v)=2-\mathbf1_N(v)\quad(v\in P),\qquad
 e_\Gamma(P,Q)=3k.
 \tag{DJ8}
```

This statement also excludes any unused edge from $`P`$ into a same-colour middle branch.

The physical graph $`\Gamma[P]`$ has maximum degree two and no cycle. A cycle would use both $`R`$ incidences of each of its vertices, contain no minority owner, and be a whole connected component of $`\Gamma[R]`$. Connectedness of $`R`$ would give $`R=P`$ equal to that cycle, contradicting $`\rho_A(R)=-1`$. Hence it is a nonempty forest of paths, and

```math
 e(P)=k-c_P,\qquad c_P\ge1.
```

The complete flip formula is

```math
 \Delta m=
 \sum_{P\cup Q}\deg_\Gamma(v)
 -2\sum_{P\cup Q}d_m(v)
 -2e(P,Q)+2e(P)+2e(Q).
 \tag{DJ9}
```

Both internal-edge corrections are present. Substituting DJ8 and
$`\Delta q=-|N\cap P|-|M\cap Q|+|N\cap Q|`$ gives

```math
 \Delta E=2\left(e(P)+e(Q)-|M\cap Q|-\sum_{v\in Q}d_m(v)\right).
```

All $`e(Q)`$ and $`d_m`$ counts are in the original physical graph. They include edges not selected for $`J`$. Since $`Q\subseteq S`$,

```math
 \sum_{v\in Q}d_m(v)=2e(Q)+e(Q,S\setminus Q).
```

Combining this with DJ6 yields

```math
 \Delta\Psi\le
 -2\left(c_P+|M\cap Q|+e(Q)+e(Q,S\setminus Q)\right)
 \le-2.
 \tag{DJ10}
```

Therefore a minimum of $`\Psi`$ over the entire weak class excludes every directed patch described in Section 2. This does not inherit TM's separate monochromatic-edge minimum.

## 4. The larger permitted patch family

The new condition is strictly broader in form than requiring $`J`$ cubic and bipartite. At a vertex of $`Q`$, divergence three and maximum physical degree five imply exactly two possibilities:

* $`J`$ degree three, with all three incidences outgoing;
* $`J`$ degree five, with four outgoing and one incoming incidence.

The second possibility is confined to an ordinary degree-five vertex and uses all its physical incidences. Since every $`P`$--$`Q`$ edge is directed out of $`Q`$, the indegree in $`D[J[Q]]`$ is zero or one. Thus each connected component of $`J[Q]`$ is a tree oriented away from its unique indegree-zero vertex, or a unicyclic graph whose directed cycle has trees oriented away from it. In the tree case the root has $`J`$ degree three; all other vertices have full physical degree five. In the unicyclic case every vertex has full physical degree five. A degree-three root may retain at most two physical incidences outside $`J`$; these are not discarded.

These descriptions concern $`J[Q]`$, not necessarily the induced graph $`\Gamma[Q]`$. Additional physical edges between roots or other retained vertices remain in DJ9--DJ10. The cubic exchange is the case with no $`Q`$--$`Q`$ edges.

The argument supplies a larger legal move family and an exact obstruction at a full-class potential minimum. It does not prove that such a directed patch exists, bound the remaining same-colour branches, suppress a physical tree, or return a smaller graph to an original minimized class.

## 5. The physical relay patch

Retain the actual orientation, error positions and full-class potential from Sections 1–3. Assume $`R\subseteq U`$. Choose nonempty balanced $`P\subseteq R`$, $`Q\subseteq S\setminus R`$, with $`|P|=|Q|=k`$, and a relay set

```math
T\subseteq V\setminus(R\cup Q\cup\{q\}).
```

Let $`J`$ be a physical subgraph on $`P\cup Q\cup T`$ with:

* exactly three incidences at every $`P`$ vertex, all leaving $`R`$;
* divergence $`+3`$ at each $`Q`$ vertex;
* divergence zero and positive degree at every $`T`$ vertex.

All divergences use the original orientation $`D`$. Since $`R`$ is closed, all three $`P`$ incidences point into $`P`$, so its $`J`$ divergence is $`-3`$. No $`J`$ edge lies inside $`R`$.

For $`v\in T\cap S`$, its original indegree is

```math
 \deg_\Gamma(v)-d_D(v)=1-\mathbf1_M(v)\le1.
```

For $`v\in T\cap U`$, its original outdegree is

```math
 d_D(v)=1-\mathbf1_N(v)\le1.
```

Neither formula has an error term, because $`T`$ avoids $`p\in R`$ and $`q`$. Zero divergence and positive $`J`$ degree therefore force every relay to have exactly one incoming and one outgoing $`J`$ incidence. In particular it has $`J`$ degree two. A component of $`J`$ consisting only of relays is a directed cycle. Delete all such components from $`J`$ and $`T`$; this changes neither $`P,Q`$ nor their divergences. The remaining relay pieces are actual directed paths with endpoints in $`P\cup Q`$. Since $`P`$ has no outgoing $`J`$ edge, each such path starts in $`Q`$ and ends in $`P`$ or $`Q`$.

```math
 \mathop{\mathrm{div}}_{D|J}=-3\mathbf1_P+3\mathbf1_Q,\qquad
 \deg_J(t)=2\quad(t\in T).
 \tag{DR1}
```

The paths retain all physical intermediate vertices. No suppression or arbitrary re-pairing is performed.

## 6. Weak membership and the entire negative family with relays

Reverse all $`J`$ edges and flip only $`P,Q`$, leaving every relay's colour unchanged. As in DJ,

```math
 A'=(A\setminus Q)\cup P,\qquad
 d_{D'}=d_{A'}+\mathbf1_p-\mathbf1_q.
 \tag{DR2}
```

Thus $`A'`$ is weak on every shore. It still has a negative shore, by the fixed missing boundary.

All old $`R`$ remains reachable from $`p`$ because $`D[R]`$ was untouched. Let $`Y`$ consist of all $`J`$ vertices not reachable from $`p`$ in $`D'`$. It contains no $`P`$. No reversed edge enters it, so no old $`J`$ edge leaves it. Summing old divergences gives

```math
 3|Y\cap Q|=\mathop{\mathrm{out}}_{D|J}(Y)-\mathop{\mathrm{in}}_{D|J}(Y)\le0.
```

Hence $`Y\cap Q=\varnothing`$. The divergence sum is then zero, so there are also no old $`J`$ edges entering $`Y`$. Every vertex of $`Y`$ is a one-in/one-out relay. Thus $`Y`$ is a union of isolated relay-cycle components, already deleted. It is empty.

Every new negative shore is closed in $`D'`$ and contains $`p`$, so it contains $`R\cup Q\cup T`$. Its target demand sum agrees with the old one because it contains all balanced $`P,Q`$. It was therefore old negative. Conversely, an old negative shore contains $`P`$, so it remains negative exactly when it contains $`Q`$. Consequently

```math
 \mathcal B(A')=\{B\in\mathcal B(A):Q\subseteq B\},\qquad
 R'\supseteq R\cup Q\cup T,\quad W'\subseteq W.
 \tag{DR3}
```

Since the family is nonempty, $`Q\cup T\subseteq W\setminus R`$ follows rather than being assumed. In particular

```math
 |Z'|\le|Z|-k-|T|.
 \tag{DR4}
```

This also rules out any candidate whose new reachable region would contain the fixed error $`q`$.

## 7. Physical energy and the cost of retaining the relays

Put $`T_S=T\cap S`$ and $`T_U=T\cap U`$. The three physical incidences leaving each $`P`$ vertex still saturate its available exterior degree. DJ's argument gives

```math
 M\cap P=\varnothing,\qquad
 \deg_R(v)=2-\mathbf1_N(v),\qquad e(P)=k-c_P,\quad c_P\ge1.
```

Unlike DJ, some exterior incidences now meet unselected relays. The exact replacement of DJ8 is

```math
 \sum_{v\in P}d_m(v)=2k-|N\cap P|+e(P,T_U),\qquad
 e(P,Q)=3k-e(P,T).
 \tag{DR5}
```

Every edge in these identities is physical. Saturation ensures there are no additional exterior incidences of $`P`$ outside $`Q\cup T`$.

Apply the full physical flip formula DJ9 to the flipped vertices $`P\cup Q`$ only. Relay colours do not change. Substitution of DR5 gives

```math
 \Delta E
 =2\left(e(P)+e(Q)-|M\cap Q|-\sum_{v\in Q}d_m(v)\right)
   +2e(P,T_S).
```

The correction involves only selected relays: the contribution from an unselected relay cancels against its old monochromatic incidence at $`P`$. All physical $`Q`$--$`Q`$ edges, including those outside $`J`$, remain in $`e(Q)`$ and $`d_m`$.

Every edge from $`T_S`$ to $`P`$ points out of the relay in the old orientation and belongs to $`J`$. A relay has only one outgoing $`J`$ incidence. Thus $`e(P,T_S)\le|T_S|`$. Combining DR4 with
$`\sum_Qd_m=2e(Q)+e(Q,S\setminus Q)`$ yields

```math
 \begin{aligned}
 \Delta\Psi
 &\le-2\left(c_P+|M\cap Q|+e(Q)+e(Q,S\setminus Q)
                  +|T|-e(P,T_S)\right)
 \\ &\le-2(c_P+|T_U|)\le-2.
 \end{aligned}
 \tag{DR6}
```

In particular arbitrarily long directed relay paths do not spend the strict potential decrease; their old middle vertices supply the required cost.

## 8. What the relay exchange does and does not force

At a full-class $`\Psi`$ minimum, no patch satisfying DR1 exists, for any actual unit-defect orientation supplied by DJ. The statement contains DJ when $`T`$ is empty. It also handles same-colour $`R`$ tails when a physical path through them is selected as part of $`J`$.

The unused edges at every relay remain in the original graph and in its shore residuals. Neither a path contraction nor a smaller original-minimum graph is asserted. The theorem does not force simultaneous paths, a balanced collection of branch vertices, or a patch meeting all three exterior incidences of a chosen $`P`$ vertex. Those are the next global existence questions.

The [orientation-free criterion](ORIENTATION-FREE-RELAY-CRITERION.md) tests a fixed balanced pair of support sets by exact outside Hall inequalities. It is equivalent to a physical relay packet over the whole old outdegree class, with the negative error vertex excluded. Choosing the support sets remains a whole-three-slot selection problem.

## 9. Rooted full-quintic merges outside the core

The physical exchange also permits ordinary unselected quintic vertices to use all five incidences as four-in, one-out merges. This is a larger move family; its rootedness hypothesis is explicit and its existence is not forced.

Retain $`A,S,U,R,p,q,D`$ and the full-class potential. Choose nonempty eligible $`P_R\subseteq R`$, ordinary degree-five vertices $`P_U\subseteq U\setminus(R\cup\{q\})`$, selected $`Q\subseteq S\setminus\{q\}`$, and relays $`T\subseteq V\setminus(R\cup P_U\cup Q\cup\{q\})`$. Put $`P=P_R\cup P_U`$, $`r=|P_R|`$, $`b=|P_U|`$, $`k=r+b`$, and $`T_S=T\cap S`$, $`T_U=T\cap U`$.

Let $`J`$ be a physical subgraph on $`P\cup Q\cup T`$, oriented as $`D`$, with:

* exactly the three exterior incidences at every $`P_R`$ vertex, and no internal $`R`$ edge;
* all five original incidences at every $`P_U`$ vertex;
* divergence three at every $`Q`$ vertex;
* one incoming and one outgoing incidence at every relay;
* a directed $`J`$ path from every support vertex to some vertex of $`P_R`$.

The last condition is rootedness. No unused physical edge is removed from $`\Gamma`$. Since $`P_U`$ consists of ordinary unselected vertices away from the errors, each has old outdegree one and indegree four. Thus all $`P`$ divergences are minus three, and integer summation proves
```math
|Q|=r+b=k.
\tag{QM1}
```

Reverse $`J`$ and set $`A_1=(A\setminus Q)\cup P`$. Balance preserves cardinality, and
```math
d_{D_1}=d_A+3\mathbf1_P-3\mathbf1_Q+\mathbf1_p-\mathbf1_q
       =d_{A_1}+\mathbf1_p-\mathbf1_q.
\tag{QM2}
```
Therefore $`A_1`$ is weak. Its negative family is nonempty, since the original missing boundary remains.

No internal $`R`$ edge changed, so all of $`R`$ is still reachable from $`p`$. Reversing the rooted paths makes every support vertex reachable from $`R`$. Every new negative shore therefore contains $`R\cup V(J)`$. On such a shore the demand change is zero, by $`|P|=|Q|`$, so it was already negative. Conversely an old negative shore containing the full support has unchanged residual. Hence
```math
\mathcal B(A_1)=\{X\in\mathcal B(A):V(J)\subseteq X\}.
\tag{QM3}
```
Some new negative shore exists, so all support vertices outside $`R`$ belonged to the old $`W`$ and hence to the old middle. This membership is a conclusion, not a further selection assumption. Since $`R_1\supseteq R\cup V(J)`$ and $`W_1\subseteq W`$,
```math
|Z|-|Z_1|\ge |P_U|+|Q|+|T|=r+2b+|T|.
\tag{QM4}
```

The full physical flip formula for arbitrary balanced $`P\subseteq U`$, $`Q\subseteq S`$ is
```math
\Delta E
=2\left(5k-|N\cap P|-|M\cap Q|
-\sum_Pd_m-\sum_Qd_m-e(P,Q)+e(P)+e(Q)\right).
\tag{QM5}
```
Both internal-edge corrections remain. Eligibility gives $`M\cap P_R=\varnothing`$, $`\deg_R(v)=2-\mathbf1_N(v)`$ and $`e(P_R)=r-c_R`$ with $`c_R\ge1`$, by the same path-forest proof used above. Since $`P_U`$ is ordinary, all minority terms in $`P`$ lie in $`P_R`$. Counting all original same-colour incidences gives
```math
\sum_Pd_m
=2r-|N\cap P_R|+2(e(P)-e(P_R))+e(P,T_U).
```
The physical $`P`$--$`P`$ edges used by $`J`$ are exactly those outside $`\Gamma[P_R]`$. The $`J`$-degree sum therefore gives
```math
e(P,Q)=3r+5b-2(e(P)-e(P_R))-e(P,T).
\tag{QM6}
```
Inserting both identities in QM5 cancels the degree and minority terms:
```math
\Delta E
=2\left(e(P)+e(Q)-|M\cap Q|-\sum_Qd_m+e(P,T_S)\right).
\tag{QM7}
```

A selected relay can receive the unique outgoing edge of a $`P_U`$ vertex. Thus the earlier isolated estimate $`e(P,T_S)\le|T_S|`$ cannot be used here. Instead put
```math
h=e(P_U,P_R)+e(P_U),\qquad z=e_D(P_U,T_S).
```
Every $`P_U`$--$`P_R`$ edge points out of $`P_U`$, since $`R`$ is closed. Each internal $`P_U`$ edge also uses one of these vertices' unique outgoing incidences. The edges counted by $`z`$ use different outgoing incidences, so
```math
e(P)=e(P_R)+h,\qquad h+z\le b.
\tag{QM8}
```
Every edge from $`P`$ to $`T_S`$ belongs to $`J`$. At most $`|T_S|`$ of them point out of a selected relay. Every remaining one originates in $`P_U`$ and is counted by $`z`$. Thus
```math
e(P,T_S)\le |T_S|+z.
\tag{QM9}
```

Using $`\sum_Qd_m=2e(Q)+e(Q,S\setminus Q)`$, the entire potential comparison is
```math
\begin{aligned}
\Delta\Psi
&\le 2\left(e(P_R)+h-|M\cap Q|-e(Q)-e(Q,S\setminus Q)
             +|T_S|+z-r-2b-|T|\right)
\\ &\le-2\left(c_R+b+|T_U|+|M\cap Q|+e(Q)+e(Q,S\setminus Q)\right)
\\ &\le-2(c_R+b+|T_U|)\le-2.
\end{aligned}
\tag{QM10}
```
Consequently a minimum of the same full-class potential excludes every rooted support described here.

These full quintic vertices may merge four incoming routes inside unselected predecessor basins. They remain physical vertices, and all their incidences are retained. A binary modulo-three support can instead use three incoming edges and no outgoing edge at an ordinary unselected vertex. Such a premature sink is not a full quintic merge; its reachability from $`R`$ after reversal has not been proved. It is not included silently. Rooted-support existence, a forced rank violation and a graph-order bound remain open.

## Written-proof review

The coordinating and independent five-flow reviewers read the complete actual DJ1–DJ10 and DR1–DR6 proofs against the saved weak orientation and physical energy identities. They checked the Hall-derived error positions, all-new-shore reachability, exact family filter, selected pseudoforest classification, both relay-colour degree bounds, isolated-cycle deletion and every physical internal-edge correction. Both passed the mathematical reviews.

The author, coordinating reviewer and independent five-flow reviewer completed actual combined saved-file and navigation reads. No numerical test, formal verification, forced-patch or order conclusion is claimed.

The author and the coordinating and independent five-flow reviewers read the complete rooted full-quintic extension QM1–QM10 and passed its whole-family reachability, physical flip accounting and joint outgoing-incidence bound. Section 9 retains that proof. The author and both reviewers then read the complete saved addition, title and lead changes, and both file diffs and passed the final proof and navigation.
