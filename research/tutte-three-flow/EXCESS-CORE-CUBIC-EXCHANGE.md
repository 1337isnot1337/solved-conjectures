# A cubic exchange out of an excess core

A physical cubic patch joining a monochromatic extremal negative core
to the opposite colour gives a simultaneous exchange in the full weak
class. The entire negative family is filtered exactly, the middle
shrinks, and the potential

```math
 \Psi(A)=m(A)+q(A)+2|Z(A)|
```

decreases by at least two. Here $`m`$ counts monochromatic edges,
$`q`$ counts owners in their designated colours, and $`Z`$ is the
middle between the extremal negative shores.

A minimum of this potential therefore excludes such cubic patches.
Their existence is not forced. This neither bounds the middle or
original order nor inherits the different monochromatic-edge minimum
used in [TM](TWO-EXCESS-MIDDLE-EXCHANGE.md). The
[upstream conditional gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates)
remain.

## 1. The full weak class and the move

Use the [seven-owner source and weak class](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness).
The graph $`\Gamma`$ is simple, has five majority owners $`M`$
and two minority owners $`N`$, degree four at these owners and degree
five elsewhere. For $`A\in\mathcal U`$, put $`S=A`$ and
$`U=V\setminus A`$. Its demands and residuals are

```math
 \begin{gathered}
 d_A(v)=1+3\mathbf1_S(v)-\mathbf1_N(v),\qquad
 \rho_A(X)=d_A(X)-e(X)\ge-1,
 \\ |S|=(|V|-1)/2,\qquad \rho_A(V)=0.
 \end{gathered}\tag{ECX1}
```

The missing boundary makes the negative family
$`\mathcal B(A)=\{X:\rho_A(X)=-1\}`$ nonempty. Let $`R`$ be its
intersection, $`W`$ its union, $`C=V\setminus W`$ and
$`Z=W\setminus R`$. The
[extremal-shore properties](UNIT-DEFECT-BOUNDARY-BISECTION.md#2-extremal-negative-shores-and-their-boundary-colours)
give nonempty $`R,C`$ and connected induced graphs on both.
All counts below refer to physical edges of $`\Gamma`$.

Write $`m(A)`$ for the number of monochromatic edges and define

```math
 \begin{gathered}
 q(A)=|M\cap S|+|N\cap U|,\qquad E(A)=m(A)+q(A),
 \\ \Psi(A)=E(A)+2|Z|.
 \end{gathered}\tag{ECX2}
```

This is a new objective on the entire finite weak class. No TM
conclusion is asserted for its minimizers.

Suppose $`R\subseteq U`$. An
[unselected excess component](MONOCHROMATIC-COMPONENT-MATCHING.md#2-orient-each-component-with-an-explicit-error)
guarantees this, because it contains $`R`$.
Take nonempty $`P\subseteq R`$ and $`Q\subseteq S\setminus R`$
with $`|P|=|Q|=k`$, and suppose a physical subgraph $`J`$ between
them is three-regular on both sides. Set $`A'=(A\setminus Q)\cup P`$.
We prove $`A'\in\mathcal U`$ and $`\Psi(A')\le\Psi(A)-2`$.

## 2. The exact negative-family filter

For any shore $`X`$, put $`d=|X\cap Q|-|X\cap P|`$. Then

```math
 \rho_{A'}(X)=\rho_A(X)-3d.\tag{ECX3}
```

If $`d\le0`$, the residual cannot decrease. Every old negative
$`B`$ contains all of $`P`$, so its new residual is
$`-1+3(k-|B\cap Q|)`$. It remains negative exactly when
$`Q\subseteq B`$; otherwise it is at least two.

Suppose $`d>0`$. The intersection $`X\cap R`$ omits some vertex
of $`P`$, so it is not negative, including when empty. The union
$`X\cup R`$ has residual at least minus one. Exact uncrossing gives

```math
 \rho_A(X)=1+\rho_A(X\cap R)+\rho_A(X\cup R)
                 +e(X\setminus R,R\setminus X).
```

Let $`c`$ count $`J`$ edges from $`Q\cap X`$ to $`P\setminus X`$,
and $`b`$ those from $`P\cap X`$ to $`Q\setminus X`$.
Cubic degrees give $`c-b=3d`$. Since $`Q\cap R=\varnothing`$,
all $`c`$ edges occur in the displayed physical crossing term. Thus

```math
 \begin{aligned}
 \rho_{A'}(X)
 &\ge1+\rho_A(X\cap R)+\rho_A(X\cup R)+c-3d
 \\ &=1+\rho_A(X\cap R)+\rho_A(X\cup R)+b\ge0.
 \end{aligned}\tag{ECX4}
```

The size of $`A`$ is preserved, so this proves weak membership.
No decreasing shore becomes negative. Consequently

```math
 \mathcal B(A')=\{B\in\mathcal B(A):Q\subseteq B\}.
 \tag{ECX5}
```

This family cannot be empty: the integral orientation criterion would
then realize the missing boundary. Thus $`Q\subseteq W`$ and

```math
 R'\supseteq R\cup Q,\qquad W'\subseteq W,\qquad
 C'\supseteq C,\qquad |Z'|\le|Z|-k.\tag{ECX6}
```

The entire negative family is filtered, not just the defects of one
orientation. In particular this patch cannot have a vertex of
$`Q`$ in the old $`C`$.

## 3. Saturated incidences and the full energy change

For $`v\in P`$, the extremal degree bound and $`R\subseteq U`$ give

```math
 \deg_R(v)\ge2-\mathbf1_N(v),\qquad
 \deg_\Gamma(v)-\deg_R(v)\le3-\mathbf1_M(v).
```

The three $`J`$ edges leave $`R`$. They exhaust all exterior
incidences at $`P`$ and exclude majority owners there. Hence

```math
 \begin{gathered}
 \deg_R(v)=d_m(v)=2-\mathbf1_N(v)\quad(v\in P),
 \\ e(P,Q)=3k,\qquad \sum_{v\in P}d_m(v)=2k-|P\cap N|.
 \end{gathered}\tag{ECX7}
```

Here $`d_m(v)`$ counts **all** same-colour incidences at $`v`$.
Its equality with $`\deg_R(v)`$ follows because every incidence
outside $`R`$ at $`P`$ goes through $`J`$ to $`Q\subseteq S`$.

The exact flip formula retains internal same-colour edges:

```math
 \begin{aligned}
 \Delta m={}&\sum_{v\in P\cup Q}\deg_\Gamma(v)
       -2\sum_{v\in P\cup Q}d_m(v)-2e(P,Q)
 \\ &+2e(P)+2e(Q),
 \\ \Delta q={}&|P\cap M|-|P\cap N|-|Q\cap M|+|Q\cap N|.
 \end{aligned}
```

Using ECX7 and the actual owner degrees gives

```math
 \Delta E
 =2\left(e(P)+e(Q)-|Q\cap M|-\sum_{v\in Q}d_m(v)\right).
 \tag{ECX8}
```

The internal-edge corrections cannot be omitted; $`E`$ alone
need not decrease.

The graph $`\Gamma[P]`$ is a forest of paths. Its maximum degree
is at most two by ECX7. If a component were a cycle, every vertex
on it would have degree two in $`R`$ and no $`R`$ edge leaving
the cycle. Connectedness would force $`R=P`$ to be that cycle.
It would have no $`N`$ owner, since those have $`R`$ degree one
in ECX7. Then $`\rho_A(R)=|R|-e(R)=0`$, a contradiction.
Thus, if $`c_P\ge1`$ counts its components, $`e(P)=k-c_P`$.

Finally, $`\sum_{v\in Q}d_m(v)=2e(Q)+e(Q,S\setminus Q)`$.
Combining this with ECX6 and ECX8 proves

```math
 \Psi(A')-\Psi(A)
 \le-2\bigl(c_P+|Q\cap M|+e(Q)+e(Q,S\setminus Q)\bigr)
 \le-2.\tag{ECX9}
```

No attachment or size bound on the middle is used.

## 4. The dual move and the remaining gate

If $`C\subseteq S`$, take $`Q\subseteq C`$ and
$`P\subseteq U\setminus C`$ of equal positive size with a physical
cubic $`J`$ between them. Flip the same two sets. For a decreasing
shore, uncross against $`W`$: $`X\cup W`$ contains a $`Q`$
vertex outside $`W`$ and is nonnegative, while $`X\cap W`$ has
residual at least minus one. The cubic cancellation again makes every
decreasing shore nonnegative. The exact family is now

```math
 \mathcal B(A')=\{B\in\mathcal B(A):B\cap P=\varnothing\}.
```

It is nonempty, so $`R'\supseteq R`$, $`C'\supseteq C\cup P`$
and the middle loses at least $`k`$ vertices. The dual degree bound
exhausts all three exterior incidences at $`Q`$, excludes minority
owners and gives $`d_m(v)=2-\mathbf1_M(v)`$ there.

The same connectedness argument makes $`\Gamma[Q]`$ a path forest.
A cycle equal to $`C`$ with no $`M`$ owner would give
$`\rho_A(W)=|C|-|C\cap M|-e(C)=0`$, contradicting negativity.
Writing $`c_Q`$ for its number of components, the full energy
calculation gives

```math
 \Psi(A')-\Psi(A)
 \le-2\bigl(c_Q+|P\cap N|+e(P)+e(P,U\setminus P)\bigr)
 \le-2.\tag{ECX10}
```

At a global minimum of $`\Psi`$, an unselected excess therefore
excludes every such cubic patch from $`R`$ to the opposite colour,
and a selected excess excludes the dual patches from $`C`$.
The opposite endpoints need not lie in the other extremal core.

This does not force a patch, prove that both excesses occur at this
new minimum, or produce a smaller graph preserving the original
response. A size bound or a stronger forcing argument is still needed.

A [directed extension](DIRECTED-EXCESS-CORE-EXCHANGE.md) permits
selected tree and unicyclic pieces, together with neutral directed
paths of either colour. Reversing an actual subgraph retains both
error positions and gives the same exact family filter and strict
potential decrease. All unused physical incidences remain, including
same-colour branches; existence of these larger patches is not forced.

## Written-proof review

The coordinating and independent five-flow reviewers read the complete
actual ECX1–ECX10 proof against the saved weak-class and component
identities. They checked every shore in both family filters, weak
membership, saturated incidences, the internal-edge corrections,
both path-forest arguments and strict potential descent. The new
minimum remains separate from TM's minimum.

The author, coordinating reviewer and independent five-flow reviewer
completed actual saved-file and navigation reads. No numerical test,
formal verification or conjecture resolution is claimed.
