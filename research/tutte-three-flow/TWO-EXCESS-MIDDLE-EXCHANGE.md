# Two monochromatic excesses force a middle region

Choose a weak boundary near-bisection minimizing the number of
monochromatic physical edges. If both colours have an excess component,
its two extremal negative shores leave a nonempty middle region.
The proof uses one balanced exchange and the exact conditions on a
new negative shore.

Retain the conditional seven-owner source $`\Gamma`$, the
[weak class and its demands](UNIT-DEFECT-BOUNDARY-BISECTION.md#1-exact-orientation-demands-and-a-weak-witness),
and the [component types MC1](MONOCHROMATIC-COMPONENT-MATCHING.md#1-three-exact-monochromatic-component-types).
The minimum below is over **all** members of that weak class. It does
not bound the middle, treat a missing excess component, or remove the
[upstream gates](PROPER-SEVEN-PATH-ELIMINATION.md#8-exact-consequence-and-the-upstream-implication-gates).

## 1. A global minimum and the hypothetical two cores

Choose $`A\in\mathcal U`$ minimizing the number $`m(A)`$ of
monochromatic edges; the class is nonempty and finite. Write
$`S=A`$ and $`U=V\setminus A`$. For a support edge
$`xy`$ with $`x\in R\cap U`$ and $`y\in C\cap S`$, the
[single-edge weak exchange](UNIT-DEFECT-BOUNDARY-BISECTION.md#3-a-cubic-support-component-repairs-every-cut)
makes $`A-y+x`$ another member of $`\mathcal U`$.

Let $`d_m(v)`$ count same-colour neighbors and put
$`\chi(v)=\mathbf1_{v\in M\cup N}`$. The graph is simple and
$`d_\Gamma(v)=5-\chi(v)`$. The edge $`xy`$ stays bichromatic;
every other incidence at either endpoint changes its monochromatic
status. Thus

```math
m(A-y+x)-m(A)
 =8-\chi(x)-\chi(y)-2\bigl(d_m(x)+d_m(y)\bigr)\ge0.
\tag{TM1}
```

No invariance of a smaller support class is presumed.

Suppose both colours have their excess component $`D_U,D_S`$ and,
for contradiction, $`R\cup C=V`$. The [MC orientation construction](MONOCHROMATIC-COMPONENT-MATCHING.md#2-orient-each-component-with-an-explicit-error)
gives $`R\subseteq D_U`$ and $`C\subseteq D_S`$. Hence

```math
R=U=D_U,\qquad C=S=D_S.
\tag{TM2}
```

Both induced cores are connected. Also $`W=V\setminus C=R`$,
so $`R`$ is the only negative shore. For either core $`T`$, let
$`q`$ count its counted owners: $`N`$ on $`R`$ and $`M`$ on
$`C`$. Excess and connectivity give

```math
e(T)=|T|-q+1,\qquad 0\le q\le2.
\tag{TM3}
```

The negative shore $`R`$ cannot be a singleton, since its demand is
nonnegative; dually $`C`$ cannot be a singleton. The saved
[extremal-shore degree inequalities](UNIT-DEFECT-BOUNDARY-BISECTION.md#2-extremal-negative-shores-and-their-boundary-colours)
give

```math
d_R(v)\ge2-\mathbf1_N(v),\qquad
d_C(v)\ge2-\mathbf1_M(v).
\tag{TM4}
```

Every internal-degree-one vertex is therefore a counted owner. All
other core vertices have internal degree at least two.

## 2. The owner count forces two paths

If a core vertex $`x`$ has $`d_m(x)\ge3`$ and a cross-core
neighbor $`y`$, TM1 is impossible. For $`d_m(y)\ge2`$ the degree
sum is at least five. For $`d_m(y)=1`$, TM4 makes $`y`$ an owner,
so the sum at least four still exceeds
$`(8-\chi(x)-\chi(y))/2`$. Thus every vertex of internal degree
at least three has no cross-core incidence. Its internal degree is
its full degree, four or five.

Let $`\ell`$ count internal-degree-one vertices of a core $`T`$.
Then $`\ell\le q`$, there are no degree-three vertices, and TM3 gives

```math
\sum_{v:\,d_T(v)\ge4}\bigl(d_T(v)-2\bigr)-\ell=2-2q.
\tag{TM5}
```

For $`q\ge1`$, the sum before subtracting $`\ell`$ is at most
$`2-q\le1`$, so it is zero. For $`q=0`$, there are no leaves and
that sum is two: exactly one vertex has degree four. It is an owner,
since it has no exterior edge. Thus there is at most one vertex of
internal degree at least four. If the core has a leaf, TM5 forces
$`q=2,\ell=2`$ with no higher-degree vertex, so it is a path whose
endpoints are its two counted owners. Without leaves, every vertex
has degree two except possibly the one degree-four owner.

At most two $`M`$ owners lie in $`C`$ by TM3, so at least three
lie in $`R`$. None is an $`R`$ leaf by TM4, and at most one has
internal degree four. At least two therefore have internal degree
two, and hence two cross-core incidences each. TM1 forces the
$`C`$ endpoint of any such incidence to have internal degree one.
Consequently $`C`$ is a path with exactly two $`M`$ endpoints.

If $`R`$ were not a path, it would have no leaves and
$`|N\cap R|\le1`$ by TM5. At least one $`N`$ owner would lie
in $`C`$. It is not a $`C`$ endpoint, so has internal degree two
and two cross-core incidences. TM1 then forces an $`R`$ leaf, a
contradiction. We have proved

```math
\begin{gathered}
R\text{ is a path with endpoints exactly }N,
\\ C\text{ is a path with two }M\text{ endpoints},
\\ \text{the other three }M\text{ owners are internal vertices of }R.
\end{gathered}\tag{TM6}
```

No $`N`$ owner lies in $`C`$. Write the three $`M`$ owners along
$`R`$ in path order as $`r_1,v,r_3`$. The two outer owners separate
$`v`$ from both endpoints of $`R`$.

## 3. A balanced exchange repairs every cut

Since $`A=C`$ has size $`(n-1)/2`$, put

```math
P=R\setminus\{v\},\qquad Q=C,\qquad |P|=|Q|.
```

Let $`J`$ contain all physical cross-core edges between $`P,Q`$.
Each $`C`$ vertex has cross-core degree three: its endpoints have
full degree four and internal degree one, while all others have full
degree five and internal degree two. Every $`R`$ vertex has
cross-core degree three except $`r_1,v,r_3`$, whose cross-core
degrees are two. Hence $`J`$ has maximum degree three and

```math
\sum_{x\in P}(3-d_J(x))
 =\sum_{y\in Q}(3-d_J(y))=2.
\tag{TM7}
```

The $`P`$ deficits occur exactly at $`r_1,r_3`$. The $`Q`$ deficits
occur at the two distinct $`C`$ neighbors of $`v`$, using simplicity.
The [two-deficit exchange NX4–NX5](UNIT-DEFECT-BOUNDARY-BISECTION.md#7-two-missing-incidences-give-an-exact-weak-exchange)
therefore makes $`A'=(A\setminus Q)\cup P=P`$ another weak member.

If $`A'`$ has no negative shore, it realizes the missing boundary,
contradicting the source. Otherwise let $`X`$ be a new negative shore.
The exact NX equality conditions against the old negative shore $`R`$
require

```math
\begin{gathered}
r_1,r_3\notin X,\qquad
\text{both }C\text{ neighbors of }v\text{ belong to }X,
\\ \rho_A(X\cap R)=0,
\\ E_\Gamma(X\setminus R,R\setminus X)\subseteq E(J).
\end{gathered}\tag{TM8}
```

The final line uses the full physical difference-crossing equality.
If $`v\notin X`$, its two edges to the included $`C`$ neighbors
violate it, since $`J`$ has no incidence at $`v`$. Thus
$`v\in I=X\cap R`$.

The induced forest $`R[I]`$ consists of intervals of the path $`R`$.
The interval containing $`v`$ contains neither $`r_1`$ nor $`r_3`$,
and hence neither endpoint of $`R`$, which are exactly $`N`$.
Every other interval contains at most one $`N`$ owner: containing
both would contain all of $`R`$, including $`r_1,r_3`$. Therefore

```math
\rho_A(I)=|I|-|N\cap I|-e(R[I])
 =\#\{\text{components of }R[I]\}-|N\cap I|\ge1,
```

contradicting TM8. Thus $`A'`$ repairs every cut, and the hypothetical
TM2 cannot occur.

## 4. Exact consequence and the remaining middle

At a monochromatic-edge minimum in the full weak class, two
monochromatic excess components force
$`V\setminus(R\cup C)\ne\varnothing`$. This is one global balanced
exchange using every physical crossing edge. It does not prove the
same conclusion when an excess component is absent. The middle's
order, neutral-component sizes and attachments, and a reduction
preserving the minimized original response remain open.

## Written-proof review

The coordinating and independent five-flow reviewers read and passed
the complete actual TM1–TM8 proof. They reopened the saved UB/NX
identities and the full MC normal form, and checked the exact minimum,
degree-four owner exception, two-path count, balanced deficits and
physical-crossing interval contradiction. Both retained the two-excess
hypothesis and the absence of an order bound.

Both reviewers then read and passed the complete saved proof and both
navigation changes at the reviewed hashes. Scoped Markdown, all seven
proof targets, control bytes, EOF and whitespace checks passed. The final
change records only these completed reviews. No enumeration, numerical
test, formal verification or unconditional conjecture resolution is claimed.
