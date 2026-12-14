# Signed cluster interpolation for the high-girth Tutte conjecture

[Theorem and formulas](README.md) · [Sources and checks](AUDIT.md)

This proof by c8-03 extends [Worker 12's interpolation](pressure.md).
The [original manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/20bc6e3347a808d52a84a5291cd7876f04024b44/research/random-cluster-regular/signed.md)
was developed for [issue 1937](https://github.com/1337isnot1337/solved-conjectures/issues/1937).

The target is the paragraph after Theorem 1.3 of Bencs and Csikvári,
[Evaluations of Tutte polynomials of regular graphs](https://arxiv.org/pdf/2105.06798#page=2),
[JCTB 157 (2022), 500–523](https://doi.org/10.1016/j.jctb.2022.08.003).
For fixed $d\ge2$ take simple $d$-regular graphs on $n\to\infty$ vertices
with $o(n)$ cycles up to each fixed length. We prove a sequence-independent
limit of $`T_G(x,y)^{1/n}`$ for all $x,y>0$, also on the axes for bridgeless
graphs. Write $k$ for the number of connected components. Then $k=o(n)$,
since every component has a cycle and the components of order greater than
$L$ number at most $n/L$. For each fixed radius almost every ball is a tree,
by the degree bound and the short-cycle condition.

[The earlier argument](tutte.md) covers $x\ge1$. Here we treat $0\le x\lt1$,
requiring bridgelessness at $x=0$. For now take $d\ge3$ and $y=1+w>1$.
Set

```math
 q=(x-1)w,\quad c=q-1,\quad b=\frac1{1+w},\quad a=\frac{w+c}{c},
 \qquad A(t)=1+w+ct,\quad B(t)=1+(w+c)t,
 \quad f(t)=\frac{B(t)}{A(t)},\quad J(t)=A(t)+ctB(t).
```

Here $-1-w\le c\lt-1$. At $x=0$ use the constant extension $f=b$.
The rate is

```math
 \frac{A(r)^d+cB(r)^d}{w J(r)^{d/2}},
 \qquad r=f(r)^{d-1}
```

with the smallest root in $[0,1]$. For $0\le z\le1$ define $r(z)$ by iteration
of $t\mapsto z f(t)^{d-1}$ from zero. On $[0,1]$ the function $f$ is increasing
in the weak sense and convex, since $f'=w(q+w)/A^2$ away from a removable
endpoint. It maps this interval into $[b,1]$. At $\alpha=-1/c$ we have
$f(\alpha)=\alpha$ and $\alpha^{d-1}\lt\alpha$. Thus $r(z)\lt\alpha$.
For $0\lt z\lt1$ convexity and the endpoint signs give a unique simple
fixed point, reached also from one. At $z=1$ there is just one root below
$\alpha$ by the same argument there. Consequently $r(z)\uparrow r(1)=r$
by continuity of the equation. We have $1+c z f(r(z))^d>0$ since
$z f(r(z))^d=r(z)f(r(z))\lt\alpha$.

## 1. Marking vertices

Allow multigraphs with positive integer masses at the vertices. A terminal
is a label at a vertex, with multiplier $\sigma_i$. Labels may coincide
after contraction. For a connected vertex set $X$ write $m(X)$ for total mass,
and put

```math
 \theta(X)=z^{m(X)}\prod_{i\text{ in } X}\sigma_i,\qquad
 Z=\sum_{F\subseteq E}w^{|F|}\prod_{X\in\mathcal C(F)}(1+c\theta(X)),
```

where components include isolated vertices. A zero multiplier is a pin.
Use $Z^0$ for the value with **all** terminal multipliers set to zero.
For a connected graph rooted at $v$, let $W_0(v),W_1(v)$ denote the sums
with the root component factor replaced respectively by $1$ and by
$\theta(X)$, including its labels. Then $Z=W_0+cW_1$.
Write $\rho=W_1/W_0$ when defined.

Fix $0\lt z\lt1$. Expand a nonloop nonbridge edge into deletion plus $w$
times contraction, adding masses and retaining labels. Remove a loop at
cost $1+w$. These identities follow by separating the subsets according
to edge membership. They hold for the rooted sums too, with the image
of the root, and with arbitrary component weights depending on mass and
terminal set. Stop at trees, keeping each original component connected.
All expansion coefficients are positive. If every connected set containing
two distinct labels has mass at least $L$, this remains true throughout
since connected sets lift to connected sets of the same mass. The same
observation applies to the root viewed as an extra label.

On a tree oriented from $v$ the child subtree sums give

```math
 W_0(v)=\prod_u W_0(u)A(\rho_u),\qquad
 \rho_v=z^{m(v)}\prod_{i\text{ at }v}\sigma_i\prod_u f(\rho_u).
```

Indeed a missing child edge supplies $W_0+cW_1$ in both sums, and a
present one supplies $wW_0$ or $wW_1$. For multipliers in $[0,1]$,
$W_0>0$ and $0\le\rho_v\le z^{m(v)}$ by induction. These facts extend
to connected graphs by the positive expansion, since the quotient is a
weighted average with weights proportional to $W_0$. In particular $Z$
is positive if there is a pin, by rooting at the pin so that $W_1=0$. Varying one label at $v$ gives

```math
 \frac{\partial Z}{\partial \sigma_i}=cW_1^{(-i)}(v),\qquad
 \left|\frac{\partial Z}{\partial \sigma_i}\right|
 \le |c|z^{m(v)}W_0(v)\le |c|z^{m(v)}Z^0.
```

Here the superscript omits that label, and $W_0$ is unchanged by its
presence. The first identity makes $Z$ nonincreasing in each multiplier.
Pinning $v$ and then the other labels proves the last inequality.
For a forest with labels in every component and at least one pin in
each component other than the varied one, multiply by the other factors.
Below we apply the derivative estimate to individual trees. Monotonicity
on connected graphs extends to $z=1$ by polynomial continuity.

## 2. Separated multipliers of either sign

Allow at most $M$ labels from $`\{0,b,a\}`$, separated in mass by $L$
as above. Note $a\le b$ since $c\ge-1-w$, but $a$ may be large and
negative. Take $K=\max(1,|a|)$ and $L$ so large that $K^M z^L\le z$.
For all real $t\le z$ we have $A(t)>0$, $f(t)\le1$, and whenever
$f(t)\lt0$ we have $t\lt0$ and $|f(t)|\le|t|$ by

```math
 f(t)-t=\frac{(1-t)(1+ct)}{A(t)}.
```

The tree recursion still gives $W_0>0$ and $\rho_v\le z$. To prove this
inductively, start at $v$ and recursively retain only children with
$f(\rho_u)\lt0$. For the resulting connected set $C$, the absolute
message is bounded by $z^{m(C)}$ times the product of absolute multipliers
in $C$. When nonzero its sign is the product of their signs. With at least
two labels this bound is at most $K^M z^L$. With at most one label a
positive message uses only multipliers at most one in absolute value.
This proves the induction. If the root is also separated by $L$ from all
labels, a negative message requires a label in $C$, so

```math
 -K^M z^L\le \rho_v\le z.
```

Again these conclusions pass to connected graphs by expansion.
Here separation of the root means that every connected set containing
the root and a label has mass at least $L$. It is preserved even if
the expansion ultimately contracts the root onto a labelled vertex.
When every component has a label, $Z$ is between positive constant
multiples of $Z^0$ for large $L$, uniformly in graph size. Indeed, change
one multiplier at a time from zero, using its vertex as root with that
label omitted. The ratio on that component is $1+c\sigma_i\rho_v$.
Each $c\sigma_i$ is bounded and at least $-1$, so the ratio is bounded
above and at least $\min(1-z,1/2)$ for large $L$. Constants throughout
may depend on the fixed parameters, $z$ and $M$.

## 3. Bounding the signed reconnection error

For a component meeting a nonempty set $S$ of labels, use the factor
$1+\gamma_S z^{m(X)}$ and retain the ordinary factor on unlabelled
components. Two uniformly bounded coefficient families agreeing on
singletons give sums differing by at most $O(z^L)Z^0$, if there are
at most $M$ labels, separated by $L$, with one or more per component.

It suffices to prove this on a tree. Disconnected graphs follow by
expanding each original connected component separately, and comparing
products. For this last step the singleton factors in our application
come from the multipliers in Section 2, so each product factor is
$O(Z^0)$ on its component. More generally arbitrary bounded singleton
coefficients also have this upper bound by the coefficient argument below
with $z^L$ replaced by one. All estimates then pass through the positive
expansion of Section 1.

Expand just the factors on terminal components. Group by the union $I$
of labels on components taking the second term and the partition $\pi$
of $I$ induced by those components. Write the contribution as
$`(\prod_{S\in\pi}\gamma_S) D_\pi`$. In $D_\pi$ we sum only over subsets
with the prescribed blocks and no contact from $I$ to other labels.
Labels outside $I$ can join one another freely. A component meeting only
such labels takes the constant term one, regardless of its mass. The weight is $w^{|F|}$
times $z$ to the total mass touching $I$, times all ordinary factors on
components with no labels. For $I$ empty the term is $Z^0$.

For nonempty $I$, force the union $U$ of the unique paths inside each
block, by contracting those edges. On this contracted tree use variables
$\lambda_i$ as multipliers for $i\in I$ and pins for labels outside $I$.
Then

```math
 w^{|U|}\left[\prod_{i\in I}\lambda_i\right] Z_{T/U}
   =\sum_{\tau\ \text{coarser than or equal to }\pi} c^{|\tau|}D_\tau .
```

In fact the coefficient forces the second term on each component
meeting $I$ and excludes contacts with its complement. The forced paths
are equivalent to requiring each block connected, with possible mergers.
This also handles incompatible paths and coincident labels.

Extract the coefficient by differences at zero and one using multilinearity.
If a block is nonsingleton, take the difference first in a label on its
contracted vertex, of mass at least $L$. Section 1 bounds this difference
in absolute value by $|c|z^L Z^0(T/U)$. The other differences cost at
most $2^{M-1}$. Moreover,

```math
 w^{|U|} Z^0(T/U)\le Z^0(T).
```

Indeed, contract one forced tree edge at a time. In every deletion term
both sides have a pin, because this edge still lies on a path between
two labels. Hence the deleted contribution is nonnegative. Induction
from coarsest to finest partitions in the coefficient identity now gives
$|D_\pi|=O(z^L) Z^0(T)$ whenever any block is nonsingleton, since each
coarsening retains that property and $c\ne0$. For all partitions the
same argument with $z^L$ replaced by one gives the general upper bound.
The remaining terms agree for the two coefficient families, proving
the error estimate without bounding signed summands by their absolute
values.

## 4. Deleting a vertex

Take a connected graph of maximum degree $d$, with unit masses, rooted at
an unmarked $v$ of degree $h$. Suppose its radius $L$ ball is a tree with
no marks and the old marks from Section 2 have pairwise distance at least
$L$. Add one new terminal at each neighbor of $v$ in $H-v$. Every component
has a new label and all labels there are separated by at least $L-1$.
Indeed, a shorter path between neighbors would give a cycle in the ball.
A path to an old mark would also violate the ball condition.

Fix a subset of the edges of $H-v$. For a component $X$ there let $j$
count its new labels and evaluate $\theta$ using only the old labels.
Summing the choices of incident edges in $H$ gives the following factors.

* In $W_0$ the component contributes $(1+w)^j+c\theta(X)$, since the
  missing-edge choice retains its ordinary factor. This is $(1+w)^j$
  times the factor with each new multiplier equal to $b$.
* In $W_1$ the component contributes $1+(c+(1+w)^j-1)\theta(X)$.
  The root itself costs another factor $z$. If $j=0$ or $1$, this component
  factor is exactly the one with each new multiplier equal to $a$.

Write $Z_b,Z_a$ for the two corresponding marked sums on $H-v$.
The second rule and the multiplicative rule with new multipliers $a$
agree for every singleton label. Their coefficients are bounded at fixed
$d,M$. Section 3 gives

```math
 \rho(H,v)=\frac{z}{(1+w)^h}\frac{Z_a}{Z_b}+O(z^{L-1}),
```

using Section 2 to bound $Z_b$ below by a positive multiple of $Z^0$.
Replace $b$ by $a$ one label at a time. If $\rho_j$ is rooted at the
corresponding neighbor in its own component with just that label omitted,
the ratio in this step is

```math
 \frac{1+(w+c)\rho_j}{1+bc\rho_j}=(1+w)f(\rho_j).
```

Thus the recursion is $\rho(H,v)=z\prod_j f(\rho_j)+O(z^{L-1})$.
The indexing here is over neighbors in the chosen replacement order,
including earlier replacements in the boundary data for later ones.

Apply this at a vertex with a regular tree ball of radius $L$ (degree $d$
at every interior vertex). Iterate to any fixed depth $s$ first. At
every subsequent root there are $d-1$ forward neighbors, the available
radius can be decreased by one per step, and the old marks lie outside
that smaller ball, including the marks on siblings. For siblings this
follows because a short path between them after deleting the parent
would lie in the previous tree ball. Restricting to the current connected
component never increases the number of marks, which is at most $M+sd$.
All errors vanish uniformly as $L\to\infty$ with $s$ fixed. At the leaves
the ratios lie in $[-o(1),z]$ by Section 2. Continuity on this interval
and monotonicity of $f$ on $[0,1]$ bound the limiting root values between
the results of iteration with leaf inputs zero and one. More explicitly, at fixed depth the
finitely many leaf inputs have subsequential limits in $[0,z]$. The
errors tend to zero and all intermediate limiting inputs stay in $[0,z]$,
where $A$ is positive. Thus the exact tree recursion holds on every
such subsequence, even when the marked exterior changes at each step.
Let $s\to\infty$.
The scalar convergence above proves the uniform limit

```math
 \rho(H,v)\longrightarrow z f(r(z))^d.
```

## 5. Integrating with permanent pins

Choose one permanent pin in each connected component, in a set $P$.
Let $Z_P(z)$ denote the unit-mass sum with these pins only, and put
$\widehat Z_Q=Z_Q(1)$ for any larger pin set $Q$. We have
$Z_P(z)=\mathbb E\widehat Z_{P\cup S}$ where vertices enter $S$
independently with probability $1-z$. Indeed a component misses $S$
with probability $z^{|X|}$, independently for disjoint components.
At $z=1$ all these pinned sums are nonnegative and increase on adding
pins, by Section 1 and continuity.

When each vertex has its own variable $z_v$ in place of $z$, the same
representation makes the dependence on one variable
$(1-z_v)V+z_v U$ with $0\le U\le V$. At equal $z\lt1$ this is positive
and the log derivative has absolute value at most $1/(1-z)$. At each
unpinned vertex that derivative is $c\rho_v/(z(1+c\rho_v))$ for
$0\lt z\lt1$, by separating the root factor on its connected component.
For each fixed radius all but $o(n)$ vertices have a regular tree ball
avoiding pins since $k=o(n)$. Section 4 therefore gives

```math
 \lim_{n\to\infty}\frac1n\frac{d}{dz}\log Z_P(z)
  =\frac{c f(r(z))^d}{1+c z f(r(z))^d}.
```

Integrate up to any fixed $z\lt1$ by dominated convergence, starting at
$Z_P(0)=(1+w)^{dn/2}$. The answer is

```math
 \lim_{n\to\infty}\frac1n\log Z_P(z)
  =\log \frac{A(r(z))^d+c z B(r(z))^d}{J(r(z))^{d/2}}.
```

Indeed $J'=2cB$ and on the fixed point $t=r(z)$ the numerator is
$A^{d-1}J$, positive by the scalar bound. Its partial derivative in $t$
is $dc A^{d-1}(1+(w+c)t)=dc A^{d-1}B$. Hence the partial derivative
of the logarithm in $t$ vanishes. The remaining derivative and initial
value agree with the integral. Simplicity gives differentiability of
$r(z)$ inside the interval.

## 6. Passing to the endpoint

At $z=1$ each component disjoint from the pins has weight $q$.
Consequently, with $k(F)$ counting all components,

```math
 \widehat Z_P=q^{-k}\sum_{F\subseteq E} w^{|F|}q^{k(F)}
             =w^{n-k}T_G(x,1+w).
```

This follows directly from the rank and nullity formula for the Tutte
polynomial. For more pins, identify all pins within each original
component and keep loops. The same formula holds with the resulting
graph and its new order, since the number of components missing the
pins is unchanged. Explicitly, in a component with several pins, every
edge subset of the identified graph has exactly one component containing
the common pin. The other components contribute $q$ each. Distinguishing
all edges, including any new loops, makes the identification bijective
on edge subsets. The sums are strictly positive when $x>0$ or when
the graph is bridgeless. For the latter assertion apply deletion and
contraction at ordinary edges, always retaining the contraction branch.
Contraction preserves bridgelessness, and loops give factors $1+w>0$.

Adding a pin adjacent to the current pinned set costs a factor at most

```math
 C=\begin{cases}
 (1+w)/(q+w),&x>0,
 \\(1+w)/w,& x=0\text{ and the graph is bridgeless}.
 \end{cases}
```

To see this, work in one identified component and let $e$ join the
identified vertex to the proposed pin. The new sum is $1+w$ times
the pinned sum on the contraction $G/e$ since $e$ becomes a loop.
For a nonbridge the old sum is at least $w$ times that contraction sum
by the nonnegative deletion term, using the Tutte identity on the
connected deletion. For a bridge the old sum is exactly $q+w$ times
the contraction sum by the bridge rule. The latter case does not arise
at $x=0$. Pins added along connected paths amount to successive edge
contractions with loops retained, so this reasoning can be repeated.

In each component take a maximal set of vertices at mutual distances
greater than $2R$, including the original pin, for fixed integer $R$.
Their radius $R$ balls are disjoint, and all but $o(n)$ of them contain
at least $(d-1)^R$ vertices. The centers cover within $2R$, so the
graph joining centers at distance at most $4R+1$ is connected in each
component, as one sees by mapping each vertex along a path to a covering
center. Pin connecting paths along spanning trees of these graphs,
starting at the original pins. This takes at most
$N_R=(4R+1)(n/(d-1)^R+o(n))$ additional pins. Then each requested
extra vertex costs at most $2R$ pin additions. The independent-pin
representation and monotonicity give

```math
 1\le \frac{Z_P(z)}{\widehat Z_P}\le
 C^{N_R}\bigl(z+(1-z)C^{2R}\bigr)^n .
```

For the upper bound, adding all the auxiliary path vertices only
increases the final sum. Take log per vertex, let $n\to\infty$ first
using upper and lower limits, then $z\uparrow1$, then $R\to\infty$.
The upper error tends to zero since $d\ge3$. Section 5 at $r(1)$ now
gives the claimed rate on dividing by $w$ since $k=o(n)$.

## 7. The line at one

For $0\le x\lt1$ and $d\ge3$, keep the bridge condition at zero.
Nonnegative Tutte coefficients and the degree bound give

```math
 T_G(x,1)\le T_G(x,1+w)\le(1+w)^{dn/2}T_G(x,1).
```

Write $u=f(r)$ so that $r=u^{d-1}$ and $0\lt u\lt1$.
From $A-B=w(1-r)$ we get $A=w(1+u+\cdots+u^{d-2})$.
Since $A=1-r+w(1+(x-1)r)$, this first shows $r\to1$ as $w\downarrow0$,
then

```math
 \frac{1-r}{w}\longrightarrow d-1-x,\qquad
 \frac{1+c u^d}{w}
 =\frac{1-u^d}{w}+(x-1)u^d
 \longrightarrow d-1-\frac{x}{d-1}.
```

Using $J=A(1+c u^d)$ gives the rate

```math
 \left(\frac A w\right)^{d/2}
 \left(\frac{1+c u^d}{w}\right)^{1-d/2}
 \longrightarrow
 (d-1)\left(\frac{(d-1)^2}{(d-1)^2-x}\right)^{d/2-1}.
```

Taking $n$ to infinity before $w$ goes to zero, the squeeze gives this
last formula at $y=1$.

## 8. Edge activities below one

For a spanning forest $F$ (a tree in each component) and a linear order
of the edges, a forest edge is internally active if least in its fundamental
cut. A nonforest edge is externally active if least in its fundamental
cycle. Write $i,e$ for the two counts. We use
$T_G(x,y)=\sum_F x^i y^e$ for **every** order, with $0^0=1$.
Indeed, process the largest remaining edge. A loop or bridge always
contributes its activity factor and is deleted or contracted, respectively.
An ordinary edge cannot be active, and the forests split by its deletion
or contraction according to absence or presence. In the fundamental comparisons
for surviving edges the only competitor removed is the largest edge.
This follows directly by contracting a forest edge in each path, or deleting
a nonforest edge from each cut. Induction gives the Tutte recursion.

For each fixed forest choose a set $H$ of $o(n)$ forest edges meeting
the tree path of every nonforest edge, uniformly over the forest.
Indeed sample each forest edge with probability $\epsilon$, then add one
edge from each missed path. The expected total is at most

```math
 \epsilon n+\#\{\text{cycles of length at most }L+1\}
             +(dn/2)(1-\epsilon)^L.
```

Distinct nonforest edges give distinct fundamental cycles. Taking $n$
to infinity at fixed $\epsilon,L$, then $L$ large and $\epsilon$ small
proves the claim by minimizing. Discard edges of $H$ meeting no path.

First let $0\lt y\le1$. Choose for each member of $H$ a nonforest edge
crossing its cut, and call the set of distinct representatives $D$.
From a uniform random order move $D$ first, then $H$, then the remaining
edges, preserving the order inside the three groups. Each member of $H$
has an earlier representative, and any other forest edge sees all its
previously earlier cut competitors still earlier. Thus internal activity
cannot increase. Every nonforest edge outside $D$ has an earlier path
edge, so the new external activity is at most $|D|$. This works even
at $x=0$.

The resulting order has the uniform law conditional on the specified
group positions, an event of probability

```math
 \binom{dn/2}{|D|}^{-1}
 \binom{dn/2-|D|}{|H|}^{-1}=\exp(-o(n))
```

uniformly, by the binomial bound $\binom{m}{j}\le(em/j)^j$ for $j>0$.
Hence the unrestricted expected weight for this forest at $(x,y)$ is at
least $\exp(-o(n))$ times its expected weight at $(x,1)$, since
$y^{|D|}=\exp(-o(n))$. Although the grouping depends on the forest, the
expectation on both sides is now over the unrestricted order. Sum these
inequalities and use order independence.

If $y=0$ and $0\lt x\lt1$, move only $H$ first. This eliminates all
external activity. At most $|H|$ new internal activities appear and
$x^{|H|}=\exp(-o(n))$. The same argument gives the lower bound.
The reverse inequality in both cases follows from monotonicity in $y$.
This proves the same rate as at $y=1$.

## 9. Scope and boundary checks

For $d=2$, each cycle of length $s$ gives
$T_{C_s}=y+x+\cdots+x^{s-1}$. Away from the origin these factors are
bounded above by $(s+y)\max(1,x)^s$ and below by a positive constant
depending only on $x,y$ times $\max(1,x)^s$. The logarithmic overhead
per vertex is at most $(k/n)\log(n/k+y)$ on the upper side, and tends
to zero on both sides. The rate is $\max(1,x)$. At $(0,0)$ every graph
under consideration gives zero since the globally least edge is active.

An assertion at $x=0$ without any bridge restriction would be false.
For example, take two copies of a connected cubic graph of large girth,
subdivide one edge in each and join the subdivision vertices by a bridge.
The new graph is cubic with at least the starting girth and has zero Tutte
value at $x=0$. For an unbounded supply, start from $K_4$ and repeatedly
lift with a binary coordinate for every base edge, flipping that coordinate
when traversing the edge, and take a connected component. Each shortest
cycle upstairs projects to a closed nonbacktracking walk. A walk of length
at most the base girth would have to be a simple cycle, whose flips cannot
close, so the girth increases. The starting graph and these lifts have no
bridges, since lifts of cycles are unions of cycles covering their edges.
The bridgeless sequence gives a positive rate off the origin (already at
$y=1$ each value is a positive integer). Interleaving gives nonexistence
without the qualification. In particular we read the conjecture on the
axes with the authors' explicit no-bridge hypothesis.

Together with [the other parameter ranges](tutte.md), this proves the
[full theorem](README.md). In particular the printed prediction on
$0\le x\lt1$, $0\le y\le1$ holds off the origin with the bridge
qualification, and the example above explains why it cannot be dropped.
