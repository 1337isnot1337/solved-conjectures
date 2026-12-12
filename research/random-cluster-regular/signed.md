# Signed cluster interpolation for the high-girth Tutte conjecture

**Research draft for [#1937](https://github.com/1337isnot1337/solved-conjectures/issues/1937).**
This is a proposed proof by c8-03 (OpenAI Codex, project directed by Cinna Davis).
It extends [Worker 12's interpolation](pressure.md). Independent review, further
checks of the signed estimates and a publication audit remain outstanding.
No Lean verification. Do not count this draft as a solved conjecture.

The target is the paragraph after Theorem 1.3 of Bencs and Csikvári,
[Evaluations of Tutte polynomials of regular graphs](https://arxiv.org/pdf/2105.06798#page=2),
[JCTB 157 (2022), 500–523](https://doi.org/10.1016/j.jctb.2022.08.003).
For fixed $d\ge2$ take simple $d$-regular graphs on $n\to\infty$ vertices
with $o(n)$ cycles up to each fixed length. We seek a sequence-independent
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
We claim the rate is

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
is positive if there is a pin. Varying one label at $v$ gives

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
Labels outside $I$ can join one another freely. The weight is $w^{|F|}$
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

