# Simple projected cycles with simultaneous control of turn averages

Research draft for [Erdős 64](https://github.com/1337isnot1337/solved-conjectures/issues/296), 12 December 2026. This extends the trace argument in [Nostos, Appendix A](https://zenodo.org/records/24635956), especially the symmetric sum over two cuts. The attenuated transition at degree two, the reversal factorization, the quadratic inequality for its two-sided spectrum and the stationary geometric-mean estimate at zero tilt also appear in [EvanDashRust's weighted trace test](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/algebra.md). Here the argument uses a uniform bound on powers of a tilted operator and one tilt for a whole interval of lengths. See the [source register](EG20-SOURCES.md) for related approaches. No independent review or formal verification is claimed.

## Statement

All graphs are finite, simple and undirected. Let $Z$ have $n$ vertices of minimum degree at least two. Its darts are the oriented edges and a turn is a pair of successive darts without reversal. Let $`w(u,v,z)\in[-1,1]^q`$ be any vector on turns satisfying $w(u,v,z)=w(z,v,u)$. Let $`\pi:Z\to J`$ be a graph homomorphism injective on each vertex neighborhood, where $J$ has girth at least $g$. The identity is allowed.

Use the matrix $M_0$ on darts with entries

```math
M_0((u,v),(v,z))=\frac1{\max(2,d(v)-1)}\qquad(z\ne u)
```

and all other entries zero. Write $\rho$ for spectral radius. All logs without a base are natural.

**Theorem 1.** Fix $q$, $`0\lt\varepsilon\lt1`$ and $`0\lt\delta\le1/2`$. Suppose

```math
\rho(M_0)\ge 2^{-1/2+\delta}.
```

There are constants $K,C,c\gt0$ and $n_0$ depending only on these parameters with the following property. If $`n\ge n_0`$ and $`g\ge C\log\log n`$, there is **one vector** $`\alpha\in[-1,1]^q`$ such that for **each even integer**

```math
K\log n\le t\le \exp(cg)
```

there is a simple cycle of length $t$ whose projection is simple and whose average of $w$ over its $t$ cyclic turns differs from $\alpha$ by at most $\varepsilon$ in each coordinate. If the minimum degree is at least three we may also insist that $\alpha_1$ be at least $\mu_1-\varepsilon$, where $\mu$ is the expectation under a uniform dart followed by a uniformly chosen nonreversing step.

No bound on maximum degree, connectivity or mixing time is required. A sufficient condition for the hypothesis is that the fraction $u$ of darts arriving at degree two be at most $`1/2-\delta`$. This includes all graphs of minimum degree three with $`\delta=1/2`$. A version allowing small positive $u$ in the last conclusion is given in the proof.

The application below permits arbitrary connected bounded pieces with length choices on a positive fraction of turns, even when the pieces have short cycles and the path lengths vary from turn to turn. The restriction on the girth of the graph connecting the pieces is substantial.

## A bound on powers in an indefinite inner product

We first prove a finite-dimensional estimate whose constants are independent of the dimension. Use complex Euclidean coordinates. Let $R$ be a Hermitian involution and let $M=RB$, with $B$ Hermitian of spectrum in $[-a,b]$, $`0\lt a\lt b`$. Set $\kappa=\sqrt{ab}$ and $`[x,y]=x^*Ry`$. Fix $`\kappa\lt\sigma\lt\tau`$.

**Lemma 2.** All eigenvalues of $M$ of modulus at least $\sigma$ are real and semisimple. Their eigenspaces have bases with columns $x_j$ satisfying

```math
M x_j=\lambda_j x_j,\qquad [x_j,x_k]=\epsilon_j\mathbf 1_{j=k},\qquad
\epsilon_j=\mathop{\mathrm{sgn}}(\lambda_j).
```

For $X$ consisting of all these columns, and every integer $i\ge0$,

```math
\|X\|\le A,\qquad
M^i=\sum_j\epsilon_j\lambda_j^i x_j x_j^*R+E_i,\qquad
\|E_i\|\le A\tau^i
```

with $`A=A(a,b,\sigma,\tau)`$.

**Proof.** Since $`B^2\preceq (b-a)B+abI`$ and $M$ is self-adjoint for the form $`[\, ,\,]`$, we have

```math
\|Mx\|^2\le \kappa^2\|x\|^2+(b-a)[x,Mx]. \tag{1}
```

A nonreal eigenvalue forces its eigenvectors to have zero form, hence its modulus is at most $\kappa$. For a real eigenvalue outside this disk the form on its eigenspace is definite with sign the sign of the eigenvalue. A Jordan chain of length two would have its first nonzero vector orthogonal for the form to the whole eigenspace, a contradiction. Distinct real eigenspaces are orthogonal for the form, giving the indicated bases.

On the span of the selected positive eigenspaces, apply (1) to $`M^{-1}x`$, using the inverse on this span. In the selected basis $`[M^{-1}x,x]\le[x,x]/\sigma`$. Iterating the inequality and using $`[M^{-k}x,M^{-k}x]\le\sigma^{-2k}[x,x]`$ gives

```math
\|x\|^2\le\frac{(b-a)\sigma}{\sigma^2-\kappa^2}[x,x].
```

Indeed the remainder $`\kappa^{2k}\|M^{-k}x\|^2`$ tends to zero for each fixed matrix by diagonalization. Use $-M,-R$ on the negative span. The triangle inequality now bounds $`\|X\|`$ uniformly. Thus

```math
P=I-X\,\mathop{\mathrm{diag}}(\epsilon_j)X^*R
```

is a uniformly bounded projection onto the invariant form-orthogonal complement $F$. It commutes with $M$.

It remains to control the powers on $F$. If $F=0$ this is immediate. In Euclidean orthonormal coordinates on $F$, let $M_F$ be the restriction and $R_F$ the compression of $R$. Then $`R_F M_F`$ is Hermitian and $`\|R_F^{-1}\|\le\|P\|`$. Indeed for $x\in F$,

```math
\|x\|=\sup_{\|y\|=1}|[x,y]|=\sup_{\|y\|=1}|[x,Py]|\le\|P\|\|R_Fx\|.
```

We prove a uniform inverse bound for $`H(z)=R_F(zI-M_F)`$ on $`|z|=\tau`$. All eigenvalues of $M_F$ have modulus less than $\sigma$, which by itself would only give a dimension-dependent bound. Put $`d=(\tau-\sigma)/2`$. In the closed annulus $`\tau-d\le |z|\le\tau+d`$, if a unit vector $x\in F$ has $`\|H(z)x\|\le\eta`$, then $`\|Mx-zx\|\le\|P\|\eta`$. Consequently (1) and the imaginary part of $`x^*H(z)x`$ give, for a sufficiently small fixed $\eta_0\gt0$ and $`0\le\eta\le\eta_0`$,

```math
(\mathop{\mathrm{Re}}z)[x,x]\ge c_0\gt0,\qquad
|(\mathop{\mathrm{Im}}z)[x,x]|\le \eta . \tag{2}
```

Here $c_0$ may be any fixed positive constant less than $`((\tau-d)^2-\kappa^2)/(b-a)`$, with $\eta_0$ chosen accordingly.

For real $z$ in $`[\tau-d,\tau+d]`$ the ordered eigenvalues of the Hermitian pencil $H(z)$ are 1-Lipschitz by the min-max principle. Wherever such a function $f$ is differentiable and $`|f(z)|\le\eta_0`$, its derivative is at least $`c_1=c_0/(\tau+d)`$. To see this, take unit eigenvectors for $f(z+h)$ along a sequence with $h\to0$ and with unit limit $x$. This is an eigenvector for $f(z)$. Subtract the eigenvalue equations after left multiplication by $`x^*`$ to obtain $`f'(z)=x^*R_Fx`$, then apply (2). On the real interval centered at $-\tau$ the derivative is at most $-c_1$ instead.

Therefore $`|f(\tau)|\ge\min(\eta_0/2,c_1d/2)`$ and similarly at $-\tau$. Otherwise, integrating the derivative in the direction toward zero until the first exit from $`(-\eta_0,\eta_0)`$ or the endpoint would force a zero. Such a zero would give a real eigenvalue of $M_F$ in the interval. This proves the inverse bound at the two real points and hence on fixed neighborhoods of them since $`\|R_F\|\le1`$. On the rest of the circle the imaginary part is bounded away from zero, so (2) proves the inverse bound there too. Finally $`(zI-M_F)^{-1}=H(z)^{-1}R_F`$. Integration on this circle for the powers of $M_F$, followed by multiplication by $P$, proves the assertion about $E_i$.

## The tilted trace and the cost of a collision

Define $M=M_s$ by multiplying the nonzero entries of $M_0$ by $`\exp(s\cdot w)`$ for $`s\in{\mathbb R}^q`$. Let $R$ be dart reversal. Then $B=RM$ consists of symmetric blocks on darts leaving the same vertex, by the symmetry of the turn weights. At zero tilt the block at a vertex of degree $d$ is the all-ones matrix minus the identity, divided by $`\max(2,d-1)`$. All eigenvalues are in $[-1/2,1]$. For $`\|s\|_1\le r`$ the perturbation of $B$ has norm at most $e^r-1$ by absolute row sums. Thus we can take

```math
a=1/2+e^r-1,\qquad b=e^r,\qquad
\theta=e^r/\sqrt2\le\kappa=\sqrt{ab}.
```

By entrywise comparison $`\rho_s=\rho(M_s)\ge\rho_*=e^{-r}2^{-1/2+\delta}`$. Fix $r\gt0$ so small that $`\kappa\lt\rho_*`$ and choose fixed $`\kappa\lt\sigma\lt\tau\lt\rho_*`$.

A useful lower bound is

```math
p(s)=\log\rho_s\ge s\cdot\mu-u\log 2. \tag{3}
```

Indeed, uniform measure on darts is stationary for the walk that chooses each nonreversing successor uniformly, since the transition matrix is doubly stochastic. Start that walk uniformly. The average row sum of $`M_s^k`$ is the expectation of the exponential of the sum of $`s\cdot w`$ over its $k$ turns minus $\log 2$ times the number of turns at degree two. Use Jensen's inequality, take $k$-th roots and let $k$ tend to infinity. The roots converge to the spectral radius because the average row sum of a nonnegative matrix of order $N$ is between its maximum row sum divided by $N$ and its maximum row sum. This also proves the sufficient condition on $u$.

Write $`N=2|E(Z)|\le n^2`$. With the eigenvalues of Lemma 2 put $`S_i=\sum_k|\lambda_k|^i`$. Perron–Frobenius gives $`S_i\ge\rho_s^i`$. At an even length $t$, the total weight over rooted cyclically nonbacktracking walks satisfies

```math
S_t-N\sigma^t\le\mathop{\mathrm{tr}} M^t\le N\rho_s^t. \tag{4}
```

The rest of this section bounds the part lost by requiring a simple projection. All constants denoted by $A'$ below are uniform in $s,Z,J$ and may increase.

Let $F_v$ be coordinate projection onto the darts whose **tails** have image $v\in V(J)$. Take the largest even integer $h=2l\lt g$. Then

```math
\|F_vM^l\|\le\theta^l,\qquad
\|F_vRM^l\|\le b\theta^{l-1}. \tag{5}
```

For the first estimate, distinct $l$-step dart walks starting in this fiber have distinct final darts. In fact their initial $l$ edges form paths to the same final tail if the final dart agrees. Cancel the maximal common suffix and concatenate one remaining path with the other reversed. If a nonempty walk remains it is internally nonbacktracking, even after projection by local injectivity. Its projected endpoints agree and its length is at most $2l\lt g$, impossible since a shortest positive subwalk with equal endpoints would give a cycle. Hence the relevant rows have disjoint supports, with each entry coming from at most one walk. Each step has sum of squared weights at most $`e^{2r}/2`$, proving the row norm bound. For the second estimate use $`RM^l=BM^{l-1}`$ and that $B$ commutes with $F_v$.

Let $\Lambda$ be the diagonal matrix with entries $`|\lambda_k|`$. Equation (5), the identity $`M^l x_k=\lambda_k^l x_k`$ and Lemma 2 give

```math
\|F_v X\Lambda^l\|+\|F_v R X\Lambda^l\|\le A'\theta^l. \tag{6}
```

The signs of the powers only change columns by signs.

For a repeated projected vertex at two specified positions of cyclic gaps $i,j$, we have $i+j=t$ and $i,j\ge g$. Its weight is exactly

```math
\sum_v\mathop{\mathrm{tr}}(F_v M^i F_v M^j).
```

Use Lemma 2 on both factors. The term with two remainders has absolute value at most $`A'N\tau^t`$ by summing the ranks of $F_v$. Terms with just one remainder have combined absolute value at most $`A'(\tau^i S_j+\tau^j S_i)`$, since $`\sum_v\|F_v x_k\|\|F_v R x_k\|\le\|x_k\|^2`$. The term with no remainders has absolute value at most

```math
\sum_{k,m} H_{km}|\lambda_k|^i|\lambda_m|^j,\qquad
H_{km}=\sum_v |x_k^*R F_v x_m|\,|x_m^*R F_v x_k|.
```

This matrix $H$ is nonnegative and symmetric. For fixed $k$ we have

```math
\sum_m H_{km}|\lambda_m|^h\le A'\theta^h. \tag{7}
```

Indeed for each $v$ the two factors, as vectors indexed by $m$ and each multiplied by $`|\lambda_m|^l`$, have Euclidean norms bounded respectively by $`A'\theta^l\|F_v R x_k\|`$ and $`A'\theta^l\|F_v x_k\|`$ by (6). Apply Cauchy–Schwarz first in $m$ then in $v$.

Now use the symmetric rearrangement of Nostos. For $x,y\gt0$, expand

```math
x^hy^h(x^{i-h}-y^{i-h})(x^{j-h}-y^{j-h})\ge0.
```

Summing with weights $H_{km}$ and using (7) bounds the term with no remainders by

```math
\sum_{k,m}H_{km}|\lambda_k|^{t-h}|\lambda_m|^h\le A'\theta^h S_{t-h}.
```

Hölder gives $`S_{t-f}\le N^{f/t}S_t^{1-f/t}`$ for $`0\le f\le t`$. For $`t\ge K\log n`$ choose $K$ large enough that $`\tau N^{1/t}/\rho_s\le\tau e^{2/K}/\rho_*\le\beta\lt1`$. Combining the bounds, the collision weight for each pair of cuts divided by $S_t$ is at most $`A'\beta^h`$. There are fewer than $t^2$ pairs. Choose $c\gt0$ so small that $`e^{2c}\beta\lt1`$. For $`t\le\exp(cg)`$, the relative loss tends uniformly to zero as $g$ grows since $`h\ge g-2`$. The loss in (4) is at most $`\beta^t S_t`$. Taking $C$ large enough that $cC\gt1$ and then $n_0$ large gives

```math
\text{weight of walks with simple projection at length }t
\ \ge\ \tfrac12 S_t\ \ge\ \tfrac12\rho_s^t . \tag{8}
```

A simple projection forces the walk itself to be a simple cycle.

## A single tilt for every length

The function $p$ in (3) is convex by Hölder applied to the sums over all walks of length $k$ used there, followed by taking the limit of their normalized logarithms. Entrywise comparison gives $`|p(s)-p(y)|\le\|s-y\|_1`$.

Choose a closed box strictly inside $`\|s\|_1\lt r`$ with first coordinate in $`[r/4,r/2]`$ and all other coordinates together of absolute sum at most $`\varepsilon r/100`$. Give each coordinate positive width. For a small fixed $z\gt0$ write

```math
D_a(s)=p(s+ze_a)+p(s-ze_a)-2p(s).
```

All these differences are nonnegative. With all other coordinates fixed, integration along one coordinate over its box interval gives at most $2z^2$ by cancellation except at the ends and the Lipschitz bound. Thus the average of $`\sum_a D_a`$ in the box is at most $`2z^2`$ times the sum of reciprocal widths. Take $z$ small enough depending only on the parameters so that the shifted boxes are still in the ball, $`z\le r/8`$ and this last bound is at most $`\varepsilon z/2`$. There exists a point $s$ where each $`D_a(s)\le\varepsilon z/2`$. Use

```math
\alpha_a=\frac{p(s+ze_a)-p(s-ze_a)}{2z}.
```

These are in $[-1,1]$. The forward and backward slopes differ from $\alpha_a$ by at most $`\varepsilon/4`$. If $`\bar w_a\ge\alpha_a+\varepsilon`$ on a rooted cyclic walk, its weight at $s$ is at most its weight at $s+ze_a$ times $`\exp(-tz(\alpha_a+\varepsilon))`$. By (4) at that tilt, the total such weight at $s$ is at most

```math
N\rho_s^t\exp(-3tz\varepsilon/4).
```

The same estimate holds for the lower tail. Increase $K$ and then $n_0$ so that the sum over all $2q$ tails is less than the right side of (8). For every allowed $t$ this leaves a cycle meeting all the requirements with the same $\alpha$.

Finally $p(0)\le0$ and (3) gives $`p(s_1 e_1)\ge s_1\mu_1-u\log 2`$. The backward slope in coordinate one dominates the secant from zero to $s_1$ with the other coordinates fixed. Using Lipschitz continuity twice gives

```math
\alpha_1\ge\mu_1-\frac{u\log2+2\varepsilon r/100}{s_1}
\ge\mu_1-4u(\log2)/r-0.08\varepsilon.
```

This proves Theorem 1 and the stated extension for small $u$.

## Realizing lengths in a graph made of pieces

Start with a graph $J$ on $n$ vertices. At each vertex put a connected piece, disjoint from all others. For each edge $e=uv$ of $J$ specify one port in the piece at each end and a link between those ports. Different ports at the same vertex may coincide. Each link can be a graph with its own internal vertices, disjoint from everything else, supplying a choice of simple paths between its two ports. At a turn one may take any simple path inside the vertex piece between the corresponding ports, using the path of length zero at coincident ports. A simple cycle of $J$ therefore gives independent choices, one at each vertex and one on each link, all yielding simple cycles in the realized graph. Extra edges can be ignored.

Fix an integer $D\ge1$. Suppose the vertex pieces have order at most $D$ and each link has an available path of length at most $D$. A **choice of gap** $d$ for $d=1$ or $2$ means that two available paths have lengths differing by $d$, both at most $D$. Measure its density by the probability for a uniform dart of $J$ that its link has such a choice, plus the probability at a uniform dart followed by a uniform nonreversing step that the turn has such a choice.

**Corollary 3.** Fix $`0\lt\gamma\le1`$. There exists $u_0\gt0$ depending only on $\gamma$ such that the following holds. Suppose $J$ has minimum degree at least two, the fraction of darts arriving at degree two is at most $u_0$, and the density of choices of one of the two gaps is at least $\gamma$. For suitable $C,K,c\gt0$ depending only on $D,\gamma$, if $n$ is sufficiently large and $`g=\mathop{\mathrm{girth}}(J)\ge C\log\log n`$, the realized graph has cycles of **every even length** in

```math
[K\log n,\exp(cg)].
```

For gap one this holds also for odd lengths. In particular there is a dyadic cycle.

**Proof.** Fix the gap $d$. At every eligible link and turn designate the shorter option of one pair of gap $d$ as baseline and the other as alternative. Elsewhere designate a single path of length at most $D$. Use the same paths in reverse. On a turn let $a$ be its baseline length plus half the sum of the two incident link baseline lengths. Let $f$ count the turn choice, if present, plus half the number of incident link choices. Thus $`1\le a\le2D`$, $`0\le f\le2`$, and on a cycle the sums $A,F$ of $a,f$ are the baseline length and the number of independent choices.

For gap two a parity precaution is useful. Fix a spanning tree of each vertex piece and color its vertices by the parity of their distance from a root. Give a link the binary label equal to its baseline length plus the colors of its two ports modulo two. Pass to the ordinary two-sheet cover of $J$, where a link switches sheets precisely when its label is one. On a closed projected walk lifted from this cover the sum of the link lengths and the **tree** path lengths is even, since the labels sum to zero and the tree path lengths have parity equal to the sum of the endpoint colors. The cover has the same degree proportions and stationary turn statistics as $J$ and is locally injective. For gap one use $J$ itself.

Apply Theorem 1 with $`\delta=1/4`$, $`w=(f/2,a/(2D))`$ and $`\varepsilon=\gamma/(1000(D+2))`$, pulling back to the cover when used. Take $`u_0\le\min(1/4,\gamma r/(32\log2))`$ using the fixed radius for $\delta=1/4$. The proof supplies a vector $`(\psi/2,\lambda/(2D))`$ with $`\psi\ge\gamma/2`$ by (3) and the last bound of Theorem 1. We have $`1\le\lambda\le2D`$ and $`0\le\psi\le2`$ by entrywise comparison for the corresponding secant slopes.

For any target $L$ in the claimed range, even when $d=2$, take the nearest even $t$ to $`L/(\lambda+d\psi/2)`$. The denominator lies in $[1,2D+2]$. We may increase $K,C$ and decrease $c$ so that $t$ lies in the range of Theorem 1, allowing for up to $2n$ vertices. The simple projected cycle given there satisfies

```math
|A-\lambda t|\le2D\varepsilon t,\qquad
|F-\psi t|\le2\varepsilon t,\qquad
|L-(\lambda+d\psi/2)t|\le2D+2.
```

For large $n$ both $L-A$ and $A+dF-L$ exceed $`\gamma t/8`$. When $d=1$ or $A$ is even we can choose the required number of alternatives directly. In the remaining case $d=2$ and $A$ is odd. At least one turn has baseline parity different from its tree path parity. Replace just this turn by its tree path. The new baseline is even, changes by at most $D$ and loses at most one choice. Both margins still suffice. This proves the result, since $C$ can be taken so that the ratio of endpoints grows without bound.

## A robust version without a density assumption on choices

Here and below girth in a multigraph counts a loop as one and a parallel pair as two.

**Theorem 4.** For each fixed integer $B\ge1$ there is a constant $\zeta\gt0$ such that for each fixed integer $D\ge B$ there is $C\gt0$ with the following property. Take a loop-allowing multigraph $J$ of minimum degree at least three with $m$ edges, for sufficiently large $m$. Use the pieces and links above, with vertex pieces of order at most $B$. At all but at most $\zeta m$ vertices require either a singleton piece or at least one pair of incident edge ends allowing a choice of gap one or two. Suppose that after deleting at most $\zeta m$ edges we have

* girth at least $`C\log\log m`$, and
* on every surviving edge either a single ordinary edge as link or a choice of gap one or two, with both lengths at most $D$.

The realized graph contains simple cycles of **every even length** from $`K\log m`$ to $`(\log m)^2`$, for a suitable constant $K$. In particular it contains a dyadic cycle. Pairs witnessing a choice in a vertex piece may be lost when edges are deleted.

**Proof.** Use thresholds $`L=10^4 B`$, $`\xi=1/(10^4 L)`$, $`\gamma=\xi/(16L)`$. Take $`\zeta\le\xi/100`$ so small that $`2\zeta/(1-3\zeta)\le u_0`$ from Corollary 3 for this $\gamma$. In particular $\zeta$ is independent of the link length bound $D$. In both applications below increase $C$ so that upper length bounds exceed $`(\log m)^2`$.

We record the deletion accounting. After losing $p$ edges from a graph of minimum degree three, the total deficit $`\sum_v\max(0,3-d(v))`$ is at most $2p$. Removing any vertex of degree at most one drops this total by at least one, since it can cost at most one further incidence at a surviving vertex. The resulting 2-core has at least $m-3p$ edges and at most $2p$ bivalent vertices. These estimates still hold if some discarded vertices have been omitted from the start, provided all their incident edges are among those lost and each retained vertex originally had degree at least three. We will always retain a positive fraction of the edges in a simple graph on at most $2m$ vertices, thus also on at least a constant times $\sqrt m$ vertices.

Call a surviving link nontrivial if it is not a single ordinary edge. Count these links plus all nonsingleton pieces at vertices of original degree at most $L$. First suppose the count is at least $\xi m$. Make the specified deletions and take the 2-core. Of the items counted, at most $`\zeta m+9\zeta m`$ are exceptional or lost or have an incident deletion, counting edges lost in forming the core as well. Thus we have at least $\xi m/2$ remaining witnesses of choices. Either at least $\xi m/4$ are links or at least $\xi m/4$ are vertices. For a link, its two orientations have total probability at least $1/m$. For a vertex witnessing a choice between two incident edges, the two orders of that turn have total probability at least $`1/(mL)`$. Selecting the better of the two gaps gives density at least $\gamma$. The fraction arriving at bivalent vertices is at most $`2\zeta/(1-3\zeta)`$. Apply Corollary 3 to the 2-core.

Now suppose the count is less than $\xi m$. Discard the nontrivial links and all edges incident to nonsingleton pieces at vertices of degree at most $L$. At each vertex of degree greater than $L$, split the incidences into groups having the same physical port, ignoring all internal edges in its piece. Count the group sizes **before** any deletions. Retain one vertex per group of size at least three and discard every edge incident to smaller groups. There are fewer than $2m/L$ high-degree vertices, with at most $B$ groups at each. Including the specified deletions, the total number $p$ of lost edges is bounded by

```math
p\le(\zeta+(1+L)\xi+4B/L)m\le m/100.
```

The retained graph is physically present, since distinct retained groups use distinct ports and all links kept are single edges. Its girth satisfies the same bound since splitting vertices projects each simple cycle to a closed trail containing a cycle. The original incidence count at every retained vertex was at least three. Take the 2-core as above, with bivalent dart fraction at most $`2p/(m-3p)\lt1/4`$. Apply Theorem 1 with zero statistic. Both cases prove the claimed interval.

## Application to bounded connected partitions

Take a simple 2-connected graph $G$ on $n$ vertices of degree at least three except for at most one vertex of degree two, the defect. Partition the vertices into connected induced pieces of order at most $B$. Write $Q$ for the quotient retaining all edges between pieces, including multiplicities, and dropping internal edges. The whole graph may have small girth.

**Corollary 5.** For fixed $B$ and sufficiently large $n$, assume the following local conditions.

1. In each cyclic piece avoiding the defect with at least three edges to other pieces there is a pair of ports joined inside it by paths differing in length by one or two.
2. In each piece avoiding the defect with just two edges to other pieces, let $d,b$ be the minimum and maximum lengths of paths between its two ports. It has a pair of such paths of consecutive lengths and $`b\ge2d+2`$.

There are constants $\eta,C\gt0$ depending only on $B$ such that if deleting at most $`\eta |E(Q)|`$ edges of $Q$ gives girth at least $`C\log\log n`$, then $G$ has a dyadic cycle.

In the case of a 3-edge-connected graph condition 2 is empty. Condition 1 follows from [eg11's marked-pair theorem](https://github.com/1337isnot1337/solved-conjectures/blob/af19db30c45ce79c3793fbdd4eac66b6477cefe4/research/erdos-gyarfas-conjecture/DFS-SPINE.md), with every vertex incident to an exterior edge marked. Indeed all vertices of internal degree below three in such a piece are marked. Every component left by deleting one vertex of the piece has a mark by 2-connectivity of $G$. Even in the unicyclic exception there are two marks whose projections on the rim have the same parity and are at the prescribed step, giving gap two.

**Proof.** Suppose there is no dyadic cycle. First expand every tree piece into its singleton vertices, keeping the tree edges. This preserves the stated girth bound after the specified deletions, since a cycle must project to a nonempty closed trail and hence contain a quotient cycle in its projection. No new nonsingleton pieces arise. The number of edges can only increase. Use $Q$ also for this refined quotient, and put $m_Q=|E(Q)|$. It is connected and bridgeless since $G$ is. Its minimum degree is at least two. Each bivalent vertex other than a piece containing the possible defect has distinct ports by 2-connectivity and the degree condition, so is covered by condition 2.

Consider any cycle in $Q$, allowing a parallel pair. Let $k$ be its number of bivalent pieces satisfying condition 2 and avoiding the defect, and $s$ the number of other pieces on it. For these $s$ pieces fix any simple port paths, of length zero when the ports agree. Include one joining edge per piece in counting lengths. The resulting crossing lengths have minimum and maximum

```math
A=a_0+\sum_{i=1}^k(d_i+1),\qquad
U=a_0+\sum_{i=1}^k(b_i+1),\qquad s\le a_0\le Bs.
```

The expansions are simple cycles, including for a parallel pair since the original graph is simple. In particular $`U-2A\ge k-Bs`$.

If $k\ge B$, reserve $B$ of these $k$ pieces for their consecutive choices. Use the minima of the other pieces and successively switch them to their maxima. Each jump is at most $B$, while the reserved pieces supply an interval of width $B$. Thus every integer in $`[A+B^2,U-B^2]`$ occurs, since the loss at either end on the reserved pieces is at most $B^2$. In particular $`k\ge Bs+3B^2`$ would force a dyadic, by giving an interval whose top is at least twice its bottom. We have proved

```math
k\lt Bs+3B^2. \tag{9}
```

If $Q$ is a cycle this bounds its order and hence $n$, which is excluded for sufficiently large $n$. Otherwise suppress all bivalent vertices to obtain a bridgeless multigraph $J$ of minimum degree at least three, possibly with loops. Denote by $r_e$ the number of $Q$-edges in the chain giving $e\in E(J)$ and by $m$ the number of edges of $J$. Each length-$`l`$ cycle in $J$, including a loop or a parallel pair, gives a cycle in $Q$ with $s\le l+1$, allowing for the one defect. By (9),

```math
\sum_{e\in C}r_e\le T|C|,\qquad T=2B+2+3B^2. \tag{10}
```

This gives $`m_Q=\sum_e r_e\le Tm`$. Indeed choose a uniform even subgraph of $J$, with loops contributing two incidences. Every edge is on a cycle and has inclusion probability one half by toggling that cycle. Decompose the subgraph into edge-disjoint cycles, apply (10) and take expectations. In particular $`m\ge n/(BT)`$.

Take $\zeta$ for $B$ from Theorem 4 and set $`\eta=\zeta/(4T)`$. In $J$ delete every edge whose chain meets a specified deletion in $Q$, every edge whose chain has an internal piece containing the defect, and every edge with $`r_e\gt 4T/\zeta`$. The first class has size at most $\zeta m/4$, the second at most one and the third at most $\zeta m/4$ by the sum bound. By (10) the remaining graph has girth at least $`(C/T)\log\log n`$. We may choose $C$ large enough for Theorem 4 since $`m\le n^2`$.

The original pieces at the unsuppressed vertices meet Theorem 4 by condition 1, with at most one exception for the defect. Each surviving chain with an internal piece gives a choice of gap one by condition 2, fixing all other paths on that chain. Both lengths are at most $`D=B\lceil4T/\zeta\rceil`$. Chains of one edge use an ordinary link. Theorem 4 applies because $\zeta$ was chosen independently of $D$, and contradicts dyadic avoidance.

**Status of condition 2.** For a least one-defect obstruction as in [eg07's note](https://github.com/1337isnot1337/solved-conjectures/blob/1d39fa7908b98aa5acd0fc40729fd93a50df0bdb/research/erdos-gyarfas-conjecture/TWO-VERTEX-SEPARATORS.md), the consecutive lengths follow from the peripheral-cycle argument there. Indeed a two-boundary piece avoiding the defect has distinct terminal vertices of internal degree at least two and all others of degree at least three. Its blocks form a chain between the terminals since $G$ is 2-connected. At least one block is a nonbridge, and on such a block the argument gives consecutive lengths. Append fixed paths on the other blocks. The strict inequality $`b\ge2d+2`$ on every such smaller piece would follow from [EvanDashRust's computer-assisted detour margin](https://github.com/EvanDashRust/Conjecture-Killers/blob/9395a3784e28031f6006cfc873461f359f6784d5/Research/Erdos64/work/astra63/detour_margin.md). That computation and its dependencies have not been independently verified here. The argument takes the exact local inequalities as hypotheses. No detour bound is used in Theorems 1 or 4.

**Remaining obstruction.** In particular, in a large 2-connected, 3-edge-connected simple graph of minimum degree three with no dyadic cycle, every bounded connected partition as above must leave cycles below the stated girth scale even after a small proportional edge deletion in its quotient, using the marked-pair theorem. This does not give the required partition in general. Neither a bounded-size partition with sparse short quotient cycles nor a separate argument covering all graphs with persistent short quotient cycles is proved here.
