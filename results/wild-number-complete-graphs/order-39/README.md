# Wild number at orders 39 and 40

**Theorem.** Every minimum proper edge colouring of $K_{39}$ or $K_{40}$ has wild number 26. At order 39 the wild edges can be taken as two edges on each of thirteen disjoint triples. At order 40 any prescribed vertex can be isolated in the wild edge set.

This is a computer-assisted partial result on [Dawkins, Nappo, Tong and Zimbizi, v1, Conjecture 6.1](https://arxiv.org/html/2610.22142v1#S6). The [audit](audit.md) records the search, checks and scope. The general conjecture remains open.

## Reduction to triples

A wild edge set connects the graph when supplemented by any one colour class. A component on two vertices would stay isolated for the colour on their edge. Two isolated vertices would stay separated from the rest for the colour of the edge joining them. At order 39 even one isolated vertex fails, by using its missing colour. There are therefore at most 13 components at order 39 and at most 14 at order 40. Both counts require at least 26 wild edges.

By capacity the 39 colour classes at order 39 are near-perfect matchings with distinct missed vertices. Complete them to perfect matchings by adding a root $z$ joined to each missed vertex in its missing colour. We call the other vertices ordinary. For a colour $c$ call an ordinary set $c$-closed when it is paired internally by $c$ after adjoining $z$ exactly when its size is odd. Say closed if this holds for some colour. Complementation among the ordinary vertices preserves closure with its colour.

Take a partition into triples and put a tree on each triple. The partition **wins** if no nonempty proper union of triples is closed. This criterion is exact. After contracting the trees, any disconnected colour has a nontrivial union of components on the side away from the root, and any closed union gives a cut. The root is a leaf for each colour, so deleting it preserves connectivity. Conversely at order 40 delete any prescribed vertex of the one-factorization, apply the odd case, then restore the vertex.

## A design with multiplicities

Let $g(T)$ count the colours closing the ordinary triple $T$. Each pair lies in exactly three triples counted with multiplicity. The possibilities come from the colour on the pair or the colours joining one of its two vertices to $z$. Thus $0\le g\le 3$ and

```math
N=\binom{39}{3}=9139,\qquad W=\sum_T g(T)=\binom{39}{2}=741.
```

Write $m$ for the number of distinct closed triples, and put

```math
\delta=1-m/W,\qquad
\rho=\frac1W\sum_T\binom{g(T)}2,\qquad
h_i=\frac{\#\{T:g(T)=i\}}{W}\quad(1\le i\le 3).
```

The union of two distinct colours consists of alternating cycles. They close a common triple exactly when the cycle through $z$ is a square. Hence $\rho$ is the fraction of colour pairs with a root square. The three counts give

```math
(h_1,h_2,h_3)=(1-3\delta+\rho,\ 3\delta-2\rho,\ \rho-\delta).
```

## The contradiction

A uniform $h$-frame consists of a uniform $h$-set $Y$ of ordinary vertices and a uniform partition of its complement into triples. It passes if no nonempty collection of these exterior triples has closed union. For a triple $A$ of $Y$ let $U(A)$ count all choices of a colour and an exterior subcollection whose union with $A$ is closed in that colour. This includes the empty subcollection.

At $h=9$, let $f_x$ be the mean of $U(A)$ over triples in $Y$ containing $x$, and $f$ the mean over all triples in $Y$. We compare two estimates for the same energy

```math
\mathcal E=4\,\mathbf E\left[\mathbf{1}_{\mathrm{pass}}
  \left(\frac19\sum_{x\in Y} f_x^2-f^2\right)\right].
```

The quantity inside the outer expectation is nonnegative. The factor four gives the squared norm of the projection onto the space of centred sums of point functions on triples. Equivalently for two independent uniform triples $A,B$ the bilinear kernel is $4(\lvert A\cap B\rvert-1)$. Indeed the law obtained by planting one common point weights the independent law by $\lvert A\cap B\rvert$.

* If there is no winning partition, the [frame inequalities](frames.md) show that passing frames must have many witnesses concentrated at particular points. They give the lower bound below.
* The [marked-triple calculation](marks.md) bounds the same energy from above. It uses at most two specified exterior triples and applies to every colouring.

```math
\begin{aligned}
\mathcal E &\ge 0.01824+0.01999\delta+0.00899\rho,
\\ \mathcal E &\le 0.01790+0.01987\delta+0.00896\rho .
\end{aligned}
```

All displayed decimals are rational and rounded outwards. Both parameters are nonnegative. This contradiction proves the theorem. The [verifier](verify_39.py) checks the two inequalities with finer rounding.
