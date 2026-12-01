# Arbitrarily long runs of represented integers

**Partial theorem.** Fix $r\ge2$, put $s=r+1$, and let $E$ be any nonempty finite set of integer shifts. There exist a degree-$`r`$ polynomial $P\in\mathbb Z[T]$ with positive leading coefficient and a residue class of $t$ modulo a fixed positive integer such that, for every sufficiently large positive $t$ in that class, *every* $P(t)+h$, $h\in E$, is a sum of $s$ positive $r$-full integers. Given $\eta>0$, each summand can be made to lie within $\eta(P(t)+h)$ of $(P(t)+h)/s$.

In particular, for every fixed $L$ there are arbitrarily large blocks of $L$ consecutive represented integers. There is such a block in $[X,X+C_{r,L}X^{1-1/r}]$ for all sufficiently large $X$, since successive values of $P$ on the progression are spaced by $O_{r,L}(X^{1-1/r})$ there. The construction does not prescribe where within that interval the block starts. Cofiniteness of the represented set, required by [Erdős #1107](https://www.erdosproblems.com/1107), remains open.

### The interpolation identity

For every shift $h$ give its $s$ terms their own positive integer nodes $b_{ih}$, all distinct even across shifts. Choose integer moments $C_0,\ldots,C_r$ common to all the shifts. Within each grid solve for rational weights $z_{ih}$ by

```math
\sum_{i=1}^s z_{ih} b_{ih}^{j}=C_j+h1_{j=0}\qquad(0\le j\le r).
```

The Vandermonde matrix is invertible. This yields the polynomial identities

```math
P(T)+h=\sum_{i=1}^s z_{ih}(1+b_{ih}T)^r,\qquad
P(T)=\sum_{j=0}^r\binom rj C_j T^j .
```

We construct positive integral weights with the following property. At a fixed finite set of primes all weights already have valuation zero or at least $r$. Outside this set any prime divides at most one weight, and divides none of the nodes of that grid at its position. There are then only finitely many remaining primes that occur to a positive power less than $r$. At such a prime $p$ choose $t\equiv-1/b_{ih}\pmod p$ for its one affected weight. At the fixed primes choose $t\equiv0\pmod p$. The Chinese remainder theorem gives a common progression. At all other primes the $r$-th-power factor already contributes valuation a multiple of $r$. This proves that every term in the identities is $r$-full.

### An elementary counting observation used twice

Suppose integer vectors range over a growing rectangular box, restricted to one fixed residue class modulo a fixed $W$ in each coordinate. Assume the side lengths are comparable to $R$ with fixed positive constants. Consider a fixed finite list of pairs of affine integral forms. At each prime $p$ under consideration, assume the linear parts of both forms in every pair are independent modulo $p$ and $p\nmid W$. The proportion on which a given pair vanishes simultaneously at some such $p>K$ is at most $\sum_{n>K}n^{-2}+o(1)$ as $R\to\infty$, provided both form values are nonzero and $O(R)$ in the boxes.

Indeed two columns give an invertible minor modulo $p$. After the other coordinates are chosen, the two coordinates in those columns have one required residue each. In the progressions their conditional proportion is at most $(1/p+1/D_R)^2$, where $D_R\gg R/W$ is the least number of choices in any one coordinate. Only $p\le C R$ need be considered. In summing this bound the cross term costs $O(\log(2R)/D_R)$ and the last term $O(R/D_R^2)$. One can also omit the finitely many exact zero hyperplanes at a cost $o(1)$. Rational forms with fixed denominators prime to all the primes under consideration are treated by clearing denominators. In what follows choose $K$ large enough that the sum of these bounds over all pairs used at either stage is less than $1/2$, and also $K>s|E|+1$. Only the number of nodes is needed in choosing $K$.

### Conditions at the small primes

Fix a positive $N_0$ with $n_h=N_0+h>0$ for all $h$. At each $p\le K$ take the local moments $(N_0,0,\ldots,0)$. For distinct nonzero nodes the corresponding weights are $n_h L_{ih}(0)$, where

```math
L_{ih}(X)=\prod_{j\ne i}\frac{X-b_{jh}}{b_{ih}-b_{jh}}
```

is the Lagrange polynomial of its node. For every $h$ we can choose local integer nodes making all those weights have valuation zero or at least $r$. Here are choices covering even $p=2$ and all $t_h=v_p(n_h)$.

* If $t_h=0$ or $t_h\ge r$, choose nodes equal to powers of $p$ with strictly decreasing valuations, successive gaps at least $r$. For the first node $L_{1h}(0)$ is a unit. At every later node the factors from earlier nodes have positive valuations whose sum is at least $r$, while those from later nodes are units.
* If $0<t_h<r$, take the first two nodes to be $p^V$ and $p^V(1+p^{t_h})$. Choose the rest as powers of $p$ with valuations strictly below $V$, again with gaps at least $r$ including the first gap. Choose $V$ large enough for this. The first two Lagrange weights each have valuation $-t_h$ before multiplication by $n_h$. All later weights have valuation at least $r$ before that multiplication.

There are no zero weights and no zero denominators within a local grid. Continuity of these finitely many rational functions gives fixed residue classes of the nodes and the moments to sufficiently high powers of $p$ preserving their valuations. Different grids may coincide locally at these small primes. Use the Chinese remainder theorem to impose all these finite conditions.

### Choosing the nodes and the real signs

Fix distinct positive real numbers $\gamma_1,\ldots,\gamma_s$ and set $d_i=\gamma_i^{-r}$. In each grid require its nodes divided by $R$ to be very close to the corresponding $\gamma_i$. Use disjoint smaller intervals of positive fixed lengths for the normalized nodes, also separating the different grids. This ensures all integral nodes are distinct. In normalized coordinates the moment vector $\mu_j=\sum_i d_i\gamma_i^j$ gives weights $d_i>0$ at the original real grid. Matrix inversion is continuous. Thus by taking the node intervals sufficiently close, moments sufficiently near $\mu$ produce positive weights with each leading term $z_i(b_i/R)^r$ as close to one as desired at this normalized scale.

Adjoin the sentinel node zero to the list of all nodes. Require that at each $p>K$ there is at most one colliding unordered pair of nodes modulo $p$. Two different unordered pairs give linearly independent difference forms even when they share one endpoint or one endpoint is the sentinel. Integer differences are nonzero and $O(R)$. The counting observation in the small-prime residue classes therefore supplies a grid meeting this requirement for large $R$. Fix that grid henceforth.

### Primes dividing node differences

Adjoin to the fixed set all primes $p>K$ dividing a difference between two nodes, including differences with the sentinel. There is just one colliding pair at each such prime. If the two entries are in different grids or one is the sentinel, each individual Vandermonde matrix is invertible modulo $p$. Each weight is a nonconstant affine linear function of the moments, so a union bound over at most $s|E|<p$ affine hyperplanes gives a moment vector making all weights units.

If two entries in grid $h_0$ collide, prescribe its weights $z_{ih_0}$ directly as independent variables and form exact integer moments from them, subtracting $h_0$ in degree zero. For any other grid $h$, interpolation expresses its weight at node $j$ as

```math
z_{jh}=\sum_i z_{ih_0}L_{jh}(b_{ih_0})+(h-h_0)L_{jh}(0).
```

The other grid is invertible modulo $p$, and none of its nodes coincides with a node of $h_0$ modulo $p$. In particular each coefficient $L_{jh}(b_{ih_0})$ is nonzero there. All the required units, including the prescribed weights, can therefore be attained simultaneously by avoiding at most $s|E|$ hyperplanes. Lift the selected weights of $h_0$ to integers and form its moments over the integers. The weights of that grid are then the selected units exactly, even though its Vandermonde determinant may be highly divisible by $p$. Fixing these moments to sufficiently high precision preserves every weight valuation. Combine the restrictions at all fixed primes by the Chinese remainder theorem.

### Choosing the integer moments

Outside the fixed primes the row of the inverse Vandermonde matrix giving $z_{ih}$ consists of the monomial coefficients of $L_{ih}$. For any two different weights these rows are linearly independent modulo $p$. In one grid their Lagrange polynomials take different delta-function values at the nodes. Across two grids their $r$ roots belong to disjoint sets of distinct residues, so the polynomials cannot be proportional. Their denominators are units. The independent-linear-forms observation now applies to pairs of weight numerators.

More precisely, let $A$ tend to infinity with the chosen nodes and $R$ fixed. Choose moments in a rectangular box where $C_j/(A R^j)$ is sufficiently close to $\mu_j$ for each $j$. Its side lengths are comparable to $A$ with constants now fixed. For every $h$, the shift $h/A$ tends to zero. The real condition above ensures that all weights are positive and that the ratios $z_{ih}b_{ih}^r/C_r$ are as close to $1/s$ as prescribed. Numerators of the weights are nonzero and $O(A)$ with fixed constants. In the already specified moment residue classes the counting observation gives integral moments for which no pair of weights vanishes modulo any prime outside the fixed set. At those primes denominators are units; at the fixed ones the constructed valuations are all nonnegative. Thus each weight is in fact a positive ordinary integer. Outside the fixed set all the nodes are units by the sentinel condition. This supplies exactly the prime-divisor property needed for the common progression of $t$.

Finally $C_r>0$. On the progression, the proportions contributed by the terms converge to $z_{ih} b_{ih}^r/C_r$. Taking the earlier neighborhoods sufficiently small proves the balance assertion and completes the finite-pattern theorem.

### A small exact polynomial certificate

For $r=3$, let $P(t)$ have nodes $(1,2,3,4)$ and weights $(8,631,81,193)$. For shifts $h=0,1,2,4$ add $h(4,-6,4,-1)$ to those weights. For $h=3$ take nodes $(1,2,3,6)$ and weights $(96,328,473,19)$. These are five identities in the indeterminate $t$. The [exact checker](check_patterns.py) compares every polynomial coefficient and verifies a common residue class covering every prime of exponent one or two in any weight. This certificate illustrates the change of nodes between shifts; the proof above works for every finite pattern and every degree.
