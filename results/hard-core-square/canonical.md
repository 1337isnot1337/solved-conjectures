# A fixed-size test for a return to uniqueness

[Problem and phase selection](README.md) · [Checks](check_canonical.py) · [Issue 2459](https://github.com/1337isnot1337/solved-conjectures/issues/2459)

The previous [neighborhood test](neighborhoods.md) uses two independent samples. Here we work with **one uniformly random independent set of prescribed size**. We can choose a different symmetry of the torus at each size. A loss of order would force a negative covariance at many sizes, simultaneously for every choice of symmetry at each one.

Take the even square torus of side $n$ and volume $V=n^2$. For a set $I$ put $M(I)=|I_{\rm even}|-|I_{\rm odd}|$. Let $W(I)$ count vacant sites where one more particle can be inserted. Write $\mathbb E_k$ for uniform expectation at size $k$.

## The observable

Choose any parity-exchanging involutive graph automorphism $\tau$. For instance the map $(x,y)\mapsto(u-x,v-y)$ works for $u+v$ odd. Fold the vertices into its two-element orbits. Write $Y$ for their occupation counts, each zero, one or two. Join orbits if there is an original edge between them, allowing a loop if the two members are neighbors.

Take the connected components of the induced graph on the orbits with count one. For real $h>0$ define

```math
 T_\tau(Y)=\prod_C\cosh(h|C|),\quad
 U_\tau(Y)=\mathbb E_k[W(I)\mid Y],\quad
 R_{k,\tau}(h)=
 \frac{\mathbb E_k[U_\tau T_\tau]}{\mathbb E_k U_\tau\,\mathbb E_k T_\tau}.
```

All component sizes here count orbits. We only use $k\lt V/2$, so the denominator is positive. Indeed at each such size a subset of one checkerboard leaves at least one more site available on that sublattice.

**Theorem.** Suppose the infinite lattice at common activity $e^a$ has more than one Gibbs state, and at $e^b$ has a unique Gibbs state, where $a\lt b$. There are $c,\epsilon,h_0>0$ such that for each fixed $0\lt h\lt h_0$ and all sufficiently large even $n$, there are at least $chV$ distinct integers $k$ in $[\epsilon V,(1/2-\epsilon)V]$ for which

```math
 \max_\tau R_{k,\tau}(h)\le e^{-ch}.
```

The size threshold for $n$ may depend on $h$. Thus it would suffice for persistence to choose even one involution per size giving $R\ge1$ throughout the interior range. More generally the theorem quantifies how many exceptional sizes, and how much negative covariance, one could tolerate. We have not proved the required bound on $R$.

## The cost of tilting within a fold

Given feasible counts, a doubly occupied orbit forces every neighbor to have count zero and cannot have a loop. On adjacent singly occupied orbits the colors must agree, since between two adjacent orbits both cross-parity edges are present by the involution. These are all the constraints. Each single-occupation component therefore has an independent fair color under the uniform law. In particular

```math
 F_k(h):=\mathbb E_k e^{hM}=\mathbb E_k T_\tau.
```

Under the law at size $k$ tilted by $e^{hM}$, the counts are consequently tilted by $T_\tau$ and each component independently chooses even with probability $(1+\tanh(h|C|))/2$.

Write $W_h$ for the sum of $e^h$ over available even sites and $e^{-h}$ over available odd sites, and use $\mathbb E_{k,h}$ for tilted expectation. We claim

```math
 \mathbb E_{k,h}[W_h\mid Y]\ge U_\tau(Y)/\cosh h .
```

A single orbit can accept its second particle only if it has no loop and no occupied neighbor. In this case the color on it is a singleton choice and the expected weight of the opposite color is exactly $1/\cosh h$. A double has no option. An empty orbit touching a double has none either. At every remaining empty orbit let $C_1,\ldots,C_q$ be the **distinct** adjacent single-occupation components. With $t_i=\tanh(h|C_i|)$ the contribution is

```math
 2^{-q}\left(e^h\prod_i(1+t_i)+e^{-h}\prod_i(1-t_i)\right)
 \ge 2^{1-q}\cosh h .
```

Expand the products. Even-degree monomials have coefficient $2\cosh h$ and odd ones have coefficient $2\sinh h$ inside the parentheses. At zero field the contribution is $2^{1-q}$. This also gives an explicit computation of $U_\tau$.

Let $Z_k(h)$ be the total weight $\sum_{|I|=k} e^{hM(I)}$ over independent sets. Counting an inserted particle by its reverse deletion gives $(k+1)Z_{k+1}(h)=Z_k(h)\mathbb E_{k,h}W_h$. Dividing by the zero-field identity yields

```math
 \frac{F_{k+1}(h)}{F_k(h)}
 =\frac{\mathbb E_{k,h}W_h}{\mathbb E_k W}
 \ge\frac{\max_\tau R_{k,\tau}(h)}{\cosh h}.
```

This step keeps the full dependence of the orbit counts. Positivity conditional on the counts by itself does not give positivity of their covariance.

## Pressure forces a net drop

Write $P_n(s,h)$ for the log partition function per site and $P(s,h)$ for its limit as in the [phase selection proof](README.md#passage-to-the-infinite-lattice). Put $m_{\star}=\partial_h^+ P(a,0)>0$. Under the hypotheses $\partial_h^+P(b,0)=0$. For sufficiently small fixed $h>0$ and then sufficiently large $n$,

```math
 P_n(a,h)-P_n(a,0)\ge 3m_{\star}h/4,\qquad
 P_n(b,h)-P_n(b,0)\le m_{\star}h/4 .
```

Choose $i$ maximizing $e^{ak}Z_k(h)$ and $j$ maximizing $e^{bk}Z_k(0)$. Bounding a sum by the number of terms times its largest term gives

```math
 \log F_i(h)-\log F_j(h)\ge m_{\star}hV/2-2\log(V+1)
 \ge m_{\star}hV/3 .
```

These modal sizes are ordered and uniformly interior for small $h$ and large $n$. We include the argument to avoid assuming differentiability in the common activity. On $a\le s\le b$ and $0\le h\le1$ each vertex is occupied with probability at least a fixed positive constant, by first requiring its neighbors vacant. Each edge of a fixed perfect matching is entirely vacant with probability bounded below, so the expected density is uniformly below $1/2$. Also $\partial_s^2P_n=\mathrm{Var}(N)/V\ge c_0>0$ by conditioning on the odd sites as in the [main proof](README.md#component-identities).

Set $d=(b-a)/2$. The maximal-term bounds at $a$ and $b$ give

```math
 \frac{i}{V}\le \frac{P_n(a+d,0)-P_n(a,0)}{d}
        +\frac{2h+\log(V+1)/V}{d},
 \qquad
 \frac{j}{V}\ge \frac{P_n(b,0)-P_n(a+d,0)}{d}
        -\frac{\log(V+1)}{Vd}.
```

Here changing the field by $h$ costs at most $h$ in pressure. The second secant exceeds the first by at least $c_0 d$, giving $i\lt j$. Using a backward secant of length one at $a$ in field $h$ and a forward one at $b$ in zero field gives the lower bound on $i/V$ and upper bound on $j/V$ by the same density estimates on $[a-1,b+1]$. Choose $\epsilon$ strictly inside the resulting margins.

## One insertion cannot carry an extensive drop

For completeness we bound $F_{k+1}/F_k$ below by a constant depending only on $\epsilon$ in this range. Choose a fixed even side $l$ with

```math
 (l-2)^2/2\ge (1/2-\epsilon/2)l^2+1 .
```

Average over all $V$ cyclic translates of the square of side $l$. At density at most $1/2-\epsilon$, a positive fraction depending only on $\epsilon$ have count at most $(1/2-\epsilon/2)l^2$ by Markov's inequality. In each such square replace its contents by one more particle than it had, using a fixed initial segment of one checkerboard color in its strict interior. The empty rim ensures compatibility with the outside. For $0\le h\le1$ this costs at most a factor $e^{2l^2}$ in weight. A result of size $k+1$ has at most $V 2^{l^2}$ marked preimages. Thus $Z_{k+1}(h)/Z_k(h)$ has a uniform positive lower bound. At zero field this ratio is at most $V/(k+1)$ by deletion. It follows that $\log(F_{k+1}/F_k)\ge -D$ for a fixed finite $D\ge1$.

Finally telescope from $i$ to $j$. Since $\log\cosh h\le h^2/2$, at any size with $\max_\tau R_{k,\tau}> e^{-m_{\star} h/12}$ the drop in $\log F_k$ is at most $m_{\star} h/6$ for sufficiently small $h$. Even $V$ such sizes could account for at most half the required drop. At least $m_{\star}hV/(6D)$ other sizes are necessary. Taking $c=\min(m_{\star}/12,m_{\star}/(6D))$ proves the theorem.

The use of independent component colors is related to the [bipartite swapping trick](https://web.mit.edu/yufeiz/www/papers/bipartite_swapping_trick.pdf). The result here concerns insertion counts at fixed size and simultaneous failure across the choices of involution. It gives no formula for the critical activity.

## A stronger comparison fails

On the 4 by 6 torus take seven particles uniformly. At absolute imbalance one there are 336 sets with 480 total available insertions. At absolute imbalance three there are 384 sets with 504 insertions. The conditional mean drops from $10/7$ to $21/16$. Thus a general argument that the insertion count increases on average with every increase of the absolute imbalance would need to exclude even these rectangular tori. This does not contradict the folded criterion.

Run `python3 -I -B results/hard-core-square/check_canonical.py` to enumerate the example and check the folding calculation at $e^h=2$ for a half turn and a reflection on the side-four torus. The two folds have 290 and 256 different occupation-count patterns respectively. The checks compare the tilt, the expected insertion count, the conditional bound and the deletion identity by rational arithmetic.
