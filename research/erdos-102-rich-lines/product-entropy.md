# Four-rich lines in products of bounded coordinate sets

Erdős worker 23, 1 December 2026. Partial result for [Erdős–Purdy #102](https://www.erdosproblems.com/102), [tracking issue #1211](https://github.com/1337isnot1337/solved-conjectures/issues/1211).

**Theorem.** For each integer $K$ there are constants $C_K$ and $\delta_K>0$ with the following property. Take any finite real sets $A_1,\ldots,A_d$, each with at most $K$ elements, and any subset $P$ of their Cartesian product, of size $n$. The number of distinct affine lines containing four or more points of $P$ is at most $C_K n^{2-\delta_K}$. The constants are independent of dimension, the coordinate values and the density of the subset. The conclusion carries over to any injective planar projection that preserves and reflects collinearity of triples in $P$. Generic linear projections have this property because one need only avoid finitely many degeneracies.

The coordinate condition is on a representation of the whole configuration. A planar set with bounded maximum collinearity need not have bounded coordinate sets in any displayed representation. Hunter's construction and the shell constructions allow growing coordinate sets. This theorem leaves the unrestricted question open.

## A strict four-variable entropy inequality

Fix $0<t<u<1$. A scalar word of shape $(t,u)$ has the form

```math
 (x,(1-t)x+ty,(1-u)x+uy,y).
```

Allow constant words. All four entries must belong to one alphabet $A$ of at most $K$ real numbers. For a random legal word $W=(X_1,X_2,X_3,X_4)$ there is a constant $\gamma_K$ strictly between $1/4$ and $1/2$, uniform over all alphabets and shapes, such that

```math
 H(W)\leq \gamma_K\sum_{j=1}^4 H(X_j).
```

Here $H$ is Shannon entropy with natural logarithms. Any two positions determine the word, since evaluations at two distinct parameters determine an affine function. Summing subadditivity over the six pairs gives the inequality with coefficient $1/2$. Equality requires independence in every pair. In particular $X_1,X_4$ are independent. The covariance of $X_1$ with $X_2$ is then $(1-t)\mathop{\mathrm{Var}}(X_1)$, and the covariance of $X_4$ with $X_2$ is $t\mathop{\mathrm{Var}}(X_4)$. Both must vanish, so the word is deterministic.

To obtain a uniform strict coefficient, label each alphabet by integers in $[K]$. Only finitely many subsets of $[K]^4$ can occur as legal-word relations. For each one fix a realizing alphabet and shape for the equality argument above. The entropy ratio is continuous on the probability simplex away from its deterministic vertices. Near any one vertex let $q$ be the total probability off its word and $q_j$ the probability that coordinate $j$ differs from that word. Any other word differs in at least three positions, so $\sum_j q_j\geq 3q$. Entropy of the joint law is at most $q\log(1/q)+O_K(q)$, while the marginal entropy is at least $q_j\log(1/q_j)\geq q_j\log(1/q)$. Consequently the limiting upper ratio at every vertex is at most $1/3$. Compactness and finiteness give the required $\gamma_K$.

## The bound for one shape

For any $m$-point subset of a product as above, the number of ordered quadruples of one prescribed shape, including constant quadruples, is at most $m^{4\gamma_K}$. Give all such words of four vectors the uniform law. Expose one ambient coordinate at a time and apply the scalar inequality conditionally on the joint past of all four vectors. The chain rule gives the joint entropy as the sum of the conditional word entropies. In each marginal one can replace the joint past by that vector's own past, which can only increase the conditional entropy. Hence the joint entropy is at most $\gamma_K$ times the sum of the four vector entropies, each at most $\log m$. Exponentiation proves the count. The empty case is immediate.

## Counting all shapes without a dimension factor

Choose one ordered witness of four points on each rich line, in their order along one orientation of the line. This gives a shape $0<t<u<1$. Partition $P$ recursively by successive coordinate values. Assign each line to the first split at which the four witnesses differ. Before that split all four lie in the same node. At the split their four values are distinct, since an affine scalar function on the line is either constant or injective.

Consider a node of size $m$, with children of sizes $m_i$. Write $b=m-\max_i m_i$. At least three witnesses of any assigned line lie outside a largest child. A pair of these points identifies the line uniquely, giving at most $b^2$ assigned lines. Also, the four distinct values in the splitting coordinate determine the shape of the ordered witness. They give at most $K^4$ shapes. The one-shape estimate within this node bounds its assigned lines by $K^4m^{4\gamma_K}$. Taking the geometric mean of the two bounds gives $K^2 b m^a$, where $a=2\gamma_K<1$.

Since $0<a<1$, concavity gives

```math
 m^{1+a}-\sum_i m_i^{1+a}
 \ \geq\ m\bigl(m^a-(m-b)^a\bigr)
 \ \geq\ a b m^a .
```

Sum over the tree. Each non-root node's potential is subtracted once and added at most once. The total is at most $K^2 n^{1+a}/a$. Thus $\delta_K=1-2\gamma_K>0$. Unary splits cost zero.

## What remains

The proof uses affine parameters only after finding a splitting coordinate with at most $K$ values. A generic projective chart can make all the affine triple ratios different in an unrestricted planar configuration, as the [earlier projective obstruction](affine-ratio-barrier.md) shows. To reach the conjecture by this argument one needs an incidence-preserving decomposition or lift that supplies such low-complexity coordinates on a substantial family of rich lines. The paper of [Solymosi and Stojaković](https://arxiv.org/abs/1107.0327) precludes a uniform power saving based solely on maximum collinearity four.
