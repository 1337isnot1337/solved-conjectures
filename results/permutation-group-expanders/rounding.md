# From directed sets to symmetric sets

We continue the [prescribed-bias proof](accuracy.md). The issue with adding inverses to a set is that some inverse pairs can already be present. The relative weight of those elements would change. Instead we will sign only the unmatched entries in each row. The rows are chosen to make this possible using matrices of polynomial dimension even when the input group has very large order.

Write $R=\lceil\log_2(16/\epsilon)\rceil$, $\eta=2^{-R}$ and let
```math
 L=2^{20} R\,\eta^{-2}.
```

## A matrix rounding estimate

Consider $q$ successive choices of independent mean-zero real symmetric matrices $X_i$ of dimension $d$, each with two possible values of norm at most one, and suppose
```math
 \mathbb E X_i^2\preceq v_i I,\qquad \sum_i v_i\le V.
```
For rational inputs and $0<\theta\le1$, a deterministic polynomial-time choice achieves
```math
 \left\|\sum_i X_i\right\|\le \theta V+\frac{\ln(2d+q)}{\theta}.
```
Use the potential $`\mathop{\mathrm{tr}}e^{\theta B}+\mathop{\mathrm{tr}}e^{-\theta B}`$ for the current sum $B$. For either sign the scalar bound $e^u\le1+u+u^2$ for $|u|\le1$ gives $\mathbb E e^{\pm\theta X_i}\preceq(1+\theta^2 v_i)I$ by the spectral theorem. The [Golden–Thompson inequality](https://www.math.uci.edu/~rvershyn/papers/golden-thompson.pdf) therefore bounds the expected next potential by $(1+\theta^2 v_i)$ times the current one. Choose the smaller of the two approximated potentials, each computed within $1/2$. This loses at most one per step. The final potential is at most $(2d+q)e^{\theta^2 V}$ and at least the exponential of $\theta$ times the norm.

For a rational implementation both matrix exponential arguments have norm at most $q$. In the power series beginning at degree $j\ge6q$ the terms in norm are at most $(e q/j)^j\le2^{-j}$. Retaining degrees through $6q+4+\lceil\log_2(2d)\rceil$ suffices by summing this bound and accounting for both traces. Clearing the individual entry denominators by their product gives a common denominator of polynomial bit length. Only polynomially many powers and factorials are needed, so the rational comparisons have polynomial cost. This procedure does not require exact transcendental comparisons.

## Small group order

Let $N=|G|\le4(ML)^2$ in the notation of the [walk](accuracy.md). Enumerate $G$. Put $m=2^{10}\eta^{-2}\lceil\log_2(8N)\rceil$. If $m\ge N$, output $G$. Otherwise group the elements into inversion orbits $O$, and consider including each whole orbit independently with probability $p=m/N$.

Let $P_g$ be the permutation matrix in the regular representation and $J$ projection onto constants. For the indicator $I_O$ use
```math
 X_O=(I_O-p)\left[\frac12\sum_{g\in O}(P_g-J)\ \oplus\ \frac{|O|}{2}\right].
```
The bracket is symmetric of norm at most one. We may take $v_O=p$, so $V=m$ suffices. With $\theta=\eta/2$ the matrix estimate gives norm at most $\eta m$, since $d=N+1$, $q\le N$ and $2d+q\le 8N$. The scalar entry bounds the final size $s$ by $|s-m|\le2\eta m$. As $\sum_g(P_g-J)=0$, the other entry gives bias at most $2\eta/(1-2\eta)\le\epsilon$ after normalization. The size $O(\eta^{-2}\log(2N))$ fits even the directed bound, since $\log(2N)=O(\log(2n)+R)$ here. The table here has polynomial size in the permitted running time.

## Short lists with sign control

We now have $|G|>4(ML)^2$. We construct $L$ distinct elements $A$ with the following property. For any $A'\subseteq A$, we can deterministically select signs $\sigma_a$ so that
```math
 \left\|\sum_{a\in A'}\sigma_a\pi(a)\right\|\le\eta L
```
for **all** unitary representations of $G$, including the trivial one. Both $A$ and the signing take polynomial time.

### Finding a small group or a segment

We need one of the following.

* A subgroup of order between $L$ and $2L^4$.
* An element of order at least $L$.

In a pointwise stabilizer chain take the last subgroup $H$ of order at least $L$. It has order at most $nL$ since the next index is at most $n$. Thus $H$ can be enumerated even when $G$ cannot. If $|H|>2L^4$, take a maximal proper normal subgroup $B$ using the [composition series algorithm](synchronization.md#computational-details). If $|B|\ge L$, descend to $B$. Otherwise the simple quotient $Q=H/B$ has order $s>2L^3$. If $Q$ is cyclic, lift a generator to obtain an element of order at least $L$.

If $Q$ is nonabelian simple it has even order by [Feit–Thompson](https://www.math.uni-bielefeld.de/~rehmann/DML/Planning/essen/feit-thompson.pdf). Some nonidentity element has centralizer of size at least $L$. Here is a counting argument in the style of [Brauer–Fowler](https://arxiv.org/abs/1807.00965). If all these centralizers had size smaller than $L$, a conjugacy class of involutions would have size $f>s/L$. The $f(f-1)$ ordered pairs of distinct members have nonidentity product. For any given product $g$ the first member inverts $g$ and determines the second, so there are at most $|C_Q(g)|$ such pairs. But $f(f-1)>s^2/(2L^2)>sL$, impossible. Since $Q$ has trivial center, the centralizer found is proper. Descend to its preimage in $H$. All searches in $Q$ may use its table from the enumeration of $H$. Each descent at least halves the order, proving the polynomial bound.

### Signing in a small dimension

In the subgroup case use any $L$ elements of that subgroup as $A$. Represent them by their regular permutation matrices $U_a$ on the subgroup. In the second case write $`A=\{1,g,\ldots,g^{L-1}\}`$ and use $U_{g^j}=S^j$ for the cyclic shift $S$ on $2L$ positions. These are auxiliary matrices of dimension $D\le2L^4$.

For $a\in A'$ take the two signs with equal probability in
```math
 X_a=\sigma_a\begin{pmatrix}0&U_a\\U_a^*&0\end{pmatrix}.
```
Apply the matrix rounding estimate with $\theta=\eta/4$, $d=2D$, $q\le L$, $V=L$. As $\ln(4D+L)\le100R$ and $L=2^{20}R\eta^{-2}$, the resulting signed sum of the $U_a$ has norm at most $\eta L/2$.

In the subgroup case every restricted representation splits into constituents of the regular representation, with repetitions permitted, so the same estimate holds on it. In the segment case, put $P(z)=\sum_{g^j\in A'}\sigma_{g^j}z^j$. For $|z|=1$, testing $P(S)$ on the vector of successive powers of $z$ (or its conjugate, according to the shift direction) gives at least $L$ entries of modulus $|P(z)|$ where none of the shifts wraps. Thus $`|P(z)|\le\sqrt2\|P(S)\|`$. Apply the spectral theorem to $\pi(g)$. This proves the sign control for both cases.

## Correcting the weights of inverse pairs

Choose the [walk multipliers](accuracy.md#a-collision-rule-for-noncommuting-labels) to make
```math
 T=\{z_w a:w\text{ a word},\ a\in A\}
```
have exactly $ML$ elements. Its bias is at most $\eta$ since the mean operator on the right factor has norm at most one.

Start the output $S$ with $T\cap T^{-1}$. This includes every involution in $T$. In row $w$ apply the signing just to $`A'_w=\{a\in A:(z_w a)^{-1}\notin T\}`$. When the sign is positive include both $z_w a$ and its inverse, and for a negative sign include neither. These inverse pairs are disjoint across all rows and disjoint from the starting set. For any representation the difference
```math
 \sum_{s\in S}\pi(s)-\frac12\sum_{x\in T}(\pi(x)+\pi(x)^*)
```
is the Hermitian part of
```math
 \sum_w\pi(z_w)\sum_{a\in A'_w}\sigma_a\pi(a).
```
Its norm is at most $M\eta L$. Applying the same statement to the trivial representation gives $\big||S|-ML\big|\le M\eta L$. Thus the bias of $S$ is at most $2\eta/(1-\eta)\le\epsilon$. The additional size factor is $O(R/\epsilon^2)$, proving the general symmetric bound. No structural assumption on the set of involutions of $G$ is used.
