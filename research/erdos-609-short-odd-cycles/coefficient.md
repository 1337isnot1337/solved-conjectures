# Short monochromatic odd cycles with a uniform coefficient of 32

**Theorem.** For every integer $k\ge1$, every $k$-edge-colouring of the complete graph on $2^k+1$ vertices contains a monochromatic odd cycle of length at most

```math
\min\{32k^2,\ 24k^2+104k\}.
```

The same conclusion holds for $k$ simple graphs covering every pair of vertices, even if they overlap. The two bounds agree at $k=13$. The second is stronger for $k>13$.

This is an upper bound for [#1371](https://github.com/1337isnot1337/solved-conjectures/issues/1371), [Erdős and Graham, question (iii), p. 526](https://users.renyi.hu/~p_erdos/1975-23.pdf#page=12). The order of growth in [Erdős 609](https://www.erdosproblems.com/609) remains unresolved here. The [earlier argument](quadratic-upper.md) and its [published Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/771568fb6027580e55cb890dc08eb4b76682cced/results/erdos-609-short-odd-cycles/FORMALIZATION.md) give $16384k^2$. The uniform estimate halves the [previous research bound](https://github.com/Clear1nsight/solved-conjectures/blob/9713121885acb7029b9d2d90f65bd4ea5e8c575d/research/erdos-609-short-odd-cycles/coefficient.md) of $64k^2$.

The proof reuses the factorisation in Section 4 of the earlier argument and the exponential moment from the previous revision. Three changes give the improvement. We subtract the diagonal **inside each partial Gram matrix**, estimate the retained volume separately in each colour, and use a second signed coordinate to absorb the cancellation at a maximising centre.

## Dimension estimate

Keep the hypotheses and notation of [Section 1](quadratic-upper.md#1-a-dimension-bound-with-nonuniform-costs). We show that the dimension conclusion still holds when the nonnegative costs satisfy

```math
\max_x\sum_i r_{ix}\le \frac{617}{2500}.
```

Write $G$ for the Gram matrix of the tensor product isometries, with vertex blocks $`G_{xy}=\bigotimes_i U_{ix}^*U_{iy}`$. Suppose $`\|G\|\le c`$ with $c\ge2$. For a nonempty set $S$ of colours put $J=[k]\setminus S$. The partial trace argument gives $0\preceq G_J\preceq 2^{|S|}cI$. Its diagonal blocks are identities. Consequently

```math
\|G_J-I\|\le 2^{|S|}c-1.
```

Indeed the eigenvalues after subtraction lie in $`[-1,2^{|S|}c-1]`$, and the upper endpoint is at least one.

As before, $`L_{xy}=\bigotimes_i(U_{ix}^*U_{iy}-A_{ix}^* B_{iy})`$ vanishes for $x\ne y$ because some colour covers the pair. Expand $L$ and remove its diagonal blocks **term by term**. The empty term becomes $G-I$. For nonempty $S$, the term with the second factor taken exactly in $S$ becomes, up to sign and tensor order,

```math
 A_S^*(I\otimes(G_J-I))B_S.
```

Here $A_S,B_S$ are the block diagonal maps from Section 1. Subtracting the identity in the middle removes precisely the original diagonal of this term. The sum of all the resulting terms vanishes. For any vector $z=(z_x)_x$, both squared norms $`\|A_Sz\|^2`$ and $`\|B_Sz\|^2`$ are at most $`\sum_x\|z_x\|^2\prod_{i\in S}r_{ix}`$. Hence

```math
\begin{aligned}
|\langle z,(G-I)z\rangle|
&\le\sum_x\|z_x\|^2\sum_{\varnothing\ne S\subseteq[k]}
 (2^{|S|}c-1)\prod_{i\in S}r_{ix}
\\ &=\sum_x\|z_x\|^2\left[c\left(\prod_i(1+2r_{ix})-1\right)
 -\left(\prod_i(1+r_{ix})-1\right)\right].
\end{aligned}
```

Put $a=\prod_i(1+r_{ix})$. Then $1\le a\le e^{617/2500}<32/25$ and $\prod_i(1+2r_{ix})\le a^2$. The expression in brackets is at most $c(a^2-1)-(a-1)$, increasing in $a$ on this interval. Thus

```math
\|G-I\|\le g(c):=\frac{399}{625}c-\frac7{25}.
```

To avoid assuming the desired norm bound, start with $K=|V|+1$ and $`\|G\|\le2+K`$, since the frame operator is a sum of $|V|$ projections. Each bound $c\ge2$ gives $`\|G\|\le1+g(c)`$. Since $g(2)=623/625$ and $399/625<2/3$, induction gives $`\|G\|\le 2+K(2/3)^m`$ for every $m$. Take $m$ so large that $K(2/3)^m<1/500$. Now $g(2+1/500)<1$, so $G$ has trivial kernel. Each vertex contributes a subspace with $2^{-k}$ times the ambient dimension, and these subspaces are in direct sum. This proves $|V|\le2^k$.

## Exponential moment

Take finitely many nonnegative coefficients $b_i$ with at least one positive. Drop any zero terms. Let $X_i$ be independent on $[1,\infty)$ with $\Pr(X_i>t)=t^{-1/2}$ for $t\ge1$. Put

```math
Y=\frac{\sum_i b_i X_i}{\max_i b_i X_i},\qquad
w_i=\sqrt{b_i},\qquad T_i=(b_i X_i)^{-1/2}.
```

**Lemma.** $\mathbb E e^{Y/2}\le15/4$.

The $T_i$ are independent uniforms on $[0,1/w_i]$. With $t=\min_i T_i$, we have $Y=\sum_j(t/T_j)^2$ almost surely. First bound the integral

```math
C=\int_1^\infty (\exp(1/(2s^2))-1)\,ds
=\sum_{j\ge1}\frac{2^{-j}}{j!(2j-1)}
\le \frac12+\frac{e^{1/2}-3/2}{3}<\frac59.
```

Termwise integration follows by nonnegativity. Write $a_0=4/9$ and $h=1/\max_i w_i$. For $0<t\le h$, integrating a nonminimum coordinate over values at least $t$ gives

```math
w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du
\le 1-w_jt+Cw_jt\le 1-a_0w_jt.
```

Here one integrates the constant term and uses $s=u/t$ for the excess. Split the joint integral according to the index of the minimum. Ties have probability zero. The minimum contributes the factor $e^{1/2}$ and density $w_i$. The other integrals already impose the minimum condition, so no conditioning factors are needed. Thus

```math
\begin{aligned}
\mathbb E e^{Y/2}
&=e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}
  \left(w_j\int_t^{1/w_j}e^{t^2/(2u^2)}\,du\right)\,dt
\\ &\le e^{1/2}\int_0^h\sum_i w_i\prod_{j\ne i}(1-a_0w_jt)\,dt
\\ &=\frac{e^{1/2}}{a_0}\left(1-\prod_i(1-a_0w_i h)\right)
\le\frac{15}{4}.
\end{aligned}
```

The equality on the last line uses the derivative of the product. All its factors are nonnegative on this interval.

### A second derivation of the integral estimate

The [Lean proof](Erdos609Moment.lean) works directly with the uniform coordinates. It bounds the contribution of a nonminimum coordinate without using the infinite series. For $0\le x\le 1/2$, the degree-two Taylor estimate gives $e^x\le 1+x+2x^2/3$. Thus for $0<t\le u$,

```math
e^{t^2/(2u^2)}\le 1+\frac{t^2}{2u^2}+\frac{t^4}{6u^4}
=\frac{d}{du}\left(u-\frac{t^2}{2u}-\frac{t^4}{18u^3}\right).
```

The primitive is $4t/9$ at $u=t$ and at most $1/w_j$ at $u=1/w_j$. This gives the same factor bound $1-4w_jt/9$ after multiplying by the density $w_j$. Each choice of minimum index contributes a product integral over the remaining coordinates. Counting ties in multiple terms preserves the upper bound.

## Weights and signed rows

For $1\le k\le12$, the number $N=2^k+1$ of vertices is at most both proposed bounds. If every colour graph were bipartite, the $k$ choices of parts would distinguish all vertices by $k$ bits, which is impossible. Thus there is an odd cycle, and its length is at most $N$.

Suppose $k\ge13$ and no colour graph has an odd cycle of length at most $L=24k^2+104k$. Set

```math
p=e^{-1/(17k)},\qquad q=p^2,\qquad
d=\frac1{14N},\qquad \delta=p^L.
```

We need three inequalities, proved in [Erdos609Estimates.lean](Erdos609Estimates.lean).

```math
 N(15/4)^k < (13/14)^k e^{419k/200},\qquad
 3(14N)^2\le e^{(24k+104)/17},\qquad q\ge9/10.
```

For the first, $e^{419/200}>81/10$ suffices at $k=13$. The left side grows by a factor less than $2(15/4)$ per step, while $(13/14)(81/10)>2(15/4)$. For the second, at $k=13$ use $3(14\cdot8193)^2<(131/20)^{13}$ and $e^{32/17}>131/20$. Each subsequent step multiplies the left side by less than four and the right side by $e^{24/17}>4$. These three exponential lower bounds follow by keeping terms through degree seven in the Taylor series. Finally $p\ge1-1/(17k)$ gives the third inequality. In particular $\delta\le d^2/3$.

In each colour let $d_+(x,z),d_-(x,z)$ be the shortest even and odd walk lengths from $x$ to $z$, using infinity when absent. Set $q^\infty=0$. Define the positive coefficients

```math
 b_{ixz}=\max\{\delta,\ q^{d_+(x,z)}+q^{d_-(x,z)}\},
```

where the distances refer to colour $i$. Choose independent uniform coordinates $U_{iz}$ on $(0,1]$ and put $X_{iz}=U_{iz}^{-2}$. Use the same array for every vertex. Write $M_{ix}=\max_z b_{ixz}X_{iz}$ and $Y_{ix}=\sum_z b_{ixz}X_{iz}/M_{ix}$.

### One choice for every vertex

Integrate on the smaller cube $d<U_{iz}\le1$ for all $i,z$. **For each colour** the volume is $(1-d)^N\ge1-Nd=13/14$, so the whole cube has volume at least $(13/14)^k$. For fixed $x$, independence across colours and the moment lemma bound the full-cube integral of $\exp(\sum_i Y_{ix}/2)$ by $(15/4)^k$. Restricting the integral only decreases it. Summing over vertices, the integral on the smaller cube is at most $N(15/4)^k$, strictly less than its volume times $e^{419k/200}$. There is therefore a single point in the smaller cube with

```math
 1\le X_{iz}\le d^{-2}\quad\text{for all }i,z,\qquad
 \sum_i Y_{ix}\le\frac{419k}{100}\quad\text{for all }x.
```

### Recovering the signed norm

Fix $i,x$, suppress $i$ and set $a_z=X_z q^{d_+(x,z)}$, $b_z=X_z q^{d_-(x,z)}$ for the two weighted terms. Their difference is the signed label $u_x(z)$ of [Section 3](quadratic-upper.md#3-signed-labels-from-a-double-cover). When both distances are finite their sum exceeds $L$, since otherwise the two walks would make a short odd closed walk. Hence in all cases

```math
 a_z b_z\le (X_z p^L)^2\le 1/9,\qquad
 (a_z+b_z)^2=u_x(z)^2+4a_z b_z\le u_x(z)^2+4/9.
```

Whenever either term is at least $9/10$, the other is at most $10/81$, so $u_x(z)^2\ge4/9$. This holds at the centre $x$ because $a_x\ge1$, and at every neighbour $y$ of $x$ because $b_y=X_yq\ge9/10$.

Thus the norm $`n_x=\|u_x\|_2`$ bounds $a_z+b_z$ at **every** centre. For $z\ne x$, add the squared coordinate at $x$ to the one at $z$. For $z=x$, use a neighbour instead. If there is no neighbour then $b_x=0$ and there is no cancellation. In addition $n_x\ge 2/3$ while $\delta X_z\le1/3$. It follows that $n_x\ge M_{ix}$, including the clipped coefficients. The ratio in the exact factorisation satisfies

```math
 R_{ix}=\frac{\sum_z(a_z+b_z)}{n_x}\le Y_{ix}.
```

### Final cost

The [factorisation in Section 4](quadratic-upper.md#4-exact-factorization-on-the-edges) applies with these weights. At every vertex,

```math
 \sum_i r_{ix}
 =\sinh(1/(17k))\sum_i R_{ix}
 \le \frac{1001}{1000}\frac1{17k}\frac{419k}{100}
 =\frac{419419}{1700000}<\frac{617}{2500}.
```

Here $\sinh(t)/t\le(1-t^2)^{-1}<1001/1000$ for $0<t\le1/221$, by the power series. The dimension estimate gives $N\le2^k$, a contradiction. Since $24k^2+104k\le32k^2$ when $k\ge13$, this proves both bounds.

## Verification

Run `python3 -I -B research/erdos-609-short-odd-cycles/check_coefficient.py` from the repository root. The [checker](check_coefficient.py) uses exact rational arithmetic for the small cases, exponential bounds, induction steps, signed-coordinate estimates and cost inequalities.

### Formal argument

The [Lean proof](Erdos609Full.lean) uses the namespace `Erdos609ShortOddCycles`. The two theorems with suffix `_refined` give one odd cycle satisfying both bounds. Those with suffix `_32` state the uniform quadratic bound in the same form as the published result.

| Setting | Combined bound | Uniform bound |
| --- | --- | --- |
| Edge colouring | `erdos609_short_odd_cycle_refined` | `erdos609_short_odd_cycle_32` |
| Cover by simple graphs | `exists_short_odd_cycle_of_cover_refined` | `exists_short_odd_cycle_of_cover_32` |

All four conclusions require `SimpleGraph.Walk.IsCycle` and odd length. The proofs discharge all auxiliary estimates in Lean. The [dimension proof](Erdos609Centered.lean) performs the diagonal subtraction by polarization. The [moment lemma](Erdos609Moment.lean) and [weight selection](Erdos609Weights.lean) use the uniform coordinates directly. The [estimates](Erdos609Estimates.lean) include the transition at $k=13$. The [support patch](support.patch) allows real square roots of the weights and separates the published rank count for reuse, retaining the original dimension theorem.

### Reproduction

The [verification script](verify_bound.py) reads eight support modules from [the published source at `771568fb`](https://github.com/1337isnot1337/solved-conjectures/tree/771568fb6027580e55cb890dc08eb4b76682cced/lean/Conjectures/Erdos609ShortOddCycles). It patches three of them in a temporary directory. The five unchanged modules provide the graph, tensor, Clifford, block and Cauchy lemmas. The script compiles these eight and the five research modules with warnings as errors. It reads both theorem types from the published `Main.lean` and checks each with both new length bounds, keeping the original hypotheses and cycle predicate.

Use a checkout containing this research revision and commit `771568fb6027580e55cb890dc08eb4b76682cced`. If that commit is missing from a shallow clone, first run `git fetch https://github.com/1337isnot1337/solved-conjectures.git 771568fb6027580e55cb890dc08eb4b76682cced`. From the repository root, with Python 3.10+ and the pinned Lean toolchain, run the following. The cache step is only needed if Mathlib is not already built.

```sh
cd lean
lake exe cache get
lake env python3 -I -B ../research/erdos-609-short-odd-cycles/verify_bound.py
```

The local run used Lean 4.35.0 and [Mathlib at `56a00585`](https://github.com/leanprover-community/mathlib4/commit/56a005855ea17e0b0958f73ec801ae140b0a1679). All four final theorems use only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects unexpected axiom reports and runs `leanchecker` on all thirteen proof modules. The shared package is unchanged. This research result awaits independent mathematical review.
