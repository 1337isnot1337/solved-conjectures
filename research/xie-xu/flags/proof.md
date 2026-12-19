# Ultra-log-concavity across two elementary matroid quotients

[Statement and scope](README.md) · [Sources and proof audit](audit.md) · [Finite checks](check.py)

## The theorem

Write $P\to Q$ for an elementary quotient on the same finite ground set, allowing equality. Thus $`r_P-r_Q`$ is nondecreasing under inclusion and takes values in $`\{0,1\}`$. All matroids here can have loops and parallel elements.

On an $n$-element set $E$, take matroids with
```math
 M\longrightarrow H\longrightarrow N_i
 \qquad (1\le i\le s).
```
Here $M,H$ are common to all $s\ge1$ choices. Add new points $`p_1,\ldots,p_s`$, called markers. Use the following feasible sets.

* Without a marker, take the independent sets of $M$.
* With marker $p_i$, take the independent sets of $N_i$ together with $p_i$.
* No set may contain two markers.

Give all points positive weights, multiply the weights in a set and let $I_j$ be the sum of these products over the feasible $j$-sets.

**Theorem.** This is an additive 2-matroid. Even with the smaller normalization $n+1$, for $`1\le k\le n`$ it satisfies
```math
 k(n+1-k)I_k^2\ \ge\ (k+1)(n+2-k)I_{k-1}I_{k+1}.
 \tag{1}
```
In particular it satisfies [Xie–Xu, Conjecture 17](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p9/pdf#page=18), including its strongest normalization by $`\binom{n+s}j`$. Inequality (1) remains true if we impose an additional matroid independence constraint on the ordinary points throughout. The additional constraint can destroy 2-augmentation.

The proof finds a **single ratio** from $H$ at each index. It gives simultaneous linear inequalities for the unmarked sequence and all the shifted marked sequences. It is important that the second comparison uses complements.

## Quotients and augmentation

An equivalent description of $P\to Q$ is that some matroid $L$ on $`E\cup\{e\}`$ has nonloop $e$, deletion $P$ and contraction $Q$. Indeed set
```math
 r_L(S)=r_P(S),\qquad r_L(S+e)=1+r_Q(S)
 \quad(S\subseteq E).
```
The increments are zero or one. Submodularity when just the second set contains $e$ follows for $`S,T\subseteq E`$ from
```math
 r_P(S)-r_P(S\cap T)
 \ge r_Q(S)-r_Q(S\cap T)
 \ge r_Q(S\cup T)-r_Q(T).
```
The other cases are submodularity on a single side. Conversely, in such an extension the rank gained by adding $e$ is nonincreasing, giving the stated condition.

For a single marker the chains cover **every quotient of rank drop at most two**. In detail, if $`r_M-r_N`$ is nondecreasing with values in $`\{0,1,2\}`$, take
```math
 r_H(S)=\min(r_M(S),r_N(S)+1).
```
This normalized integer function has increments zero or one. For submodularity the only new case is when the minima at $S,T$ use different terms. If they use $r_M(S)$ and $r_N(T)+1$, apply the preceding displayed inequality with $M,N$ in place of $P,Q$ to bound their sum below by $`r_M(S\cap T)+r_N(S\cup T)+1`$. This suffices. Both successive rank differences are nondecreasing with values zero or one. Conversely their sum has the required property.

In particular, in an ordinary matroid one can group two specified independent elements into a **single item**. Either neither is chosen, or both are chosen and contribute one to the size. Deletion and contraction of the pair give the required $M,N$, as one sees by first deleting one element and contracting the other for $H$. This description counts each ordinary point separately.

Return to the unfiltered construction. The independence families are nested along each chain, so the rules give a downset. For feasible $S,T$ with $`|T|\ge |S|+2`$, let $S',T'$ be their ordinary parts. If $S$ is unmarked, then $`|T'|\gt |S'|`$ and ordinary augmentation in $M$ works. If $S$ has marker $p_i$ and $T$ has no marker, then
```math
 r_{N_i}(T')\ge |T'|-2\ge |S'|+1 .
```
If both have markers, $T'$ is independent in $H$, so $`r_{N_i}(T')\ge |T'|-1\ge |S'|+1`$. In either case augment $S'$ in $N_i$ towards a basis of $T'$. This proves the additive axiom.

## A comparison for one step

Suppose $P\to Q$ and let $K$ be any additional matroid on $E$, possibly free. Write $a_j,b_j$ for the total product weights of $j$-sets independent in both $P,K$ and both $Q,K$, respectively. Entries outside $`[0,n]`$ are zero. Set $`\ell=n+1-k`$. We will prove the two inequalities
```math
 2a_k b_{k-1} b_k
 \ge \frac{k+1}{k}a_{k+1} b_{k-1}^2
       +\frac{\ell+1}{\ell}a_{k-1} b_k^2,
 \tag{2}
```
```math
 2 b_{k-1}a_{k-1}a_k
 \ge \frac{k+1}{k} b_k a_{k-1}^2
     +\frac{\ell+1}{\ell} b_{k-2}a_k^2.
 \tag{3}
```

Use the extension $L$ above. The ternary polynomial
```math
 F(x,y,z)=\sum_{j=0}^n a_j x^j y^{n+1-j}
        +z\sum_{j=0}^n b_j x^j y^{n-j}
 \tag{4}
```
is Lorentzian. So is its complementary version obtained by replacing the pair of rows $`(a_j,b_j)`$ by $`(b_{n-j},a_{n-j})`$. We give the details for both assertions below.

Differentiate (4) $k-1$ times in $x$ and $n-k$ times in $y$. Its quadratic Hessian has at most one positive eigenvalue. In variable order $x,y,z$ this Hessian is
```math
 \begin{pmatrix}
 (k+1)!(\ell-1)!a_{k+1}& k!\ell!a_k & k!(\ell-1)!b_k
 \\ k!\ell!a_k & (k-1)!(\ell+1)!a_{k-1}& (k-1)!\ell!b_{k-1}
 \\ k!(\ell-1)!b_k &(k-1)!\ell!b_{k-1}&0
 \end{pmatrix}.
```
The determinant is nonnegative because the matrix has nonnegative entries and hence has a positive eigenvalue unless zero. Expanding along the last row and cancelling positive factorials gives (2). Apply (2) to the complementary polynomial at index $`\ell`$. Since $`n-\ell=k-1`$, this gives precisely (3). No division by a level count has occurred.

## Adding the comparisons

Let $m_j,h_j,c_{ij}$ be the weighted counts for $M,H,N_i$ after imposing $K$. Write $u_i$ for the marker weights. Then
```math
 I_j=m_j+\sum_i u_i c_{i,j-1}.
```
If $I_{k+1}=0$ there is nothing to prove. Otherwise $h_k$ and $h_{k-1}$ are positive. This follows by nesting if some $c_{i,k}$ is positive. If $m_{k+1}$ is positive, a corresponding set has rank at least $k$ in $H$, and the extra constraint $K$ is hereditary.

Put $`t=h_{k-1}/h_k`$. Divide (2) for $M\to H$ and (3) for every $H\to N_i$ by $h_{k-1}h_k$. This gives
```math
 \begin{aligned}
 2m_k &\ge \frac{k+1}{k}t m_{k+1}
        +\frac{\ell+1}{\ell}t^{-1}m_{k-1},
 \\ 2c_{i,k-1} &\ge \frac{k+1}{k}t c_{i,k}
        +\frac{\ell+1}{\ell}t^{-1}c_{i,k-2}.
 \end{aligned}
```
Multiply each second inequality by $u_i$ and add. The result
```math
 2I_k\ge\frac{k+1}{k}tI_{k+1}
      +\frac{\ell+1}{\ell}t^{-1}I_{k-1}
```
implies (1) by the arithmetic–geometric mean inequality. Increasing the ambient size weakens the required bound at fixed $k$. The remaining inequalities for $n+s$ follow from the trailing zeros. This proves the theorem subject to the two polynomial assertions.

## Why the two polynomials are Lorentzian

For a family $`\mathcal A`$ on a finite ground set $D$, write $`X^S=\prod_{i\in S}X_i`$ and use its homogeneous polynomial
```math
 Z_{\mathcal A}(\mathbf X,y)
    =\sum_{S\in\mathcal A} X^S y^{|D|-|S|}.
```
We need this polynomial both for the independent sets of a matroid and for their **setwise complements**, meaning the family of $`D\setminus S`$ over independent $S$. These are generally different from the independent sets of the dual matroid.

Both polynomials are Lorentzian by [Ardila-Mantilla, Cristancho, Denham, Eur, Huh and Wang, Example 1.1 and Theorem 1.5](https://arxiv.org/pdf/2601.02547v2#page=4). Use the function zero on the family and $`-\infty`$ elsewhere, with any $`0\lt q\lt1`$. The independent-set function is $`M^\natural`$-concave. Taking setwise complements preserves this exchange condition by reversing the two sets in the exchange, as in [Schweitzer, Lemma 1](https://arxiv.org/pdf/2608.23262v1#page=6).

With $K$ free, (4) follows by setting $X_i=w_i x$ for ordinary points and $X_e=z$ in the polynomial for the independent sets of $L$. Here $w_i$ are the ordinary weights. For the complementary version use the complements in $`E\cup\{e\}`$, replace the ordinary weights by their reciprocals and multiply by $`\prod_{i\in E}w_i`$. Sets formerly containing $e$ now contribute to the first row, and ordinary size $j$ becomes $n-j$.

For general $K$ one must enforce the common constraint only on the ordinary points. We use [Schweitzer's differential operator, Lemma 2 and the proof of Theorem 5](https://arxiv.org/pdf/2608.23262v1#page=7), keeping the extra point separate. Let $`\mathcal K`$ be the independent sets of $K$ for (4), and their setwise complements on $E$ for the complementary assertion. Define
```math
 D_{\mathcal K}=
  \sum_{S\in\mathcal K}\frac{|S|!}{n!}
       \left(\prod_{i\in S}\partial_{X_i}\right)\partial_x^{n-|S|}.
```
This preserves Lorentzian polynomials, including in the presence of variables $y,z$ on which it does not act. Indeed, reverse its symbol with degree bounds one on $\mathbf X$, $n$ on $x$ and zero on $y,z$. Dividing each resulting monomial by its multi-index factorial gives exactly
```math
 \frac1{n!}\sum_{S\in\mathcal K} X^{E\setminus S} x^{|S|}.
```
This is Lorentzian by the preceding facts for $K$. Now apply [Ross, Süß and Wannerer, Theorem 4.4](https://arxiv.org/pdf/2304.08399v3#page=6).

Let $Z$ be the polynomial for $L$ on $`E\cup\{e\}`$ with $X_e=z$ and ordinary variables scaled by $w_i$. Apply $`D_{\mathcal K}`$ to $x^n Z$ and set all the $X_i$ to zero. For each monomial, only the derivative indexed by its exact ordinary support can survive. Its coefficient from differentiating $x^n$ cancels the factorial factor in the operator. Hence we obtain (4). For the complementary assertion repeat with the complementary families, reciprocal weights and the common multiplier above. This uses closure under products, nonnegative linear substitutions and partial derivatives, together with the quadratic eigenvalue condition, from [Brändén and Huh, Theorem 2.10, Corollary 2.11, Theorem 2.30 and Corollary 2.32](https://arxiv.org/pdf/1902.03719v8). This proves both assertions.

## Scope of the common constraint

The numerical comparison holds even when two different filters are used for successive steps, provided the filtered middle row is the same and the required positivity at $k-1,k$ holds. The additive conclusion was proved only before filtering. For example, ordinary matchings in a bipartite graph are the intersection of its two endpoint partition matroids. Take two disjoint paths with three edges each. The two middle edges form a matching that cannot be augmented toward the four outer edges. Setting all underlying matroids in the chain equal to one endpoint matroid and imposing the other as $K$ realizes this obstruction.

The [audit](audit.md) exhibits an additive 2-matroid escaping the unfiltered construction. The unrestricted conjecture remains open.

## What would suffice for the whole conjecture

The common comparison has a converse which uses no matroid assumption. Fix positive weights on all but one point in any downset, and give the remaining point weight $u$. Write the three affected levels as
```math
 I_j(u)=A_j+uB_{j-1},\qquad j=k-1,k,k+1 .
```
Here $A$ counts sets avoiding the point and $B$ counts its link. Suppose $I_{k+1}(1)>0$. With $`\alpha=(k+1)/k`$ and $`\beta=(\ell+1)/\ell`$, inequality (1) holds for **all** $u>0$ if and only if some single $t>0$ satisfies
```math
 \begin{aligned}
 \alpha tA_{k+1}+\beta t^{-1}A_{k-1}&\le2A_k,
 \\ \alpha tB_k+\beta t^{-1}B_{k-2}&\le2B_{k-1}.
 \end{aligned}
```
Sufficiency is the same addition argument. For necessity, consider the positive points
```math
 (x,y)=
 \left(\frac{\alpha I_{k+1}(u)}{I_k(u)},
       \frac{\beta I_{k-1}(u)}{I_k(u)}\right).
```
Their set is convex. A convex combination before dividing by the middle total yields a convex combination after division, with the mixing coefficient varying continuously between the same endpoints. By hypothesis $xy\le1$. The set is bounded, since midpoints with any one fixed positive point would otherwise have unbounded products.

Maximize the product on the compact closure at $`(a,b)`$. Both coordinates are positive. Differentiating along segments starting there gives $`bx+ay\le2ab`$ throughout. Hence $`t=\sqrt{b/a}`$ gives $`tx+t^{-1}y\le2\sqrt{ab}\le2`$. Multiply by $I_k(u)$ and take the constant and leading coefficient inequalities, using the limits at zero and infinity. This works even when one of the separate middle totals is zero.

The unresolved step is to obtain a common comparison for general deletions and links from additive augmentation. For the quotients the middle matroid supplies it directly.
