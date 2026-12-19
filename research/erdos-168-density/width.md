# Controlling exact relations among weighted block sums

This is the linear algebra used in the [bounded-run argument](bounded-runs.md) for [Erdős 168(ii)](https://github.com/1337isnot1337/solved-conjectures/issues/1362). The block sums may have arbitrary exact dependencies involving the changing powers of 2 and 3. The point is to control the exponent ranges of coefficients needed to remove them.

## Setup

Use $`D`$ variables $`U`$, specialized along a sequence to positive rational units $`U_n`$ of $`\mathbb Z[1/6]`$. Let $`P_n`$ be positive and tend to infinity. Suppose that for each exponent $`a\in\mathbb Z^D`$ and each place $`v`$ in $`S=\{\infty,2,3\}`$ the limit exists

```math
w_v(a)=\lim_n -P_n^{-1}\log_2\lvert U_n^a\rvert_v .
```

Use the absolute values $`\lvert 2\rvert_2=1/2`$ and $`\lvert 3\rvert_3=1/3`$. The weights are linear forms and sum to zero. Assume their common kernel contains no nonzero **integer** vector.

Let $`c_n`$ be a column of $`m`$ elements of $`\mathbb Z[1/6]`$, including 1, with bounded real absolute values. Suppose the denominators all divide $`2^{a_n}3^{b_n}`$ with $`a_n,b_n`$ nonnegative integers and

```math
\limsup_n P_n^{-1}(a_n+b_n\log_2 3)\le B .
```

**Lemma.** After passing to an infinite subsequence there exist an index set $`I`$ of size $`d\ge1`$, a nonzero Laurent polynomial $`\Delta`$ and a $`d`$ by $`m`$ matrix $`A`$ of Laurent polynomials, all with rational coefficients, such that for all sufficiently large indices

```math
\Delta(U_n)c_n=A(U_n)^{\mathsf T}c_{n,I}.
```

For every $`v`$ the $`w_v`$-width of the union of supports of $`A`$ and $`\Delta`$ is at most $`dB`$. The width of a finite set is the maximum minus the minimum of the indicated weight. Common monomial factors, including negative powers, are immaterial.

If a fixed Laurent polynomial vector $`F`$ of length $`m`$ with real algebraic coefficients satisfies

```math
\lvert F(U_n)^{\mathsf T}c_n\rvert\le 2^{-LP_n+o(P_n)},
```

then every monomial occurring with nonzero coefficient in $`AF`$ has weight

```math
w_\infty\ \ge\ L+\min_{\mathop{\mathrm{supp}}\Delta} w_\infty-dB.
```

Here the minimum is over the exponent vectors of distinct terms after collection.

## Arithmetic preliminaries

We use the [p-adic Subspace Theorem, Theorem 9.2](https://pub.math.leidenuniv.nl/~evertsejh/dio17-9.pdf). The following consequence will be used repeatedly. Suppose a fixed finite list $`x_n`$ of elements of $`\mathbb Z[1/6]`$, depending on $`n`$, can be cleared to integers of size $`2^{O(P_n)}`$ by multiplying by a common power product of 2 and 3. Suppose no nontrivial fixed rational linear relation holds infinitely often. For each place take a fixed invertible system of linear forms, rational at 2 and 3 and real algebraic at infinity. Then

```math
\limsup_n\frac1{P_n}\sum_{v\in S}\sum_k
  -\log_2\lvert L_{v,k}(x_n)\rvert_v\le0. \tag{1}
```

Indeed clearing the vector leaves this sum unchanged by the product formula. A positive limsup would give the multiplicative inequality of that theorem for a fixed positive exponent on a subsequence. A proper rational subspace would then contain infinitely many vectors. In dimension one the conclusion follows directly from the product formula for integers.

First, any fixed distinct monomials in $`U`$ specialize without a nontrivial rational relation holding infinitely often. Otherwise take a shortest such relation on a subsequence. Some place separates two weights. Omit a term of largest weight there and use the remaining monomials as coordinates. At that place replace a coordinate of least weight by the linear combination giving the omitted term. Use coordinate forms elsewhere. The resulting gain in (1) is strictly positive, since each monomial has product one over $`S`$. Minimality allows (1), a contradiction. Applying (1) once more, replacing a minimum-weight coordinate at infinity by a fixed nonzero rational Laurent polynomial $`Q`$ on its support, gives

```math
\lvert Q(U_n)\rvert=2^{-P_n\min_{\mathop{\mathrm{supp}} Q} w_\infty+o(P_n)}. \tag{2}
```

The upper bound is the triangle inequality.

Pass to a diagonal subsequence on which every rational Laurent polynomial relation among the entries of $`c_n`$ either holds eventually or fails eventually. There are only countably many relations. Regard the resulting entries as sequences modulo eventual equality, and take their span over $`K=\mathbb Q(U)`$. This makes sense by the eventual nonvanishing of each nonzero denominator. Denote the resulting abstract vectors by $`v_1,\ldots,v_m`$ and their rank by $`d`$. A finite list of monomial multiples of these vectors independent over $`\mathbb Q`$ has no rational relation holding infinitely often on the subsequence. Any such list of specialized entries meets the size assumption of (1), since its exponents are fixed.

## Width of a space of relations

Represent the vectors by columns of a $`d`$ by $`m`$ matrix over $`K`$. Normalize the collection of its maximal minors by a common multiplier so they are Laurent polynomials with no common nonunit factor in the Laurent ring. Call the union of their supports $`E`$. This is independent of the basis, up to common translation.

For a positive integer $`H`$ let $`J_H=\{0,\ldots,H-1\}^D`$. Consider the list

```math
\mathcal V_H=(U^a v_j)_{a\in J_H,\ 1\le j\le m}
```

over $`\mathbb Q`$. Write $`N_H`$ for its rank. For any real weight $`w`$ let $`W_H(w)`$ be the difference between the largest and smallest total weights of bases selected from this list, giving $`U^a v_j`$ weight $`w(a)`$. We prove

```math
N_H=dH^D+O(H^{D-1}),\qquad
\liminf_{H\to\infty}\frac{W_H(w)}{H^D}
 \ge \mathop{\mathrm{width}}_w(E). \tag{3}
```

The lower rank bound follows from any $`K`$-basis among the $`v_j`$. For the upper bound clear fixed denominators in their coordinates. All supports are then in a box enlarged by a constant in each direction.

For each cut $`t`$ let $`V_-`$ and $`V_+`$ be the spans from the entries of weight respectively below $`t`$ and at least $`t`$. Then

```math
W_H(w)=\int_{\mathbb R}\dim_{\mathbb Q}(V_-\cap V_+)\,dt.
```

Indeed, greedily selecting in descending order maximizes the number selected above each cut simultaneously, attaining $`\dim V_+`$. Ascending order minimizes that number, attaining $`N_H-\dim V_-`$. Integrating their difference gives the formula. In particular $`W_H(e_i^*)=O(H^D)`$ for each coordinate weight. For these cuts the intersection can have support only in a slab of bounded thickness after clearing denominators. It thus has dimension $`O(H^{D-1})`$ at each of $`O(H)`$ unit intervals. As $`W_H`$ is subadditive and absolutely homogeneous, the functions $`W_H/H^D`$ are uniformly Lipschitz. It therefore suffices to prove the second assertion in (3) for primitive integer $`w`$, then use homogeneity and density.

Change the Laurent variables by a unimodular change of exponents so $`w`$ reads the exponent of one variable $`z`$. Take $`k`$ to be the rational function field in the remaining variables. Over $`k`$ the rank of

```math
(z^a v_j)_{0\le a\lt L,\ 1\le j\le m}
```

is $`dL+\delta`$ for all sufficiently large $`L`$, where $`\delta=\mathop{\mathrm{width}}_w(E)`$. Here are details. The polynomial relations form a free module of rank $`m-d`$ over $`k[z]`$, with torsion-free quotient. Take a basis of rows with independent leading coefficient vectors. To obtain it, whenever the leading vectors are dependent, reduce the degree of a row of maximal degree in a dependency by subtracting polynomial multiples of the others. This preserves the basis and strictly decreases the sum of degrees. If the final degrees are $`h_i`$, a combination with coefficients $`b_i`$ has degree $`\max_{b_i\ne0}(\deg b_i+h_i)`$ unless all coefficients vanish. Thus the dimension of relations of degree below $`L`$ is $`\sum_i(L-h_i)`$ for $`L`$ large.

The row minors of maximal size have gcd one in $`k[z]`$ since the quotient is torsion-free, by the Smith normal form. Their maximum degree is $`\sum_i h_i`$ by leading independence. They are proportional, with the usual complementary signs, to the complementary column minors above, since the rows span the kernel. The primitive Laurent minors stay relatively prime on localization in the other variables. After shifting the smallest $`z`$ exponent to zero they have gcd one in $`k[z]`$. Consequently $`\sum_i h_i=\delta`$, proving the rank formula, also with empty kernel and $`\delta=0`$.

It follows that the two lists with exponents $`-L,\ldots,-1`$ and $`0,\ldots,L-1`$ have spans intersecting in dimension $`\delta`$ over $`k`$, by subtracting the rank for $`2L`$ from twice the rank for $`L`$. Clear denominators in the tangential variables in both representations of an intersection basis. We get $`\delta`$ vectors independent over $`k`$, each represented over $`\mathbb Q`$ by finitely many original monomials on either side of the weight-zero cut.

Translate these representations by every integer $`a`$ in $`J_H`$ at distance at least a suitable fixed constant from its boundary. At any fixed integer weight $`t=w(a)`$ the resulting vectors are jointly independent over $`\mathbb Q`$. After factoring off one translation the others differ by distinct tangential monomials, and the original vectors were independent over $`k`$. All these vectors lie in the intersection at cut $`t`$, hence also for cuts in $`(t-1,t]`$. Summing gives at least $`\delta(H-O(1))^D`$ in the integral. This proves (3).

## Using all three places

For fixed $`H`$, at each place select a basis of $`\mathcal V_H`$ of largest total $`w_v`$-weight $`M_v`$. These give fixed rational invertible systems of forms on any one reference basis. Apply (1). The contribution of the monomials is $`\sum_v M_v`$. The entries of $`c_n`$ can cost at most $`B N_H`$ in total in the limit by their common denominator and real bound. Hence

```math
\sum_{v\in S} M_v\le B N_H.
```

This sum dominates $`W_H(w_v)`$ for **each** $`v`$. Indeed compare all three maxima with the same basis minimizing the weight at that $`v`$. The three total weights for any one basis sum to zero. By (3), $`\mathop{\mathrm{width}}_{w_v}(E)\le dB`$.

Choose any nonzero primitive minor $`\Delta`$ on columns $`I`$. Cramer's rule gives the required matrix $`A`$ with entries zero or signed primitive minors. This proves the first part.

## Using the approximation

If $`AF=0`$ we are done. Otherwise let $`\lambda`$ be its smallest weight at infinity and let $`\gamma=\min_{\mathop{\mathrm{supp}}\Delta}w_\infty`$. Use as coordinates **all** monomial translates for $`a\in J_H`$ of just the $`d`$ basis entries $`c_{n,I}`$. These are independent in the sense of (1). At infinity take a term in $`AF`$ of least weight, resolving ties by lexicographic order of exponents and then by component. For every integer translation $`b`$ putting the entire support into $`J_H`$, replace the coordinate corresponding to this translated term by the whole translated form. The replacements are triangular in that order, with nonzero diagonal. Their number is $`H^D+O(H^{D-1})`$. At the finite places keep coordinates.

Each replaced form is the specialization of

```math
U^b(AF)^{\mathsf T}c_{n,I}
  = U^b\Delta F^{\mathsf T}c_n,
```

so gains at least $`L+\gamma-\lambda`$ over the weight of its original monomial, in the limit. The unmodified monomial weights sum to zero over places, with a total possible cost at most $`BdH^D`$ for the block entries. Applying (1), dividing by $`H^D`$ and letting $`H`$ tend to infinity yields $`L+\gamma-\lambda\le Bd`$. This proves the lemma. All uses of the Subspace Theorem fix $`H`$ before sending $`n`$ to infinity.
