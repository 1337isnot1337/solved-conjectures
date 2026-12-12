# Minor arcs for all words

[Orbit and notation](orbit.md) · [Middle matrix count](boxes.md)

**Draft argument.** We seek

```math
 \int_{\mathbb T\setminus\mathfrak M(U)}|S(\theta)|^2\,d\theta
 \ll (M^2/X)U^{-1/4}.
 \tag{1}
```

This is the part of [Bourgain and Kontorovich, ``5–6](https://arxiv.org/pdf/1107.3776#page=25) adapted to the varying terminal vectors. All vector distances below use the maximum norm, with double bars for distance to the integer lattice.

By Dirichlet approximation it suffices to cover by $`\theta=a/q+\beta`$ with $`(a,q)=1`$, $`1\le q\le\sqrt X`$ and $`|\beta|\le2/(q\sqrt X)`$. Group them by powers of two $`Q\le q<2Q`$ and $`K\le \max(1,X|\beta|)<2K`$. Then $`U/2<R=QK\le 2\sqrt X`$ outside the specified arcs. Let $`B`$ bound the supremum of $`|S|`$ in one group and $`L`$ its sum over the reduced fractions there at any fixed $`\beta`$. The integral over that group is bounded by

```math
 O((K/X)\min(Q^2 B^2,BL)).
 \tag{2}
```

## Bilinear bounds

Split off a first prefix stopped at height $`H`$ and use its bottom row as a column $`x`$. These columns occur with bounded multiplicity, by the continued fraction for the reversed digits. They satisfy $`|x|\asymp H`$. For the suffix $`h`$ let $`y=hv`$, so $`|y|\asymp Y=X/H`$. We can sum independently over stopped prefixes and over all suffixes and terminal vectors with $`N(h)\asymp Y/V`$. Take the implicit interval wide enough to include every nonzero term. Conversely, the stopping rule makes the resulting concatenations unique. All scales used below have $`Y/V\gg1`$ tending to infinity. Each $`y`$ is primitive, with bounded multiplicity. Indeed its slope is in $`h[0,1]`$, and a point belongs to at most two such intervals in an antichain, with bounded nesting depth in the stated range. Given $`h,y`$ the vector $`v`$ is unique.

The smooth factor $`\Phi(\langle x,y\rangle/X)`$ can be separated with bounded total cost. In the normalized variables $`x/H,y/Y`$, insert smooth cutoffs equal to one on the relevant boxes, extend periodically on a larger box and take the absolutely summable Fourier series. Thus we may use arbitrary bounded separate weights. The same applies for the three factors below with entries divided by their own scales. For sums of absolute values use the triangle inequality over Fourier coefficients.

For any list of frequencies $`\xi_j\in\mathbb T^2`$ and bounded weights $`a_x,b_j`$, we use

```math
 \left|\sum_x a_x\sum_j b_j e(\langle x,\xi_j\rangle)\right|
 \ll_c H^2
  \left(\#\{(j,k):\|\xi_j-\xi_k\|\le c/H\}\right)^{1/2}
 \tag{3}
```

for any sufficiently small fixed $`c>0`$. Apply Cauchy–Schwarz in $`x`$, using $`O(H^2)`$ columns. Majorize the remaining sum of squares by a sum on the integer lattice with a nonnegative Schwartz weight $`W(x/H)`$ at least one on the box and Fourier transform supported in $`[-c,c]^2`$. One obtains such a weight by squaring a sufficiently slowly varying real band-limited Schwartz function positive at zero, then multiplying by a constant. Poisson summation gives (3). For $`L`$ insert an arbitrary unit phase for each fraction before applying (3) and index $`j`$ by both fraction and suffix.

## Large product of denominator and offset

For $`R\ge X^{1/1000}`$ first use $`H=Y=\sqrt X`$ for $`B`$. Split the $`y`$ box into a bounded number of boxes of diameter $`cY`$ and sum the absolute bounds. Within a box, $`\|(y-y')\theta\|\le c/H`$ implies

```math
 \|(y-y')a/q\|\le c/H+cY|\beta|<1/q
```

for small enough $`c`$. Hence $`y\equiv y'\pmod q`$. The same inequality before reducing modulo one gives $`|y-y'|\ll Y/K`$, using the box alone at $`K=1`$. For each $`y`$ there are $`O((1+Y/R)^2)=O((Y/R)^2)`$ choices. Equation (3) gives $`B\ll X^2/R`$.

For $`L`$ take $`H=X^{3/4}`$, $`Y=X^{1/4}`$, again in small boxes. Now (3) requires

```math
 \|y a/q-y'a'/q'\|
 \le c/H+cY|\beta|
 \ll c X^{-1/4}/Q .
```

Taking determinants with $`y,y'`$ shows that $`q,q'`$ both divide $`D=\det(y,y')`$, since the resulting errors are strictly less than $`1/(2Q)`$. For $`D\ne0`$, the least common multiple is at most $`\min(4Q^2,|D|)\ll Q X^{1/4}`$ as $`|D|\ll\sqrt X`$. Choosing $`c`$ sufficiently small forces equality of the two rational vectors modulo one. Their orders are exactly $`q,q'`$ by primitivity. So $`q=q'`$, with $`O_\epsilon(X^\epsilon)`$ choices from divisibility. There are $`O(Q)`$ choices for $`a`$ and then at most one for $`a'`$.

For $`D=0`$ the primitive positive vectors coincide. If $`|y(a/q-a'/q')-k|\le c/H`$ for an integer vector $`k`$, taking determinants gives $`\det(y,k)=0`$ since $`O(Y/H)<1`$. Thus $`k`$ is an integer multiple of $`y`$. The fractions must coincide by spacing at least $`1/X`$ and $`c/(H|y|)<1/X`$. Altogether (3) gives

```math
 L\ll_\epsilon H^2(Y^4 Q X^{2\epsilon}+Y^2 Q^2)^{1/2}
 \ll_\epsilon X^2(Q^{1/2}X^\epsilon+Q X^{-1/4}).
```

By (2) the group integral is at most

```math
 O_\epsilon\left(X^{3+\epsilon}
     \min(K^{-1},Q^{-1/2}+X^{-1/4})\right)
 \ll (M^2/X)R^{-3/10}.
```

Indeed $`\min(K^{-1},Q^{-1/2})\le R^{-1/3}`$, $`X^{-1/4}\ll R^{-1/2}`$, and with $`\epsilon=10^{-6}`$ the cost $`X^{4(1-\delta)+\epsilon}`$ is at most $`R^{0.002}`$.

## Small product

For $`2\le R<X^{1/1000}`$, split at two successive stops of height $`H=Y=R^{100}`$, restarting the denominator count after the first stop. The summand uses $`\langle x,g\eta\rangle`$ with $`x`$ the first bottom row, $`g`$ the middle matrix, and $`\eta=hv`$ primitive of size $`W=X/(HY)`$. The complete suffix has enough pairs for both stops since $`X/V\ge X^{19/20}`$ and $`HY\le X^{1/5}`$. There are $`O(V^2(W/V)^{2\delta})=O(M/(HY)^{2\delta})`$ choices of $`(h,v)`$. Fix one.

For $`B`$, (3) forces $`g\eta\equiv g'\eta\pmod q`$ as $`c/H+O(YW|\beta|)\ll K/H<1/q`$ once $`R`$ exceeds a fixed constant. Also $`|(g-g')\eta|\ll YW/K`$. By the [matrix count](boxes.md), for each of $`O(Y^2)`$ middle matrices there are $`O(Y^2/R^2)`$ partners. The bound at fixed suffix is $`O(H^2Y^2/R)`$.

For $`L`$ the error $`O(K/H)`$ is even less than $`1/(4Q^2)`$ for sufficiently large $`R`$. This forces equality of the rational vectors $`a g\eta/q`$ and $`a'g'\eta/q'`$ modulo one. Again $`q=q'`$ by primitivity. For $`O(Q^3)`$ triples $`q,a,a'`$ and $`O(Y^2)`$ choices of $`g`$, the matrix count at real parameter one gives $`O(Y^2/Q^2)`$ partners. Thus (3) gives $`O(H^2Y^2\sqrt Q)`$ at fixed suffix. The count $`O(Y^2)`$ itself follows by fixing the top row and using the determinant equation.

Summing over suffixes, we get

```math
 B\ll M R^{400(1-\delta)}/R,\qquad
 L\ll M R^{400(1-\delta)}\sqrt Q.
```

Bounded $`R`$ can be absorbed by the trivial estimates. By (2) the integral is again $`O((M^2/X)R^{-3/10})`$. For each dyadic $`R`$ there are $`O(\log(2R))`$ pairs $`Q,K`$. Summing over $`R>U/2`$ proves (1).
