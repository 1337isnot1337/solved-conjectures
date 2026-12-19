# The order in uniformity six for all edge counts

For the unavoidability problem of Chung and Erdős, in [Bucić, Draganić, Sudakov and Tran, Question 6.1](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=27), put $`N=\binom n6`$ and $`L=\log n/\log(N/e)`$, with L infinite at N. Then
```math
 \mathrm{un}_6(n,e)\asymp
 \begin{cases}
 1 & 1\le e\le n^3,
 \\ (e/n^3)^{1/3} & n^3\le e\le n^4,
 \\ e^{5/6}/n^3 & n^4\le e\le n^{84/19},
 \\ (e/n)^{1/5} & n^{84/19}\le e\le n^5,
 \\ \min\{N,L e^{6/5}/n^{26/5},L e^{1/6}\} & n^5\le e\le N .
 \end{cases}
```
At zero the answer is zero. All constants are uniform. This proof uses [exact real linear arithmetic](six_order.py) for one six-position lemma.

The [first growing interval](first.md) proves both estimates through $`n^4`$. We first address $`n^4\le e\le n^5`$. Write
```math
 \lambda=\log_n(n^6/e),\quad d=2-\lambda,\quad
 \sigma=d/2,\quad a=1-\lambda/3,\quad
 X=n^\sigma,\quad Y=n^a,\quad K_j=(e/n^j)^{1/(6-j)} .
```
Here $`K_3=Y`$, $`K_4=X`$, and the target is $`\min\{K_1,XY\}`$. Their exponents are $`(3+d)/5`$ and $`(2+5d)/6`$, equal at $`d=8/19`$.

## Upper bound

Let H be unavoidable. By the [ordering and degree arguments](first.md), we can order its vertices so that each has boundedly many earlier neighbours. In any edge, knowing a vertex in a given position then determines the preceding vertices up to bounded choice. We may put boundedly many specified vertices first. Also, for each $`1\le j\le5`$, any j vertices lie in $`O(\max\{1,K_j\})`$ edges. Indeed, the polynomial block proof applies with field order rounded down to a power of two from $`\eta\min\{n,(n^6/e)^{1/(6-j)}\}`$. In particular five vertices lie in boundedly many edges. These statements hold for the same H, even when derived from different hosts.

For $`e\le\binom{n-1}5`$ a star forces a common vertex, proving the $`O(K_1)`$ bound. From there up to $`n^5`$ the same bound follows by monotonicity and the [dense estimate](README.md) at $`n^5`$, since these edge counts are comparable.

It remains to prove $`O(XY)`$ for $`d\le8/19`$. Here $`d\le a`$, $`X\le Y`$ and $`XY=o(n)`$. Use a star to get a common vertex z and put it first. Embed H in a host consisting of a matching of $`\lceil Cn^d\rceil`$ special pairs completed in every way by four ordinary vertices. Throughout, C is a sufficiently large constant and ordinary vertices are all those outside the special sets. Such hosts with at least e edges suffice because we can trim to e.

### When z is ordinary

Partition the edges according to the positions $`2\le i\lt j\le6`$ of their matching pair.

* If $`j\ge4`$ each pair gives boundedly many possibilities for the first four vertices, hence $`O(X)`$ edges per pair. This totals $`O(n^d X)=O(XY)`$.
* If $`j=3`$ then position two also determines position three by the matching. Thus, within this part, knowing any vertex in a position from two onward gives boundedly many choices for the first three. Now embed H into a different host, with all pairs of a special set of $`\lceil CX\rceil`$ vertices completed by all ordinary four-sets. Every edge has a special vertex in position two or later. There are $`O(X)`$ possible first triples, with $`O(Y)`$ edges through each.

### When z is special

Its mate is also common. Put these two vertices first in the order. Use a product of two polynomial systems on six classes. Each class has Q groups of size $`\lfloor n/(6Q)\rfloor`$, where Q is a power of two rounded down from $`\eta n^{\lambda/2}`$. Use three classes in each half. Independently in each half evaluate a linear polynomial, including a possible constant term, at three distinct points over the field of order Q. Each pair of words specifies six groups. Include all crossing edges on these groups. The number of edges is
```math
 Q^4\lfloor n/(6Q)\rfloor^6\ge 12^{-6} n^6 Q^{-2}\ge e
```
for sufficiently small fixed $`\eta>0`$. Two vertices in the same half of an edge determine the remaining group there, with $`O(X)`$ vertices.

Partition H according to the permutation matching ordered positions to classes in this embedding. If the two common vertices are in the same half, there are $`O(X)`$ possibilities for a later vertex and therefore for the first three positions. This gives $`O(XY)`$ edges in this part.

Otherwise, for each first triple the half containing position three has two known vertices. This gives $`O(X)`$ choices for a vertex in position four or later, hence $`O(X)`$ possible first four vertices. Each such four-set supports $`O(X)`$ edges. Thus **every first triple in this part supports at most $`O(X^2)`$ edges**.

To bound the whole part, use one more host. There are three special classes. In each, vertices have labels
```math
 (g,b,c)\in(\mathbb Z/M\mathbb Z)^2\times\{1,\ldots,D\},
 \qquad M=\lceil CX\rceil,\quad D=\lceil CY/X\rceil .
```
A special triple uses one vertex of each class, with identical g and $`b_1+b_2+b_3=0`$ modulo M. The c coordinates are unrestricted. Complete every such triple by every ordinary triple. There are $`M^3D^3\ge C^6Y^3`$ special triples and $`O(XY)=o(n)`$ special vertices. Since $`Y^3n^3=e`$ this suffices.

Consider how many of the two common vertices are special in this new embedding.

* With none special, some special vertex is in position five or later, giving $`O(XY)`$ possibilities for the first five, with boundedly many edges each.
* With one special, g is fixed. One of the other two special vertices is at position four or later. There are $`O(MD)=O(Y)`$ choices and hence $`O(Y)`$ possible first four vertices, with $`O(X)`$ edges each.
* With two special, both g and the last b are fixed. The third special vertex has $`D=O(Y/X)`$ choices. The number of first triples is therefore $`O(Y/X)`$. Each gives $`O(X^2)`$ edges **in the part being counted**, by the product host.

All three bounds are $`O(XY)`$. There are at most $`6!`$ parts. This proves the upper bound.

## Lower bound

Use the [tree embedding](embedding.md) with [the normalization for this interval](interval-order.md). Put
```math
 u=\min\{\sigma/\lambda,2/15\},\qquad
 (b_1,\ldots,b_6)=(0,\lambda u,0,1-\lambda(1/3+u),\lambda u,0).
```
The middle positive rate is at least $`\lambda/6`$ since $`\lambda u\le 1-\lambda/2`$. The sum is $`a+\lambda u=\min\{a+\sigma,1-\lambda/5\}`$.

For every nondecreasing supermodular W on the six positions V, zero on the empty set with total $`\lambda`$ and increments at most one, it suffices to find an order p with prefixes $`S_i`$ such that
```math
 W(p_j\mid S_i)+\sum_{\ell=i+1}^j b_\ell\le1
 \qquad (0\le i\lt j\le6).
```
Here $`W(y\mid A)=W(A+y)-W(A)`$. Set $`w=6W/\lambda`$, $`s=6u\in[0,4/5]`$ and $`h=6/\lambda-3-s\ge0`$. The scaled right side is $`3+s+h`$ and the scaled rates are $`(0,s,0,1+h,s,0)`$. For intervals containing position four the h terms cancel. Elsewhere decreasing h to zero can only strengthen the requirement. Intervals avoiding positions two, four and five already satisfy the original bound. For other intervals we can start at the first of these three positions that the interval contains, since a longer prefix increases increments.

### Six-position lemma

For every nondecreasing supermodular w with empty weight zero and total six, and every $`0\le s\le4/5`$, there is an order satisfying the scaled bounds at h zero for intervals starting at two, four or five.

Write z for the first position, Z for the first triple, t for position four and $`F=Z+t`$. The required inequalities are exactly
```math
 \begin{aligned}
 w(x\mid z)&\le3 &&(x\in Z-z),
 \\ w(t\mid z)&\le2,\qquad w(t\mid Z)\le2+s,
 \\ w(y\mid z)&\le2-s,\qquad w(y\mid Z)\le2,\qquad
 w(y\mid F)\le3 &&(y\in V\setminus F).
 \end{aligned}
```
Swapping the second and third positions or the last two leaves this list unchanged. There are $`6\binom52\cdot3=180`$ orders to consider.

**Computer-assisted proof.** The [checker](six_order.py) asserts the negation as a quantifier-free formula in linear real arithmetic. The variables are the 64 weights and s. In addition to the two normalizations, singleton bounds and the range for s it uses all 240 elementary squares
```math
 w(A+x)+w(A+y)\le w(A)+w(A+x+y)
 \qquad (x\ne y,\ x,y\notin A).
```
These give increasing increments by adjoining one point at a time. Nonnegative singleton weights imply all increments are nonnegative. For symmetry we may label the points successively by greatest increment given the already labelled points, breaking ties by greatest $`w(V)-w(V-x)`$. Every function admits this labelling. The checker requires a strict violation for each of the 180 orders. Z3 uses the displayed list and cvc5 instead sums the rates over the intervals directly. Both return unsatisfiable, with internal proof checking enabled in cvc5. See [versions and reproduction](sources.md).

The lemma gives the original bounds, so the same tree with $`\gg\min\{K_1,XY\}`$ edges embeds in every host.

## Dense range

For $`n^5\le e\le n^{6-\epsilon}`$ with fixed small positive $`\epsilon`$ use the [dense theorem](README.md). Here L stays bounded above and below by positive constants. Choose $`\epsilon`$ sufficiently small for [Bucić et al., Theorem A.3](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=30) to apply above this interval with small class size at least two before rounding. Through $`N/2`$ that theorem gives a fixed union of complete partite systems of size
```math
 \gg (e/n)^{1/6} n^{1/6}\frac{\log n}{\log(n^6/e)}
 \asymp L e^{1/6}.
```
Here the logarithmic denominators are comparable and $`e^{1/6}\le e^{6/5}/n^{26/5}`$. Conversely a clique host gives at most $`O(e^{1/6})`$ nonisolated vertices v in H. The probability of finding its h edges in a uniform e-edge host is at most $`n^v(e/N)^h`$, so $`h\le vL`$.

From $`N/2`$ up to N the formula follows from the [near-complete theorem](https://github.com/1337isnot1337/solved-conjectures/blob/d6882b7c09c4ad837bcdcacd22d200387345ec0c/research/unavoidable-near-complete/proof.md) since $`\log(N/e)\asymp(N-e)/N`$ below N. At N the complete hypergraph itself is unavoidable.
