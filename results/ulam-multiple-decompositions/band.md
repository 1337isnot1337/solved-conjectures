# A growing gap between uniformity and number of inputs

Take fixed integers
```math
 r=q+1,\quad k=q-a,\quad a\ge2,\quad
 F=q^2,\quad \Delta=(a-1)q+1,\quad C=kq-1=F-q-\Delta .
```
We prove that if $`F>12\Delta`$ then
```math
 U_k(n,r)\asymp_{k,r}
 \left(\frac{n^q}{\log n}\right)^{q(k-1)/C}.
 \tag{1}
```
In particular this holds with every fixed $`a\ge2`$ for all sufficiently large q. The gap can be a positive fraction of q. The inequality implies $`q\ge13`$, $`q>6a`$ and $`C>5F/6`$. Thus the [lower examples](examples.md) have kernel size one and give the required order.

## Edge counts

Put $`L=\log n`$, $`p_*=(L/n^q)^{q/C}`$, $`m_*=n^rp_*`$. At each stage take a largest common piece, with m denoting the current edge count in each input and $`p=m/n^r`$, $`t=(m/n)^{1/q}`$. The desired cost is
```math
 p_*^{1-k}=\frac{m_*}{(m_*/n)^{1/q} L}
 =n^{q-(F-q)/C} L^{-q(k-1)/C}.
```
For $`m\ge m_*`$ independent random permutations give expected size at least $`n^r p^k`$, and summing over dyadic ranges of m gives cost $`O(p_*^{1-k})`$.

For $`m\lt m_*/L^3`$ put $`Z=C\log_n(1/p)`$.

* If $`Z\le F+q+1`$, then for large n
```math
 1\lt Z/C\le(F+q+1)/C\lt7/5\lt q/(\lceil q/2\rceil+2).
```
  The [one-centre tree theorem](https://github.com/1337isnot1337/solved-conjectures/blob/bb4cecb301b4f2c2ea5a06fb36045612f568ad19/research/unavoidable-hypergraphs/sparse.md) gives common size $`\gg t`$. Summing $`O(m/t)`$ on dyadic ranges costs $`O(p_*^{1-k} L^{1-3(1-1/q)})`$.
* Otherwise, by the [sunflower theorem of Bradač, Bucić and Sudakov](https://arxiv.org/pdf/2110.11319v2#page=2) with kernel $`\lfloor(r-1)/2\rfloor`$, a common piece has size $`\gg n p^{1/\lceil r/2\rceil}`$, using a single edge when this estimate is small. Thus a dyadic range costs
```math
 \ll n^{q-Z(1-1/\lceil r/2\rceil)/C}.
```
  Since $`(F+q+1)(q-1)/(q+1)>F-q`$, there is a fixed power saving, even after summing over $`O(L)`$ ranges.

In the remaining window $`m_*/L^3\le m\le m_*`$ put
```math
 h=tL,\qquad W=1+\log(h/(n^rp^k))=1+(k-1/q)\log(m_*/m).
```
We prove common size $`\gg h/W`$. As in [the case of two fewer inputs](two.md), the cost on $`m\asymp 2^{-j}m_*`$ is then $`O((1+j)2^{-j(1-1/q)}p_*^{1-k})`$, which sums to the required bound.

## Projection estimates in the window

Suppose along a sequence the largest common size is $`o(h/W)`$. Both h and $`n^r p^k`$ equal $`n^{1-q/C+o(1)}`$, and $`p=n^{-F/C+o(1)}`$. Use [the limiting profiles](projections.md) through (1) there, without prescribing an endpoint. As in [the one-fewer-input proof](one-less.md), each input i has a nondecreasing supermodular weight $`w_i`$ on subsets of its $`q+1`$ positions, with empty weight zero, total F and increments at most C. For every sufficiently small fixed $`\epsilon>0`$ a positive proportion of partite tuples x in each input satisfy simultaneously
```math
 m n^{-|S|+w_i(S)/C-\epsilon}\le\deg_i(x_S)
 \le m n^{-|S|+w_i(S)/C+\epsilon}
```
for all S. Degrees are taken before selection. Only one input A has positive singleton weights, by the small cover and the gain from aligning two small supports. Its two largest singleton weights u and e satisfy $`q\le u\le C`$, $`e\le F/2`$. Call the other $`q-a-1`$ inputs R systems and put
```math
 M_i(b)=\max_{|S|=b} w_i(S),\quad D_b=bC-\sum_i M_i(b),
 \quad v=M_A(2),\quad x_i=M_i(2)\quad(i\text{ an R}).
```

The [matching, concentration and projected star arguments](one-less.md) depend only on the profile bounds above and the fact that any gain by a fixed power over $`n^rp^k`$ is impossible. They apply here with k inputs and the present C and F. In particular $`D_b\ge C-u`$ for $`1\le b\le q`$. For a fixed b at most one input has a maximizing b-set S with an outside y satisfying
```math
 w_i(S+y)-M_i(b)>D_b .
 \tag{2}
```
For pairs either
```math
 v+\sum_R x_i\le C+e,\qquad \sum_R x_i\le C-u,
 \tag{3}
```
or every $`x_i`$ vanishes, or $`v=u`$, $`e=0`$ and exactly one $`x_i`$ is positive. The second inequality in (3) follows from the first since $`v\ge u+e`$.

Writing $`H=\max_i M_i(3)`$, we also have
```math
 D_3\ge C-H/2,\qquad D_4\ge C-F/3,\qquad
 D_b\ge C-F/\lceil b/2\rceil\quad(5\le b\le q).
 \tag{4}
```
Indeed the same projections as in [the two-fewer-input proof](two.md) have at least $`n^{b-F/C+o(1)}`$ different edges and the triples have at least $`n^{3-H/C-\epsilon+o(1)}`$. Use the sunflower theorem above except for four-sets, where [Bucić, Draganić, Sudakov and Tran, Theorem 1.1(ii)](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=2) gives the minimum of $`3(2C-F)/4`$ and $`C-F/3`$ in these units. That minimum is $`C-F/3`$ since $`C>5F/6`$. Lift the common projected piece using the degree bounds and let the tolerance decrease to zero.

The [row argument](band-rows.md) chooses one position y in each input as row and aligns the other q into common columns so that for each i and every set S of b columns
```math
 w_i(S+y)+\sum_{\ell\ne i}w_\ell(S)\lt bC+q
 \qquad(0\le b\le q).
 \tag{5}
```
Then [the matching count](matching.md) gives common size $`\gg h`$. Indeed, for sufficiently small tolerance, the normalized joint contribution from agreement on these columns and the row of i is $`o(1/h)`$ by the strict margins in (5). The only exception to this construction is $`u=C`$ with all pairs of one R having weight q. The [link argument](band-links.md) gives the required bound there as well.
