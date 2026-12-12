# Simultaneous decompositions with two fewer inputs than positions

For fixed $`q\ge6`$ we prove
```math
 U_{q-1}(n,q+1)\asymp
 n^{q-1-1/(q^2-q-1)}/(\log n)^{q(q-2)/(q^2-q-1)} .
```
The [examples](examples.md) with kernel size one give the lower bound. Write
```math
 k=q-1,\quad r=q+1,\quad C=q^2-q-1,\quad F=q^2,\quad L=\log n,
 \qquad p_*=(L/n^q)^{q/C},\quad m_*=n^rp_* .
```
Remove a largest common piece at each step, writing m for the current common edge count and $`p=m/n^r`$, $`t=(m/n)^{1/q}`$. Above $`m_*`$ the expected common size under independent random bijections is at least $`n^rp^k`$, giving a geometric sum of costs $`O(p_*^{1-k})`$. The [sparse estimate](two-sparse.md) gives a smaller order below $`m_*/L^{4/\eta}`$, with $`\eta=1/(100q^4)`$.

In the remaining window we show a common size $`\gg h/W`$ for
```math
 h=tL,\qquad W=1+\log(h/(n^rp^k))=1+(k-1/q)\log(m_*/m).
```
Then the steps starting at $`m\asymp2^{-j}m_*`$ in this window cost $`O((1+j)2^{-j(1-1/q)}p_*^{1-k})`$ since $`n^rp_*^k=(m_*/n)^{1/q}L`$. Summing gives the claimed bound.

## Concentration in the critical window

Suppose there were a sequence with largest common size $`o(h/W)`$. Both h and $`n^rp^k`$ equal $`n^{1-q/C+o(1)}`$, with $`p=n^{-F/C+o(1)}`$. Use the [limiting profile argument](projections.md) before (3) there, without designating a low endpoint. As in [the one-fewer-input case](one-less.md), a system A has a cover of size $`O(h)`$ and all other systems, called R systems, have zero singleton weights.

In detail, the weights $`w_i`$ on subsets of the positions are nondecreasing and supermodular with empty weight zero, total F and increments at most C. For every sufficiently small fixed $`\epsilon>0`$ a positive proportion of partite tuples x in each input satisfy
```math
 m n^{-|S|+w_i(S)/C-\epsilon}\le\deg_i(x_S)
 \le m n^{-|S|+w_i(S)/C+\epsilon}
```
simultaneously for all S, where the degrees are before selection. The two largest singleton weights u,e in A satisfy $`q\le u\le C`$, $`e\le F/2`$ by the cover and supermodularity. Write
```math
 M_i(b)=\max_{|S|=b} w_i(S),\quad D_b=bC-\sum_i M_i(b),
 \quad v=M_A(2),\quad x_i=M_i(2)\quad(i\text{ an R}).
```
The matching and projected star arguments of [the linked proof](one-less.md) apply unchanged with this C, F and number of inputs, since any lifting gain by a fixed power contradicts the assumed common size. Thus
```math
 D_b\ge C-u\quad(1\le b\le q)
```
and either
```math
 v+\sum_R x_i\le C+e
 \tag{1}
```
or every $`x_i`$ vanishes, or $`v=u`$, $`e=0`$ and only one $`x_i`$ is positive. Under (1) we have $`\sum_R x_i\le C-u`$ since $`v\ge u+e`$.

For additional projection bounds put $`H=\max_i M_i(3)`$. We use
```math
 D_3\ge C-H/2,\qquad
 D_4\ge\min\{3(2C-F)/4,C-F/3\},\qquad
 D_b\ge C-F/3\quad(5\le b\le q).
 \tag{2}
```
Indeed the selected simple b-projections have at least $`n^{b-F/C+o(1)}`$ edges by counting completions. For triples they have at least $`n^{3-H/C-\epsilon+o(1)}`$ by the degree bounds. Use the [Bradač–Bucić–Sudakov sunflower theorem](https://arxiv.org/pdf/2110.11319v2#page=2) with kernel $`\lfloor(b-1)/2\rfloor`$ for triples and for $`b\ge5`$, lifting as before with arbitrarily small tolerances. For four-sets use [Bucić–Draganić–Sudakov–Tran, Theorem 1.1(ii)](https://people.math.ethz.ch/~sudakovb/unavoidable-hypergraphs.pdf#page=2) on the projections with edge count reduced to a common $`n^{4-F/C+o(1)}`$ in the interval from $`n^2`$ to $`n^3`$. Its unavoidable pattern has size of exponent at least the indicated bound for $`D_4`$ divided by C. In particular
```math
 D_3+q\ge F/2-1,\qquad D_b+q>F/2+1\quad(4\le b\le q),
 \qquad 4q+3D_4>2F .
 \tag{3}
```
The last inequality uses $`q^2-2q-18>0`$ and $`q>3`$.

## Required row inequalities

Choose one row position y in each input and align the remaining q positions into common columns. We seek for all sets S of b columns, using the corresponding positions in each input,
```math
 w_i(S+y)+\sum_{\ell\ne i}w_\ell(S)\lt bC+q
 \qquad(0\le b\le q).
 \tag{4}
```
Indeed the normalized contribution from agreement of two witnesses in these columns and the row of i then has exponent strictly below $`-1+q/C`$ by the degree bounds, taking $`\epsilon`$ sufficiently small compared with the strict margins. The [matching count](matching.md) yields $`\gg h`$ common edges.

The [row construction](two-rows.md) proves (4) except if $`u=C`$ and one R has weight q on every pair. The [link argument](two-links.md) proves the required bound in that exceptional case as well.
