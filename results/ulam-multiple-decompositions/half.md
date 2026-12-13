# Simultaneous decompositions with at least half the uniformity plus a constant

Let $`q\ge16`$ and $`q/2+5\le k\le q`$ be fixed integers. We prove
```math
 U_k(n,q+1)\asymp_{k,q}
 \left(\frac{n^q}{\log n}\right)^{q(k-1)/(kq-1)} .
 \tag{1}
```
Thus a gap of nearly half the uniformity is allowed. The [polynomial examples](examples.md) give the lower bound with kernel size one.

## The reduction to rows

Use
```math
 r=q+1,\quad F=q^2,\quad C=kq-1\ge F/2+5q-1,
 \qquad p_*=(L/n^q)^{q/C},\quad m_*=n^r p_*,\quad L=\log n .
```
The edge-count argument of [the previous growing-gap estimate](band.md) up to its projection estimates applies. In detail, repeatedly delete a largest common piece. With $`p=m/n^r`$ at edge count m, independent random bijections give size at least $`n^r p^k`$, sufficient above $`m_*`$. For $`m\lt m_*/L^3`$ put $`Z=C\log_n(1/p)`$. The necessary change to the comparison for the [one-centre tree](https://github.com/1337isnot1337/solved-conjectures/blob/bb4cecb301b4f2c2ea5a06fb36045612f568ad19/research/unavoidable-hypergraphs/sparse.md) is
```math
 1\lt Z/C\le (F+q+1)/C\lt q/(\lceil q/2\rceil+2)
 \quad\text{if }Z\le F+q+1 .
```
Indeed $`(q+1+1/q)(q/2+5/2)\lt F/2+5q-1`$. Thus the same tree gives size $`\gg t=(m/n)^{1/q}`$. For larger Z the same sunflower bound gives size $`\gg np^{1/\lceil r/2\rceil}`$, and $`(F+q+1)(q-1)/(q+1)>F-q`$ gives a fixed power saving in cost.

For $`m_*/L^3\le m\le m_*`$ we need common size $`\gg h/W`$, where
```math
 h=tL,\qquad W=1+\log(h/(n^r p^k))=1+(k-1/q)\log(m_*/m).
```
Indeed the dyadic costs for $`m\asymp2^{-j}m_*`$ here are $`O((1+j)2^{-j(1-1/q)}p_*^{1-k})`$. Together these estimates give cost $`O(p_*^{1-k})`$ as required.

Suppose a sequence has largest common size $`o(h/W)`$. Now $`h,n^rp^k=n^{1-q/C+o(1)}`$ and $`p=n^{-F/C+o(1)}`$. Apply [the limiting profile argument](projections.md) through its inequality (1) and [the matching and pair projection bounds](one-less.md) with these C, F and k. We recall the resulting hypotheses to separate them from the stronger numerical assumptions in the earlier row proofs.

* In each input i there are nondecreasing supermodular weights $`w_i`$ on subsets of its $`q+1`$ positions V, with empty weight zero, total F and increments at most C. For every sufficiently small fixed $`\epsilon>0`$ a positive proportion of partite tuples x satisfy
```math
 m n^{-|S|+w_i(S)/C-\epsilon}\le\deg_i(x_S)
 \le m n^{-|S|+w_i(S)/C+\epsilon}
```
  for all S, using degrees before selection.
* Only one input A has positive singleton weights. Its two largest singleton weights u,e satisfy $`q\le u\le C`$, $`u+e\le F`$. Indeed A has an $`O(h)`$ cover and aligning sublinear supports in two inputs would give a fixed power gain.
* With $`M_i(b)=\max_{|S|=b} w_i(S)`$ and $`D_b=bC-\sum_i M_i(b)`$, lifting a matching gives $`D_b\ge C-u`$ for $`1\le b\le q`$. Also
```math
 D_b\ge C-F/\lceil b/2\rceil\qquad (3\le b\le q).
 \tag{2}
```
  Indeed the selected projections have at least $`n^{b-F/C+o(1)}`$ distinct b-edges by counting completions. The [Bradač–Bucić–Sudakov theorem](https://arxiv.org/pdf/2110.11319#page=2) with kernel $`\lfloor(b-1)/2\rfloor`$ gives the bound after lifting. The exponent comparison uses $`F/C\lt2`$.
* Denote the remaining inputs by R systems. Write $`v=M_A(2)`$ and $`x_i=M_i(2)`$ in an R. By the projected star argument, either
```math
 v+\sum_R x_i\le C+e,\quad \sum_R x_i\le C-u ,
 \tag{3}
```
  or all $`x_i`$ vanish, or $`v=u`$, $`e=0`$ and just one $`x_i`$ is positive. Indeed lifting a common union of stars forces this alternative whenever gaining a fixed power over $`n^r p^k`$ is impossible. It does not require $`C>5F/6`$.

Choose one position y as row in each input and align the remaining q positions as columns. We seek
```math
 w_i(S+y)+\sum_{\ell\ne i}w_\ell(S)\lt bC+q
 \qquad(0\le b\le q)
 \tag{4}
```
for each i and each set S of b columns. These inequalities give $`\gg h`$ edges by [the matching count](matching.md), since with sufficiently small profile tolerance the normalized contribution for agreement on the columns and on row i is $`o(1/h)`$. We prove (4) by [avoiding small marked sets](half-small.md) and [arranging the first remaining large set](half-large.md). In one equality case we instead [work in links](half-links.md).
