# Three systems of five-sets

We prove
```math
 U_3(n,5)\asymp n^{32/11}/(\log n)^{8/11}.
```
This is a **computer-assisted** argument. The [examples](examples.md) give the lower bound. In the upper bound an exact linear arithmetic check enters the sparse estimate only. Write
```math
 L=\log n,\quad p=m/n^5,\quad t=(m/n)^{1/4},
 \quad p_*=(L/n^4)^{4/11},\quad m_*=n^5p_* .
```
As before m is the common remaining edge count and each step removes a largest common piece. For $`m\ge m_*`$ random permutations give a common piece of size at least $`n^5p^3`$, costing $`O(p_*^{-2})`$ steps by a geometric sum. The [sparse estimate](five-sparse.md) handles $`m\lt m_*/L^{300}`$.

In the remaining window put
```math
 h=tL,\qquad W=1+\log(h/(n^5p^3))=1+(11/4)\log(m_*/m).
```
It suffices to prove a common size $`\gg h/W`$. Indeed for steps starting at $`m\asymp 2^{-j}m_*`$, this costs $`O((1+j)2^{-3j/4}p_*^{-2})`$ since $`n^5 p_*^3=(m_*/n)^{1/4}L`$. Summing proves the result.

## The critical window

Suppose along a sequence that the largest common size is $`o(h/W)`$. Here $`p=n^{-16/11+o(1)}`$ and both h and $`n^5p^3`$ have order $`n^{7/11+o(1)}`$. Apply the [limiting profile argument](projections.md) before its estimates (3), without designating a low endpoint. We use the [same units convention as in the one-fewer-input proof](one-less.md) but now the scale is 11, the total is 16 and there are **three** inputs.

Let A be the input with a cover of size $`O(h)`$ from a maximal matching, and call the others B and D. Each partite system i has a nondecreasing supermodular weight $`w_i`$ on its five positions, with empty weight zero, total 16 and all increments at most 11. For every sufficiently small fixed $`\epsilon>0`$, a positive proportion of its tuples satisfy the simultaneous bounds
```math
 m n^{-|S|+w_i(S)/11-\epsilon}\le\deg_i(x_S)
 \le m n^{-|S|+w_i(S)/11+\epsilon}.
```
Singleton weights vanish in B and D by the one-concentration argument. Write u and e for the two largest singleton weights in A, so $`4\le u\le11`$ by the cover, and $`e\le8`$. Put
```math
 M_i(b)=\max_{|S|=b}w_i(S),\quad D_b=11b-\sum_i M_i(b),
 \quad v=M_A(2),\quad x_i=M_i(2),\quad Y_i=M_i(3).
```
The matching and sunflower projection bounds from the linked proof apply with the new units. In particular
```math
 D_b\ge11-u\quad(1\le b\le4),\qquad D_3,D_4\ge3 .
 \tag{1}
```
The sunflower exponents in these units are $`11-16/2=3`$ in both dimensions. The argument with projected stars in the same proof gives the following alternatives.
* In the ordinary case, $`v+x_B+x_D\le11+e`$. Since $`v\ge u+e`$, both $`x_B,x_D`$ are at most $`11-u`$.
* Otherwise either both pair maxima outside A vanish, or $`v=u`$, $`e=0`$ and only one of $`x_B,x_D`$ is positive.

Choose one row y in each input and align the remaining four columns. For a common column subset S of size b, our goal is
```math
 w_i(S+y)+\sum_{\ell\ne i}w_\ell(S)\lt11b+4\qquad(0\le b\le4).
 \tag{2}
```
Indeed the [matching count](matching.md) then gives $`\gg h`$ disjoint-row hits. The saving in the normalized pair count before the tolerance errors is $`b+1`$ minus the left side divided by 11, which strictly exceeds $`7/11`$ even at zero columns. Take the tolerance much smaller than the least strict margin. The [row choices](five-rows.md) achieve (2) except in the following case.

## Equality at a single column

Suppose $`u=11`$ and every pair in one of the two systems, say B, has weight four. Every nonempty j-set there weighs $`4(j-1)`$ by extension and the total weight. The ordinary case is impossible. Thus $`v=11`$ and the pairs in D weigh zero.

We give the details needed to apply the [exceptional link argument](one-less-links.md). Use the heavy centre in A and arbitrary centre positions in B and D. Write P, Q and R for the respective four-position links. Put
```math
 f_i(S)=w_i(S+\text{centre})-w_i(\text{centre}),\qquad
 N_i(b)=\max_{|S|=b}f_i(S),\qquad E_b=11b-\sum_i N_i(b).
```
Q has weight $`4b`$ on b positions, P has total five, and P and R have zero singleton weights. Thus $`E_1=7`$, and $`E_b\ge D_{b+1}\ge3`$ for b two and three because the centre weights sum to 11. We need rows with
```math
 f_i(S+\text{row})-N_i(b)\lt4+E_b\qquad(1\le b\le3).
```
Any rows work in P and Q. At b three in R, the total of the three relevant weights is at most $`16+12+5=33\lt37`$. A problematic pair in R would have weight at least 11. A problematic triple would have weight at least $`26-8-5=13`$ and exceed the maximum pair weight by at least seven. There cannot be two such problematic sets, even of different sizes, since the first costs at least 11 and adjoining the other costs at least seven, starting with the smaller. Choose a row outside the one possible set.

The rest of the link proof now uses $`q=4`$ link positions, scale 11, and only two targets P and R. To make the parameter changes explicit, choose $`\xi`$ sufficiently small relative to the displayed strict margins as there. The selected J centres in A each give link size $`\gg m/J^2`$, the fresh B and D centres give sizes $`\gg m/n=t^4`$, and $`J\le n^{2\xi}`$. The degree bound (2) there holds with denominator 11. Use the actual row bounds for zero columns. All the normalized row agreements for positive b save a power strictly above $`7/11`$ by the preceding inequalities, so the matching case works.

For the small support case in Q set $`W_J=W+2\log J`$. With row degree d in the indicated range between constant multiples of $`t^3/L`$ and $`t^3`$, use
```math
 s=\lceil\eta d L/(t^3 W_J)\rceil,\qquad
 \mu\gg d n p^2/J^2,\qquad
 s/\mu\ll J^2 L/(t^3 n p^2)=\exp(W_J-1)\quad(s\ge2).
```
Thus the same switch inequality holds. The variance savings before tolerance errors are $`E_b/11\ge3/11`$ for positive b, and when a target row also agrees the savings exceed $`7/11`$. Repeated images cost a fraction $`O(h/n)`$. These are the strict bounds used by the link proof to retain $`\gg h/W_J`$ edges per step with fresh rows until h hits are obtained. Restoring the distinct centres gives $`\gg h/W`$ common edges as there. This proves the critical estimate also in the equality case.
