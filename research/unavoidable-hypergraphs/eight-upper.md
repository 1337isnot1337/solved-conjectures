# Eight-uniform upper bound between the first and adjacent intervals

Let $`n^5\le e\le n^6`$. Put
```math
 \lambda=\log_n(n^8/e),\quad H=1/\lambda,\quad d=H-1/3,\quad
 B=H-1/4,\quad A=H-1/5,\quad C=H-1/6 .
```
Thus $`0\le d\le1/6`$. We prove
```math
 \mathrm{un}_8(n,e)\ll n^{\lambda\min\{C,S\}},\qquad
 S=\max\{\min\{B+d/2,A\},15d/7\}.
 \tag{1}
```
In order of increasing e, the four pieces of the bound are
```math
 n^{3/2-5\lambda/12},\qquad
 (e/n^3)^{1/5},\qquad
 (e/n^5)^{5/7},\qquad
 (e/n^2)^{1/6}.
```
They switch at $`d=1/10,7/60,7/48`$ respectively.

## The rates

By using a bounded number of disjoint pairs, each extended by all six-sets outside those pairs, obtain a host with at least e edges. In an embedding of the unavoidable pattern keep the largest part with a common such pair. This part is still unavoidable. Apply the [prefix lemma](prefix.md) with the tests below. In each test omit unrestricted singleton blocks of entry H from the notation. The rates have the form $`(0,0,x,y,z,w,0,0)`$ by the common pair and the bound after position six. Write $`T=x+y+z+w`$. The suffix bounds give
```math
 T\le C,\qquad y+z+w\le A,\qquad z+w\le B,\qquad w\le d .
 \tag{2}
```
Three singleton blocks with entry d give $`x\le d`$ since the last of the three is at position three or later. Suppose $`T>S`$.

## When x is positive

Put $`U=S-d`$, $`Q=\max\{0,(3d-S)/2\}`$, $`V=\max\{0,3d-2U\}`$. We use
```math
 Q+B\le S,\qquad 5Q/2\le U,\qquad V+Q\le U.
 \tag{3}
```
For the first inequality it suffices that $`S\ge B`$ and $`3S\ge 3d+2B`$, which follow on the three pieces of S. For the other two, $`S\ge15d/7`$ gives $`U\ge8d/7`$, $`Q\le3d/7`$ and $`V\le5d/7`$.

Use a triple with entries $`(a,b,c)`$ in decreasing order, allowing ties, with $`a\le S`$ and $`a+b+c\ge3d`$. Its last position must be three, four or five since otherwise $`T\le a`$. By (2) of the prefix lemma the possibilities give respectively
```math
 \begin{array}{c|l}
 3 & x\le c\\ 4 & x+y\le b,\quad y\le c\\ 5 & x+y+z\le a,\quad y+z\le b,\quad z\le c.
 \end{array}
 \tag{4}
```
Indeed when the last position is four the first occurs no later than position two, and when it is five the first two occur no later than positions three and four.

Use the three tests
```math
 (S,2Q,0),\qquad (S,Q,Q),\qquad (S,3Q/2,Q/2).
```
These lists decrease and meet the budget. We have $`S\le H`$ throughout. As $`x>0`$, the first test forces either $`y=0`$ with $`x\le2Q`$, or $`z=0`$ with $`y\le2Q`$.

* If $`y=z=0`$, then $`T\le2d\le S`$. If $`y=0`$ and $`z>0`$, the second test gives $`x\le Q`$ or $`z\le Q`$. The former yields $`T\le Q+B`$, so assume $`x>Q`$ and $`z\le Q`$. The third test gives $`x\le3Q/2`$ or $`z\le Q/2`$. Either yields $`x+z\le5Q/2`$, contrary to (2) and (3).
* Suppose $`z=0`$ and $`y>0`$. The second test gives $`x\le Q`$ or $`y\le Q`$. If $`x\le Q`$, use the third to obtain $`x\le Q/2`$ or $`y\le3Q/2`$. Then $`x+y\le5Q/2`$. Otherwise $`y\le Q`$. Use $`(U,U,V)`$ in (4), giving $`x\le V`$ or $`x+y\le U`$. Again $`x+y\le U`$ in all cases, impossible.

## When x vanishes

We have $`T\le A`$, so only $`d\lt1/10`$ remains. Here $`S=B+d/2`$ and $`U=B-d/2`$. Use a four-point block $`(S,S,U,U)`$ of sum $`4B`$. Its last position is at most five, so at least two of its coordinates are among the first three. Thus $`y\le U`$, and if the last position is five then $`y+z\le U`$.

Use two disjoint blocks $`(H,H,H,0)`$. Their combined loss $`2H`$ is at most one. In both blocks the last two positions must be tied in cumulative rate. Both last positions are at least four. If y, z and w were all positive, both blocks would need two positions each among the last three. Thus at least one rate vanishes. If $`y=0`$ then $`T\le B`$, and if $`z=0`$ then $`T\le U+d`$. Hence $`w=0`$ and $`y+z>S`$.

Use the four-point block $`(S,S,S,B-3d/2)`$, again of sum $`4B`$. Its last entry is nonnegative since $`d\lt1/10`$. Its last position must be four, since the entire rate has accumulated by position five. Thus
```math
 y\le B-3d/2,\qquad z>2d,\qquad y>d/2,
```
where the last inequality uses $`z\le B`$.

Finally take the two blocks
```math
 (H,H,2d,d/2),\qquad (H,H,H,d/2).
```
Their sum is $`5H+3d=8H-1`$. In each block the last two positions must both be among positions five through eight, since a gap crossing either positive step would exceed $`d/2`$. Thus each has exactly two coordinates there. In the first block the first two positions are at most four. The bound given these two positions now gives $`z\le2d`$, the last contradiction. This proves (1).
