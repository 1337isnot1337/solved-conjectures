# Collisions among squares in a translated interval

Take integer roots in $I=[N,N+H]$, where $1\le H\le N$, and put $K=H^2/N$. Let $E$ count four-element subsets of $I$ whose squares have two different unordered pairs of equal sum. There are absolute constants such that
```math
E\ll HK\log(2+K),\qquad E\asymp HK\log K\quad(K\longrightarrow\infty).
```
The lower estimate is uniform in the position of the interval. It identifies a logarithmic number of scales of primitive differences, each contributing order $HK$ collisions. For the number of *strong* Sidon squares one can select in this interval, including the prohibition on diagonal coincidences, the estimates below imply
```math
\gg_\varepsilon (NH)^{1/3}
\qquad\text{if }N^{1/2+\varepsilon}\le H\le N.
```
This local bound recovers the known exponent two thirds when $H=N$. It gives no improvement of the exponent for the full problem. The hypergraph selection step uses the method of Lefmann and Thiele in the form of Bosio's Proposition 3.2. [Lefmann–Thiele](https://doi.org/10.1007/BF01299744) · [Bosio](https://arxiv.org/abs/2607.02728)

## Primitive differences

Orient an equality as $x^2-z^2=w^2-y^2>0$. Write $x-z=gu$ and $w-y=gv$, with $g>0$ and coprime positive $u,v$. Interchanging the two differences allows $u>v$, since equal differences force equal sums and then the same pair. The two sums have the form $x+z=vh$ and $w+y=uh$. In particular,
```math
u\le H,\qquad g\le H/u,\qquad (u-v)h\le 2H,\qquad 2N\le uh\le 2N+2H.
```
For a fixed $u$ there are at most $Hu/N$ choices for $u-v$, at most $H/u$ choices for $g$, and at most $3H/u$ choices for $h$. Thus $u\ge N/H$ and its contribution is at most $3H^3/(Nu)$. Summing proves the upper bound.

For the reverse estimate take a dyadic integer $U$ between $256N/H$ and $H/256$, and take $U\le u<2U$. Let $j=u-v$ run up to $J=\lfloor HU/(64N)\rfloor$. At least a fixed positive proportion of the $UJ$ pairs have coprime $u,j$. Indeed the number having a common divisor is at most
```math
UJ\sum_{d\ge2}d^{-2}+J\sum_{d=2}^{J}d^{-1}.
```
The first sum is less than $2/3$, and the second sum is less than $U/16$ since $U\ge256$ and $J\le U/64$.

Choose even positive integers $g,h$ with
```math
g\le H/(8u),\qquad 2N+H\le uh\le 2N+5H/4.
```
There are order $H/U$ choices for each. Since $hj\le H/16$ and $ug\le H/8$, the four integers $(vh+gu)/2$, $(vh-gu)/2$, $(uh+gv)/2$ and $(uh-gv)/2$ all belong to $I$. Their indicated differences of squares coincide. The larger-center pair has the larger upper endpoint and the larger lower endpoint, because $h>g$. The only possible repetition between pairs is the upper endpoint of the first equalling the lower endpoint of the second, which requires $g(u+v)=hj$. At most one $g$ is lost for fixed $u,v,h$. The range for $g$ has at least eight even choices. The band therefore supplies at least a constant times $UJ(H/U)^2$, of order $H^3/N$, parameter tuples. Each underlying four-set has at most 24 orderings, each determining all parameters. The number of eligible bands is of order $\log K$ as $K$ tends to infinity. This proves the matching lower bound.

## Extracting a Sidon subset

Use the four-element collisions as edges of a four-uniform hypergraph. Any fixed pair of roots lies in at most $N^{o(1)}$ edges. When they give the same side of the equal-sum equation, the other pair represents their sum of squares. Its representation count is at most four times the divisor count. When they occur on opposite sides, completing the other two roots factors their nonzero difference of squares. In both cases the integer has size at most $8N^2$ and the usual divisor bound applies. The number of intersecting pairs of distinct edges with at least two common vertices is therefore $O(E N^{o(1)})$.

For $K\ge N^{2\varepsilon}$ let $q=K^{-7/24}$ and $t=q(K\log(2+K))^{1/3}$. Both $t$ and $qH$ tend to infinity. The edge condition in Bosio's Proposition 3.2 is $E(q/t)^3=O(H)$. For intersections of size two or three the proposition requires the respective counts times $q^5$ or $q^4$ to be $O(H)$. Even the larger weight $q^4$ works since $Kq^4=K^{-1/6}$ absorbs the logarithm and $N^{o(1)}$. The proposition gives a weak Sidon set of size at least a constant times
```math
H(q/t)(\log t)^{1/3}\gg H K^{-1/3}=(NH)^{1/3}.
```
To include doubles, direct an arrow from each element $a$ in this weak Sidon set of squares to the smaller summand in the unique off-diagonal representation of $2a$, whenever it exists. Arrows decrease and each vertex has at most one successor. One parity class of the distance to a terminal vertex retains at least half the set and contains no such arrow. This is Bosio's Lemma 2.1 for multiplicity one.

When $K$ grows very slowly, the divisor bound above need not be small relative to a power of $K$. Independent sampling and deletion still give $\gg H/(1+K\log(2+K))^{1/3}$ for every $H$. Choose inclusion probability a sufficiently small constant times $(1+K\log(2+K))^{-1/3}$ and remove one vertex for each surviving four-edge, then apply the same parity argument. For the ranges in which the entire interval is Sidon, Garaev, Garayev and Konyagin give a sharper result. [Their Theorem 1](https://arxiv.org/abs/2602.08807)
