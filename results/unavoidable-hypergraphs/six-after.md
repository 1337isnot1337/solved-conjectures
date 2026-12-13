# Six positions after the start

We give an analytic proof of the [interval estimate](interval.md) from the first transition onward in uniformity nine and through the first transition in uniformity eight. The earlier part for nine uses the [seven-position result](seven.md), which includes computer-assisted steps.

Use the [normalized embedding criterion](middle.md), with $`q=r-1`$, $`t_j=1/(r-j)`$, $`H=1/\lambda=1/2+\delta`$ and $`T=\max\{t_1,\min(t_2,t_3-\delta)\}`$. We order the positions V of a nondecreasing supermodular function w with empty weight zero, total one and increments at most H. All the rates below are multiplied by $`\lambda`$ for the embedding.

For $`r=8`$ and $`\delta\le t_3-t_2`$ start with a pair Z with rates zero and set $`s=0`$. For $`r=9`$, the [seven-position argument](seven.md) already covers $`\delta\le t_3-t_2`$. For the rest take an initial triple Z with first point z and rates $`(0,s,0)`$ where $`s=t_3-T\le\delta`$. In both cases $`U=1/6=T+s`$. Use blocks B and Y with rates
```math
 B:(1/6+\delta-s,0,0),\qquad Y:(1/6,s,0).
```
These sum together with the initial rates to $`H-T`$. Write R for the final pair of Y. As before, it suffices to check intervals starting at a positive rate since increments increase with conditioning. Here are sufficient conditions.

1. All points outside Z have increment at most $`1/3`$ over Z. For a triple Z each of its other points has increment at most $`1/2`$ given z.
2. The points in Y have increments at most U given Z, allowing $`U+s`$ on the first. For a triple Z the points of R have increments at most T given z, and the first point of Y at most U given z.
3. The increments on Y given $`V\setminus Y`$ are at most $`1/3`$, allowing $`1/3+s`$ on the first. The increments on R given $`V\setminus R`$ are at most $`1/2`$.

For instance, the smallest cap on increments in B is $`H-s-(1/6+\delta-s)=1/3`$. For Y the two caps using starts in B are $`U+s`$ and U. The caps for starts at the second point of Z in the triple case are U and T. The caps from starts within Y follow from $`\delta\ge s`$.

## Starting on eight points

The [starting pair argument](middle.md) works also on eight points, with $`N=6`$ and total at most one. Thus all outside increments over the pair can be kept at most $`1/3`$, with at least three at most U. If exactly three are at most U their increments stay at most U given their entire complement.

Indeed the only step requiring attention is the intersection of two closures of admissible pairs when every such closure misses at most two points. An intersection of size at least five contains an admissible pair as before. If the intersection I has size four, the two closures are six-sets with disjoint missing pairs. Suppose I contains no admissible pair. Since I is closed, the [one-position fact](interval-select.md) after any one point x in I gives $`w(I)-w(x)>2/3`$. Consequently every pair outside I is admissible. The increments at points outside I are at most $`1-w(I)`$. At any point x of I, adding the rest of I afterwards costs above $`2/3`$.

In particular the two points of either six-set outside I are an admissible pair. Take a pair outside I crossing the two differences and consider its closure. Its intersection with each six-set has size at most four. Otherwise the intersection contains an admissible pair and must be the whole six-set, since closures have size at least six. This would make the new closure contain at least seven points and similarly the other six-set, which is impossible. Thus the new closure contains both missing pairs, because it has at least six points and overlaps each six-set in at most four. Its intersection with either six-set then contains an admissible pair, again impossible.

Every intersection therefore contains an admissible pair. A smallest closure lies in all the others. The rest of the [proof](middle.md) applies unchanged since $`1/3+(6-2)/6=1`$ and $`2/3+(6-4)/6=1`$.

For the pair case use this start. Let M count the points with increments at most U given Z. If $`M=3`$ keep all three for Y. If $`M=4`$, after fixing their complement the remaining weight is below $`1-2U=2/3`$, so leave three by the one-position fact at threshold $`1/3`$. With at least five, use the two-position fact on five, fixing their complement. In all cases choose the first of the triple by the one-position fact at $`1/2`$ after fixing its complement.

## The triple case

Here $`1/8\le T\le1/7`$. If a pair has weight above $`1/2`$, complete it to Z at threshold $`1/3`$ by the one-position fact, then order Z by that fact within Z at $`1/2`$. More than $`6-1/(2T)\ge2`$ outside points have increment at most T over Z. With exactly three such candidates the remaining weight after fixing their complement is below $`1/2-3T\lt1/3`$. With at least four, choose four and use the one-position fact at $`1/3`$ to leave three. The last pair meets its bound since less than $`1/2`$ remains after Z.

Suppose from now on that all pairs have weight at most $`1/2`$. First consider a point z having at most one neighbour of increment above T given z. Apply the starting pair argument on the other eight points after z. This gives Z. Among the M candidates of increment at most U given Z there may be one point a with increment above T given z. If used it must come first in Y.

With no such candidate use the pair-case argument. With $`M=3`$ the closure property ensures condition 3 since the remaining weight over their complement is below $`1-3U=1/2`$. With $`M=5`$ use the [distinguished candidate lemma](middle-tail.md) after fixing the complement, since at most $`1-U=5/6`$ remains. With $`M=6`$ use the five other candidates. We treat $`M=4`$ next.

### Exchanging the initial and final choices

Let E be the four candidates and $`F=V\setminus E`$. Write $`F=Z\cup\{h_1,h_2\}`$. Both h points have increment above U given Z. Draw arcs on E from x to y if $`w(y\mid F+x)>1/3`$. There is no directed path on three distinct points and no two disjoint arcs, because $`w(F)>2U`$.

If a has no outgoing arc we can use the other three for Y. Otherwise take an arc from a to p. If p has no outgoing arc, take the other three with a first. The final pair works since $`w(F+a+p)>2U+1/3`$. So we may assume a and p form a two-cycle. Neither of the other points i, j can have an outgoing arc. Each could be fixed with F to leave a triple starting with a. For such a choice the other remaining point besides p meets the final bound, since $`w(F+a+p)>2U+1/3`$. We are therefore done unless
```math
 w(p\mid F+a+i)>1/2,\qquad w(p\mid F+a+j)>1/2.
```
In particular $`w(V-p)\lt1/2`$. Since $`w(F+a)>2U+T=1/2-s`$, adjoining i and j together to $`F+a`$ costs below s. Each of i and j has even its full increment below s, by the two displayed bounds and the weight of $`F+a`$.

Try each of the h points as the first point of Y, with i and j last. Both h points have increment at most T over z since a is the only exception there. Each has increment below $`U+s`$ over Z by $`w(V-p)\lt1/2`$, since the other h point and a add above $`U+T`$ after it. Thus this works unless both have
```math
 w(h_\ell\mid V\setminus\{h_\ell,i,j\})>1/3+s .
```

Now use $`Z'=(z,i,j)`$ and $`Y'=(p,h_1,h_2)`$. The two other points formerly in Z and a form B. For any point of $`F-z`$ the increment over the new triple is below $`T+s=U`$ since adjoining i and j costs below s on subsets of $`F+a`$. For a this bound becomes $`U+s`$, still below $`1/3`$. For p use the two full increments of i and j, giving at most $`T+2s=U+s`$. These prove conditions 1 and 2.

Put $`L=V\setminus Y'`$, of weight above T since it contains z and a. For each h point its increment over L is below $`1/2-T-U\lt1/3`$ by adding the other h point afterwards within $`V-p`$. The increment at p over L is below $`1-T-U-(1/3+s)=1/3`$, by then adding both h points, the second with increment above $`1/3+s`$. Either h point has increment over $`L+p`$ below $`1-T-(1/3+s)=1/2`$ by adding the other afterwards. This proves condition 3.

## Growth from every point

It remains that every point has at least two neighbours with increments above T given that point. Use the [singleton growth argument](middle.md) at threshold T, taking a smallest closure C. Its size is from three through seven. Begin Z with a generating z and the first two additions. Then $`w(Z)>2T`$. For $`|C|=7`$ choose this beginning by the additional restricted growth inside C from the same argument. It gives u in $`C\setminus Z`$ with
```math
 w(u\mid z)\le U,\qquad w(u\mid Z)\le U+s.
```
Here $`(|C|-1)U=1`$ and $`2T+(q-4)(U+s)=1+(q-6)s`$ as required.

Suppose all outside increments over Z are at most $`1/3`$. Call a point outside Z low if its increment over Z is at most T. All points outside C are low.

* With two or three low points and $`|C|=7`$, take both points outside C for R. Choose as first point of Y the low point inside C if one exists, and u otherwise. The three other points of $`C\setminus Z`$ all cost above T over Z. Thus the increment at the first point of Y given its complement is below $`1-5T\le1/3+s`$. The last pair satisfies all remaining bounds by closedness.
* With three low points and $`|C|\le6`$, these three are the complement of C. Their increments over C are at most T, and $`w(C)>2T+3T\ge1/2`$ by counting the points in C outside Z.
* With exactly four low points, fix their complement. At most $`1-4T\le1/2`$ remains. Apply the one-position fact at $`1/3`$ to leave three. With five or more low points use the two-position fact on five. Apply the one-position fact on Y at $`1/2`$ after fixing its complement for the terminal pair.

Finally suppose there is an increment above $`1/3`$ over Z. Make that point the next addition, and continue growing C. Then
```math
 w(C)>1/3+(|C|-2)T,\qquad |C|\ge4.
```
We choose a six-set S and Y its complement.

* For $`|C|=4`$ enlarge it by two points using the two-position fact at U on the other five after fixing C. At most $`2/3-2T\le3U`$ remains initially.
* For $`|C|=5`$ similarly add one point by the one-position fact on four since $`2/3-3T\le2U`$.
* For $`|C|=6`$ take C.
* For $`|C|=7`$ let S be C without the last addition. Its weight is above $`1/3+4T\ge1-U`$. Use the removed point first in Y and the two points outside C last.

In all cases Y has increments at most U over S and the two points of R have increments at most T over z for any z chosen in $`S\cap C`$. The weight remaining after S is at most $`3U=1/2`$. Choose z in that intersection and complete Z inside S by the two-position fact at threshold $`1/3`$ on the other five. This gives all three conditions and finishes the proof.
