# The two transitions in intermediate uniformities

Here we prove the lower bound of the [interval theorem](interval.md) for $`11\le r\le15`$. We also prove it through the first transition in uniformity ten. For notation local to this proof divide weights and rates in [the general embedding criterion](interval-order.md) by $`\lambda=\log_n(n^r/e)`$. Write
```math
 q=r-1,\quad H=1/\lambda=1/2+\delta,\quad
 t_j=1/(r-j),\quad T=\max\{t_1,\min(t_2,t_3-\delta)\}.
```
The target is $`n^{1-\lambda T}`$ up to constants. Let w be any nondecreasing supermodular function of total one on the r positions V, zero on the empty set, with increments at most H. We give nonnegative rates of sum $`H-T`$ and order the points so for each interval the sum of its rates plus the increment at its endpoint given the prefix before the interval is at most H. This embeds one fixed tree of the stated order by the [sampling and pruning proof](embedding.md), with branching exponents equal to the rates here multiplied by $`\lambda`$.

## Blocks and bounds

Use the following initial block Z.

* For $`\delta\le t_3-t_2`$ take a pair, put $`s=0`$ and give both positions rate zero. Here $`T=t_2`$.
* Otherwise take a triple with rates $`(0,s,0)`$ where $`s=t_3-T\le\delta`$. Its first point is called z.

Write $`N=r-|Z|`$, so that $`8\le N\le13`$ in the claimed ranges. Put
```math
 U=1/N=T+s,\qquad P=U+1/6,\qquad D=U+1/3.
```
After Z take a block B of size b equal to three for $`N\le10`$ and four otherwise. Take a block X of size $`N-b-3`$ and then a triple Y. Give the first point of B rate $`1/6`$ and the first point of X rate $`1/6-U+\delta-s`$. Give their other points rate zero. In Y use rates $`(1/6,s,0)`$. The sum of the rates is $`H-T`$.

Here are sufficient conditions. Write R for the final pair of Y, and $`w(x\mid S)=w(S+x)-w(S)`$.

1. For a triple Z each other point of Z has increment at most $`1/2`$ given z. Every point outside Z has increment at most $`1/3`$ given Z.
2. Each x in X satisfies $`w(x\mid Z)\le P`$ and $`w(x\mid Z\cup B)\le D`$.
3. On Y the increments given Z are at most U, allowing $`U+s`$ for its first point. For a triple Z, the increments on R given z are at most T, and that on the first point of Y given z is at most U.
4. On Y the increments given $`Z\cup B`$ are at most P, allowing $`P+s`$ for its first point, and those given $`V\setminus Y`$ at most $`1/3`$. On R the increments given $`V\setminus R`$ are at most $`1/2`$.

Indeed for intervals containing a positive rate one can start the interval at its first such rate by supermodularity. For an endpoint in B the smallest cap on the increment is $`H-s-1/6\ge1/3`$. For X the smallest caps for starts before X and within X are P and $`D+s`$. For Y, starts in Z and B give condition 3. Starts at the first point of X, the first point of Y and its second point follow from condition 4 since $`\delta\ge s`$. Intervals of zero rates only use the original increment cap.

## A starting pair

On $`N+2`$ points with total at most one, $`N\ge7`$, there is a pair A such that all outside increments over A are at most $`1/3`$ and at least three are at most $`1/N`$.

Call a pair meeting the first bound admissible. Every five points contain a pair meeting this bound **within those five** by the [two-position fact](interval-select.md). In particular admissible pairs exist on the whole set. Starting with any admissible pair, repeatedly adjoin points whose increment over the current set exceeds $`1/N`$. The closure obtained is proper by the total weight bound. As increments only increase with conditioning, the result is the least closed superset and intersections of closed sets are closed.

Suppose all such closures miss at most two points. Any two intersect in at least $`N-2\ge5`$ points. The two-position fact inside the intersection gives a pair admissible globally, since the intersection is closed. Thus a smallest closure C is contained in all of them. Take a pair containing all points missing from C. It cannot be admissible, so there is a triple Q containing it of weight greater than $`1/3`$. No admissible pair in C can meet Q. Indeed start with Q and such a pair, replay its growth to C skipping points already present, and obtain all of V at cost above
```math
 1/3+(N-2)/N\ge1 .
```
Here the closure of any admissible pair in C is C by minimality.

If C misses just one point, the pair in $`Q\cap C`$ is therefore inadmissible. Its failure is witnessed inside C since C is closed. Starting with Q, adjoining that witness and then adjoining an admissible pair in C and replaying its growth would cost above $`2/3+(N-4)/N\ge1`$. If C misses two points, let y be its sole point in Q. No pair in C through y is admissible even within C, so the [one-position fact](interval-select.md) after fixing y gives $`w(C)-w(y)>2/3`$. Supermodularity now gives $`w(V)\ge w(Q)+w(C)-w(y)>1`$.

This proves the assertion, with the extra property that at least three points remain outside the closure. In particular, if exactly three increments over A are at most $`1/N`$, those three points still have increments at most $`1/N`$ given their entire complement.

In all applications of the block lemma below include its [eight-position extension](eight.md) when $`N=8`$. In the pair case of our construction take A as Z and apply the [block lemma](middle-tail.md) on the rest with $`t=U`$ and no distinguished point. Its hypotheses hold and it supplies conditions 2 through 4.

## Choosing a triple

Henceforth $`10\le q\le14`$, $`N=q-2`$, $`1/q\le T\le 1/(q-1)`$. All conditioning below uses the original w. First suppose some pair has weight above $`1/2`$. Complete that pair to Z so that every outside increment over Z is at most $`1/3`$, by the [one-position fact](interval-select.md) since less than $`1/2`$ remains. Use the same fact inside Z to choose z for condition 1. At least three outside points have increment at most T over Z, since more than $`N-q/2\ge3`$ do. As $`w(Z)>2T`$, we may use the [block lemma](middle-tail.md) with $`t=T`$ after fixing Z. The remaining total is at most $`1-2T\le NT`$. The chosen Y satisfies condition 3 in any order, and the lemma supplies the other bounds.

Assume now that every pair has weight at most $`1/2`$. If some z has at most one other point with increment above T given z, apply the starting pair assertion after fixing z. This completes Z, leaving at least three points with increment at most U over Z. Apply the block lemma after Z with $`t=U`$, distinguishing the possible one among these points with increment above T given z. If used it comes first in Y, as required by condition 3. For $`N=8`$ its increment given Z is above $`T\ge1/10`$, and the extra property of the starting pair applies when exactly three increments over Z are at most U. In every other use of the block lemma with a triple Z and $`N=8`$, its threshold t is $`T\le1/9`$ and there is no distinguished point.

### Growth from a singleton

We are left with the case that every z has at least two points of increment above T given z. Start from each z and adjoin points of increment above T over the current set until closed. Every closure is proper since $`qT\ge1`$. Each has at least three points. Choose a smallest closure C. Start Z with a generating z and the first two additions. Thus $`w(Z)>2T`$. If C misses at least three points there are at least three points of increment at most T over Z.

Otherwise the closures intersect pairwise, so C is contained in every closure. It misses exactly two points since starting with a unique missing point would give all of V. Any point of C generates C. We may choose z and the first two additions so there is a further point u of C with
```math
 w(u\mid z)\le U,\qquad w(u\mid Z)\le U+s .
```
Indeed use the same growth restricted to C at threshold U. The closures there are proper since $`(|C|-1)U=1`$. If one has at least three points take its first three and any point outside that closure in C. Otherwise for any z in C at most one point there has increment above U given z. Take it first if it exists, then complete the two additions at threshold T. If all remaining points of C failed the second bound we would have
```math
 1\ge w(C)>2T+(q-4)(U+s)=1+(q-6)s .
```

If condition 1 holds, and at least three points outside Z have increments at most T over it, again apply the block lemma at $`t=T`$. If only two do, use them for R and the extra u for the first point of Y. Here the residual weight
```math
 w(Z\cup A)-w(Z)-T|A\setminus R|
```
on the other N points has total at most $`2T`$ and is nondecreasing. Include in B every point with increment above P over Z. At most one exists since each costs above $`1/6`$ in this residual weight, and none is in Y since $`U+s\lt P`$. Fill B arbitrarily outside Y. All increments given $`Z\cup B`$ are at most $`3T`$, sufficient for X. More precisely the remaining weight after fixing $`V\setminus Y`$ is at most $`1-(N-1)T\le3/q\le\min\{P+s,1/3\}`$. For $`q=10`$ use $`s\ge1/8-1/9`$. On R the increments given $`Z\cup B`$ are at most T since R consists of the two points outside the closed set C. Thus condition 4 holds by supermodularity.

It remains to handle a failure of condition 1. Since the pair weights are at most $`1/2`$, this produces a four-set Q containing Z with
```math
 w(Q)>1/3+2T.
```
We now choose Z anew in the [heavy four-set case](middle-heavy.md).
