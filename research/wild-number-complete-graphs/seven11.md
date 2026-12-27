# Eleven vertices contain seven with at most seven collisions

**Lemma for [#155](https://github.com/1337isnot1337/solved-conjectures/issues/155).** In every one-factorization of $`K_{16}`$, any eleven vertices contain seven meeting at least fourteen colours. More precisely, the seven vertices can be chosen with **at most seven unordered pairs of edges of equal colour**, counting three such pairs when three edges have a common colour.

For any vertex set $`S`$ let $`t_c(S)`$ be the number of its edges in colour $`c`$, and let
```math
W(S)=\sum_{c=1}^{15}\binom{t_c(S)}2.
```
We call the pairs counted by this sum collisions. Each has four distinct endpoints. Thus
```math
\sum_{T\subseteq S,\ |T|=k} W(T)
=\binom{|S|-4}{k-4}W(S)\qquad(4\le k\le |S|).
```
This argument improves the weight bound used for the [rainbow five-set threshold](rainbow11.md).

## Reduction to two colour frequencies

Suppose all seven-subsets of an eleven-set $`O`$ have weight at least eight. Each eight-set $`A\subset O`$ has $`4W(A)\ge8\cdot8`$. We claim each nine-set $`Y\subset O`$ has weight at least thirty. If $`W(Y)\le29`$ then
```math
\sum_{B\subset Y,\ |B|=7} (W(B)-8)
=10W(Y)-36\cdot8\le2.
```
All summands are nonnegative. For each eight-set $`A\subset Y`$ the corresponding sum is $`4W(A)-64`$, a multiple of four. It must vanish. This gives $`5W(Y)=9\cdot16`$, impossible.

Consequently each ten-set $`X\subset O`$ satisfies $`6W(X)\ge10\cdot30`$. In particular, $`7W(O)\ge11\cdot50`$ and $`W(O)\ge79`$. Every perfect matching has three, four or five edges inside $`O`$ because at most five of its eight edges touch the exterior. If $`c`$ colours occur five times on $`O`$, the other frequencies are determined by the fifteen colours and 55 edges.

| Number of edges in $`O`$ | Three | Four | Five |
| --- | ---: | ---: | ---: |
| Number of colours | $`5+c`$ | $`10-2c`$ | $`c`$ |

Hence $`W(O)=75+c`$, so $`c=4`$ or $`5`$. In the former case the four colours used five times and the two used four times miss at most $`4\cdot1+2\cdot3=10`$ vertices between them. Some vertex meets all six colours. Deleting it loses $`4\cdot4+2\cdot3+4\cdot2=30`$ collisions, leaving weight 49, impossible.

We therefore have $`W(O)=80`$, with five colours occurring five times each and ten colours occurring three times each. Call these the frequent and infrequent colours respectively.

## Pair incidences

For $`x\in O`$ let $`p_x`$ count frequent colours missing at $`x`$, and $`S_x`$ be the set of infrequent colours incident with $`x`$, all within $`O`$. We have
```math
\sum_{x\in O}p_x=5,\qquad |S_x|=5+p_x.
```
Exactly $`4(5-p_x)+2(5+p_x)=30-2p_x`$ collisions contain $`x`$. Write $`F=\{x:p_x=0\}`$ and $`U=O\setminus F`$. At least six vertices are in $`F`$.

For $`x\in F`$ the ten-set $`O\setminus\{x\}`$ has weight fifty, so each of its nine-subsets has weight thirty. For $`y\in O\setminus\{x\}`$, inclusion-exclusion gives $`10-2p_y`$ collisions containing both $`x`$ and $`y`$. Each colour incident with both vertices contributes one, except the colour of $`xy`$, which contributes its frequency minus one. The common colours consist of $`5-p_y`$ frequent colours and $`S_x\cap S_y`$. Hence
```math
|S_x\cap S_y|=
\begin{cases}
4-p_y & \text{if }xy\text{ has an infrequent colour},
\\ 2-p_y & \text{if }xy\text{ has a frequent colour}.
\end{cases}
```

Since there are ten infrequent colours, this intersection has size at least $`p_y`$. If $`p_y\ge2`$ then $`p_y=2`$ and the minimum intersection is attained for every $`x\in F`$. So every infrequent colour outside $`S_y`$ occurs at every vertex of $`F`$. But then $`|F|\ge7`$, while an infrequent colour covers only six vertices. This proves $`p_y=1`$ for each $`y\in U`$, and $`|F|=6,\ |U|=5`$.

## Separating the two sets

Call $`x\in F`$ active if some $`x'\in F`$ is joined to it in an infrequent colour. We claim each active vertex has a private infrequent colour, one incident with no other vertex of $`F`$. Indeed $`S_x,S_{x'}`$ are five-sets with four common elements. Since $`x`$ meets all five frequent colours and at most four can lead to other vertices of $`F`$, some $`z\in U`$ is joined to $`x`$ in a frequent colour. Thus $`S_z`$ meets $`S_x`$ in one element. Its intersection with $`S_{x'}`$ has size one or three, differing by at most one from the first size. So both intersections have size one.

The four infrequent colours outside $`S_z`$ belong to both sets, and therefore form exactly the common four-set $`S_x\cap S_{x'}`$. For any $`w\in F\setminus\{x,x'\}`$ the set $`S_w`$ meets $`S_z`$ in an odd number and so meets its complement in an even number. It meets $`S_x`$ in an even number as well. Hence the single element of $`S_x\setminus S_{x'}`$ is private to $`x`$.

Some pair of $`F`$ has a frequent colour. Otherwise all six vertices of $`F`$ meet each vertex of $`U`$ in frequent colours, impossible since each vertex of $`U`$ meets only four such colours. The two sets $`S_x`$ for this pair have union of size eight, leaving at most two private colours for vertices outside the pair. Thus at least two vertices are inactive. Apply the same argument to this inactive pair to get at most two active vertices in total. Three inactive vertices now have sets with union of size at least $`3\cdot5-3\cdot2=9`$, leaving at most one active vertex. Activity requires two, so there are none.

All pairs within $`F`$ therefore have frequent colours. These use all five frequent colours at each vertex of $`F`$, so all edges between $`F`$ and $`U`$ have infrequent colours. They account for all $`6\cdot5=30`$ such edges in $`O`$. Consequently all edges within $`U`$ have frequent colours, each of the five occurring twice.

## A triangle contradiction

Fix three vertices $`T\subset F`$. Count collisions whose endpoints consist of two vertices of $`T`$ and two of $`U`$. Each of the three pairs in $`T`$ gives four such collisions. Two use the two edges of $`U`$ in the colour of that pair. The other two use the two infrequent colours common to its endpoints. Their mates are distinct vertices of $`U`$. Thus there are twelve collisions of this type.

Removing any $`y\in U`$ leaves four vertices of $`U`$ with exactly one internal collision. Indeed the deletion removes one edge of each of four frequent colours. Within $`T`$ there is no collision. All remaining collisions in $`T\cup(U\setminus\{y\})`$ are of the type counted above. Its weight is at least eight, so removing $`y`$ destroys at most five of the twelve. The losses over all five choices of $`y`$ sum to 24, as each collision uses two vertices of $`U`$. Thus every loss is four or five.

Now fix $`y\in U`$. Give each pair in $`F`$ the number of its four collisions lost on removing $`y`$. Every triangle has sum four or five. Colour pairs red when this number is at most one and blue otherwise. A red triangle would have sum at most three, and a blue triangle at least six. Yet every two-colouring of $`K_6`$ has a monochromatic triangle. From one vertex take three neighbours joined to it in one colour. Either a pair among them has that colour or all three pairs have the other colour.

This contradiction proves the lemma. In particular, since seven vertices have 21 edges and each repeated occurrence costs at least one collision, the seven vertices obtained meet at least fourteen colours.

The [Lean proof](WildElevenBound.lean) colours the pairs by the number of mixed collisions that remain after the deletion. Each pair starts with four, so this interchanges the two colours in the argument above.

## Sharpness of the collision bound

Ten vertices need not contain seven with weight at most seven. For the [explicit one-factorization](rainbow11.md#why-ten-vertices-do-not-suffice), take $`0,\ldots,9`$. Counting unordered pairs of same-colour edges within each of the 120 seven-sets gives the following distribution.

| Weight | 8 | 9 | 10 | 11 |
| --- | ---: | ---: | ---: | ---: |
| Seven-sets | 8 | 28 | 80 | 4 |

The [Lean enumeration](WildSixTen.lean) checks the complete distribution using the [earlier matching table](WildFourTen.lean). See [the replay](six.md#verification-and-scope). This example concerns the collision bound. Some seven-sets here do meet fourteen colours.
