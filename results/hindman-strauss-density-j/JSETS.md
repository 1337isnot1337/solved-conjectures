# A J-set with no image of a first entries matrix

OpenAI Codex and Cinna Davis, 27 December 2026

We answer the J-set part of [Hindman and Strauss, Question 5.7](http://www.nhindman.us/research/largeiprpost.pdf#page=16). We use condition (h) of their Theorem 5.6 as the point of comparison. The matrix below satisfies (h). For one J-set in the positive integers the entire preimage is empty. Thus neither the existence condition nor the preservation condition for J-sets follows from (h).

Write $`\mathbb N=\{1,2,\ldots\}`$. As in [Definition 2.1(4)](http://www.nhindman.us/research/largeiprpost.pdf#page=4), a **J-set** $`C\subseteq\mathbb N`$ is one for which every finite list of functions $`f_1,\ldots,f_m:\mathbb N\to\mathbb N`$ admits an $`a\in\mathbb N`$ and a finite nonempty $`H\subset\mathbb N`$ with
```math
 a+\sum_{t\in H} f_i(t)\in C\qquad (1\le i\le m).
\tag{1}
```

## The matrix

Use four positive integer variables $`x,y,z,w`$ and write
```math
 a=x,\qquad b=2a+y,\qquad c=2b+z,\qquad d=c+b-a.
```
Let $`A`$ have the twelve rows
```math
 t+jw\qquad (t\in\{a,b,c,d\},\ j=0,1,2).
\tag{2}
```
The integer input $`(1,-1,-1,0)`$ gives all ones. In column order $`z,y,x,w`$ every row has first nonzero entry one. This gives image partition regularity by [Hindman, Leader and Strauss, Theorem 2.2(c)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v22i2p29/pdf/#page=6), using the first entries matrix itself. Thus (h) holds.

We construct $`C`$ in short blocks separated by large gaps. Every progression of three terms in $`C`$ must stay in one block. Its step $`w`$ will bound the size of that block in terms of the exponent of two in $`w`$. This lets the last block of a proposed image recognize and exclude the difference $`b-a`$ between two earlier blocks.

## Differences between blocks of bounded size

We use Hindman’s finite unions theorem, in the form of [Baumgartner, Theorem 2](https://people.dm.unipi.it/dinasso/ULTRABIBLIO/Baumgartner%20-%20A%20short%20proof%20of%20Hindman%27s%20Theorem%20%281974%29.pdf#page=1). For a finite coloring of the nonempty finite subsets of $`\mathbb N`$, there are successive finite nonempty sets $`H_1,H_2,\ldots`$ with $`\max H_i<\min H_{i+1}`$ such that every finite nonempty union of them has the same color. From an infinite disjoint collection one obtains successive sets by thinning, because only finitely many members can intersect any given initial segment.

Consider any sequence of nonempty finite blocks
```math
 C_i=T_i+P_i,\qquad 0=\min P_i,\qquad
 T_i>10(1+\max P_i+\max C_{i-1}),
\tag{3}
```
where $`\max C_0=0`$. For $`h\ge1`$ put
```math
 E_h=\{v-u:u\in C_i,\ v\in C_j,\ i\lt j,\ |C_i|,|C_j|\le h\}.
```

**Lemma.** No $`E_h`$ contains a translate of all nonempty finite sums of an infinite sequence of positive integers.

*Proof.* Suppose all the numbers $`c_0+\sum_{i\in I}t_i`$ for finite nonempty $`I`$ lie in $`E_h`$, with $`c_0`$ fixed and $`t_i>0`$. Choose a witnessing difference for each one. Color $`I`$ by the positions of the upper and lower points in their respective increasingly ordered blocks, giving at most $`h^2`$ colors. By the finite unions theorem, replacing the sequence by successive disjoint block sums gives two fixed positions for all witnesses.

All differences with upper point in $`C_j`$ lie in $`(0.9T_j,1.1T_j)`$. By (3) these intervals are separated by factors greater than two. For a fixed positive finite sum $`s`$ and a sufficiently large disjoint finite sum $`t`$, the two numbers
```math
 c_0+t,\qquad c_0+t+s
```
therefore have the same upper block. The upper point is the same since its position is fixed. Their lower points, of a fixed position in their blocks, differ by $`s`$. For this position there are only finitely many pairs at distance $`s`$, because there is at most one point per block and the gaps between blocks tend to infinity. Hence the lower point witnessing $`c_0+t`$ is bounded above by a constant depending only on $`s`$.

Take a second finite sum $`s'`$ larger than this bound and disjoint from the first, then a sufficiently large $`t`$ disjoint from both. The comparison with $`c_0+t+s'`$ forces that very same lower point to exceed $`s'`$. This is impossible. $`\square`$

## The construction

For a finite set $`P`$ let $`\partial P=\{v-u:u,v\in P,\ v>u\}`$. Write $`\nu(r)`$ for the exponent of two in a positive integer $`r`$.

Enumerate the nonempty finite subsets $`P`$ of the nonnegative integers with minimum zero, each infinitely often. At stage $`i`$ test the current $`P`$ as follows.

1. Each $`r\in\partial P`$ must be divisible by $`2^{|P|}`$.
2. For every $`r,s\in\partial P`$, the number $`s`$ must be absent from $`E_{\nu(r)}`$ computed using just the earlier blocks. The test includes $`r=s`$.

Set $`P_i=P`$ if both tests hold, and $`P_i=\{0\}`$ otherwise. Choose any integer $`T_i`$ as in (3). Set $`C=\bigcup_i C_i`$ and let $`E_h`$ now use the whole sequence. Both tests hold for each placed block with respect to its past. In the other direction, any normalized $`P`$ satisfying both tests for the final $`E_h`$ occurs at arbitrarily late stages, since the earlier difference sets are smaller.

## Why the union is a J-set

Take functions as in (1). First pass to successive disjoint blocks of indices on which the sums of each of the $`m`$ functions are divisible by $`2^m`$. Such blocks can be chosen past any position by taking equal partial sums modulo $`2^m`$ of the vector of values. Write $`g_i(j)`$ for the resulting block sums.

For any finite nonempty $`H`$ form the set $`P(H)`$ of the $`m`$ numbers $`\sum_{j\in H}g_i(j)`$ with their common minimum subtracted. Its cardinality is at most $`m`$. Thus the first test always holds. If it also passes the second test for the final sequence, we get (1). Take a copy with $`T_i`$ greater than the subtracted minimum. The required translation is their positive difference. Use the union of the original index blocks in $`H`$.

Suppose instead every $`H`$ fails the second test for the final sequence. Color $`H`$ by two ordered pairs of indices from the list witnessing this failure. Thus their differences of sums are positive $`r(H)`$ and $`s(H)`$ with $`s(H)\in E_{\nu(r(H))}`$. By the finite unions theorem take successive nonempty finite sets on all of whose unions the two pairs are fixed. Write $`r_i,s_i`$ for their positive differences. Because the index pairs are fixed the differences add. Hence for every finite nonempty $`I`$,
```math
 \sum_{i\in I}s_i\in E_{\nu(\sum_{i\in I}r_i)} .
```

Put $`h=\nu(r_1)`$. Group the indices after the first into successive nonempty finite groups on each of which the sum of the $`r_i`$ is divisible by $`2^{h+1}`$, again using partial sums modulo this integer. Adding any finite selection of groups to the first index keeps the exponent exactly $`h`$. Thus $`E_h`$ contains $`s_1`$ plus every nonempty finite sum of the corresponding group sums of the $`s_i`$, contradicting the lemma. This proves the J-set property.

## Why no image fits

Suppose all twelve numbers in (2) belong to $`C`$. In each of the four three-term progressions the last two terms have ratio less than two and must lie in a single block by (3). Their difference is then less than $`T_i/10`$ in that block, so the first term is greater than $`0.9T_i`$ and must lie in the same block. The first test implies that each block involved has size at most $`h=\nu(w)`$.

Since $`b>2a`$ and $`c>2b`$, the terms $`a,b,c`$ occur in three strictly increasing blocks. But $`c\lt d<2c`$, so $`c,d`$ lie in the same block. This block contains the two positive differences $`w`$ and $`d-c=b-a`$. The latter lies in $`E_h`$ from the two earlier blocks. This contradicts the second test with $`r=w`$ and $`s=b-a`$. Thus $`S_A(C)=\varnothing`$. $`\square`$
