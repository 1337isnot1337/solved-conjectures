# Two choices of radii on a pair of chains

For the [one-stability problem of De Lellis, Glaudo, Massaccesi and Vittone](https://arxiv.org/pdf/2404.17536v2#page=4), the radial test for a packing with positive radii at most one is

```math
 c\sum r_i>\frac12+\max_i(|x_i|+r_i).
\tag{1}
```

Here $`c=2\sigma`$ and distances are from a distinguished origin $`O`$. We use disjoint open balls. This note reduces the radius and cycle length in the [earlier induced cycle argument](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/hole.md) from 346 and 839 to $`49/2`$ and 61.

**Two chains.** Let $`c\ge1287/1000`$. Consider two finite chains, each starting within distance one of $`O`$, proceeding by steps at most one, and reaching distance at least $`47/2`$ from $`O`$. Assume the distance between points of different chains is always at least $`9/7`$. Then the union of the chains and $`\{O\}`$ admits a packing satisfying (1). This holds in any metric space.

The idea is to construct two packings separately along each chain, using the same order of centres but different upper bounds on the radii. One packing can gain length when the other has a gap. Across the two chains we use opposite choices of the upper bound.

## One chain

List the different distances from the origin attained by points of the chain, in increasing order. Keep one centre at each distance. The first distance is at most one and consecutive distances differ by at most one, since a chain crossing a gap would need a step at least as large as the gap.

Start both packings with a unit ball at $`O`$. Denote the caps on all further radii by

```math
 r=\tfrac12,\qquad R=\tfrac{11}{14},\qquad d=R-r=\tfrac27 .
```

The current reaches $`p,q`$ are the largest distance to a centre plus the radius there in the respective packings. Initially $`p=q=1`$. At distance $`x`$ set

```math
 u=(x-p)_+,\quad v=(x-q)_+,\quad b=\min(u,r),\quad B=\min(v,R).
```

Insert a ball of radius $`b`$ in the first packing and one of radius $`B`$ in the second, always omitting zero radii. Each insertion is disjoint from earlier balls by the reverse triangle inequality. The new reaches are $`p+u+b,q+v+B`$. In particular both cover the processed distances in the sense of being at least their maximum, so $`0\le u,v\le1`$.

At every step $`|p-q|\le d`$. Indeed for the update with cap $`s`$ and old reach $`y`$, the new reach equals

```math
 \max(y,\min(2x-y,x+s)).
```

The max and min are nonexpansive in the sup norm and the two caps differ by $`d`$. This proves the invariant by induction. In particular $`|u-v|\le d`$.

We claim

```math
 b+B\ \ge\ \tfrac12(u+b)+\tfrac3{10}(v+B).
\tag{2}
```

Equivalently $`(7B-3v)/10\ge (u-r)_+/2`$. If $`v\ge R`$, the left side is at least $`(7R-3)/10=1/4`$, which suffices. Otherwise it is $`2v/5`$. When $`u>r`$ use $`v\ge u-d`$ and $`2(u-d)/5\ge(u-r)/2`$ for $`u\le1`$. This proves (2).

Write $`H=(5p+3q)/8`$. After every prefix of the list, the two sums of radii **excluding the unit balls** add to at least $`4(H-1)/5`$ by (2). The numbers $`H`$ start at one, finish at or above $`47/2`$ and increase in steps of at most

```math
 1+(5r+3R)/8=45/28 .
```

## Matching the reaches

Choose one prefix from each chain. On the chain with smaller final $`H`$, use the whole list. On the other take the closest $`H`$ to that final value. The resulting $`H_1,H_2`$ differ by at most $`45/56`$. Thus $`h=(H_1+H_2)/2\ge47/2-45/112>23`$.

Combine the two prefixes in two ways, taking the first cap on one and the second on the other, with a single unit ball at $`O`$. This preserves disjointness since $`r+R=9/7`$. Averaged over the two choices, the sum of radii is at least $`1+4(h-1)/5`$. The average reach is

```math
 \tfrac12\big(\max(p_1,q_2)+\max(q_1,p_2)\big)\le h+7/16 .
```

In fact write $`D_i=q_i-p_i`$, so $`p_i=H_i-3D_i/8`$ and $`q_i=H_i+5D_i/8`$. If both maxima come from the same chain, the average is at most $`h+45/112+d/8=h+7/16`$. Otherwise it is at most $`h+5d/8`$, which is smaller.

Now

```math
 \frac{1287}{1000}\left(1+\frac45(h-1)\right)>h+\frac{15}{16},
```

since the slope on the left exceeds one and the inequality already holds at 23. The average satisfies the strict test, so one choice satisfies (1).

## Induced cycles

Suppose $`P`$ contains $`O`$ in a proper metric space, and each point of $`P`$ within distance $`47/2`$ of $`O`$ has two witnesses in $`P`$ within one of it and at distance at least $`c`$ from each other. If (1) never holds, the graph on $`P\cap\overline B(O,49/2)`$ with edges at distances at most $`9/7`$ has an induced cycle of length from 4 to 61.

Indeed, if this graph is chordal, the [clique separator argument](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/hole.md#separating-the-two-witnesses-of-the-origin), with $`L=49/2`$, gives two unit-step chains as above from the witnesses of $`O`$. This is impossible. From an induced cycle on $`n`$ vertices choose $`\lfloor n/2\rfloor`$ pairwise nonconsecutive vertices and put radius $`9/14`$ at each. There are at most 30 of them since

```math
 31\cdot\frac{1287}{1000}\cdot\frac9{14}>\frac{49}2+\frac9{14}+\frac12 .
```

The argument covers all $`c`$ strictly above the [trapezoid threshold](https://github.com/1337isnot1337/solved-conjectures/blob/ee087081acae4ad3429cb77fa8ae3b5c6463552c/research/besicovitch-half/cycle.md). It still allows longer than unit steps on the cycle, which need not contain the origin.
