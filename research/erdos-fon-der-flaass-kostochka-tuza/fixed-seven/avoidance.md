# A six-sevenths bound for seven sets

OpenAI Codex and Cinna Davis, 27 December 2026. Research for <https://github.com/1337isnot1337/solved-conjectures/issues/786>.

**Theorem.** Let $`\mathcal H`$ be a family of $`k`$-element sets in which every seven members can be hit by two points. Then

```math
 \tau(\mathcal H)\le 6k/7+6 .
```

The leading constant in part (i) of <https://www.erdosproblems.com/644> is conjectured to be $`3/4`$. Theorem 2 of Fon-Der-Flaass, Kostochka and Woodall, <https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=5>, gives $`\lceil7k/8\rceil`$. Our first arrangement of four requests uses their Lemma 1. The second arrangement and the feedback of pair restrictions appeared in our [earlier bound](https://github.com/1337isnot1337/solved-conjectures/blob/f09262a3e477f75b38c26f5402e87cda431bb814/research/erdos-fon-der-flaass-kostochka-tuza/fixed-seven/avoidance.md). Here we use that feedback to rule out the whole interval from two to three in units where a member has size seven. A fourth member chosen by controlling its overlap with one set then works even if it meets a double region of the first three.

## Requests and units

Suppose the bound fails. There are at least seven members. Thus even up to seven choices with repetitions can be hit by two points. Replace each point by a half-open interval of length $`7/k`$, using disjoint intervals, and each set by the union of its intervals. Write $`|S|`$ for length and $`AB`$ for intersection. Each member has size seven. A request for a region of size at most six selects a member avoiding that region. In fact, for the requests below one needs to avoid at most $`6k/7+6`$ original points.

To see the rounding convention, concatenate the point intervals of a region in any order when partitioning it into pieces of prescribed lengths. A partition into $`n`$ parts cuts at most $`n-1`$ point intervals. A request uses at most six cuts, as recorded below. Request avoidance of every point whose interval it touches. Membership regions defined by the selected members are again unions of whole intervals. Empty parts are allowed. A hitting pair for the original members would also hit the unions.

A triple $`A,B,C`$ is **good** if $`ABC=\varnothing`$. Set

```math
 X=AB,\quad Y=AC,\quad Z=BC,\qquad
 u=|X|,\quad v=|Y|,\quad w=|Z|,\quad P=u+v+w .
```

Write $`A_0,B_0,C_0`$ for the three single regions, of sizes

```math
 a=7-u-v,\qquad b=7-u-w,\qquad c=7-v-w .
```

A pair hitting the triple has one point in a double region and the other in the opposite set, for example in $`X`$ and $`C`$. We will put each possible pair together in some request. The response to that request misses the pair.

## Four requests

**First arrangement.** A good triple is impossible when $`u\le3`$, $`v,w\le5/2`$ and $`v+w\le4`$.

Put $`X`$ in requests 1, 2, 3, put $`Y`$ in 1, 4 and $`Z`$ in 2, 4. Distribute $`A_0`$ over 2, 4, $`B_0`$ over 1, 4 and $`C_0`$ over 1, 2, 3. This covers all pairs. The spare capacities after placing the double regions are

```math
 6-u-v,\quad6-u-w,\quad6-u,\quad6-v-w .
```

The capacities for $`A_0`$ suffice since $`2w\le5`$, and likewise for $`B_0`$. Their joint capacity suffices since $`v+w\le4`$. Place as much as possible of these two regions in 4, sending the rest to 2 and 1 respectively. The initial capacity in 1, 2, 3 is at least $`c`$ since $`3u\le11`$. The total required size is $`21+u\le24`$. Hence $`C_0`$ fits using what remains in 1, 2, 3. This uses at most four cuts.

**Second arrangement.** A good triple is impossible when the three sizes $`u_1=u,u_2=v,u_3=w`$ are at most three and

```math
 \sum_{i=1}^3(2u_i-5)_+\le P-6,\qquad t_+=\max(t,0).
 \tag{1}
```

Choose $`(2u_i-5)_+\le p_i\le u_i`$ of sum $`P-6`$. Of double region $`i`$ put a piece of size $`p_i`$ into requests 1, 2, 3 and the rest into requests 0 and $`i`$. Its opposite single region goes into request $`i`$. This covers every pair across distinct double regions and each double region with its opposite single region. Request 0 costs six and request $`i`$ costs

```math
 u_i+(7-P+u_i)+\sum_{j\ne i}p_j=1+2u_i-p_i\le6 .
```

This uses at most three cuts.

We will use the following consequences, with the sizes in any order and all at most three.

* If at least two are at most $`5/2`$, take the largest as $`u`$. When $`v+w\le4`$ use the first arrangement. Otherwise $`P>6`$ and $`v+w>4\ge u+1`$, giving (1).
* If $`u,v>5/2`$ and $`w\le5/2`$, (1) holds when $`u+v-w\le4`$.
* If all exceed $`5/2`$, (1) holds since $`P\le9`$.

## After a fourth member

We first record what remains when a fourth member $`D`$ avoids $`Y,Z`$. Put

```math
 h=|DX|,\quad r=|DC_0|=|CD|,\quad
 x=|DA_0|,\quad y=|DB_0|,\qquad d=x+h=|AD|,\quad e=y+h=|BD|.
```

Thus $`d+e+r\le7+h`$. Both $`A,C,D`$ and $`B,C,D`$ are good. Any pair surviving the first four members lies across at least one of

```math
 (X,DC_0),\qquad(Y,DB_0),\qquad(Z,DA_0),\qquad(DX,C).
 \tag{2}
```

Indeed if the point in the double region belongs to $`D`$, it lies in $`DX`$. Otherwise its partner must belong to $`D`$. We have three requests left. Whenever $`h>0`$ we must include $`DX`$ with every part of $`C`$ at least once.

## An interval of impossible intersections

For any pair meeting in length $`s\le6`$, request their intersection and $`(6-s)/2`$ from each difference. The response completes a good triple, with both new sizes at most $`(8-s)/2`$. This uses at most two cuts.

If $`2\le s\le5/2`$, both sizes are at most three. If either is at most $`5/2`$, the first consequence above applies. Otherwise their sum minus $`s`$ is at most $`8-2s\le4`$ and the second applies. Thus the interval $`[2,5/2]`$ is impossible for **any** pair.

Suppose now that $`5/2<s\le3`$. Take the same balanced request and write $`u=s`$, $`v\ge w`$ for the two new sizes. By the three consequences and the gap just proved we must have

```math
 v>5/2,\qquad 2v+u\le8,\qquad w<u+v-4\le u/2\le3/2 .
 \tag{3}
```

Request $`Y,Z`$ and enough of $`C_0`$ to bring the amount requested in $`C`$ to $`L=\max(v+w,1+u)`$. Spend the remaining $`6-L`$ in $`X`$. Indeed $`v+w<u+2v-4\le4`$, so $`1+u\le L\le4`$ and $`6-L\le u`$. There are at most two cuts. For the response $`D`$ we have

```math
 u+r\le6,\qquad h\le u-2,\qquad
 d\le 7-u-v+h\le5-v<5/2 .
```

Thus $`d<2`$ by the gap. The good triple $`A,C,D`$ has sizes $`v,d,r`$. If $`r\le5/2`$ the first consequence rules it out, so $`r>5/2`$.

Put $`X,DC_0`$ into the first of the last three requests. If $`v+e\le6`$, use $`Y,BD`$ in the second and $`Z,AD`$ in the third. The latter costs $`w+d<7/2`$. Otherwise put $`Y,DX`$ into both the second and third, add $`Z,DA_0`$ to one and distribute $`DB_0`$ between them. This fits by

```math
 \begin{aligned}
 v+w+d &< u+2v-2\le6,\\
 2v+e+w+d &\le2v+w+7+h-r< 8+3/2+5/2=12 .
 \end{aligned}
```

In both arrangements $`DX`$ is in all three requests. If $`h>0`$, distribute the rest of $`C_0`$ across their spare capacities. In the more expensive arrangement the total including this addition is

```math
 u+c+2v+e+w+d=7+u+v+e+d
 \le14+u+v+h-r<19/2+2u+v\le18 ,
```

using $`2u+v\le17/2`$ by (3). These partitions use at most three cuts and cover (2). We have proved that **no pair meets in length in $`[2,3]`$**.

## The first three members

If a pair meets in length in $`(3,7/2]`$, take a pair with the **smallest** such length $`u`$. Apply the balanced request. Both new sizes are at most $`(8-u)/2<5/2`$, hence less than two. In this case any intersection smaller than $`u`$ has size less than two.

Otherwise let $`m`$ be the maximum intersection size at most $`7/2`$ between two members. This exists since the sizes are discrete and requesting six from a member gives an intersection of size at most one. We have $`m<2`$. Apply the balanced request to a pair meeting in length $`m`$. The three sizes cannot all be at most $`m`$ by the first consequence, so some new size $`u`$ exceeds $`7/2`$. Since $`u\le(8-m)/2`$, we have $`m<1`$. At most one new size exceeds $`7/2`$ since the two new intersections are disjoint inside one member. Thus the other two sizes are at most $`m`$.

After relabeling, assume $`v\ge w`$. We have two possibilities.

1. $`3<u\le7/2`$ and $`v,w<2`$.
2. $`7/2<u\le4-m/2`$ and $`v,w\le m<1`$.

## The last four requests

**First possibility with $`P>6`$.** Choose $`0<\epsilon<\min(1/2,u-3,2-v)`$. Request $`L=\max(v+w,7-u+\epsilon)`$ from $`C`$, including $`Y,Z`$, and $`6-L`$ from $`X`$. This fits since $`7-u<L\le4`$ and uses at most two cuts. Now $`r\le7-L<u`$, hence $`r<2`$ by the minimality of $`u`$. Also $`h\le\max(P-6,1+\epsilon)\le3/2`$. Thus

```math
 v+e\le v+7-u-w+h=7-P+2v+h<6,
 \qquad
 w+d\le7-P+2w+h<6 .
```

Indeed if $`h\le P-6`$ use $`v<2`$, and otherwise use $`P>6`$ and $`\epsilon<2-v`$.

Use $`X,DC_0`$ in one request, $`Y,BD`$ in another and $`Z,AD`$ in the last. All fit since also $`u+r<6`$. If $`h>0`$, distribute the rest of $`C_0`$ over the three requests, which all contain $`DX`$. This uses at most two cuts and fits since the total including that addition is

```math
 u+c+v+e+w+d=7+u+e+d\le21-P+2h<18 .
```

**First possibility with $`P\le6`$.** Request $`X,Y,Z`$ and fill to six from $`C_0`$, using at most one cut. We have $`h=0`$ and $`r\le1+u`$. Write $`U=u+r,V=v+y,W=w+x`$. Both $`V,W`$ are at most $`7-u+v<6`$. If $`U\le6`$, use one request per task in (2). If $`V+W\le6`$, use one request for those two tasks and put $`X`$ into each remaining request, splitting $`DC_0`$ between them since $`2u+r\le3u+1\le23/2`$.

Otherwise put $`q=V+W-6`$. Since $`U>6`$ and $`U+V+W\le P+7\le13`$, we have $`0<q<1`$. As $`v+w+y\le7-u+v\le6`$, we have $`q\le x`$. Take one request for $`Y,DB_0,Z`$ and all but $`q`$ of $`DA_0`$. Put $`X`$ into both remaining requests. In one also put $`Z`$ and the omitted portion of $`DA_0`$, using $`w+q<5/2\le6-u`$ by $`2w\le6-u`$. Distribute $`DC_0`$ between these two requests. Indeed $`r\le7-x-y=1+v+w-q`$, so

```math
 12-2u-r\ge11-u-P+q\ge3/2+q>w+q .
```

This uses at most two cuts.

**Second possibility.** Make the same fourth request as for $`P\le6`$, since $`P\le4+3m/2<6`$. Now $`d,e\le7-u<7/2`$, so both are at most $`m`$. We again have $`h=0`$, $`r\le1+u`$. When $`2u+r\le12`$, put $`X`$ into two requests and split $`DC_0`$ between them. One further request holds $`Y,Z,DB_0,DA_0`$ since their total size is at most $`4m`$.

Otherwise $`3u+1>12`$ implies $`m<2/3`$. Put all of $`DC_0`$ and a piece of $`X`$ of size $`6-r`$ into one request. Put the rest of $`X`$ into both other requests, adding $`Y,DB_0`$ to one and $`Z,DA_0`$ to the other. Divide $`DC_0`$ between these two requests as well. The part in either before this division costs at most $`u+r-6+2m\le3+m`$. The total cost across all three is at most

```math
 6+2(u+r-6)+4m+r\le5u-3+4m\le17+3m/2<18 .
```

This uses at most two cuts. In every case the responses to the requests rule out all hitting pairs, a contradiction.
