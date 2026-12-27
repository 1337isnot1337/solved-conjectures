# The integral six-sevenths bound for local transversals

OpenAI Codex and Cinna Davis, 27 December 2026. Research on part (i) of <https://www.erdosproblems.com/644>, tracked at <https://github.com/1337isnot1337/solved-conjectures/issues/786>.

**Theorem.** Let $`\mathcal H`$ be any family of sets of size $`k\ge1`$. If every seven distinct members can be hit by two points, then

```math
 \tau(\mathcal H)\le \max\{6,\lceil 6k/7\rceil\}.
```

The constant six accounts for families with fewer than seven members. The conjectured leading coefficient is $`3/4`$. The theorem does not settle that question or the separate convergence question.

[The 1999 paper of Fon-Der-Flaass, Kostochka and Woodall](https://kostochk.web.illinois.edu/docs/2000/dm1999FlaWoo.pdf#page=5) proves the upper bound with leading constant $`7/8`$. [Xiang, Theorem 1.1](https://aixiv.online/pdf/2612.03865#page=2), reports $`\lfloor173k/200\rfloor+10`$. The [September Ansatz report](https://github.com/uclanlp/continual-graph-memory/blob/23367c6568c344d9c4dbf59be3f39b39f5d54324/results/erdos_644.pdf) claims $`\lceil(6k+3)/7\rceil+1`$ for $`k\ge150`$, with two covering arguments left in outline. Here is a complete proof with the smaller integer bound above. We use an interval of excluded pair sizes, the least intersection above the interval, and a construction with four disjoint traces. No computational result is required.

## Requests

Suppose the bound fails. There must be at least seven members, so any selection of at most seven members, with repetitions allowed, has a hitting pair. A **request** for a set of at most $`\max\{6,\lceil 6k/7\rceil\}`$ points selects a member avoiding it. We will cover all possible hitting pairs for some initial members by requests, meaning that each pair lies together in one of the requested sets. No pair then hits the initial members and all the responses.

For $`k\le6`$, select two disjoint members by requesting the first one. Divide each of them into two parts of size at most three. Four requests, one for each union of a part from each member, cover all possible pairs.

Henceforth $`k\ge7`$. Put

```math
 \delta=\lfloor k/7\rfloor,\qquad T=k-\delta=\lceil6k/7\rceil,
 \qquad b=(k-2\delta)/2,\quad M=\lceil(k-\delta)/2\rceil .
```

Thus $`T`$ is the request budget, $`k\ge7\delta`$ and $`\delta\ge1`$. In particular

```math
 3\delta\le M\le k-4\delta,\quad 3M\le2k-3\delta,\quad M+b\le T .
```

Write $`AB`$ for intersection. A triple $`A,B,C`$ is **good** if $`ABC=\varnothing`$. Put

```math
 X=AB,\quad Y=AC,\quad Z=BC,\qquad
 u=|X|,\quad v=|Y|,\quad w=|Z|,\quad P=u+v+w .
```

The regions $`A_0,B_0,C_0`$ belonging to just one member have sizes $`k-u-v,k-u-w,k-v-w`$. Every pair hitting the triple has one point in a double region and the other in the opposite set, for instance in $`X`$ and $`C`$.

## Two arrangements of four requests

**First arrangement.** A good triple is impossible if $`u\le M`$, $`v,w\le b`$ and $`v+w\le k-3\delta`$.

Use the arrangement in Lemma 1 of the 1999 paper. Put $`X`$ in requests 1, 2, 3, put $`Y`$ in 1, 4 and $`Z`$ in 2, 4. Distribute $`A_0`$ over 2, 4, $`B_0`$ over 1, 4 and $`C_0`$ over 1, 2, 3. This covers all possible pairs. The spare capacities after placing the double regions are

```math
 T-u-v,\quad T-u-w,\quad T-u,\quad T-v-w .
```

The two capacities for $`A_0`$ suffice since $`2w\le k-2\delta`$, and likewise for $`B_0`$. Their joint capacity in 1, 2, 4 suffices since $`v+w\le k-3\delta`$. Place as much of them as possible in 4 and send the remaining amounts to 2 and 1 respectively, first ensuring that the amounts exceeding those two capacities go into 4. The initial spare capacity in 1, 2, 3 suffices for $`C_0`$ since $`3u\le2k-3\delta`$. Also the total required size including $`C_0`$ is $`3k+u\le4T`$. Thus $`C_0`$ fits, whether 4 is full or all of $`A_0,B_0`$ went there.

**Second arrangement.** A good triple with sizes $`u_1=u,u_2=v,u_3=w`$ at most $`M`$ is impossible if

```math
 \sum_{i=1}^3 (2u_i-k+2\delta)_+ \le P-T,\qquad z_+=\max(z,0).
 \tag{1}
```

Choose integers $`(2u_i-k+2\delta)_+\le p_i\le u_i`$ summing to $`P-T`$. This is possible by (1) and $`M\le k-2\delta`$. Of double region $`i`$ put $`p_i`$ points in all of requests 1, 2, 3, and the rest in requests 0 and $`i`$. Its opposite single region goes in request $`i`$. Each pair across distinct double regions is covered, as is each double region with its opposite single region. Request 0 costs $`T`$ and request $`i`$ costs

```math
 u_i+(k-P+u_i)+\sum_{j\ne i}p_j=\delta+2u_i-p_i\le T .
```

These give three exclusions, assuming all three sizes are at most $`M`$ and allowing any permutation.

1. At least two sizes are at most $`b`$. Take the largest as $`u`$. Use the first arrangement when $`v+w\le k-3\delta`$. Otherwise $`P>3(k-3\delta)/2\ge T`$ and $`v+w>k-3\delta\ge u+\delta`$, so (1) holds.
2. Two sizes $`u,v`$ exceed $`b`$, the third $`w\le b`$, and $`u+v-w\le k-3\delta`$. This is (1).
3. All sizes exceed $`b`$ and $`P\le k+\delta`$. This suffices for (1) since $`k+\delta\le2k-5\delta`$.

## Surviving pairs after a fourth member

When a fourth member $`D`$ avoids $`Y,Z`$, put

```math
 h=|DX|,\quad r=|DC_0|=|CD|,\quad
 x=|DA_0|,\quad y=|DB_0|,\quad d=x+h=|AD|,\quad e=y+h=|BD| .
```

Thus $`d+e+r\le k+h`$. The triple $`A,C,D`$ is good. Every pair hitting the four members lies across at least one of

```math
 (X,DC_0),\qquad(Y,DB_0),\qquad(Z,DA_0),\qquad(DX,C).
 \tag{2}
```

Indeed if the point in the double region belongs to $`D`$, it lies in $`DX`$. Otherwise its partner belongs to $`D`$. We still have three requests.

## A forbidden interval for all pairs

Given a pair with intersection size $`s\le T`$, request the intersection and divide the rest of the budget as evenly as possible between the two differences. The response completes a good triple. The new sizes have sum at most $`k+\delta-s`$, and each is at most $`\lceil(k+\delta-s)/2\rceil`$.

If $`2\delta\le s\le b`$, all sizes are at most $`M`$. If either new size is at most $`b`$, exclusion 1 applies. Otherwise the sum of the new sizes minus $`s`$ is at most $`k+\delta-2s\le k-3\delta`$ and exclusion 2 applies. Hence **no pair meets in $`[2\delta,b]`$**.

Suppose $`b<s\le3\delta`$. Apply the same request and put $`u=s`$, $`v\ge w`$ for the new sizes. All sizes are at most $`M`$. Exclusions 1 and 3 give $`v>b`$, $`w\le b`$. By the balanced request and exclusion 2,

```math
 2v+u\le k+\delta+1,\qquad w\le u+v-k+3\delta-1 .
 \tag{3}
```

Consequently $`v+w\le4\delta`$ and $`2w\le u+7\delta-k-1\le3\delta-1`$.

Request $`L=\max(v+w,\delta+u)`$ points of $`C`$, including $`Y,Z`$, and $`T-L`$ of $`X`$. This fits since $`L\le4\delta`$ and $`2u>k-2\delta`$. The response $`D`$ satisfies

```math
 u+r\le T,\qquad h\le u+4\delta-T,\qquad
 d\le k-u-v+h\le5\delta-v<b .
```

By the gap $`d<2\delta`$. Now $`A,C,D`$ has sizes $`v,d,r`$, so $`r>b`$ by exclusion 1.

Take $`X,DC_0`$ in one request. If $`v+e\le T`$, take $`Y,BD`$ in another and $`Z,AD`$ in the third, which costs $`w+d<4\delta`$. Otherwise put $`Y,DX`$ in both remaining requests, add $`Z,DA_0`$ to one, and distribute $`DB_0`$ between them. This fits since

```math
 \begin{aligned}
 v+w+d &\le 6\delta\le T,\\
 2v+w+d+e &\le 2v+w+k+h-r
      \le k+6\delta+1+w-r\le k+5\delta\le2T .
 \end{aligned}
```

Here $`2w\le3\delta-1`$ and $`2r\ge k-2\delta+1`$ imply $`w-r\le-\delta-1`$.

All three requests contain $`DX`$. Add the remaining points of $`C_0`$ wherever there is room, thereby covering (2). In the more expensive arrangement the resulting total is

```math
 k+u+v+d+e\le k+5\delta+2u+v-r\le k+11\delta\le3T ,
```

since $`4u+2v\le k+10\delta+1`$ by (3) and $`2r\ge k-2\delta+1`$. Thus **no pair meets in $`[2\delta,\max(b,3\delta)]`$**.

## The smallest intersection above the interval

Suppose a pair meets in size strictly above $`\max(b,3\delta)`$ and at most $`k/2`$. Choose such a pair with the **smallest** intersection size $`u`$. Apply the balanced request. Each new size is at most $`\lceil(k-2\delta-1)/2\rceil\le b`$, so both are less than $`2\delta`$. Write them as $`v\ge w`$. Any intersection of size less than $`u`$ is now smaller than $`2\delta`$.

**When $`P>T`$**, request $`L=\max(v+w,k-u+1)`$ points in $`C`$, including $`Y,Z`$, and $`T-L`$ in $`X`$. This works since $`v+w<4\delta`$, $`u>3\delta`$ and $`T-L\le u`$. The response $`D`$ has $`r<u`$, hence $`r<2\delta`$. Also

```math
 h\le\max(P-T,\delta+1).
```

Use requests $`X,DC_0`$, then $`Y,BD`$, then $`Z,AD`$. The first fits since $`u+r\le k/2+2\delta\le T`$. For the other two we have

```math
 v+e,\ w+d\ \le k-P+2v+h .
```

If $`h\le P-T`$, this is at most $`\delta+2v\le T`$. Otherwise it is at most $`(\delta-1)+2(2\delta-1)+(\delta+1)\le T`$. Distribute the rest of $`C_0`$ over the three requests. This covers (2) because they all contain $`DX`$. The required total is

```math
 k+u+d+e\le3k-P+2h\le3T .
```

For the last inequality, $`h\le P-T`$ gives $`P\le k+\delta\le 2k-5\delta`$ from the balanced request, while $`h\le\delta+1`$ gives $`P-2h\ge T+1-2(\delta+1)\ge3\delta`$.

**When $`P\le T`$**, request $`X,Y,Z`$ and fill to $`T`$ from $`C_0`$. Then $`h=0`$ and $`r\le\delta+u`$. Put $`U=u+r,V=v+y,W=w+x`$. Both $`V,W`$ are at most $`k-u+v\le T`$. If $`U\le T`$, take one request per nonempty task in (2). If $`V+W\le T`$, take one for these two tasks and split $`DC_0`$ between two copies of $`X`$ since $`2u+r\le3u+\delta\le2T`$.

Otherwise put $`q=V+W-T`$. We have $`0<q<\delta`$ since $`U>T`$ and $`U+V+W\le P+k\le T+k`$. Also $`q\le x`$ since $`v+w+y\le k-u+v\le T`$. Request $`Y,DB_0,Z`$ and all but $`q`$ points of $`DA_0`$. Put $`X`$ in each remaining request. Add $`Z`$ and the omitted part of $`DA_0`$ to one of them. This fits since $`2w\le T-u`$ and $`T-u\ge2\delta`$. Divide $`DC_0`$ between the two requests, using $`r\le k-x-y=\delta+v+w-q`$ and

```math
 2T-2u-r\ge 2k-3\delta-u-P+q
          \ge k-2\delta-u+q\ge w+q .
```

The last step uses $`u\le k-3\delta`$ and $`2w\le T-u`$. This rules out the chosen pair in both cases.

## Four disjoint traces

Every intersection of size at most $`k/2`$ must now be smaller than $`2\delta`$. Let $`m`$ be the largest such size, which exists since requesting $`T`$ from one member gives an intersection of size at most $`\delta`$. Make the balanced request at a pair meeting in size $`m`$. Some new size must exceed $`k/2`$ by exclusion 1, so $`m\le\delta`$ by the bound $`\lceil(k+\delta-m)/2\rceil`$.

If $`k=7`$ and $`m=0`$, this triple has sizes $`u\le4,v=w=0`$ after relabeling. Put $`X`$ in all four requests and partition $`C`$ between them. This works since $`4(T-u)\ge8`$.

Choose $`A,B_1`$ with $`|AB_1|=m`$. We will choose $`B_2,B_3,B_4`$, making their traces $`P_i=AB_i`$ on $`A`$ pairwise disjoint. Write $`p_i=|P_i|`$. At each step request $`\lceil k/2\rceil`$ points of $`A`$ including all previous traces. The new trace has size at most $`k/2`$, hence at most $`m`$. Thus all earlier traces always fit, since $`3m\le3\delta`$. In addition each request can specify

```math
 B=\lfloor k/2\rfloor-\delta\ge2\delta
```

points outside $`A`$.

For $`B_2`$ specify $`B`$ points of $`B_1\setminus A`$. Put $`R=B_1B_2`$ and $`r=|R|`$. Then $`r\le k-m-B`$. In fact $`r>k/2`$, since otherwise the good triple $`A,B_1,B_2`$ would have all sizes at most $`m`$, contrary to exclusion 1.

For $`k\ge8`$, $`3B\ge k`$. Indeed $`k\ge6\delta+3`$ suffices, which holds for $`\delta\ge3`$, and the even cases $`k=8,14`$ also work. Thus $`2B-r\ge m`$. Partition $`R`$ into pieces of sizes $`r-B`$ and $`B`$. For $`B_3`$ specify the first piece and additional points outside $`A`$ as follows.

* Take $`m-p_2`$ points in $`B_2\setminus(A\cup B_1)`$.
* Take $`2B-r-m+p_2`$ points in $`B_1\setminus(A\cup B_2)`$.

These lengths are nonnegative, sum with the first piece to $`B`$ and fit in the indicated regions of sizes $`k-r-p_2,k-r-m`$ since $`2B+p_2\le k`$. For $`B_4`$ specify the second piece of $`R`$. No point lies in all four $`B_i`$. Put $`T_i=\bigcap_{j\ne i} B_j`$, where the indices range from 1 to 4. We have

```math
 |T_1|\le k-r-m,\quad |T_2|\le k-2B-p_2,\quad
 |T_3|\le r-B,\quad |T_4|\le B .
```

Indeed $`T_1`$ lies in $`B_2\setminus(A\cup B_1)`$, avoiding the first additional selection, and likewise for $`T_2`$. Thus $`P_1,T_1,P_3,T_3`$ fit together in one request, costing at most $`k-B+p_3\le T`$. Similarly $`P_2,T_2,P_4,T_4`$ fit in another.

The remaining case is $`k=7,m=1`$. Then $`B=2,r=4`$. Use one half of $`R`$ for $`B_3`$ and the other half for $`B_4`$, again in addition to the requests inside $`A`$. Here $`|T_3|,|T_4|\le2`$, $`|T_1|\le3-p_2`$ and $`|T_2|\le2`$. If $`p_2=1`$, use the same two final groupings. Otherwise $`P_2`$ is empty, so use one request for $`P_1,T_1`$ and one for $`P_3,T_3,P_4,T_4`$. Both cost at most six.

In either case a point of $`A`$ in a hitting pair must lie in some $`P_i`$, since the other point cannot hit all four $`B_j`$. It lies in only that trace, so the other point lies in $`T_i`$. The two final requests cover every such pair. This contradiction proves the theorem.
