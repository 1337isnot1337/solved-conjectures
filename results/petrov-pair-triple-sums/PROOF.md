# Distinct pair sums and distinct triple sums

OpenAI Codex and Cinna Davis, 27 December 2026 UTC

For a finite set $`A`$ of distinct integers write $`j\wedge A`$ for the set of sums of $`j`$ different members of $`A`$, and $`W_j=|j\wedge A|`$. [Fedor Petrov](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1176994_454618) asked whether $`W_2\le W_3`$ always holds in the range $`|A|\ge6`$. [Tao’s answer](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454605#454605) covers sufficiently large sets. We prove the comparison for every size in the question and determine all cases of equality.

**Theorem.** If $`|A|\ge6`$, then $`W_3\ge W_2`$. Equality holds exactly for translates of
```math
 \{0,i,i+j,3i+j,3i+2j,4i+2j\}
 \quad\text{with positive integers }i,j.
 \tag{1}
```
In (1) both counts are $`13`$ if $`i\ne j`$, and $`11`$ if $`i=j`$. The family was suggested by [ho boon suan’s numerical observations](https://mathoverflow.net/questions/454590/is-number-of-different-sums-monotone/454618#comment1177362_454618). The parametrization here lists the six elements in increasing order.

The proof compares the two counts by reducing the interior pair sums modulo the diameter. A small difference between the counts forces very few residues, hence many repeated differences between interior elements. Apart from sets of six, seven or eight elements, this forces the interior into a dense part of one coset.

## 1. An exact count

Translate so that the endpoints of $`A`$ are $`0,D`$. Write
```math
 B=A\setminus\{0,D\},\quad m=|B|\ge4,\quad U=2\wedge B.
```
In $`G=\mathbb Z/D\mathbb Z`$ let $`R`$ be the image of $`U`$, and put $`r=|R|`$. We can treat $`B`$ as a subset of $`G`$ since it consists of different elements of $`[1,D-1]`$. The sums in $`U`$ are still ordinary integers. Define
```math
 \begin{aligned}
 \delta&=\mathbf 1_{\{D\in U\}}=\mathbf 1_{\{0\in R\}},
 \\ q&=|\{x\in B:x,x+D\in U\}|,
 \\ E&=|(3\wedge B)\setminus(U\cup(U+D)\cup(B+D))|.
 \end{aligned}
```
Then
```math
 \Delta:=W_3-W_2=r-m-1+\delta+q+E.
 \tag{2}
```

Indeed each occupied residue has one or two consecutive lifts in $`U\subset(0,2D)`$. Hence $`|U\cup(U+D)|=|U|+r`$. Write $`\eta_x=\mathbf 1_U(x)+\mathbf 1_U(x+D)`$ for $`x\in B`$. Adding pairs that use an endpoint gives
```math
 W_2=|U|+2m+1-\delta-\sum_{x\in B}\eta_x.
 \tag{3}
```
Triples using an endpoint form $`U\cup(U+D)\cup(B+D)`$. A member $`x+D`$ of $`B+D`$ is already in the first two sets precisely when $`\eta_x\gt0`$. Thus
```math
 W_3=|U|+r+m-|\{x\in B:\eta_x\gt0\}|+E .
```
Subtraction proves (2). In particular $`\Delta\gt0`$ if $`r\ge m+2`$.

## 2. Many repeated differences

Work in $`G`$ and write
```math
 L=B-B,\qquad \rho(t)=|B\cap(B+t)|,\qquad
 S_x=x+(B\setminus\{x\})\quad(x\in B).
```
Each $`S_x`$ has size $`m-1`$ and lies in $`R`$. For $`t=x-y\in L`$ we have
```math
 \rho(t)\ge |S_x\cap S_y|\ge2m-2-r.
 \tag{4}
```
We also use the following observation. If $`\rho(t)+\rho(u)\gt m`$, then $`t+u\in L`$. Indeed more than $`m`$ elements are counted with multiplicity by the two conditions $`z+t\in B`$ and $`z-u\in B`$ on $`z\in B`$, so some $`z`$ satisfies both. Their difference is $`t+u`$.

Suppose first that
```math
 r\lt 3m/2-2.
 \tag{5}
```
Every $`t\in L`$ then has $`\rho(t)\gt m/2`$, so $`L`$ is a subgroup $`H`$. Counting nonzero ordered differences gives
```math
 |H|\le \left\lfloor 1+\frac{m(m-1)}{\lfloor m/2\rfloor+1}\right\rfloor\le 2m-3 .
```
The outer floor uses the integrality of $`|H|`$. Before rounding, the expression is $`2m-5+12/(m+2)`$ for even $`m\ge4`$ and $`2m-3+4/(m+1)`$ for odd $`m\ge5`$. Choose $`b\in B`$. Then $`B\subset b+H`$ and for each $`v\in 2b+H`$ we have $`|B\cap(v-B)|\ge2m-|H|\ge3`$. At most two members of the cyclic group solve $`2x=v`$, so $`v`$ is represented by two different elements. We have proved
```math
 R=2b+H,\qquad r=|H|\ge m .
 \tag{6}
```

For $`m\ge5`$ condition (5) implies $`\Delta\gt0`$. To see this, note that $`|3\wedge B|\ge 3m-8`$ in the integers. Starting with indices $`(1,2,3)`$ in increasing order, move the third index to $`m`$, the second to $`m-1`$ and the first to $`m-2`$, one place at a time. This gives $`3(m-3)+1`$ strictly increasing sums.

* If $`2b\notin H`$, then $`3b+H`$ misses both $`2b+H`$ and $`b+H`$. Every interior triple contributes to $`E`$, so $`\Delta\ge r+2m-9\gt0`$.
* If $`2b\in H`$ and $`b\notin H`$, then $`\delta=1`$ and $`3b+H`$ misses $`2b+H`$. At most $`m`$ interior triple sums are in $`B+D`$, so $`\Delta\ge r+m-8\gt0`$.
* If $`b\in H`$, then $`\delta=1`$ and $`r\ge m+1`$ because $`0\notin B`$. Hence $`\Delta\ge r-m\gt0`$.

Thus for $`m\ge7`$ the strict inequality follows from (5) whenever $`r\le m+1`$, and from (2) otherwise. For $`m=5,6`$ we only have to rule out equality at $`r=m+1`$. We treat $`m=4`$ separately.

## 3. The two borderline residue counts

Assume $`m\in\{5,6\}`$, $`r=m+1`$ and $`\Delta=0`$. By (2),
```math
 0\notin R,\qquad E=q=0.
 \tag{7}
```
In this section $`H`$ denotes the subgroup *generated* by $`L`$, so that $`B\subset b+H`$ for any $`b\in B`$. If $`2b\notin H`$, every interior triple sum has residue outside $`R\cup B`$, contrary to $`E=0`$. Thus $`2b\in H`$, giving $`B\cup(-B)\subset b+H`$. There are no distinct opposite members of $`B`$ by (7), and at most one nonzero self-inverse element of $`G`$. Therefore
```math
 |H|\ge 2m-1.
 \tag{8}
```

### Six interior elements

Here $`r=7`$, and (4) gives $`\rho(t)\ge3`$ on $`L`$. There are 30 ordered differences of different elements, so $`|L|\le11`$. If equality held, every nonzero difference would have multiplicity three. The intersections $`S_x\cap S_y`$ would then have size exactly three for all distinct $`x,y\in B`$. This would make the six two-element sets $`R\setminus S_x`$ pairwise disjoint inside a seven-element set, an impossibility. Hence $`|L|\le10`$.

Some nonzero $`t`$ has $`\rho(t)\gt3`$. For each such $`t`$, (4) and the observation following it give $`L+t\subset L`$, hence $`L+t=L`$. Let
```math
 P=\{t\in G:L+t=L\},\qquad p=|P|\ge2 .
```
Every member of $`L\setminus P`$ has multiplicity exactly three. There is such a member, since $`P\subseteq L`$ and $`|L|\lt|H|`$ by (8).

Let $`C`$ be the image of $`B`$ in $`G/P`$ and put $`a=|C|\ge2`$. The set $`C-C`$ has no nonzero period, since $`L`$ is a union of full $`P`$-cosets and any period downstairs would lift to one upstairs. We claim $`|C-C|\ge 3a/2`$. Otherwise for $`x,y\in C`$ the sets $`x-C`$ and $`y-C`$ would intersect in more than $`a/2`$ elements. Every difference of $`C`$ would then have multiplicity greater than $`a/2`$. The observation after (4), applied to $`C`$, would make $`C-C`$ a nontrivial subgroup, a contradiction.

It follows that $`6\le ap\le 2|L|/3\le 20/3`$, so $`ap=6`$ and $`B`$ is a union of full $`P`$-cosets. All difference multiplicities are multiples of $`p`$, one of them three. Hence $`p=3`$ and $`a=2`$. The two elements of $`C`$ do not differ by an element of order two, since then $`C-C`$ would be a subgroup. Their two doubles and their sum are three different residues in $`G/P`$. All three cosets occur in full in $`R`$, since even within one coset of order three the three distinct pairs have different sums. This gives $`r=9`$, a contradiction.

### Five interior elements

Each pair-sum residue has at most two representations by unordered pairs of different elements, since two different pairs with the same sum are disjoint. Ten pairs occupy six residues, so exactly four residues have two representations. Each supplies an equality between the sums of two complementary pairs on some four-element subset.

First suppose one four-element subset admits two such equalities. After relabeling they read $`a+b=c+d`$ and $`a+c=b+d`$ in $`G`$. Then $`b-c=d-a`$ and $`2(b-c)=0`$. Thus these four elements are two cosets of the subgroup $`P`$ of order two. In $`G/P`$ write $`u,v`$ for the two cosets, $`w`$ for the coset of the remaining point. They are distinct. The four points have four pair-sum residues, namely the full coset $`u+v`$ and one member of each of $`2u,2v`$. The two latter members are distinct even if $`2u=2v`$ in the quotient, since equality upstairs would make the original cosets equal.

The fifth point adds two full cosets $`w+u,w+v`$, different from each other and from $`u+v`$. To finish with six residues, both old singleton sums must be in the new cosets. This forces $`w+u=2v`$ and $`w+v=2u`$, hence $`3(u-v)=0`$ and $`w\in u+\langle u-v\rangle`$. The differences of $`B`$ would generate a group of order at most six, contrary to (8).

Otherwise exactly four of the five four-element subsets have one relation each. Translate in $`G`$ so that the point omitted by the relation-free subset becomes $`0`$. This preserves the relations and $`H`$. Using any one relation through $`0`$, write the five points as
```math
 0,\ u,\ v,\ u+v,\ w.
```
The remaining three relations through $`0`$ require, respectively,
```math
 w\in\{u-v,v-u\},\qquad
 w\in\{-v,2u+v\},\qquad
 w\in\{-u,u+2v\}.
```
Indeed one just pairs $`0`$ with each of the three other points in turn and discards repetitions among the five points. Swapping $`u,v`$ if necessary, put $`w=u-v`$. The second condition forces $`u=-2v`$. The third gives $`5v=0`$ or $`3v=0`$. Thus $`H`$ has order at most five, again contradicting (8).

## 4. Four interior elements

There are six unordered pairs. As in Section 3 each residue occurs at most twice. Two different equalities force two cosets of order two, which give four distinct residues as shown there. Thus $`r\ge4`$. The case $`r=6`$ gives $`\Delta\gt0`$ immediately.

### Five residues

If $`r=5`$, then $`\Delta\ge0`$ and equality would imply $`0\notin R`$ and $`E=0`$. Let $`S`$ be the common residue in the one matching of equal pair sums. We have $`S-B=B`$, the sum of the four elements is $`2S`$ modulo $`D`$, and the triple residues are therefore $`2S-B=S+B`$. For some $`a,u,v`$ we can write $`B=a+\{0,u,v,u+v\}`$ in $`G`$, giving
```math
 R=\{S,S+u,S-u,S+v,S-v\}.
```
Since $`E=0`$, for each $`x\in B`$ we have $`S+x\in B\cup R`$. If $`S+x\in B`$, then $`-x\in B`$ by the symmetry $`S-B=B`$. Since $`0\notin R`$ and $`0\notin B`$, this is possible for at most one $`x`$. So at least three $`x`$ satisfy $`S+x\in R`$, and therefore belong to $`\{u,-u,v,-v\}`$. This is impossible since $`B`$ contains at most one member of each opposite pair.

### Four residues

The two equalities force $`D=2h`$ and
```math
 B=\{b,c,b+h,c+h\},\qquad 0\lt b\lt c\lt h.
```
Directly,
```math
 U=\{b+c,b+c+h,b+c+2h,2b+h,2c+h\}.
```
Only $`b+c`$ has both lifts in $`U`$, and $`c\lt b+c\lt b+h`$, so $`q=0`$. Moreover $`\delta=1`$ exactly when one of $`b+c,2b,2c`$ equals $`h`$. Put
```math
 X=2b+c,\qquad Y=b+2c.
```
The four interior triple sums are $`X+h,X+2h,Y+h,Y+2h`$. Reduce for the moment modulo $`h`$. Every member of $`U\cup(U+D)\cup(B+D)`$ then belongs to
```math
 \{b,c,b+c,2b,2c\}\pmod h .
 \tag{9}
```

If $`\delta=0`$, membership of $`X`$ in (9) requires $`2b\equiv c\pmod h`$. Indeed the other four options force one of $`b+c,2b,b,c`$ to vanish modulo $`h`$. Similarly membership of $`Y`$ requires $`2c\equiv b\pmod h`$. The two congruences together would give $`b+c\equiv0\pmod h`$. Thus at least one of the two residues is missing from (9), so $`E\ge2`$ and $`\Delta=-1+E\gt0`$.

If $`b+c=h`$, then $`3\wedge B=B+D`$ and $`\Delta=-1+1=0`$. In the remaining case with $`\delta=1`$, reflect $`A`$ about $`h`$ if needed to arrange $`2b=h`$. Reflection preserves both counts. Now $`Y`$ can match only $`2b`$ in (9), since the other options would force one of $`2c,b+c,c,b`$ to vanish modulo $`h`$. The only members of $`U\cup(U+D)\cup(B+D)`$ congruent to $`2b`$ modulo $`h`$ are $`2h`$ and $`4h`$. They cannot contain both $`Y+h`$ and $`Y+2h`$, which differ by $`h`$. Hence $`E\ge1`$ and again $`\Delta\gt0`$.

Finally $`b+c=h`$ gives (1) with $`i=b`$ and $`j=c-b`$, and every choice in (1) arises this way. In (3) the sum of the $`\eta_x`$ is zero except when $`2b=c`$, in which case $`2b+h=c+h`$ and $`2c+h=b+D`$ give two hits. Since $`|U|=5`$ and $`\delta=1`$, this gives exactly the counts claimed. $`\square`$
