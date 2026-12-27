# The least codimension of a nonunimodal pure O-sequence of socle degree four

Claude and Cinna Davis, 27 December 2026.

Let $`S`$ be a finite nonempty set of monomials of degree $`e`$. The numbers $`h_i`$ of monomials of degree $`i`$ dividing a member of $`S`$ form a pure $`O`$-sequence $`(h_0,\ldots,h_e)`$ of socle degree $`e`$ and codimension $`h_1`$. [Migliore, Nagel and Zanello, Section 5, Problem 4](https://arxiv.org/pdf/1204.5247#page=16) ask for the smallest codimension of a nonunimodal pure $`O`$-sequence of socle degree four.

**Theorem.** A nonunimodal pure $`O`$-sequence of socle degree four and codimension $`r`$ exists if and only if $`r\ge13`$.

Monomials of degree four, three and two are called quartics, cubics and quadrics. [Hibi’s inequalities](https://doi.org/10.1016/0097-3165(89)90025-3) $`h_i\le h_j`$ for $`i\le j\le e-i`$ give $`h_0\le h_1\le h_2`$ and $`h_1\le h_3`$ when $`e=4`$. So a pure $`O`$-sequence of socle degree four is nonunimodal exactly when $`h_2>h_3`$ and $`h_3\lt h_4`$.

## 1. Thirteen variables

Take variables $`a_1,\ldots,a_5`$ and $`y_v`$ for the eight nonzero $`v\in\mathbb F_3^2`$. Let $`S`$ consist of

* the $`65`$ quartics in $`a_1,\ldots,a_5`$ in which $`a_5`$ has exponent at most two,
* the four quartics $`y_v^2y_{-v}^2`$,
* for each of the eight lines $`\{u,v,w\}`$ of $`\mathbb F_3^2`$ that miss the origin, the quartic $`a_iy_uy_vy_w`$, where $`i\in\{1,2,3,4\}`$ numbers the direction of the line.

The first family has as divisors all $`15`$ quadrics in the $`a_i`$ and all $`35`$ cubics except $`a_5^3`$. Each $`y_v^2y_{-v}^2`$ adds two cubics and the quadrics $`y_v^2,y_{-v}^2,y_vy_{-v}`$. Each quartic $`a_iy_uy_vy_w`$ adds four cubics and six quadrics. These additions are disjoint. Two distinct points lie on one line, and that line contains the origin exactly when the points are opposite. A point $`v\ne0`$ lies on one line of each direction, so a quadric $`a_iy_v`$ belongs to at most one quartic of the third family. Hence
```math
 h_2=15+4\cdot3+8\cdot6=75,\qquad h_3=34+4\cdot2+8\cdot4=74,\qquad h_4=65+4+8=77,
```
and $`(1,13,75,74,77)`$ is a nonunimodal pure $`O`$-sequence. Adding the fourth power of a new variable adds one to each of $`h_1,\ldots,h_4`$, which gives every $`r\ge13`$.

The rest of this note shows that twelve variables do not suffice. From now on $`V`$ is a set of twelve variables and $`S`$ is a finite set of quartics in them, possibly empty.

## 2. Notation and a covering inequality

For a set $`G`$ of monomials of one degree let $`\partial G`$ be the set of monomials dividing a member of $`G`$ with degree one less. Put $`C=C(S)=\partial S`$ and $`P=P(S)=\partial C`$, and
```math
 p=|P|,\qquad c=|C|,\qquad s=|S|,\qquad \lambda(S)=3c-2p .
```
For a quadric $`u\in P`$ let $`d(u)`$ be the number of cubics in $`C`$ divisible by $`u`$.

Let $`w\in S`$. A cubic is *private* to $`w`$ if $`w`$ is the only member of $`S`$ it divides. Let $`J`$ be the set of cubics private to $`w`$ and let $`U=P(S)\setminus P(S\setminus\{w\})`$. If $`u\in U`$, every cubic $`m`$ with $`u\mid m\mid w`$ is private. So $`U\subseteq U(J)`$, where $`U(J)`$ is the set of quadrics $`u\mid w`$ such that all cubics $`m`$ with $`u\mid m\mid w`$ lie in $`J`$. Up to renaming variables the possibilities are as follows.

**Table 1.**

| $`w`$ | $`J`$ | $`U(J)`$ |
| --- | --- | --- |
| $`xyzt`$ | one cubic | empty |
| $`xyzt`$ | two cubics | their common quadric |
| $`xyzt`$ | three cubics | three quadrics, two in each cubic of $`J`$ |
| $`xyzt`$ | all four | all six |
| $`x^2yz`$ | $`xyz`$ | $`yz`$ |
| $`x^2yz`$ | $`x^2y`$ | empty |
| $`x^2yz`$ | $`xyz,\ x^2y`$ | $`yz,\ xy`$ |
| $`x^2yz`$ | $`x^2y,\ x^2z`$ | $`x^2`$ |
| $`x^2yz`$ | all three | $`x^2,\ xy,\ xz,\ yz`$ |
| $`x^2y^2`$ | $`x^2y`$ | $`x^2`$ |
| $`x^2y^2`$ | both | $`x^2,\ y^2,\ xy`$ |
| $`x^3y`$ | $`x^2y`$ | $`xy`$ |
| $`x^3y`$ | $`x^3`$ | empty |
| $`x^3y`$ | both | $`x^2,\ xy`$ |
| $`x^4`$ | $`x^3`$ | $`x^2`$ |

In every row $`2|U(J)|\le3|J|`$, and $`U(\varnothing)=\varnothing`$. Since adding $`w`$ to $`S\setminus\{w\}`$ adds $`|J|`$ cubics and $`|U|`$ quadrics, this proves the following.

**Lemma 1.** If $`S_0\subseteq S`$, then $`\lambda(S_0)\le\lambda(S)`$.

Call $`S`$ *robust* if it is nonempty and has no private cubics, so that every cubic in $`C`$ divides at least two members of $`S`$. A quartic with a private cubic lies in no robust subset of $`S`$. Remove quartics with private cubics one after another as long as there are any. The process ends in the largest robust subset of $`S`$, or in the empty set if $`S`$ has no robust subset. In the latter case we call $`S`$ *peelable*.

## 3. Few cubics on five variables

**Lemma 2.** Suppose that $`p>c`$ and $`s>c`$. Then for any five variables at most $`29`$ of the $`35`$ cubics in them belong to $`C`$.

*Proof.* Let $`K`$ be a set of five variables, called inner. The other seven are outer. In this proof $`a,b`$ denote distinct inner variables and $`y,z,t`$ distinct outer ones. A cubic or quartic is inner if all its variables are. Let $`C_K`$ and $`S_K`$ be the sets of inner members of $`C`$ and $`S`$, let $`P_K=\partial C_K`$, and write $`c_K,s_K,p_K`$ for the sizes. Let
```math
 T=C\setminus C_K,\qquad N=P\setminus P_K,\qquad Q=S\setminus S_K .
```
Give quadrics the charges
```math
 \gamma(ay)=6,\quad \gamma(yz)=3,\quad \gamma(y^2)=5,\quad \gamma(ab)=0,\quad \gamma(a^2)=2 .
```
The main step is
```math
 \sum_{u\in N}\gamma(u)+|Q|\le7|T| .                                        \tag{1}
```

For $`Q'\subseteq Q`$ let $`T'`$ be the set of noninner cubics dividing a member of $`Q'`$, let $`N'`$ be the set of quadrics outside $`P_K`$ dividing a member of $`T'`$, and let $`f(Q')=\sum_{u\in N'}\gamma(u)+|Q'|-7|T'|`$. For $`Q'=Q`$ we have $`T'=T`$ and $`N'=N`$, because every quartic divisible by a noninner cubic is noninner. We show $`f(Q')\le0`$ by induction on $`|Q'|`$. The inner cubics dividing a member of $`Q'`$ lie in $`C_K`$.

*First case. Some $`w\in Q'`$ is the only member of $`Q'`$ divisible by some noninner cubic.* Let $`J\ne\varnothing`$ be the set of all such cubics for this $`w`$, and let $`U`$ be the set of quadrics that $`N'`$ loses when $`w`$ is removed from $`Q'`$. Let $`u\in U`$. All noninner cubics $`m`$ with $`u\mid m\mid w`$ are in $`J`$, and there are no inner ones, since they would put $`u`$ into $`P_K`$. The next table lists all types of noninner quartics and the largest possible total charge of $`U`$ for $`|J|=1,2,3,4`$. Here $`a,b,e`$ are inner and $`x,y,z,t`$ outer.

**Table 2.**

| $`w`$ | noninner cubics | total charge at most, for $`\lvert J\rvert=1,2,\ldots`$ |
| --- | --- | --- |
| $`abey`$ | $`aby,aey,bey`$ | $`0,6,18`$ |
| $`a^2by`$ | $`a^2y,aby`$ | $`6,12`$ |
| $`a^3y`$ | $`a^2y`$ | $`6`$ |
| $`abyz`$ | $`aby,abz,ayz,byz`$ | $`0,6,15,27`$ |
| $`a^2yz`$ | $`a^2y,a^2z,ayz`$ | $`3,9,17`$ |
| $`aby^2`$ | $`aby,ay^2,by^2`$ | $`0,6,17`$ |
| $`a^2y^2`$ | $`a^2y,ay^2`$ | $`5,13`$ |
| $`ayzt`$ | $`ayz,ayt,azt,yzt`$ | $`0,6,18,27`$ |
| $`ay^2z`$ | $`ay^2,ayz,y^2z`$ | $`6,12,20`$ |
| $`ay^3`$ | $`ay^2,y^3`$ | $`6,11`$ |
| $`xyzt`$ | all four | $`0,3,9,18`$ |
| $`y^2zt`$ | $`y^2z,y^2t,yzt`$ | $`3,6,14`$ |
| $`y^2z^2`$ | $`y^2z,yz^2`$ | $`5,13`$ |
| $`y^3z`$ | $`y^3,y^2z`$ | $`3,8`$ |
| $`y^4`$ | $`y^3`$ | $`5`$ |

The entries are at most $`7|J|-1=6,13,20,27`$. So $`f(Q')-f(Q'\setminus\{w\})=\sum_{u\in U}\gamma(u)+1-7|J|\le0`$, and induction applies.

*Second case. Every cubic in $`T'`$ divides at least two members of $`Q'`$.* For $`m\in T'`$ let $`X(m)=\{v\in V:mv\in Q'\}`$ and $`n=|X(m)|`$, so $`2\le n\le12`$. For $`u\in N'`$ let $`d'(u)`$ be the number of cubics in $`T'`$ divisible by $`u`$. Every $`u\in N'`$ with $`u\ne ab`$ passes its charge in equal parts $`\gamma(u)/d'(u)`$ to these cubics. Every $`w\in Q'`$ passes one unit in equal parts to the cubics in $`T'`$ dividing it. We show that no cubic has to carry more than $`7`$, after two small corrections. This gives $`f(Q')\le0`$.

Let $`m\in T'`$ and let $`u\in N'`$ divide $`m`$, say $`m=uv_0`$. If $`v\in X(m)`$ then $`uv`$ divides a member of $`Q'`$. If $`u`$ has an outer variable, $`uv`$ is in $`T'`$. If $`u=a^2`$, then $`uv`$ is not inner because $`a^2\notin P_K`$, and it is again in $`T'`$. So
```math
 d'(u)\ge|X(m)\cup\{v_0\}| ,                                                  \tag{2}
```
and in particular $`d'(u)\ge n`$. Counting the noninner cubics that divide $`mv`$ gives the following bounds for the load of $`m`$. The bounds are convex in $`n`$, so it is enough to look at the smallest and largest $`n`$.

* $`m=yzt`$. Each quartic passes at most $`1/3`$. The load is at most $`9/n+n/3\le31/6`$.
* $`m=y^2z`$. The quartics $`y^3z`$ and $`y^2z^2`$ pass $`1/2`$, the others $`1/3`$. The load is at most $`8/n+1+(n-2)/3\le5`$.
* $`m=y^3`$. The quartic $`y^4`$ passes $`1`$ and the others $`1/2`$. The load is at most $`5/n+1+(n-1)/2\lt7`$.
* $`m=ay^2`$. The quartics $`ay^3`$ and $`a^2y^2`$ pass $`1/2`$, the others $`1/3`$. The load is at most $`11/n+1+(n-2)/3\le13/2`$.
* $`m=aby`$. The quartics $`a^2by`$ and $`ab^2y`$ pass $`1/2`$, the others at most $`1/3`$. The load is at most $`12/n+1+(n-2)/3\le7`$.
* $`m=a^2y`$. The quartic $`a^3y`$ passes $`1`$, the quartics $`a^2by`$ and $`a^2y^2`$ pass $`1/2`$, and $`a^2yz`$ passes $`1/3`$. If $`a^2\notin N'`$, the load is at most $`6/n+1+(n-1)/2\le7`$. If $`a^2\in N'`$, then $`X(m)`$ has no inner variable, so $`n\le7`$ and the load is at most $`8/n+1/2+(n-1)/3\lt5`$.
* $`m=ayz`$. The quartics $`a^2yz,ay^2z,ayz^2`$ pass $`1/3`$, the others $`1/4`$. If $`n\ge3`$, the load is at most $`15/n+1+(n-3)/4\le6`$. Let $`n=2`$ and use (2). If $`X(m)`$ contains none of $`a,y,z`$, the load is at most $`15/3+1/2`$. If $`X(m)=\{a,v\}`$ with $`v\ne y,z`$, it is at most $`12/3+3/2+7/12`$. If $`X(m)=\{y,v\}`$ with $`v\ne a,z`$, it is at most $`6/3+6/2+3/3+7/12`$, and likewise with $`z`$ in place of $`y`$. All these are below $`7`$. Two cases remain.
  * $`X(m)=\{y,z\}`$. Then $`d'(ay),d'(az)\ge2`$ and $`d'(yz)\ge3`$, so the load is at most $`3+3+1+2/3`$. Since $`ay^2z\in Q'`$, the cubic $`ay^2`$ is in $`T'`$ and $`z\in X(ay^2)`$. If some $`v\in X(ay^2)`$ is different from $`y`$ and $`z`$, then $`ayz,ay^2,ayv`$ are three cubics over $`ay`$ and the load of $`m`$ is at most $`2+3+1+2/3`$. Otherwise $`X(ay^2)=\{y,z\}`$. Then $`d'(ay)\ge2`$ and $`d'(y^2)\ge3`$, and the load of $`ay^2`$ is at most $`6/2+5/3+1/2+1/3=11/2`$. In this case $`ay^2`$ takes over $`2/3`$ from $`m`$. It does this only for $`m=ayz`$, as $`z`$ is determined by $`X(ay^2)`$.
  * $`X(m)=\{a,y\}`$, or the same with $`z`$ in place of $`y`$. Then $`d'(ay)\ge3`$ and $`d'(az),d'(yz)\ge2`$, so the load is at most $`2+3+3/2+2/3=7+1/6`$. Since $`ay^2z\in Q'`$, the cubic $`y^2z`$ is in $`T'`$ and $`a\in X(y^2z)`$. If some $`v\in X(y^2z)`$ is different from $`a`$ and $`y`$, then $`ayz,y^2z,yzv`$ are three cubics over $`yz`$ and the load of $`m`$ is at most $`2+3+1+2/3`$. Otherwise $`X(y^2z)=\{a,y\}`$, and the load of $`y^2z`$ is at most $`5/3+3/2+1/3+1/2=4`$. In this case $`y^2z`$ takes over $`1/6`$ from $`m`$. It does this only for $`m=ayz`$.

After these transfers no load exceeds $`7`$. This proves (1).

There are at most $`21`$ quadrics $`yz`$ and $`7`$ quadrics $`y^2`$ in $`N`$. Let $`\mu_1`$ and $`\mu_2`$ be the numbers of quadrics $`ab`$ and $`a^2`$ in $`K`$ that are not in $`P_K`$, so that $`p_K=15-\mu_1-\mu_2`$. The left side of (1) is at least $`6|N|-63-7-6\mu_1-4\mu_2+|Q|`$, hence
```math
 6(|N|-|T|)+(|Q|-|T|)\le70+6\mu_1+4\mu_2 .
```
By hypothesis $`p_K+|N|\ge c_K+|T|+1`$ and $`s_K+|Q|\ge c_K+|T|+1`$. Therefore
```math
 6(1+c_K-15+\mu_1+\mu_2)+(1+c_K-s_K)\le70+6\mu_1+4\mu_2 ,
```
that is, $`7c_K-s_K\le153-2\mu_2\le153`$.

Suppose $`c_K=35-j`$ with $`0\le j\le5`$. A quartic in $`S_K`$ is divisible by none of the $`j`$ inner cubics missing from $`C`$. Each cubic divides five of the $`70`$ inner quartics, and two cubics divide at most one common quartic. So the $`i`$-th missing cubic excludes at least $`6-i`$ quartics not excluded by the earlier ones, and altogether at least $`\kappa_j`$ quartics are excluded, where $`(\kappa_0,\ldots,\kappa_5)=(0,5,9,12,14,15)`$. Then $`7c_K-s_K\ge7(35-j)-(70-\kappa_j)=175-7j+\kappa_j\ge155`$, a contradiction. Hence $`c_K\le29`$. $`\square`$

## 4. A weight

Let $`\ell(S)`$ be the number of variables $`x`$ with $`x^2\in P`$, and put
```math
 \omega(S)=3p+2s-5c-\tfrac12\ell(S)=3(p-c)+2(s-c)-\tfrac12\ell(S) .
```
Squares in $`P`$ thus count $`5/2`$ and other quadrics $`3`$. Write $`\mathrm{wt}(U)`$ for the total of these weights over a set $`U`$ of quadrics.

**Lemma 3.** (i) If $`w\in S`$ has a private cubic, then $`\omega(S)\le\omega(S\setminus\{w\})`$.

(ii) If $`S`$ is peelable and $`G\subseteq C(S)`$, then $`\omega(S)\le-2(|G|-|\partial G|)`$.

*Proof.* Let $`J\ne\varnothing`$ and $`U\subseteq U(J)`$ be as in Section 2 and put $`L=5|J|-2-\mathrm{wt}(U)`$, so that $`\omega(S)=\omega(S\setminus\{w\})-L`$. We claim that
```math
 2\bigl(|G|-|\partial G\cap U|\bigr)\le L\qquad\text{for all }G\subseteq J .    \tag{3}
```
If $`|U|\le|J|-1`$, then $`L\ge5|J|-2-3(|J|-1)=2|J|+1`$ and (3) is clear. The remaining cases with $`|U|\ge|J|`$ are found in Table 1. In each of them $`L\ge0`$ and $`|\partial G\cap U|\ge|G|`$ for all $`G\subseteq J`$, which gives (3).

* $`w=xyzt`$, $`|J|=|U|=3`$. Here $`L=4`$, and the three quadrics in $`U`$ are the common divisors of the pairs of cubics in $`J`$. So one cubic in $`J`$ is divisible by two of them, and two cubics together by all three.
* $`w=xyzt`$, $`|J|=4`$, $`|U|\ge4`$. Here $`L=18-3|U|\ge0`$. For $`|G|=1,2,3,4`$ we have $`|\partial G|=3,5,6,6`$, and at most two quadrics of $`w`$ are not in $`U`$.
* $`w=x^2yz`$. For $`J=\{xyz\}`$, $`U=\{yz\}`$ we have $`L=0`$. For $`J=\{xyz,x^2y\}`$, $`U=\{yz,xy\}`$ we have $`L=2`$. For $`|J|=3`$ and $`|U|\ge3`$ we have $`L\ge3/2`$, and $`|\partial G|\ge|G|+1`$ for $`G\ne\varnothing`$, while at most one of the four quadrics is not in $`U`$.
* $`w=x^2y^2`$. For $`J=\{x^2y\}`$, $`U=\{x^2\}`$ we have $`L=1/2`$. For $`|J|=2`$ and $`|U|\ge2`$ we have $`L\ge0`$, and $`|\partial G|=|G|+1`$ for $`G\ne\varnothing`$, while at most one of the three quadrics is not in $`U`$.
* $`w=x^3y`$. For $`J=\{x^2y\}`$, $`U=\{xy\}`$ we have $`L=0`$. For $`J=\{x^3,x^2y\}`$, $`U=\{x^2,xy\}`$ we have $`L=5/2`$.
* $`w=x^4`$. Here $`J=\{x^3\}`$, $`U=\{x^2\}`$ and $`L=1/2`$.

Taking $`G=\varnothing`$ in (3) gives $`L\ge0`$ and (i). For (ii) build $`S`$ from the empty set by reversing a complete removal process. The $`i`$-th step adds a nonempty set $`J_i`$ of cubics and a set $`U_i`$ of quadrics, and lowers $`\omega`$ by $`L_i`$. The sets $`J_i`$ partition $`C(S)`$ and the $`U_i`$ partition $`P(S)`$. By (3),
```math
 -\omega(S)=\sum_iL_i\ge2\sum_i\bigl(|G\cap J_i|-|\partial(G\cap J_i)\cap U_i|\bigr)\ge2\bigl(|G|-|\partial G|\bigr),
```
since the sets $`\partial(G\cap J_i)\cap U_i`$ are disjoint subsets of $`\partial G`$. $`\square`$

The lower bound in the theorem follows from the next statement, which Sections 5 to 7 prove.

**Proposition 4.** Let $`S`$ be a set of quartics in twelve variables such that

* (H1) no five variables have $`30`$ or more of their cubics in $`C(S)`$,
* (H2) $`\lambda(S)\le75`$.

Then $`\omega(S)\le0`$. If $`S`$ contains a robust subset, then $`\omega(S)\le-3/2`$.

*Proof of the theorem from Proposition 4.* Suppose a nonunimodal pure $`O`$-sequence of socle degree four and codimension at most twelve exists. It comes from a set $`S`$ of quartics in $`V`$ with $`p\ge c+1`$ and $`s\ge c+1`$. Lemma 2 gives (H1). As $`p\le78`$, we have $`\lambda(S)=3c-2p\le3(p-1)-2p=p-3\le75`$, which is (H2). Removing a quartic with $`j\ge1`$ private cubics changes $`s-c`$ by $`j-1\ge0`$. So $`s-c\ge1`$ throughout the removal process, which therefore does not end in the empty set, and $`S`$ has a robust subset. By Proposition 4, $`\omega(S)\le-3/2`$. But $`\ell(S)\le12`$ gives $`\omega(S)\ge3+2-6=-1`$, a contradiction. $`\square`$

We prove Proposition 4 by induction on $`|S|`$. It holds for $`S=\varnothing`$. By Lemma 1, (H1) and (H2) pass to subsets. If $`S`$ is not robust, remove a quartic $`w`$ with a private cubic. By Lemma 3(i) $`\omega`$ does not go down, and robust subsets of $`S`$ survive, so induction applies. **From here on $`S`$ is robust and satisfies (H1) and (H2), and the proposition holds for all proper subsets of $`S`$.** We must show $`\omega(S)\le-3/2`$.

## 5. Links

Let $`x`$ be a variable that occurs in $`S`$. Put
```math
 \Gamma=\{\gamma:x\gamma\in S\},\qquad B=\{u:xu\in C\}=\partial\Gamma,\qquad A=\{v:xv\in P\}=\partial B,
```
sets of cubics, quadrics and variables, and let $`g=|\Gamma|`$, $`b=|B|`$, $`a=|A|`$. We view $`A`$ as the vertex set of a graph with edge set $`B`$, where $`y^2\in B`$ is a loop at $`y`$. For $`y\in A`$ let $`N(y)=\{z:yz\in B\}`$ and $`\delta(y)=|N(y)|`$, so a loop counts once. The members of $`\Gamma`$ are called triangles. If a triangle is divisible by $`y`$, it equals $`yzz'`$ with $`z,z'\in N(y)`$, not necessarily distinct from each other or from $`y`$. Therefore at most $`\delta(y)(\delta(y)+1)/2`$ triangles are divisible by $`y`$.

Since $`S`$ is robust, every edge divides at least two triangles. This has two consequences.

* $`\delta(y)\ge2`$ for all $`y\in A`$. If $`yz`$ were the only edge at $`y`$, a triangle $`yzv`$ would need $`v\in N(y)=\{z\}`$, which leaves one triangle over $`yz`$.
* If $`B`$ has no loops, then $`\delta(y)\ge3`$ for all $`y\in A`$. An edge $`yz`$ then has two triangles $`yzv,yzv'`$ with $`v,v'\notin\{y,z\}`$.

Counting edges at vertices, with $`l`$ the number of loops,
```math
 2b-l=\sum_{y\in A}\delta(y)\ge2a,\qquad\text{and}\qquad 2b\ge3a\ \text{ if }l=0 .        \tag{4}
```

Let $`S-x`$ be the set of members of $`S`$ not divisible by $`x`$. A cubic $`m\in C`$ not divisible by $`x`$ divides a member of $`S`$ other than $`mx`$, so it is in $`C(S-x)`$. A quadric $`u\in P`$ not divisible by $`x`$ is in $`P(S-x)`$. Indeed $`u`$ divides some $`m\in C`$, and if $`m=ux`$ then $`m`$ divides $`uxv,uxv'\in S`$ with $`v\ne v'`$, and $`uv`$ or $`uv'`$ is a cubic in $`C`$ not divisible by $`x`$. So passing from $`S`$ to $`S-x`$ removes exactly $`g`$ quartics, $`b`$ cubics and $`a`$ quadrics, among them at most one square, namely $`x^2`$. With
```math
 \chi_x=3a+2g-5b=3(a-b)+2(g-b)
```
(the *link value* of $`x`$) we get
```math
 \omega(S)=\omega(S-x)+\chi_x-\tfrac12[x^2\in P],\qquad \lambda(S)=\lambda(S-x)+3b-2a .     \tag{5}
```

**Lemma 5.** If $`\chi_x\ge0`$, there is a nonempty $`\Gamma^*\subseteq\Gamma`$ such that, with $`B^*=\partial\Gamma^*`$, $`A^*=\partial B^*`$ and degrees $`\delta^*`$ counted in $`B^*`$, every $`y\in A^*`$ has $`\delta^*(y)\ge4`$ and
```math
 \chi^*:=3|A^*|+2|\Gamma^*|-5|B^*|\ge\chi_x .
```

*Proof.* Start with $`(A,B,\Gamma)`$ and repeat the following moves on the current vertex set $`A'`$, edge set $`B'\supseteq\partial\Gamma'`$ and triangle set $`\Gamma'`$. The current value is $`\chi'=3|A'|+2|\Gamma'|-5|B'|`$.

1. If some edges divide no triangle in $`\Gamma'`$, delete all these edges, and all vertices that are left without an edge.
2. Otherwise, if some vertex has degree at most three, let $`y`$ be a vertex of least degree $`\delta`$. Delete $`y`$ together with the edges and triangles divisible by $`y`$.

In move 2 no other vertex $`z`$ loses its last edge. Otherwise $`yz`$ is the only edge at $`z`$, and it divides a triangle $`yzv`$ with $`v\in N(z)=\{y\}`$. Then $`y`$ has a loop and $`\delta(y)\ge2>\delta(z)`$, against the choice of $`y`$. So move 2 changes $`\chi'`$ by at least
```math
 5\delta-3-\delta(\delta+1)=(\delta-1)(3-\delta)\ge0,
```
which is at least $`1`$ if $`\delta=2`$.

Consider move 1. Let $`Z`$ be a connected component of the graph formed by the deleted edges, with $`f`$ edges, so at most $`f+1`$ vertices. Its contribution to the change of $`\chi'`$ is at least $`5f-3(f+1)=2f-3`$. This is positive if $`f\ge2`$. If $`f=1`$ and the edge is a loop, the contribution is at least $`2`$. If $`f=1`$ and the edge is $`yz`$ with $`y\ne z`$, the contribution is at least $`-1`$, and it is negative only if $`y`$ and $`z`$ are both left without an edge. In that case $`\{y,z\}`$ with the single edge $`yz`$ and no loop is a component of the current graph. Call this a lone edge.

A lone edge that divides no triangle can only arise in a move 2. At the start every edge divides a triangle, and after move 1 all remaining edges divide triangles. So suppose the lone edge $`yz`$ arises when $`v`$ is deleted in a move 2. Before this move $`yz`$ divided a triangle, which must be $`yzv`$. So $`N(y)=\{z,v\}`$ and $`N(z)=\{y,v\}`$ at that time. By the choice of $`v`$ its degree is at most two, hence $`N(v)=\{y,z\}`$. None of $`y,z,v`$ has a loop, so $`yzv`$ is the only triangle divisible by $`v`$ and this move 2 raised $`\chi'`$ by $`10-3-2=5`$. The next move 1 deletes only the edge $`yz`$. Together the two moves raise $`\chi'`$ by at least $`4`$.

So $`\chi'`$ never drops below its initial value. The process ends with all degrees at least four and $`B'=\partial\Gamma'`$, or with nothing. It remains to exclude the latter. If nothing is left, the final value is $`0`$, so $`\chi_x\ge0`$ forces every change to be $`0`$. Then there is no move 1, and all moves 2 have $`\delta\in\{1,3\}`$. Let $`v`$ be the last vertex deleted. At that time its only edge is the loop $`v^2`$. Initially $`\delta(v)\ge2`$. Let $`y\ne v`$ be the last deleted neighbour of $`v`$. When $`y`$ was deleted, $`N(v)=\{v,y\}`$, so $`y`$ had degree at most two, hence degree one, and $`N(y)=\{v\}`$. So $`y`$ has no loop. Initially $`\delta(y)\ge2`$. Let $`y'`$ be the last neighbour of $`y`$ deleted before $`y`$. When $`y'`$ was deleted, $`N(y)=\{v,y'\}`$, so again $`y'`$ had degree one and $`N(y')=\{y\}`$. At that time $`yy'`$ divided a triangle $`yy'v'`$ with $`v'\in N(y')=\{y\}`$, which needs a loop at $`y`$. This is a contradiction. $`\square`$

We call $`\Gamma^*`$ a *core* of the link of $`x`$ and write $`a^*,b^*,g^*,l^*`$ for the numbers of its vertices, edges, triangles and loops. As in (4), $`2b^*-l^*\ge4a^*`$, so
```math
 b^*\ge2a^*+\tfrac12l^*,\qquad a^*\ge4 .                                         \tag{6}
```

**Lemma 6.** Suppose $`\chi^*\ge1`$.

* If $`a^*=4`$, then $`b^*=10`$ and $`g^*=20`$. So $`\Gamma^*`$ consists of all cubics on $`A^*`$.
* If $`a^*=5`$, then $`b^*\ge14`$. More precisely, let $`t`$ be the number of quadrics on $`A^*`$ missing from $`B^*`$, and let $`\sigma`$ be the number of cubics on $`A^*`$ that are not in $`\Gamma^*`$ although no missing quadric divides them. Then either $`t=0`$ and $`\sigma\le4`$, or $`t=1`$ and $`\sigma\le2`$.
* If $`a^*=6`$, then $`b^*\ge17`$.
* If $`a^*=7`$, then $`b^*\ge15`$.

*Proof.* For $`a^*=4`$ all degrees equal four, so $`b^*=10`$, and $`12+2g^*-50\ge1`$ gives $`g^*=20`$.

For $`a^*=5`$ each vertex lies in at most one missing quadric. So the $`t`$ missing quadrics are pairwise coprime, and no cubic is divisible by two of them. Each divides five cubics on $`A^*`$. Hence $`g^*=35-5t-\sigma`$ and $`\chi^*=15+2(35-5t-\sigma)-5(15-t)=10-5t-2\sigma\ge1`$.

For $`a^*=6`$ let $`t=21-b^*`$ be the number of missing quadrics on $`A^*`$. Each vertex lies in at most two of them, and $`b^*\ge12`$ gives $`t\le9`$. Suppose $`t\ge5`$. Let $`\nu`$ be the sum, over the cubics on $`A^*`$ divisible by at least one missing quadric, of the number of missing quadrics dividing the cubic minus one. Each quadric divides six cubics, so $`g^*\le56-6t+\nu`$ and
```math
 1\le\chi^*\le18+2(56-6t+\nu)-5(21-t)=25-7t+2\nu .
```
A cubic divisible by $`k\ge2`$ missing quadrics is their least common multiple for each two of them, and these two share a vertex. As $`k-1\le\binom k2`$, $`\nu`$ is at most the number of pairs of missing quadrics that share a vertex. Each vertex lies in at most two missing quadrics, so there are at most six such pairs. For $`t\ge6`$ we get $`25-42+12\lt1`$, a contradiction. For $`t=5`$ we need $`\nu\ge11/2`$, so $`\nu=6`$ and every vertex lies in two missing quadrics. But five quadrics have at most ten incidences with vertices, a contradiction. So $`t\le4`$.

For $`a^*=7`$ we have $`b^*\ge14`$. If $`l^*\ge1`$, (6) gives $`b^*\ge15`$. If $`l^*=0`$, all triangles are squarefree and each edge divides at most five of them, so $`3g^*\le5b^*`$ and $`\chi^*\le21+\frac{10}3b^*-5b^*\le21-\frac53\cdot14\lt0`$, a contradiction. $`\square`$

## 6. Some link value is at most zero

Suppose some variable $`x`$ of $`S`$ has $`\chi_x\le0`$. We show $`\omega(S)\le-3/2`$. By induction $`\omega(S-x)\le0`$. If $`S-x`$ has a robust subset, then $`\omega(S-x)\le-3/2`$ and (5) gives the claim. So let $`S-x`$ be peelable.

*Case 1: $`x^2\notin P`$.* Then no triangle is divisible by $`x`$, so $`\Gamma\subseteq C(S-x)`$ by Section 5. Lemma 3(ii) with $`G=\Gamma`$, $`\partial G=B`$ gives $`\omega(S-x)\le-2(g-b)`$. With (5), $`\omega(S)\le3(a-b)`$. By (4), $`b-a\ge l/2\ge1/2`$ if $`l\ge1`$. If $`l=0`$, then $`b-a\ge a/2\ge1/2`$. So $`\omega(S)\le-3/2`$.

*Case 2: $`x^2\in P`$ and $`\chi_x\le-1`$.* Then $`\omega(S)\le0-1-\frac12`$ by (5).

*Case 3: $`x^2\in P`$ and $`\chi_x=0`$.* Take a core as in Lemma 5 and let $`G`$ be the set of its triangles not divisible by $`x`$. Again $`G\subseteq C(S-x)`$. We show $`|G|>|\partial G|`$. Then Lemma 3(ii) gives $`\omega(S-x)\le-2`$, and we are done by (5). Since $`\chi^*\ge0`$, we have $`2g^*\ge5b^*-3a^*`$.

If $`x\notin A^*`$, then $`G=\Gamma^*`$ and $`2(|G|-|\partial G|)=2(g^*-b^*)\ge3(b^*-a^*)>0`$ by (6).

Let $`x\in A^*`$, let $`\delta=\delta^*(x)\ge4`$, and let $`\tau`$ be the number of triangles of the core divisible by $`x`$. Put $`a'=a^*-1`$ and $`b'=b^*-\delta`$. Then $`|G|=g^*-\tau`$ and $`|\partial G|\le b'`$, and $`3\le a'\le11`$. We need $`D:=2(g^*-\tau-b')>0`$. We have
```math
 D\ge5(b'+\delta)-3(a'+1)-2\tau-2b'=3b'+5\delta-3a'-3-2\tau .                    \tag{7}
```
Let $`\varepsilon=1`$ if $`x^2\in B^*`$ and $`\varepsilon=0`$ otherwise. The other vertices have degree at least four, and $`\delta-\varepsilon`$ of them are neighbours of $`x`$. So $`2b'\ge4a'-(\delta-\varepsilon)`$.

If $`\varepsilon=0`$, no triangle is divisible by $`x^2`$, so $`\tau\le b'`$. Then (7) gives $`D\ge b'+5\delta-3a'-3\ge\frac92\delta-a'-3\ge15-11>0`$.

If $`\varepsilon=1`$, then $`\tau\le b'+\delta`$, since $`xu\mapsto u`$ maps the triangles divisible by $`x`$ into $`B^*`$. Then (7) gives
```math
 D\ge b'+3\delta-3a'-3\ge\tfrac52(\delta-1)-a' .
```
This is positive if $`\delta\ge6`$, and if $`\delta=5`$ and $`a'\le9`$. Also $`\tau\le\delta(\delta+1)/2`$, and (7) gives
```math
 D\ge3b'+5\delta-3a'-3-\delta(\delta+1)\ge3a'+\tfrac52\delta-\tfrac32-\delta^2 .
```
For $`\delta=4`$ this is $`3a'-\frac{15}2>0`$. For $`\delta=5`$ it is $`3a'-14`$, which is positive if $`a'\ge5`$. So $`D>0`$ in all cases.

## 7. All link values are positive

Now suppose $`\chi_x\ge1`$ for every variable $`x`$ of $`S`$. Fix a core for each $`x`$, with $`\chi^*\ge\chi_x\ge1`$, and write $`A_x^*`$ for its vertex set. Lemma 6 applies.

**7.1. Each $`x`$ lies in $`A_x^*`$.** Suppose $`x\notin A_x^*`$. The subset $`S_0=\{x\gamma:\gamma\in\Gamma^*\}`$ of $`S`$ has the $`b^*+g^*`$ cubics $`xB^*\cup\Gamma^*`$ and the $`a^*+b^*`$ quadrics $`xA^*\cup B^*`$. If $`a^*=4`$, these are $`30`$ cubics in five variables, against (H1). If $`a^*\ge5`$, then by $`2g^*=\chi^*+5b^*-3a^*`$
```math
 \lambda(S_0)=b^*+3g^*-2a^*=\tfrac{17}2b^*-\tfrac{13}2a^*+\tfrac32\chi^* .
```
This is at least $`88`$ for $`a^*=5`$, $`107`$ for $`a^*=6`$ and $`83`$ for $`a^*=7`$. For $`a^*\ge8`$ it is at least $`\frac{21}2a^*\ge84`$ by (6). All this contradicts (H2) and Lemma 1.

In particular $`x^2\in P`$ for every variable $`x`$ of $`S`$, and $`d(x^2)\ge\delta^*(x)\ge4`$, since $`xy\in B^*`$ means that $`x^2y\in C`$.

**7.2. A formula for $`\lambda`$.** For a variable $`x`$ of $`S`$ let $`a_x,b_x`$ be the numbers of vertices and edges of its full link, $`l_x`$ the number of loops, and
```math
 q(x)=b_x-a_x-\tfrac12l_x+\tfrac32d(x^2)+[x^3\in C]-1 .
```
Then $`\lambda(S)=\sum_xq(x)`$. To see this let $`c_i`$ be the number of cubics in $`C`$ with exactly $`i`$ different variables and $`n`$ the number of variables of $`S`$. Then $`\sum b_x=3c_3+2c_2+c_1`$ and $`\sum l_x=\sum d(x^2)=c_2+c_1`$, because $`l_x`$ counts the $`y`$ with $`xy^2\in C`$. Moreover $`\sum a_x=2p-n`$, since all $`n`$ squares are in $`P`$. The sum is $`3c_3+3c_2+3c_1-2p=3c-2p`$.

**7.3. Lower bounds.** Compare the full link of $`x`$ with its core. Let $`R=A\setminus A_x^*`$, and let $`E_R`$ and $`l_R`$ be the numbers of edges and loops of $`B`$ that meet $`R`$. By Section 5, $`2|R|\le\sum_{y\in R}\delta(y)\le2E_R-l_R`$. Further edges of $`B`$ within $`A_x^*`$ only help. Hence
```math
 b_x-a_x-\tfrac12l_x\ge b^*-a^*-\tfrac12l^*,\qquad 3b_x-2a_x\ge3b^*-2a^* .        \tag{8}
```

* *$`a^*=4`$.* Let $`D=A_x^*\ni x`$. By Lemma 6, $`x\gamma\in S`$ for all cubics $`\gamma`$ on $`D`$. The set $`S_D`$ of these quartics satisfies $`C(S_D)=\{\text{all }20\text{ cubics on }D\}`$. We call $`D`$ a *full quadruple*. Here $`q(x)\ge10-4-2+6+1-1=10`$ and $`3b_x-2a_x\ge22`$.
* *$`a^*=5`$.* Count the cubics of $`C`$ on the five variables $`A_x^*`$. At least $`b^*=15-t`$ of them are divisible by $`x`$, and the others include the triangles of the core not divisible by $`x`$. If $`t=0`$, there are at least $`20-\sigma\ge16`$ of these, in total $`31`$, against (H1). So $`t=1`$ and $`\sigma\le2`$. If $`x`$ divides the missing quadric, there are at least $`20-\sigma\ge18`$ of these, in total $`32`$, against (H1). So $`x`$ does not divide it. Hence $`\delta^*(x)=5`$, $`x^3\in C`$ and $`d(x^2)\ge5`$. With $`l^*\le5`$ we get $`q(x)\ge14-5-\frac52+\frac{15}2+1-1=14`$, and $`3b_x-2a_x\ge32`$.
* *$`a^*=6`$.* With $`l^*\le6`$ we get $`q(x)\ge17-6-3+6-1=13`$, and $`3b_x-2a_x\ge39`$.
* *$`a^*\ge7`$.* By (6), $`q(x)\ge a^*+6-1\ge12`$ and $`3b_x-2a_x\ge4a^*\ge28`$.

So $`q(x)\ge10`$ and $`3b_x-2a_x\ge22`$ always. A variable outside all full quadruples has $`a^*\ge5`$ and $`q(x)\ge12`$. We call it *free*. We use $`\sum_xq(x)=\lambda(S)\le75`$ throughout.

**7.4. At least two full quadruples.** Let $`D\ne D'`$ be full quadruples. The set $`S_D\cup S_{D'}`$ has the cubics on $`D`$ and those on $`D'`$, and the corresponding quadrics. If $`|D\cap D'|=3`$, these are $`20+20-10=30`$ cubics on five variables, against (H1). If $`|D\cap D'|`$ is $`1`$ or $`0`$, then $`\lambda(S_D\cup S_{D'})`$ is $`3\cdot39-2\cdot19=79`$ or $`80`$, against (H2). So $`|D\cap D'|=2`$ and
```math
 \lambda(S_D\cup S_{D'})=3\cdot36-2\cdot17=74 .
```
If a variable $`v\notin D\cup D'`$ occurs in $`S`$, then $`S-v`$ contains $`S_D\cup S_{D'}`$, and by (5) $`\lambda(S)\ge74+22`$, a contradiction. So $`S`$ has only the six variables of $`D\cup D'`$. Call a quadric *mixed* if it is $`zz'`$ with $`z\in D\setminus D'`$ and $`z'\in D'\setminus D`$. A cubic on $`D\cup D'`$ that is neither on $`D`$ nor on $`D'`$ is divisible by one or two mixed quadrics. Suppose $`C`$ contains $`n'\ge1`$ such cubics, and let $`i'`$ be the number of mixed quadrics in $`P`$. A mixed quadric $`u\in P`$ divides at least two cubics in $`C`$. Indeed it divides some $`uv\in C`$, which divides $`uvv_1,uvv_2\in S`$ with $`v_1\ne v_2`$, so $`uv_1,uv_2\in C`$. Hence $`2i'\le2n'`$ and $`n'\ge2`$, and $`\lambda(S)=74+3n'-2i'\ge74+n'\ge76`$, a contradiction. So $`C`$ consists of the cubics on $`D`$ and on $`D'`$, no member of $`S`$ is divisible by a mixed quadric, and $`s\le35+35-5=65`$. With $`p=17`$, $`c=36`$ and $`\ell=6`$,
```math
 \omega(S)\le51+130-180-3=-2 .
```

**7.5. Exactly one full quadruple $`D`$.** If $`S`$ has only the variables of $`D`$, then $`p=10`$, $`c=20`$, $`s\le35`$ and $`\ell=4`$, so $`\omega(S)\le30+70-100-2=-2`$. Otherwise all variables outside $`D`$ are free. Let $`n`$ be the number of variables of $`S`$.

If $`n=5`$, let $`x`$ be the free variable. Its core has the five vertices $`D\cup\{x\}`$, so at least $`14`$ cubics of $`C`$ are divisible by $`x`$. With the $`20`$ cubics on $`D`$ this contradicts (H1).

If $`n=6`$, let $`x,y`$ be the free variables. Their cores have five or six vertices, so $`b_y\ge14`$ and $`3b_x-2a_x\ge32`$. The cubics of $`S-x`$ include the $`20`$ cubics on $`D`$ and the $`b_y-d(xy)\ge14-6`$ cubics of $`C`$ divisible by $`y`$ and not by $`x`$. Its quadrics are among the $`15`$ quadrics in five variables. So $`\lambda(S-x)\ge3\cdot28-2\cdot15=54`$ and $`\lambda(S)\ge54+32`$, a contradiction.

If $`n\ge7`$, then $`\lambda(S)\ge4\cdot10+3\cdot12=76`$, a contradiction.

**7.6. No full quadruple.** All variables are free, so $`n\ge5`$. If $`n\ge7`$, then $`\lambda(S)\ge7\cdot12`$. If $`n=6`$, all cores have five or six vertices and $`\lambda(S)\ge6\cdot13=78`$. Both are contradictions. If $`n=5`$, all cores have five vertices. For each variable $`x`$ at least $`14`$ of the $`15`$ cubics divisible by $`x`$ are in $`C`$. Every missing cubic is divisible by some $`x`$, so at most five are missing and $`c\ge30`$, against (H1).

So $`\omega(S)\le-2`$ whenever all $`\chi_x\ge1`$. This completes the proof of Proposition 4 and of the theorem. $`\square`$

## 8. Remark

The example of Section 1 has $`\lambda(S)=3\cdot74-2\cdot75=72`$, so it satisfies (H2). It violates (H1), since $`34`$ of the $`35`$ cubics on $`a_1,\ldots,a_5`$ belong to $`C(S)`$. In twelve variables Lemma 2 rules this out.
