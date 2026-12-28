# Sharp size thresholds for the intersecting shadow inequality

OpenAI Codex and Cinna Davis · 27 December 2026 · [Research record](https://github.com/1337isnot1337/solved-conjectures/issues/3434)

[Frankl and Katona, Problem 7.4](https://real.mtak.hu/221015/1/1-s2.0-S0097316521001096-main.pdf#page=20) ask how large a $`t`$-intersecting family has to be for their strengthened shadow inequality to hold. We give the least sufficient constant by a finite formula. In positive degree it is rational and depends only on the width, the intersection requirement and the depth of the shadow. We prove the inequality at the constant itself.

## 1. The formula

Write $`[n]=\{1,\ldots,n\}`$ with $`[0]=\varnothing`$. A family is $`t`$-intersecting if any two of its members, possibly equal, have at least $`t`$ common points. For a family of $`a`$-sets, called a family of rank $`a`$, write $`\partial^j`$ for its shadow of rank $`a-j`$. This consists of all $`(a-j)`$-sets contained in a member.

Fix integers $`k>t\ge1`$, $`1\le j\le t`$ and $`0\le w\le k-t-1`$. Put
```math
 b=w+1,\qquad d=t+b,\qquad m=t+2b,\qquad s=k-d,\qquad
 C=\binom md.
```
Set
```math
 \gamma=\frac{\binom{m-2}{d-1-j}}{\binom{m-2}{d-1}},
 \qquad D(\mathcal A)=\gamma|\mathcal A|-|\partial^j\mathcal A|.
 \tag{1}
```
We use the width ratio of [equation (2.7)](https://arxiv.org/pdf/2101.03015#page=7), as used in the deduction of (7.8). The abbreviation at the start of Section 7 has a misprint. Its printed top argument $`t+2(\ell-t)`$ would give an undefined ratio at $`\ell=0`$.

Let $`M(n)`$ be the maximum size of a $`t`$-intersecting family $`\mathcal F\subseteq\binom{[n]}k`$ with $`D(\mathcal F)>0`$. Take the maximum to be zero when there is no such family. We seek the least nonnegative $`c`$ such that for all sufficiently large $`n`$,
```math
 M(n)\le c\binom ns.
 \tag{2}
```
If $`j=t`$, then $`\gamma=1`$ and Katona's intersecting shadow theorem gives $`M(n)=0`$. Henceforth $`1\le j\lt t`$. The width $`w=k-t`$ lies outside (2), since it would give $`s=-1`$. Its shadow inequality holds without a size condition by the same theorem.

**Theorem 1.** Suppose $`s\ge1`$. Let $`K`$ be the maximum of $`C`$ and the numbers
```math
 |\mathcal A|+
 \frac{D(\mathcal A)}
 {|\partial^j\mathcal B|/|\mathcal B|-\gamma}
 \tag{3}
```
for pairs of nonempty families on $`[m]`$ satisfying

* $`\mathcal A`$ has rank $`d`$ and $`D(\mathcal A)>0`$,
* $`\mathcal B`$ has one rank $`\ell`$ in $`t\le\ell\lt d`$ and $`D(\mathcal B)\lt0`$,
* $`\mathcal A\cup\mathcal B`$ is $`t`$-intersecting.

Then
```math
 \lim_{n\to\infty}\frac{M(n)}{\binom ns}=K,\qquad
 M(n)\le K\binom ns\quad\text{for all sufficiently large }n.
 \tag{4}
```
In fact $`K\lt 2C`$. For $`w=0`$ we have $`K=C=t+2`$.

**Theorem 2.** For $`s=0`$, the maximum $`M(n)`$ is eventually the integer $`K_0`$ in Section 6, also given by a finite formula on $`[m]`$. It satisfies $`C\le K_0\lt 2C`$. If one constant $`c(k,t,j)`$ is required to work for all the widths in (2), its least value is $`K_0`$ computed at $`d=k`$.

The two families in (3) play different roles. One gives a positive difference in (1). The other can be extended over a smaller set of outside points to use up that difference. For the upper bound we must explain why *one pair* suffices to control all the different sections of an arbitrary family. We will first separate sets by their last $`s`$ points. Most of the sections obtained this way fit into a single $`t`$-intersecting family of rank $`d`$.

## 2. Two facts about initial segments

We may left-shift any family of a fixed rank. For $`x\lt y`$, replace each member containing $`y`$ but missing $`x`$ by its mate with $`x`$ instead of $`y`$ if that mate is absent. Repeat until no shift changes the family, which happens since every change decreases the sum of all entries. This preserves size and $`t`$-intersection. A loss of intersection could only occur between a moved member and an unmoved one containing $`y`$ but missing $`x`$. The latter's mate was present before the shift and would already have given a violation with the original of the moved member.

Shifting does not increase the shadow size. The shadow after a shift is contained in the same shift of the old shadow. Indeed a newly covered subset has moved from $`y`$ to $`x`$ with its covering member. If a covered subset contains $`y`$ but misses $`x`$, its covering member either contains both points or has a mate present, so the subset's mate was covered too. Subsets containing both or neither cannot be newly covered. Thus it suffices for upper bounds on $`M(n)`$ to treat shifted families.

**Prefix lemma.** If $`X,Y`$ belong to a shifted $`t`$-intersecting family, there is a prefix $`[r]`$ with
```math
 |X\cap[r]|+|Y\cap[r]|\ge r+t.
 \tag{5}
```
In particular for a family of rank $`a`$ its traces on $`[2a-t]`$ are $`t`$-intersecting.

To see this, list the common points in increasing order. If (5) fails, then at the $`i`$th common point there have been at least $`i-t+1`$ earlier points outside $`X\cup Y`$. Replace in $`X`$ each common point from the $`t`$th on by a different earlier unused point outside the union. The result belongs to the family by shiftedness and meets $`Y`$ in only $`t-1`$ points. This proves (5). In rank $`a`$ its witness satisfies $`r\le2a-t`$, and there must be at least $`t`$ common points in that prefix.

Say $`X`$ hits $`(u,v)`$ if for some $`0\le h\le v`$,
```math
 |X\cap[u+2h]|\ge u+h.
```
A negative $`v`$ allows no hit. The following argument is the restricted shadow method of [Frankl and Katona, Section 2](https://arxiv.org/pdf/2101.03015#page=5).

**Width lemma.** Suppose all members of a uniform family hit $`(u,v)`$, where $`u\ge j`$ and $`v\ge0`$. Its shadow has size at least
```math
 R(u,v)=\frac{\binom{u+2v}{u+v-j}}{\binom{u+2v}{u+v}}
       =\prod_{i=0}^{j-1}\frac{u+v-i}{v+1+i}
 \tag{6}
```
times its size. If $`j\lt u`$ and the family is nonempty of rank greater than $`u+v`$, the inequality is strict.

Partition the family by the last qualifying $`h`$ and by the part outside $`[u+2h]`$. In each part delete $`j`$ points inside the prefix. These shadows are disjoint across the parts. For a larger $`h'`$, a set from the part indexed by $`h`$ has fewer than $`u+h'`$ points in $`[u+2h']`$ and loses $`j`$ of them. If the inside rank is $`a\ge u+h`$, counting incidences gives a ratio at least
```math
 \frac{\binom{u+2h}{a-j}}{\binom{u+2h}a}\ge R(u,h)\ge R(u,v).
```
The first ratio increases strictly with $`a`$. In (6) one may reverse the order of the bottom factors to pair $`u+v-i`$ with $`v+j-i`$. Thus $`R(u,v)`$ decreases with $`v`$, strictly if $`j\lt u`$. In the proposed strict case, equality in the restricted count requires every set to have exactly $`u+v`$ points in $`[u+2v]`$. Deleting one outside point and $`j-1`$ inside gives an additional shadow set. This proves the lemma.

Here is a consequence we will use twice. Let a shifted $`t`$-intersecting family have a member $`X`$ missing $`(t,w)`$. For any other member $`Y`$, if $`|Y\cap[P]|\le d-1`$ and (5) can be witnessed by $`r\le P`$, with $`P\ge m`$, then $`Y`$ hits $`(t+1,w-1)`$. Indeed $`|X\cap[m-2]|\le d-2`$, so for $`m-2\le r\le P`$ the left side of (5) is at most
```math
 d-2+(r-m+2)+d-1=r+t-1.
```
Before $`m-2`$, the walk $`2|X\cap[r]|-r`$ stays below $`t`$, since its first visit to $`t`$ would be a hit. At a witness of (5) the walk for $`Y`$ must therefore reach at least $`t+1`$. Its first visit to $`t+1`$ is at most $`m-3=t+1+2(w-1)`$.

For $`w=0`$ this rules out every such $`Y`$. For $`w\ge1`$, every nonempty uniform collection of these traces on $`[P]`$ has shadow ratio at least
```math
 R(t+1,w-1)=\gamma\frac{w+j}{w}.
 \tag{7}
```
In particular its ratio exceeds $`\gamma`$ by at least $`\gamma j/w`$.

## 3. The constructions

For $`r\ge d`$ write $`\rho_r=\binom r{d-j}/\binom rd`$. Direct cancellation gives
```math
 \frac{\rho_m}{\gamma}=\frac{d}{d-j}\frac{b}{b+j}\lt1,
 \qquad 0\lt 1-\frac{\rho_m}{\gamma}\lt\frac{j}{b+j}.
 \tag{8}
```
The first strict inequality follows from $`d-b=t>j`$. Thus $`\binom{[m]}d`$ has positive difference. All its pairs intersect in at least $`2d-m=t`$ points.

Consider a fixed family $`\mathcal L`$ of rank $`a`$ on $`[m]`$. Extend each member by all $`(k-a)`$-sets on a disjoint set of $`N`$ points. For $`k>a`$ the size and shadow size are
```math
 |\mathcal L|\binom N{k-a},\qquad
 |\partial^j\mathcal L|\binom N{k-a}+O(N^{k-a-1}).
 \tag{9}
```
The error counts shadow sets that have lost at least one outside point. Taking the full rank $`d`$ in (9) with $`N=n-m`$ gives the lower bound $`C`$ in the limit when $`s\ge1`$.

For a pair from (3), choose any
```math
 0\lt x\lt \frac{D(\mathcal A)}{-D(\mathcal B)}.
```
Extend $`\mathcal A`$ on all $`n-m`$ remaining points and $`\mathcal B`$ on just $`N`$ of those points, where
```math
 N=\left\lfloor
 \left(\frac{x(k-\ell)!}{s!}\right)^{1/(k-\ell)}
 n^{s/(k-\ell)}\right\rfloor.
```
Here $`k-\ell>s\ge1`$, so $`N=o(n)`$ and $`\binom N{k-\ell}/\binom ns\to x`$. The two families are disjoint by their different ranks on $`[m]`$. Their union is $`t`$-intersecting. By (9) its difference divided by $`\binom ns`$ is at least $`D(\mathcal A)+xD(\mathcal B)+o(1)>0`$ for large $`n`$. The normalized size tends to $`|\mathcal A|+x|\mathcal B|`$. Letting $`x`$ increase to its upper limit proves the lower bound in (4).

We also record a bound for (3). Simultaneously shift the two families, equivalently shift their union. This does not decrease either difference. The shifted $`d`$-family still has positive difference, so by the width lemma it has a member missing $`(t,w)`$. Apply (5) to this member and a member of the shifted smaller family. The witness has $`r\le d+\ell-t\le m`$. Consequently $`w=0`$ allows no such pair, and for $`w\ge1`$ the original denominator in (3) is at least $`\gamma j/w`$ by (7). Local incidence counting gives $`|\partial^j\mathcal A|\ge\rho_m|\mathcal A|`$. By (8), for every $`w`$,
```math
 K\le C\left(1+\frac w\gamma(\gamma-\rho_m)/j\right)\lt 2C.
 \tag{10}
```

## 4. Sections with a common intersection condition

Let $`s\ge1`$, take $`n\ge P=2k-t=m+2s`$ and let $`\mathcal F`$ be shifted and $`t`$-intersecting with $`D(\mathcal F)>0`$. For each $`s`$-set $`T\subseteq[n]`$ put $`u=\min T`$ and
```math
 \mathcal A_T=\{X\in\binom{[u-1]}d:X\cup T\in\mathcal F\}.
```
The $`T`$ here are exactly the last $`s`$ elements of the corresponding members. The shadow obtained by deleting $`j`$ of the first $`d`$ elements retains those same last elements. Thus
```math
 |\mathcal F|=\sum_T |\mathcal A_T|,\qquad
 D(\mathcal F)\le\sum_T D(\mathcal A_T).
 \tag{11}
```

Call $`T`$ regular if $`u\ge m+3`$ and at most one element of $`T`$ is in $`[P]`$. Write $`\mathcal J`$ for the union of $`\mathcal A_T`$ over regular $`T`$.

**Lemma.** The family $`\mathcal J`$ is shifted and $`t`$-intersecting.

Every shift to an earlier element in $`X\in\mathcal A_T`$ stays in that section. For intersection, the traces of $`\mathcal F`$ on $`[P]`$ are $`t`$-intersecting by (5). A regular section contributes either $`X\cap[P]`$, if $`u>P`$, or $`X\cup\{u\}`$, if $`u\le P`$.

Take two sections with first tail elements $`u\le v`$ and first parts $`X,Y`$. There is nothing to prove if $`u>P`$. Otherwise the trace $`X\cup\{u\}`$ meets the other trace $`Z`$ in at least $`t`$ points. If $`v\le P`$, its element $`v`$ cannot belong to $`X`$. Hence $`|X\cap Y|\lt t`$ would imply $`|X\cap Z|=t-1`$ and $`u\in Z`$. In $`[u-1]`$ there are at most $`d`$ elements of $`Z`$, so at most $`2d-(t-1)=m+1`$ points are used by $`X\cup Z`$ there. Since $`u-1\ge m+2`$, we can shift $`u`$ into an unused earlier position. The new trace meets $`Z`$ in only $`t-1`$ points, a contradiction. ∎

We separate a case in which $`\mathcal F`$ is small. Suppose every member of $`\mathcal J`$ hits $`(t,w)`$. Group the members of $`\mathcal F`$ by their entire outside part $`U=F\setminus[P]`$, keeping the family of traces on $`[P]`$ for each $`U`$. Again the sum of the trace differences bounds $`D(\mathcal F)`$ from above, by deleting only inside $`[P]`$. All traces have size at least $`t`$ by (5).

* Trace ranks greater than $`d`$ account for only $`O(n^{s-1})`$ members, since $`|U|\lt s`$.
* At rank $`d`$ the family of traces at each $`U`$ is a regular section with $`\min U>P`$, or a subfamily of it. Each nonempty one has strictly negative difference by the strict part of the width lemma, since $`d>t+w`$.
* At smaller ranks apply the last observation of Section 2 to $`\mathcal F`$ with prefix $`[P]`$. A member missing $`(t,w)`$ exists since $`D(\mathcal F)>0`$. The smaller ranks are absent if $`w=0`$, and otherwise their differences are strictly negative by (7).

The negative difference per member in the last two cases is bounded away from zero, since there are only finitely many trace families on $`[P]`$. Positivity of the total forces $`|\mathcal F|=O(n^{s-1})`$. This suffices for (4).

Now suppose $`\mathcal J`$ has a member missing $`(t,w)`$. The family
```math
 \mathcal H=\{X\cap[m]:X\in\mathcal J\}
```
is $`t`$-intersecting by the lemma and (5). Every nonempty uniform subfamily $`\mathcal B`$ of $`\mathcal H`$ of rank less than $`d`$ satisfies (7), with no such subfamily if $`w=0`$. Put
```math
 \theta=\max_{\mathcal B}\frac{1}{|\partial^j\mathcal B|/|\mathcal B|-\gamma},
 \qquad 0\le\theta\le\frac{w}{\gamma j},
 \tag{12}
```
using zero for the maximum over an empty collection. Define
```math
 S(\mathcal L)=|\mathcal L|+\theta D(\mathcal L).
```

For every regular $`T`$ we have $`S(\mathcal A_T)\le K`$. In fact, partition $`\mathcal A_T`$ by the part outside $`[m]`$. The sum of $`S`$ on the resulting trace families bounds $`S(\mathcal A_T)`$ from above. Each family of rank less than $`d`$ contributes at most zero by (12). Only the empty outside part can give rank $`d`$. Its contribution is at most $`C`$ if its difference is nonpositive or $`\theta=0`$. Otherwise use (3) with a maximizing $`\mathcal B`$ from (12), possible because all these traces are in the same $`t`$-intersecting family $`\mathcal H`$.

## 5. Paying for the exceptional sections

By (11), $`|\mathcal F|\le\sum_T S(\mathcal A_T)`$. We show that the irregular sections together contribute at most $`K`$ per section on average, for all sufficiently large $`n`$.

First consider a fixed minimum $`u\le m+2`$ and put $`r=u-1`$. The section is empty for $`r\lt d`$. Otherwise incidence counting on $`[r]`$ gives
```math
 S(\mathcal A_T)\le
 G_r:=\binom rd\max\{0,1+\theta(\gamma-\rho_r)\}.
```
Set $`G_r=0`$ for $`r\lt d`$. We claim
```math
 \sum_{r=0}^{m+1} G_r\lt (m+2)C.
 \tag{13}
```
For $`d\le r\le m-1`$ we have $`\rho_r\ge\rho_{m-1}=\gamma d/(d-j)`$. Consequently
```math
 \sum_{r=0}^{m-1}G_r\le\binom m{d+1}=C\frac{b}{d+1}\lt C.
```
Also $`G_m\lt 2C`$ by (8) and (12). For the last term,
```math
 \frac{\rho_{m+1}}{\gamma}
 =\frac{d}{d-j}\frac{b(b+1)}{(b+j)(b+j+1)},
 \qquad
 1-\frac{\rho_{m+1}}{\gamma}
 \le \frac{j}{b+j}+\frac{j}{b+j+1}\le\frac{2j}{b+1}.
```
Using $`w=b-1`$ gives
```math
 G_{m+1}\le C\frac{m+1}{b+1}
 \left(1+\frac{2(b-1)}{b+1}\right)
 \le \frac9{16}(m+1)C,
```
since $`9(b+1)^2-16(3b-1)=(3b-5)^2`$. This proves (13), as $`3+9(m+1)/16\lt m+2`$ for $`m\ge4`$.

There are $`\binom{n-u}{s-1}`$ tails with minimum $`u`$. If $`s=1`$, (13) covers all irregular tails, once each. If $`s\ge2`$, these counts equal $`\binom n{s-1}+O(n^{s-2})`$ for $`1\le u\le m+2`$. Thus (13) saves at least a positive constant times $`n^{s-1}`$ compared with assigning $`C`$ to each such tail. All bounds used in (13) are uniform in (12). Each remaining irregular tail has two or more elements in $`[P]`$, so there are $`O(n^{s-2})`$ of them. Its section lies on $`[P]`$ and has bounded score. The saving exceeds their entire possible excess for large $`n`$. Since $`C\le K`$, this proves (4).

## 6. The constant scale

Here $`d=k`$, $`s=0`$, $`m=2k-t`$. We first bound the size of any shifted family of positive difference. Group it by the part outside $`[m]`$. All trace families of rank less than $`d`$ obey (7) or are absent, by Section 2 and the existence of a member missing $`(t,w)`$. Put $`\theta=w/(\gamma j)`$. These traces have nonpositive score $`S`$. The remaining trace family has rank $`d`$ and contributes at most $`G_m\lt2C`$ as in Section 5. Hence every counterexample has fewer than $`2C`$ members.

Here is an integer formula for $`K_0`$. Fix the colex order on sets of a given size in the positive integers. Of two distinct sets the later one contains the largest point in their symmetric difference. Let $`L_{u,v}(a)`$ count the $`v`$-sets contained in at least one of the first $`a`$ sets of size $`u`$, for $`0\le v\le u`$. Use $`L_{u,v}(0)=0`$ and allow only $`a\le1`$ for $`u=0`$. These integers are computable by the usual binomial representation in the Kruskal–Katona theorem.

Use one integer $`a_X\ge0`$ for every $`X\subseteq[m]`$ with $`t\le|X|\le k`$. Require
```math
 1\le\sum_X a_X\lt 2C,\qquad
 a_X\le1\ \text{if }|X|=k,\qquad
 \{X:a_X>0\}\ \text{is }t\text{-intersecting}.
```
Then $`K_0`$ is the largest $`\sum_X a_X`$ subject also to
```math
 \sum_{\substack{Y\subseteq[m]\\ |Y|\le k-j}}
 \max_{\substack{X\supseteq Y,\ t\le|X|\le k\\ |X|-|Y|\le j}}
 L_{k-|X|,\,k-j-|Y|}(a_X)
 \ \lt\ \gamma\sum_X a_X,
 \tag{14}
```
with empty maxima set to zero. The constraint set is nonempty by (8), using all $`d`$-sets on $`[m]`$.

Indeed for a shifted counterexample set $`a_X`$ equal to the number of members with trace $`X`$ on $`[m]`$. Its nonempty traces satisfy the intersection requirement by (5). For each proposed shadow trace $`Y`$, a trace $`X`$ in the maximum contributes at least the indicated number of outside parts by Kruskal–Katona. Their union has size at least the maximum, giving (14).

Conversely, for each $`X`$ take as outside parts the first $`a_X`$ sets of rank $`k-|X|`$ in colex, using a single common ordering of the points outside $`[m]`$. This uses only finitely many points and works for all sufficiently large $`n`$. The family is $`t`$-intersecting by its traces. Shadows of colex segments are colex segments, so for each $`Y`$ the outside families in the union are nested. Its size is exactly the maximum in (14). This realizes the formula and proves the assertion about $`M(n)`$.

Finally, increasing $`d`$ by one replaces $`C`$ by a number larger by the factor
```math
 \frac{(2d-t+2)(2d-t+1)}{(d+1)(d-t+1)}>2,
```
since $`2d-t+2>2(d-t+1)`$ and $`2d-t+1>d+1`$. Thus all the positive-degree constants are less than the value of $`C`$ at $`d=k`$, and this value is at most $`K_0`$. There are only finitely many widths for fixed $`k,t`$, which proves the common-constant assertion. ∎

## 7. A nonintegral sharp constant

Take $`t=2`$, $`j=1`$, $`w=5`$ and any $`k\ge9`$. We show that
```math
 K=3007+\frac1{35}>\binom{14}8=3003.
```
Here $`d=8`$, $`m=14`$ and $`\gamma=7/6`$. Let $`\mathcal B`$ consist of one seven-set $`Y`$. Take as $`\mathcal A`$ all eight-sets meeting $`Y`$ in at least two points. This excludes seven eight-sets, the complements of the six-subsets of $`Y`$. The only seven-set absent from $`\partial\mathcal A`$ is the complement of $`Y`$. The pair satisfies the intersection condition, and
```math
 D(\mathcal A)=\tfrac76\cdot2996-3431=\tfrac{193}3,
 \qquad
 2996+\frac{193/3}{7-7/6}=3007+\frac1{35}.
```

For the upper bound take any pair in (3). Write $`R=|\partial\mathcal B|/|\mathcal B|`$, so $`R\ge7/5`$ by (7) and Section 3. Let $`\mathcal D`$ consist of the complements of the eight-sets outside $`\mathcal A`$. Put $`q=|\mathcal D|`$ and let $`p`$ count the seven-sets all of whose six-subsets lie in $`\mathcal D`$. By complementation, $`p`$ counts the missing members of $`\partial\mathcal A`$ in the full seventh layer. Subtracting $`C`$ from (3) now gives
```math
 \frac{143/2+p-Rq}{R-7/6},
 \qquad
 \tfrac76\binom{14}8-\binom{14}7=\tfrac{143}2.
 \tag{15}
```
Every six-set containing all but at most one point of some member of $`\mathcal B`$ belongs to $`\mathcal D`$. In particular $`q\ge7`$, by extending a member to a seven-set and taking its six-subsets.

Write $`q=\binom x6`$ for real $`7\le x\le14`$. We use the [Lovász form of Kruskal–Katona](https://arxiv.org/pdf/0806.2023#page=1). A family of $`\binom ya`$ sets of rank $`a`$, with $`y\ge a`$, has at least $`\binom y{a-1}`$ sets in its shadow. Applying this to the seven-sets counted by $`p`$ gives $`p/q\le(x-6)/7`$, also valid for $`p=0`$.

If $`q\ge84=\binom96`$, then
```math
 Rq-p\ge\binom x6\left(\frac75-\frac{x-6}7\right)>\frac{143}2.
```
Indeed on $`[9,14]`$ the middle expression is a product of positive affine factors up to a positive multiplier. Its logarithm is concave, so the minimum is at an endpoint. The endpoint values are $`84\cdot34/35`$ and $`3003\cdot9/35`$. Thus (15) is negative.

Suppose $`q\lt84`$. If $`\ell\le5`$, extend a member of $`\mathcal B`$ to a five-set. All six-sets meeting this five-set in at least four points lie in $`\mathcal D`$, giving $`q\ge5\binom92+9=189`$. If $`\ell=6`$, a single member gives $`q\ge1+6\cdot8=49`$. All nine six-sets containing any given member of $`\partial\mathcal B`$ belong to $`\mathcal D`$, whence $`6q\ge9|\partial\mathcal B|`$. This forces $`|\partial\mathcal B|\lt56=\binom85`$, so $`|\mathcal B|\lt\binom86`$ and $`R\ge2`$ by Kruskal–Katona. Hence $`Rq-p\ge49(2-3/7)=77`$, again enough.

It remains to handle $`\ell=7`$. Here $`\partial\mathcal B\subseteq\mathcal D`$. Writing $`|\mathcal B|=\binom y7`$ gives $`y\le x`$ and $`R\ge7/(x-6)`$. For $`28=\binom86\le q\lt84`$ we have
```math
 Rq-p\ge f(x):=\binom x6\frac{(13-x)(x+1)}{7(x-6)}
 \ge f(8)=90.
```
In fact, for $`8\le x\le9`$,
```math
 (\log f)'(x)=\sum_{i=0}^5\frac1{x-i}-\frac1{13-x}
 +\frac1{x+1}-\frac1{x-6}
 \ge\frac69-\frac14+\frac1{10}-\frac12=\frac1{60}.
```

Finally let $`q\lt28`$, so $`h=|\mathcal B|\le7`$ and $`p/q\le2/7`$. Two distinct seven-sets share at most one six-subset. Thus $`q\ge|\partial\mathcal B|\ge7h-\binom h2`$. For $`h=2,3`$ we have $`q\ge13`$ and $`R\ge6`$. For $`4\le h\le7`$ we have $`q\ge22`$ and $`R\ge4`$. Both $`13(6-2/7)`$ and $`22(4-2/7)`$ exceed $`143/2`$. For $`h=1`$ we have $`R=7`$. If $`q\ge8`$ then $`Rq-p\ge8(7-2/7)>48`$, while for $`q=7`$ we have $`p\le1`$ by Kruskal–Katona. Thus at this fixed $`R`$ the maximum in (15) occurs at $`q=7`$, $`p=1`$, as in the construction. ∎
