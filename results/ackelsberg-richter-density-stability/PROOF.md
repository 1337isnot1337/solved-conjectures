# Stability for the inverse theorem on density sumsets

## Statement

Write $`[M]=\{1,\ldots,M\}`$, $`d_M(S)=|S\cap[M]|/M`$ and $`d(S)=\lim_{M\to\infty}d_M(S)`$ when the limit exists. For a sequence $`\mathbf N=(N_s)`$ tending to infinity, write $`d_{\mathbf N}`$ for the limit just along that sequence. All sets of integers below consist of positive integers unless indicated otherwise.

**Theorem.** Fix $`\alpha,\beta>0`$ with $`\sigma=\alpha+\beta\lt1`$. For every $`\epsilon>0`$ there exists $`\delta>0`$ with the following property. Suppose
```math
 d(A)=\alpha,\qquad d(B)=\beta,\qquad
 \sigma\le d_{\mathbf N}(A+B)\le\sigma+\delta,
```
and $`B`$ meets every residue class modulo every positive integer. There are sets $`A',B'`$ and a subsequence $`\mathbf N'`$ of $`\mathbf N`$ such that
```math
 d(A')=\alpha,\qquad d(B')=\beta,\qquad d(A'+B')=\sigma,
 \qquad d_{\mathbf N'}(A\triangle A')\le\epsilon,\qquad
 d_{\mathbf N'}(B\triangle B')\le\epsilon.
```

In fact one can use one of the following two pairs. The notation $`x\bmod h`$ in the descriptions denotes a whole residue class in the positive integers.

* For some $`h\ge1`$, $`A'`$ is an irrational rotation interval within $`x\bmod h`$. The set $`B'`$ consists of all classes except $`y\bmod h`$, together with a rotation interval of the same frequency inside that class. Both intervals have positive length.
* For some $`h\ge2`$, $`\beta=1-1/h`$, $`A'=A`$ lies in a single residue class modulo $`h`$, and $`B'`$ consists of all classes except one, together with one point of the remaining class.

This answers [Ackelsberg and Richter, Question 16.7](https://arxiv.org/pdf/2604.12864v1#page=113) affirmatively. Their requested equality only concerns the subsequence, and they do not prescribe the two new densities. The condition on meeting all classes applies to the input $`B`$.

The [linear estimate](LINEAR.md) bounds the change by a constant times the density excess when the latter is sufficiently small. The [finite comparison](COMPARISON.md) gives a direct proof of the local inputs used below.

## Proof strategy

Write AR for [Ackelsberg and Richter](https://arxiv.org/abs/2604.12864v1). We use their intermediate scales and a finite inverse argument following their Sections 4 and 10. One interval near the beginning of a long sample suffices. It gives a model of the local first summand and of the prefix of the second summand. There are two possibilities.

When the sum misses an arc, translates of that gap by **all** small elements of $`A`$ have to fit inside the complement of the local $`B`$. Their total available length forces the whole prefix of $`A`$ into one arc. The opposite inclusions constrain the prefix of $`B`$. We then check that the resulting rotation cannot degenerate to a rational one.

When the exceptional part of the prefix of $`B`$ is sparse, we reverse the local comparison as in AR Section 11. Nearly equal translates by a complete system of residues give the small-modulus information needed in the reverse direction. The location of the missing class is forced by the original prefix.

## 1. A cyclic input

We record a sequential form of the finite argument so that the densities in the finite groups can approach $`\alpha,\beta`$ from either side. Use normalized counting measure $`\mu`$ on cyclic groups $`G=\mathbb Z/Q\mathbb Z`$ with $`Q\to\infty`$. Suppose
```math
 \mu(X)\to a>0,\qquad \mu(Y)\to b>0,\qquad
 \mu(X+Y)\le a+b+o(1),\qquad a+b\lt1,
```
and $`Y`$ meets every coset of every subgroup of bounded index, eventually for each bound.

After passing to a subsequence there is a fixed $`h\mid Q`$ and fixed residues $`x,y\bmod h`$ such that $`X`$ is contained in $`x\bmod h`$ and $`Y`$ misses only $`o(Q)`$ points outside $`y\bmod h`$. Put
```math
 u=ha,\qquad v=hb-h+1.
```
Then $`u>0`$, $`v\ge0`$, $`u+v\lt1`$. If $`v>0`$, there is a character $`t\mapsto t\theta`$ from $`G`$ to $`\mathbb T=\mathbb R/\mathbb Z`$ whose restriction to $`hG`$ has order tending to infinity, and closed arcs $`I,J`$ of lengths tending to $`u,v`$, respectively, such that
```math
 t\in X\ \Longrightarrow\ t\theta\in I,\qquad
 t\in Y,\quad t\equiv y\pmod h\ \Longrightarrow\ t\theta\in J .
```

**Proof of the cyclic input.** Use [Griesmer, Theorem 1.15 and Definitions 1.13–1.14](https://arxiv.org/pdf/1807.01694#page=5) with tolerance tending to zero sufficiently slowly. For each fixed tolerance the permitted sum excess is positive and the subgroup index bound is finite, so we can ensure the hypothesis on the sum and that $`Y`$ meets all cosets up to that index bound. Denote the returned subgroup by $`K`$.

* In (I), $`X+Y+K=G`$, so near periodicity would make the sum density tend to one.
* In (III), $`Y`$ lies in one coset of $`K`$, hence $`K=G`$. A finite group cannot map onto the circle. The two parallel cyclic progressions given by the theorem yield the two arcs, with $`h=1`$. The quotient orders must tend to infinity. A bounded order along a subsequence would make the progression containing $`Y`$ the whole group, contradicting its size $`(b+o(1))Q`$.
* In (II), any nonempty periodic part of $`X`$ contains all but $`o(|K|)`$ points of some coset. Translating it by $`Y`$ would give density tending to one. Thus $`X`$ lies in one coset, the index $`h_0`$ of $`K`$ is bounded by $`1/\mu(X)`$, and $`h_0\ge2`$ because a periodic part must be nonempty. Apart from its exceptional coset, $`Y`$ fills every coset up to a total of $`o(|K|)`$ omissions. Pass to a subsequence with fixed index and cosets. Translate the two exceptional sections into $`K`$. Their densities there tend to $`h_0a`$ and $`h_0b-h_0+1`$. If the latter is zero we are done. Otherwise their sum has at most the sum of their sizes plus $`o(|K|)`$ by (II). The second section still meets all bounded-index cosets in $`K`$, since the indices in $`G`$ increase only by the fixed factor $`h_0`$.

Repeat inside $`K`$ in the last case. Each descent at least doubles the limiting first density, so the process terminates. The successive indices multiply and the missed points outside the final exceptional coset total $`o(Q)`$. A character on $`hG`$ extends to $`G`$ by taking a value on $`1`$ whose $`h`$-fold multiple is the prescribed value on $`h`$. Translations only shift the arcs. This proves the input.

We also use the direct finite Kneser bound. If one summand meets every coset of every subgroup of index at most $`D`$, a nonempty pair has sum density at least
```math
 \min\{1,\mu(X)+\mu(Y)-1/D\}.
```
Indeed a stabilizer of index at most $`D`$ gives the full sum, and otherwise Kneser's loss is at most the density of that stabilizer. See [AR, Theorem 4.4](https://arxiv.org/pdf/2604.12864v1#page=12).

## 2. One early window and its modulus

Suppose the theorem including the stated alternatives fails for some $`\epsilon`$. For $`i\to\infty`$ choose counterexamples $`A_i,B_i,\mathbf N_i`$ with excess at most $`1/i`$. Suppress $`i`$ and write $`C=A+B`$, $`N=N_s`$. First let $`s\to\infty`$ for each fixed $`i`$, passing freely to subsequences of $`\mathbf N_i`$, then let $`i\to\infty`$. Below $`o(1)`$ means an error whose absolute value has inner limsup tending to zero in the outer limit. Write $`o_s(1)`$ for an error tending to zero at each fixed $`i`$. In particular every finite collection of fixed shifts chosen for an individual pair is negligible relative to any length tending to infinity in the inner limit.

Here and below we use sequential compactness in this order. For clarity, an assertion of approximation by the models in Section 1 with errors $`o(1)`$ and orders tending to infinity follows from that sequential lemma as follows. For any fixed accuracy $`1/k`$, require the stated coset and arc approximations to that accuracy, and order at least $`k`$ in the arc case. Only indices $`h\le 2/\alpha`$ with $`v=h\beta-h+1\ge0`$ need be considered. If the models failed for infinitely many outer indices and arbitrarily large inner indices at each, we could select one failure per row with the input errors tending to zero and coset tests up to an increasing bound. This would contradict Section 1. Thus one can use $`k=k_i\to\infty`$ sufficiently slowly. The same selection argument applies to other sequential estimates below. We stabilize finite choices first within rows and then across rows.

Pass to a sequence with $`N_{s-1}/N_s\to0`$. Choose an intermediate length $`H=H_s`$ with $`H\to\infty`$ and $`H/N\to0`$ so that AR Theorem 9.1 is available in both directions and, uniformly on integer intervals $`L\subseteq[2N]`$,
```math
 |A\cap L|=\alpha|L|+o_s(H),\qquad
 |B\cap L|=\beta|L|+o_s(H).
```
Indeed the largest absolute prefix discrepancy up to $`2N`$ for either set is $`E_s=o_s(N)`$ by natural density. Use $`\lceil\sqrt{N(1+E_s)}\rceil`$ and $`N`$ as the lower and upper scales in [AR, Theorem 8.7](https://arxiv.org/pdf/2604.12864v1#page=55), first for $`1_A`$, then inside the resulting range for $`1_B`$. Choose an intermediate scale strictly between the last two bounds in the sense of vanishing ratios. It is $`U^2`$ good for both sets, and $`E_s=o_s(H)`$.

Put $`W_L=\{0,\ldots,L-1\}`$. By [AR, Theorem 9.1](https://arxiv.org/pdf/2604.12864v1#page=62), for all but $`o_s(N)`$ starts $`1\le n\le N`$ there is a modulus $`Q`$ with $`H\le Q=(1+o_s(1))H`$, divisible by all integers up to a bound tending to infinity, and subsets
```math
 X\subseteq(A-n)\cap W_Q,\qquad Y\subseteq B\cap[H]
```
missing $`o_s(H)`$ points of their respective sets. Taking residues and using representatives in $`W_Q`$,
```math
 |(X+Y\bmod Q)\setminus ((C-n)\cap W_Q)|=o_s(H).
```
Here $`Y`$ still meets all residue classes modulo each bounded modulus by the last clause of that theorem. The possible endpoint $`H=Q`$ in $`Y`$ represents zero with no collision. We can omit the initial $`N_{s-1}`$ starts.

Consequently
```math
 c(n)=\frac{|(C-n)\cap W_H|}{H}\ge\sigma-o_s(1)
```
at these starts, by the direct finite bound and the interval discrepancies. The mean of $`c(n)`$ over $`[N]`$ is at most $`\sigma+1/i+o_s(1)`$, by shifting endpoints by at most $`H`$. Thus $`c(n)=\sigma+o(1)`$ off $`o(N)`$ exceptions. In particular we can select a start $`n=o(N)`$ satisfying both the cyclic comparison and this estimate. For example the proportion above $`\sigma+i^{-1/3}`$ is at most $`i^{-2/3}+o_s(1)`$, so we can look in the first $`i^{-1/3}N`$ starts.

Apply Section 1 to this comparison with $`a=\alpha,b=\beta`$. Fix $`h,x,y`$ after extraction and put
```math
 u=h\alpha,\qquad v=h\beta-h+1,\qquad
 w=1-u-v=h(1-\sigma)>0,\qquad z=x+y\bmod h.
```
Residues in the local sets $`A-n,B-n,C-n`$ refer to their coordinates after subtracting $`n`$. In particular $`x`$ is a local coordinate, whereas $`y`$ describes the original prefix of $`B`$.

## 3. The positive interval case

Assume $`v>0`$. Let $`\theta=\theta_{i,s}`$ and $`I,J`$ be the character and arcs from Section 1. Within $`W_Q`$ the local $`A-n`$ differs by $`o(H)`$ points from
```math
 \{t:t\equiv x\pmod h,\ t\theta\in I\}.
```
Indeed the character is uniform on a translated grid of growing order inside each class, and the model has the correct size. Also $`C-n`$ differs by $`o(H)`$ points from
```math
 \{t:t\not\equiv z\pmod h\}
 \;\cup\; \{t:t\equiv z\pmod h,\ t\theta\in I+J\}.
```
To see this, the cyclic sum is contained in the displayed model, has density at least $`\sigma-o(1)`$, and lies in the actual local sum with $`o(H)`$ exceptions. Both the model and the actual local sum have density $`\sigma+o(1)`$. We may replace $`W_Q`$ by $`W_H`$ in these comparisons.

### Distribution on shorter intervals

For each fixed positive integer $`q`$ we claim
```math
 H\|q\theta\|_{\mathbb T}\longrightarrow\infty .
 \qquad (1)
```
If this fails, take a diagonal sequence of rows and sufficiently late columns with the product bounded. After extraction $`\theta=p/q+\lambda_s/H`$ modulo one, with $`\lambda_s`$ converging to a finite limit. That limit is nonzero. Indeed $`Q\theta=0`$ in the circle and the character order tends to infinity, so $`\|q\theta\|_{\mathbb T}\ge 1/Q`$ eventually. We may also take a limit of $`I`$.

On each class modulo $`hq`$ the phase has a fixed rational part and a drift linear in $`t/H`$. Divide $`[0,1]`$ at the finitely many crossings of endpoints of the limiting arc by any of these limiting phases. On every closed subinterval of positive length inside any resulting open piece, the model for $`A-n`$ is a fixed union of classes modulo $`hq`$ for all sufficiently large indices. At least one class is present by the uniform interval discrepancy in Section 2 and $`\alpha>0`$. Hence on that subinterval the actual set fills one class up to $`o(H)`$ omissions. For each row choose representatives in $`B`$ of all classes modulo $`hq`$. They may depend on the row, but in choosing late columns we ensure that their maximum is $`o(H)`$. Their translates fill all classes of the corresponding local sum up to $`o(H)`$ omissions and end effects. Taking subintervals covering arbitrarily close to the full length gives $`c(n)\to1`$, a contradiction. This proves (1).

Choose $`\tau_i>0`$ tending to zero sufficiently slowly, and put $`L=\lfloor\tau_i H\rfloor`$. Then $`L\|q\theta\|_{\mathbb T}\to\infty`$ for each fixed $`q`$. In particular the phases $`t\theta`$ on each residue class modulo $`h`$ are equidistributed both in $`[L]`$ and in $`W_H`$ in our two-limit convention. This follows from the geometric sum bound at every nonzero integer frequency $`k`$, using (1) with $`q=|k|h`$. Interval discrepancy on the prefix is $`o(L)`$ for $`A,B`$, since $`\tau_i`$ is fixed in the inner limit.

### How the gap determines both prefixes

Pass first within each row and then across rows to limits of the arcs $`I,J`$. Denote the final arcs by $`I_*,J_*`$ and the open complementary arc of $`I_*+J_*`$ by $`U`$, of length $`w`$. For each $`r\bmod h`$ take the same two stages of Hausdorff limits of
```math
 D_{r,i,s}=\{a\theta:a\in A\cap[L],\ a\equiv r\pmod h\}.
```
Write $`D_{r,i}`$ for the inner limit and $`D_r`$ for the outer one. We allow the empty set as an isolated choice. Also take these limits for
```math
 F_{i,s}=\{b\theta:b\in B\cap[L],\ b\equiv y\pmod h\},
```
obtaining $`F_i,F`$. These extractions are possible by compactness of the space of nonempty compact subsets of the circle.

Write $`m`$ for normalized length on the circle. The prefix density and equidistribution give
```math
 \sum_r m(D_r)\ge h\alpha=u .
 \qquad (2)
```
Indeed each phase set is eventually inside any fixed open neighborhood of its limit. Cover the compact limits by finite unions of arcs of arbitrarily small excess measure and count the available integers in each class.

For every $`a\in A\cap[L]`$ the set $`(B-n)+a`$ lies in $`C-n`$. Thus, if $`a\equiv r\pmod h`$, the local $`B-n`$ must avoid, up to $`o(H)`$ points, the gap translated by $`-a`$ in the class $`z-r`$. The $`o(H)`$ includes at most $`L`$ boundary positions. Take any fixed finite number of phases from the $`D_r`$, approximate them by actual prefix phases, and take the union of these exclusions. Different $`r`$ use disjoint classes. By equidistribution, since $`B-n`$ has density $`\beta+o(1)`$ in $`W_H`$, we obtain
```math
 \sum_{r:D_r\ne\varnothing} m(U-D_r)
 \le h(1-\beta)=u+w\lt1 .
 \qquad (3)
```
For detail, first use closed subarcs strictly inside the limiting gap, then exhaust the open gap. The open union over a compact $`D_r`$ is already the union over a countable dense subset, so taking the supremum over finite selections suffices. This avoids summing errors over growing prefixes.

For any nonempty compact $`D`$ with $`m(U-D)\lt1`$,
```math
 m(U-D)\ge m(D)+w,
```
with equality only for a closed arc, allowing a point. In fact expansion by an open arc of length $`w`$ increases the measure by the sum of $`\min(g,w)`$ over the lengths $`g`$ of the complementary gaps of $`-D`$. Some gap has length greater than $`w`$, since the expanded set has measure below one. Equality leaves no other gap.

By (2) and (3), exactly one $`D_r`$ is nonempty, and it is a closed arc of length $`u`$. Call it $`D`$ and its residue $`r_0`$. In the other direction take any limiting phase $`f\in F`$ and use $`(A-n)+b\subseteq C-n`$ for approximating $`b\in B\cap[L]`$ in the class $`y`$. Since $`A-n`$ fills the local arc $`I`$ up to $`o(H)`$ points, equidistribution implies
```math
 I_*+f\subseteq I_*+J_* .
```
A failure would leave an interval of positive length in the open gap. As $`u+v\lt1`$, lifting the containing arc to a real interval shows $`f\in J_*`$. Thus $`F\subseteq J_*`$.

### Freezing the frequency

Pass within each row to a limit $`\theta_i`$ of $`\theta_{i,s}`$. Each fixed element in that row eventually belongs to the prefix of length $`L`$, so its limiting phase belongs to the corresponding inner Hausdorff limit. Consequently, for all large $`i`$,
```math
 A_i\subseteq r_0\bmod h,\qquad
 \{a\theta_i:a\in A_i\}\subseteq D^{+\eta_i},\qquad
 \{b\theta_i:b\in B_i,\ b\equiv y\pmod h\}\subseteq J_*^{+\eta_i},
 \qquad (4)
```
where the superscript denotes a closed neighborhood of radius $`\eta_i\to0`$. Empty outer limits for the other residues force empty inner limits eventually.

These row frequencies are irrational for all sufficiently large $`i`$. Otherwise let $`q_i`$ be the order of $`h\theta_i`$ in rational rows. Since $`B_i`$ meets every class modulo $`hq_i`$, its exceptional section realizes a translated grid of $`q_i`$ points. By (4),
```math
 1-1/q_i\le v+2\eta_i .
```
Thus along a subsequence $`q_i=q`$ is bounded and fixed, and $`u\lt1-v\le1/q`$.

Here we must use the **moving** phases as well. Fix a sufficiently large such row. In late columns the phases of $`A_i\cap[L]`$ at $`\theta_{i,s}`$ are all in a fixed enlargement of $`D`$ of length strictly less than $`1/q`$, and all the integers are in $`r_0\bmod h`$. This follows from the inner Hausdorff convergence. The phases of that class at $`\theta_i`$ form a grid of $`q`$ points. There is an open interval of shifts taking the whole grid outside this enlarged arc. Choose $`0\lt c\lt d\lt1`$ in such an interval, with the sign of the shifts chosen to match the sign of $`e_s=\theta_{i,s}-\theta_i`$ along a subsequence, using real lifts near zero. Indeed for either sign the forbidden shifts have total length less than one. By the choice of $`L`$ and (1) with $`hq`$, we can take the row so large that $`L|e_s|>1`$ for all sufficiently late columns. Hence $`e_s\ne0`$, and
```math
 [c/|e_s|,d/|e_s|]\subseteq[1,L]
```
eventually contains no member of $`A_i`$. As $`e_s\to0`$ this contradicts positive natural density in this fixed row.

Use $`\theta_i`$ to define $`A',B'`$ by the first alternative of the theorem with arcs $`D,J_*`$ and residues $`r_0,y`$. By irrational equidistribution on each residue class these have densities $`\alpha,\beta`$. By (4) their upper symmetric-difference densities from $`A_i,B_i`$ tend to zero as $`i\to\infty`$. Indeed the outer excess of each enlarged container has density at most $`2\eta_i/h`$, and the two compared densities agree. Their sum has density $`\sigma`$. Outside $`r_0+y\bmod h`$ one fixed member of $`A'`$ already suffices for all large integers. Inside, the phases lie in $`D+J_*`$ and every phase separated from its endpoints by a fixed positive margin is represented for all sufficiently large integers in that class. To see the latter, the interiors of $`D`$ and the reflected translate of $`J_*`$ then overlap on an arc of uniformly positive length. A finite initial segment of the rotation on $`r_0\bmod h`$ hits every such arc. Let the margin decrease to zero. Taking a further subsequence on which both difference densities converge contradicts the choice of the row.

## 4. The sparse exceptional class

Now $`v=0`$, so $`h\ge2`$, $`\beta=1-1/h`$ and $`0<u=h\alpha\lt1`$. In the selected window, $`A-n`$ is contained in $`x\bmod h`$ up to $`o(H)`$ points. In $`[H]`$, $`B`$ differs by $`o(H)`$ points from the complement of $`y\bmod h`$. In $`W_H`$, the local $`C-n`$ fills every class other than $`z`$ up to $`o(H)`$ omissions. Indeed one element of $`X`$ translates the large part of $`Y`$ in the cyclic comparison. Thus the $`z`$ section of $`C-n`$ has $`\alpha H+o(H)`$ elements.

### Residues within the first section

Let
```math
 P=\{t\in[H]: n+t\in A,\ t\equiv x\pmod h\}.
```
It has size $`\alpha H+o(H)`$. For any fixed $`d\ge1`$, choose in this row $`d`$ elements of $`B`$ representing all the classes $`y+jh\bmod hd`$, $`0\le j\lt d`$. Translating $`P`$ by any of them fills the $`z`$ section of $`C-n`$ up to $`o(H)`$ points in symmetric difference, since each translation loses only $`o_s(H)`$ points at the ends. Counting in one fixed class above $`z`$ modulo $`hd`$ in all these translates shows that $`P`$ has
```math
 \alpha H/d+o(H)
```
points in each class above $`x`$ modulo $`hd`$. This is valid for each fixed $`d`$. It does not require expressing a small shift as a long integer combination of differences of the representatives.

### Reverse the local comparison

Apply AR Theorem 9.1 with first set $`B`$ and arbitrary auxiliary subset $`P\subseteq[H]`$ at this scale. We chose $`P`$ before choosing the new starts. For all but $`o_s(N)`$ starts $`m`$ we obtain a highly divisible modulus $`R=(1+o_s(1))H`$, and subsets of $`(B-m)\cap W_R`$ and $`P`$ with at most $`o_s(H)`$ deletions, whose cyclic sum lies up to $`o_s(H)`$ errors inside $`(C-n-m)\cap W_R`$. Indeed $`B+P\subseteq C-n`$. Since $`n=o(N)`$, for all but $`o(N)`$ such starts $`c(m+n)=\sigma+o(1)`$, by Section 2. Thus the reverse cyclic sum has density at most $`\sigma+o(1)`$.

For each class $`j\bmod h`$ let $`b_j`$ be the density of the retained local $`B-m`$ within that class, normalized by $`R/h`$. We have $`\sum_j b_j=h-1+o(1)`$. Translate the retained $`P`$ by $`-x`$ and divide by $`h`$, obtaining a set in $`\mathbb Z/(R/h)\mathbb Z`$ of density $`u+o(1)`$. It still meets every class of bounded index by the preceding counts. Reduction modulo $`R`$ is injective on $`[H]`$ and $`R`$ is eventually divisible by every fixed $`hd`$.

We claim that the local $`B-m`$ is full up to $`o(H)`$ errors outside one class and has only $`o(H)`$ points in that class, off $`o(N)`$ starts. Otherwise pass to limiting values of the $`b_j`$ at offending starts. If one limit is zero, all others are one, as required. If they are all positive, the direct finite bound applied in the subgroup to each section, whose outputs occupy distinct classes, gives in the limit
```math
 h-1+u=h\sigma\ge\sum_j\min(1,u+b_j)
 =h-1+\sum_j\min(u,1-b_j).
```
But the deficits $`1-b_j`$ sum to one and each is strictly less than one. Their sum after truncation at $`0<u\lt1`$ is strictly greater than $`u`$. Indeed either none is truncated, or one contributes $`u`$ and another contributes positively. This proves the claim after restoring the deleted points and replacing $`W_R`$ by $`W_H`$.

### Pinning down the omitted class

If infinitely many rows had two elements of $`A_i`$ in different classes modulo $`h`$, choose two such elements in each of those rows. Their shifts of the same local $`B-m`$ together fill $`W_H`$ up to $`o(H)`$ errors, since the two omitted classes differ and the shifts are fixed within each row. This contradicts $`c(m)=\sigma+o(1)\lt1`$ at typical starts. Thus in all sufficiently large rows $`A_i`$ is literally contained in a single class $`r\bmod h`$.

At each typical start $`m`$ there is some $`t=o_s(H)`$ with $`m+t\in A`$, by the uniform interval discrepancy. The sum of this element and the original prefix of $`B`$ shows that $`C-m`$ fills $`W_H`$ up to $`o(H)`$ errors outside the class $`r-m+y\bmod h`$. If the omitted class of the local $`B-m`$ were different from $`y-m\bmod h`$, a fixed member of $`A`$ plus this local set would fill that last class as well, again contradicting the local sum density. Therefore in original coordinates the omitted class must be $`y`$ at all but $`o(N)`$ starts.

Averaging the symmetric differences over the windows, with endpoint error $`O(H/N)`$, gives
```math
 d_N\big(B\triangle\{b\ge1:b\not\equiv y\pmod h\}\big)=o(1).
```
Take $`A'=A`$ and let $`B'`$ consist of those other classes together with a single positive integer in class $`y`$. Then $`d(B')=\beta`$. In class $`r+y`$ the sum is a translate of $`A`$, and in all other classes it is cofinite. Thus $`d(A'+B')=\alpha+\beta`$. Choose a sufficiently large row and a subsequence on which the difference density converges. This contradicts the counterexample assumption in the second case and completes the proof.
