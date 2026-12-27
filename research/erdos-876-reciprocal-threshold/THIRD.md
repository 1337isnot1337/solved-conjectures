# A third term for the reciprocal sum with prescribed minimum

OpenAI Codex and Cinna Davis, 27 December 2026

Let $`A`$ be a set of positive integers in which no term is a sum of two or more distinct other terms. Put $`w(A)=\sum_{x\in A}1/x`$. Write $`R(n)`$ for the supremum of $`w(A)`$ when the minimum is $`n`$ and $`R_+(n)`$ when it is at least $`n`$. Finite and infinite sets give the same suprema. Indeed finite sets extend by taking each new term larger than the sum of all previous ones.

**Theorem.** With natural logarithms and Euler's constant $`\gamma`$, both suprema satisfy
```math
 R_*(n)=\log 2+\frac{3}{4n}
  +\frac{2}{3n}\left(\log n-\log\log n+\gamma-1+\log\frac34\right)
  +o(1/n).
 \tag{1}
```
If $`\min A=n`$ and $`R(n)-w(A)=o(1/n)`$, then for all sufficiently large $`n`$ the set $`A`$ contains **every** integer from $`n`$ to $`2n`$ inclusive.

[Yang's Problem 5.2](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=19) concerns the optimum with prescribed first term. The [preprint *Two correction terms for the reciprocal sum of a sum-free sequence*](https://github.com/TenLights-Nanxiao/sum-free-reciprocals/blob/4aa3f490c6a16ff2c79a44d4499ffa2f68de6e4b/paper.typ), cited below as **TC**, gives (1) with an $`O(1/n)`$ remainder after the two logarithmic corrections, and a bounded number of holes in the first interval. We use its construction, initial interval estimates and reflection method. Here we determine the coefficient inside that error. The exact function $`R(n)`$ and the [unrestricted supremum](https://www.erdosproblems.com/876) are separate questions.

The main step is to get more width from an early cluster of terms than its own diameter suggests. A succession of nearly full later clusters forces a displacement each time we translate by an early term. We add up these displacements and use only the two end clusters for the actual subset sums. This also handles sequences whose first substantial tail weight occurs arbitrarily far out.

## 1. Construction and initial interval

Use $`\ell=\log n`$ and $`c=3/2`$. In the construction of TC, Section 3, take
```math
 P_0=[n,2n],\qquad b=\left\lfloor\frac{cn}{2\ell}\right\rfloor,\qquad
 U=\sum_{x\in P_0}x+2nb+1 .
```
Here and below sets of summands in intervals consist of integers. Take $`P_0`$ and all $`jU+[n,2n)`$ for $`1\le j\le b`$. In a sum representing a term, the sum of the quotients on division by $`U`$ is at most $`b`$, so the sum of the remainders is less than $`U`$. A remainder at least $`2n`$ is impossible in a positive layer. In $`P_0`$ the smallest sum of two distinct terms is $`2n+1`$. Thus this set is allowed.

Write $`H_m=\sum_{i=1}^m 1/i`$. The weight of $`P_0`$ is $`H_{2n}-H_{n-1}=\log 2+3/(4n)+O(n^{-2})`$. For the other terms the weight multiplied by $`cn`$ is
```math
 \frac{cn^2}{U}H_b+O(1/n)
 =\ell-\log\ell+\gamma+\log(c/2)-1+o(1).
```
Indeed $`U/(cn^2)=1+1/\ell+O(1/n)`$ and the error from the remainders is bounded using $`\sum j^{-2}`$. This gives the lower bound.

For the upper bound take finite sets with minimum $`n`$ and $`R(n)-w(A)=o(1/n)`$. It suffices to work with these, since an infinite set can be truncated to within $`n^{-2}`$ while keeping every term through $`3n`$. Put
```math
 P=A\cap[n,2n),\quad h=n-|P|,\quad
 D=2n+2h+4,\quad Q=\sum_{x\in P}x-D,\quad Z=A\cap(3n,\infty).
```
Write $`\Sigma`$ for the set of all finite subset sums, including zero. We use the following facts from TC, Theorem 2 and Sections 7–8,
```math
 h=O(1),\qquad [D,Q]\subset\Sigma(P),\qquad \min Z\gt Q
 \quad\text{if } Z\ne\emptyset .
 \tag{2}
```
For completeness we give a derivation in Section 8 using just the coarse [harmonic estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md) and the [sparse estimate, equation (3)](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PROOF.md).

Each term $`x`$ strictly between $`2n`$ and $`3n`$ requires its own hole $`x-n`$ in $`P`$. The weight lost at each hole, even after such a replacement, is at least $`1/(6n)`$. Also $`3n`$ is excluded by (2). Thus
```math
 w(A\setminus Z)\le w(P_0)-\frac{h}{6n}
                   -\frac{\mathbf 1_{\{2n\notin A\}}}{2n}.
 \tag{3}
```
No member of $`Z`$ is a sum of distinct other members plus an element of $`\Sigma(P)`$. In particular positive differences in $`Z`$ avoid $`\Sigma(P)`$, which contains all but $`O(1)`$ integers of $`[n,Q]`$. We have
```math
 Q=cn^2+O(n),\qquad W=D-n=n+O(1),\qquad L=Q/W=cn+O(1).
```
A subset of $`Z`$ of diameter at most $`Q`$ has diameter less than $`D`$ and at most $`W`$ terms. In the first $`2n`$ positions starting at its least term, at most one of each pair at distance $`n`$ is allowed.

Set $`T(t)=Lw(Z\cap[1,t])`$, $`T=Lw(Z)`$. The lower bound, (3) and the coarse harmonic estimate show that
```math
 T=\ell-\log\ell+O(1).
```
It remains to prove
```math
 \limsup (T-\ell+\log\ell)\le\gamma-1+\log(c/2).
 \tag{4}
```
Together with (3) this will also imply the asserted absence of holes, including the endpoint.

## 2. Where the tail is dense

Write $`N(t)=|Z\cap[1,t]|`$. We have
```math
 LN(t)\le t,\qquad L(N(t)-N(u))\le t-u+Q\quad(0\le u\le t)
 \tag{5}
```
by packing from the right, using $`\min Z\gt Q`$ in the first inequality.

Here are details of how we use the coarse estimate. There is a number $`B\ge Q`$, depending on the set, for which
```math
 T(B)=O(1),\qquad X_0=C_0 Bn/\ell,\qquad T-T(X_0)=o(1)
 \tag{6}
```
with $`C_0`$ fixed. Moreover at some $`E\in[n^{1/4}B,n^{1/2}B]`$ we have $`1-LN(E)/E=O(1/\ell)`$. Indeed use $`B`$ from Section 2 of the [harmonic estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md), with its lower endpoint parameter equal to $`D`$. It must exist since $`T`$ tends to infinity. With $`\epsilon,\delta`$ there, its last inequality before optimization gives
```math
 T\le\ell+\log\delta-\epsilon\ell/8+O(1),\qquad
 0\le\delta-\epsilon\le n^{-1/8}.
```
Hence $`\delta\ell`$ is bounded above and away from zero. The dense case applies and its cutoff is at most $`X_0`$ for large enough $`C_0`$. In that case the estimate preceding (9) there gives $`o(1)`$ since $`F/L\gg n^{1/4}`$ and $`\log F=O(\ell)`$.

Starting with the first unused term $`z`$, group together the terms of $`Z`$ in $`[z,z+Q]`$, then repeat. Call each group a cluster with start $`z`$ and size $`m_z`$. Its terms lie in $`[z,z+D)`$, all but $`O(1)`$ of them in $`[z,z+n)`$, by the exclusions for differences from $`z`$. The starts are separated by more than $`Q`$. On the real line put
```math
 \rho(t)=\sum_z (m_z/W)\mathbf 1_{[z,z+Q)}(t),\qquad 0\le\rho\le1 .
```
For $`v\ge u\ge Q`$,
```math
 T(v)-T(u)=\int_u^v\rho(t)\,\frac{dt}t+O(Q/u).
 \tag{7}
```
A complete interval contributes an error $`O(Q^2/z^2)`$ by comparing both weights with $`Lm_z/z`$. Sum by separation and add at most two boundary errors. Also $`\int_0^t \rho\le LN(t)+Q`$ since at most one cluster is cut. It follows from (6), (7) and the size of $`T`$ that
```math
 \int_B^{X_0}(1-\rho(t))\,\frac{dt}t=O(1).
 \tag{8}
```

## 3. The cost of increasing the interval

Pass to a subsequence realizing the limsup in (4), denoted by $`b_0`$. Fix $`0\lt a\lt1/4`$. Pass further so that
```math
 \ell\min_{n^aB\le t\le n^{1-a}B}\left(1-\frac{LN(t)}t\right)\longrightarrow p
 \tag{9}
```
for some finite $`p\ge0`$. This is possible by Section 2. Write $`E`$ now for a minimizing argument in (9).

Fix $`d\gt p`$ and $`s\gt0`$. Suppose that on some further subsequence we can form a whole integer interval
```math
 [A_0,A_0+2H]\subset\Sigma(P)+\Sigma(Z\cap[1,C B]),\qquad
 H=\left\lceil\frac Q2(1+d/\ell)\right\rceil,\qquad
 A_0\le (s+o(1))Bn/\ell
 \tag{10}
```
for some fixed $`C`$. We claim that for every fixed $`r\ge1`$,
```math
 b_0\le\limsup T(rB)-\log r+\log s-(1-2a)p+O(1/r).
 \tag{11}
```
The limsup may be taken on the subsequence of (9) and the constant in the last error is absolute for this sequence, independent of $`s,d,C,r`$.

We adapt the reflection in TC, Sections 11–13, using a short fixed fraction of the interval near $`E`$. Choose $`0\lt\eta\lt1/4`$ with $`p/(1-\eta)\lt d`$. Reserve $`n`$ terms in $`[\eta E/4,\eta E/2]`$, possible since (5), (9) give $`LN(t)\ge t-(p+o(1))E/\ell-Q`$ for $`t\le E`$ and $`E/Q\ge n^a`$. For an integer $`t\in[(1-\eta)E,E]`$ take the terms in $`(CB,t]`$ except the reserves and those with $`|2z-t|\le H`$. Call this set $`V_t`$. The last deletion costs at most $`W`$ terms, and $`CB+nL+Q=o(E/\ell)`$. Thus
```math
 L|V_t|\ge t-(p+o(1))E/\ell.
```
There must be two distinct terms $`u,v`$ in $`V_t`$ with $`|u+v-t|\le H`$. Otherwise $`V_t`$ and its reflection $`t-V_t`$ are more than $`H`$ apart, even for a term and its own reflection. Their union in $`[0,t]`$ then has at most $`W`$ terms per interval of diameter $`H`$. This implies $`2H|V_t|/W\le t+H`$, contradicting the previous bound and $`H=o(E/\ell)`$.

Use (10) to represent $`A_0+H+t-u-v`$ and add $`u,v`$. We obtain an interval of diameter at least $`\eta E-2`$ without using any reserve. We can successively add all reserves, extending the right endpoint to at least $`Y=\eta n E/4`$. For any fixed $`s'\gt s`$, the resulting interval contains all integers in $`[X,Y]`$ where $`X=s' Bn/\ell`$, since $`E=o(Bn/\ell)`$. The summands used from $`Z`$ are at most $`E\lt X`$. Thus all terms beyond $`X`$ exceed $`Y`$, and their positive differences also avoid $`[X,Y]`$.

As in the coarse estimate, any group of these terms of diameter at most $`Y`$ has diameter less than $`X`$ and size at most $`(X+Q)/L`$. Their counting function is at most $`t/F`$ for $`F=YL/(X+Q)`$ by packing from the right. Since $`F/L\gg n^a`$ and $`\log F=O(\ell)`$, the sparse estimate gives $`T-T(X)=o(1)`$.

To account for the density loss, put $`J(t)=\int_{rB}^t(1-\rho(u))\,du`$ for $`t\ge rB`$. This is nonnegative, and on the interval in (9) we have
```math
 J(t)\ge(p+o(1))t/\ell-rB-Q .
```
Integration by parts gives
```math
 \int_{rB}^X(1-\rho(t))\,\frac{dt}t
 =\frac{J(X)}X+\int_{rB}^X \frac{J(t)}{t^2}\,dt
 \ge(1-2a)p-o(1).
```
Apply (7) from $`rB`$ to $`X`$ and let $`s'`$ decrease to $`s`$. This proves (11).

## 4. No fixed weight can disappear at the lower end

We will repeatedly enlarge $`[D,Q]\subset\Sigma(P)`$ by taking two translates of the current interval. If disjoint sets of unused tail terms have sums $`v`$ and $`v+g`$ with $`0\lt g\le Q-D`$, the translates overlap. The new interval starts $`v`$ later and is $`g`$ longer. All terms of both choices are then set aside. The same reasoning works if the available diameter has already increased.

We claim that
```math
 \lim_{\xi\downarrow0}\limsup_n T(\xi B)=0.
 \tag{12}
```
Suppose instead that $`T(b)\ge\kappa\gt0`$ along a subsequence with $`b=o(B)`$. In particular $`b\ge Q`$. For any remaining set $`V`$ through $`b`$ with $`Lw(V)\ge\kappa/2`$ there are terms $`x\lt y`$ in the same cluster, with $`g=y-x`$, such that
```math
 nx\le M b g,\qquad n^3\le M xg,
 \tag{13}
```
where $`M`$ is sufficiently large depending on $`\kappa`$. Indeed the first remaining term from each cluster forms a set of counting function at most $`t/Q`$ because its $`i`$th term is at least the $`i`$th original start and hence exceeds $`iQ`$. Thus its scaled weight is $`O(L\log Q/Q)=o(1)`$ by the sparse estimate. Take $`x,y`$ the first and last remaining in each cluster. If (13) fails, the weight excluding $`x`$ is at most
```math
 g/x\le n/(M b)+n^3/(M x^2).
```
Summing over at most $`b/Q`$ clusters with starts separated by $`Q`$ gives scaled weight $`O(1/M)`$.

For fixed $`d\gt p`$, use (13) until reaching the diameter $`2H`$ in (10). Each increment is below $`D`$, and the total, including overshoot, is $`O_d(n^2/\ell)`$. The terms set aside have scaled weight at most $`2LM\sum g/n^3=o(1)`$, so the process cannot run short. The total shift is at most $`M b\sum g/n=o(Bn/\ell)`$. Thus (10) holds for every $`s\gt0`$, contradicting (11) at $`r=1`$ as $`s`$ decreases to zero. This proves (12).

## 5. Displacement along translated clusters

Take any further subsequence and any choice of one cluster per set on it such that
```math
 z/B\longrightarrow\beta\in(0,\infty),\qquad
 m_z/n\longrightarrow\alpha\gt0 .
```
Put $`\lambda=(1+\alpha)/\beta`$. We prove that for every $`d\gt p`$ and $`s\gt cd/\lambda`$, condition (10) holds. Using pairs within the chosen cluster would account only for $`\alpha`$ in the numerator. The extra unit comes from the other clusters.

Fix a small $`\tau\gt0`$, with $`\tau\lt\alpha/10`$ and $`\tau\lt1/100`$. Let $`y`$ be the $`\lceil\tau n\rceil`$-th smallest term of this cluster. It supplies at least $`\lceil\tau n\rceil`$ low terms at most $`y`$, and at least $`\lceil\tau n\rceil`$ high terms at least $`y+(\alpha-3\tau)n`$ for large $`n`$, by counting distinct integers. All the terms are within $`D`$ of $`y`$ and $`y/B\to\beta`$.

**Choosing later clusters.** There is a positive integer $`k`$, bounded independently of $`n`$ but as large as required in terms of $`\tau,\beta`$, such that
```math
 [\tau k y,2ky]\subset[B,X_0],\qquad
 \int_{\tau k y}^{2ky}(1-\rho(t))\,\frac{dt}t\le\tau^4 .
```
Choose a sufficiently long fixed list of integers $`k`$ with successive ratios greater than $`2/\tau`$, starting sufficiently far out. The intervals are disjoint, all lie in $`[B,X_0]`$ for sufficiently large $`n`$, and (8) gives the claim. We can fix $`k`$ by passing to a further subsequence.

Call a point good if it is in $`[v+\tau Q,v+(1-\tau)Q]`$ for some cluster with start $`v`$ and size at least $`(1-\tau)n`$. There is a real $`t\in[\tau ky,2\tau ky]`$ such that at least $`(1-O(\tau))(k+1)`$ of the points
```math
 t+i y,\qquad 0\le i\le k
```
are good. Indeed the measure in $`[\tau k y,2ky]`$ where $`\rho\lt1-\tau`$ is at most $`2\tau^3ky`$. In an interval of length $`\tau k y`$ the end strips of the cluster intervals have total measure at most $`2\tau(\tau ky+2Q)`$ by separation. Choose $`t`$ uniformly in its interval and use these bounds for each $`i`$, taking $`\tau k y\ge 5Q`$ and $`1/k\le\tau`$. Since $`W\ge n`$, these exclusions suffice.

For each good index $`i`$ let $`v_i`$ be the corresponding start, itself a term of $`Z`$. The starts are distinct since $`y\gt Q`$, and all are past the chosen early cluster by taking $`k`$ sufficiently large. For good $`i\lt j`$,
```math
 |v_j-v_i-(j-i)y|\le(1-2\tau)Q .
 \tag{14}
```
In fact
```math
 v_j\le v_i+(j-i)y-(1-4\tau)n .
 \tag{15}
```
To see this take the sum $`u`$ of any $`j-i`$ distinct low terms. Write $`e=v_j-v_i-u`$, so $`|e|\le(1-2\tau)Q+kD`$. The clusters at $`v_i,v_j`$ each miss at most $`\tau n+O(1)`$ positions in the first $`n`$ integers from their start. The former cluster translated by $`u`$ and the latter cluster must be disjoint. If $`|e|\le(1-4\tau)n`$, their first intervals overlap in more positions than the total number of holes, which is impossible. If $`e\gt(1-4\tau)n`$, consider the differences between the latter cluster and $`v_i+u`$. More than half of the first $`n`$ positions of this cluster give differences in $`[n,Q]`$ even after deletions, by the upper bound on $`e`$. Some difference lies in $`\Sigma(P)`$ since only $`O(1)`$ integers there are missing. This is also impossible, proving (15) since $`u\le(j-i)y`$.

**Using the two end clusters.** Let $`i,j`$ be the first and last good indices, $`q=j-i`$ and $`f`$ the number of good indices minus one. Both $`q`$ and $`f`$ are at least $`(1-O(\tau))k`$. Summing (15) over consecutive good indices yields
```math
 v_j\le v_i+q y-f(1-4\tau)n .
```
Use as one choice a term from $`[v_j,v_j+n)`$ of the last cluster, and as the other a term of the first cluster in $`[v_i,v_i+n)`$ together with $`q`$ distinct high terms. The latter sum exceeds the former by an amount $`g`$ satisfying
```math
 g\ge \bigl(q(\alpha-3\tau)+f(1-4\tau)-1\bigr)n
    \ge (1+\alpha-O(\tau))kn .
```
Also $`g\le(1-2\tau)Q+O(kD)\le Q-D`$ by (14) for large $`n`$. The smaller sum is at most $`(1+2\tau)ky+n`$. In particular the ratio of the smaller sum to the increment is at most
```math
 \frac{B}{n}\left(\frac{1}{\lambda}+O_\beta(\tau)+o(1)\right).
```
All supports are through $`CB`$ for some fixed $`C`$. Nothing from the intermediate clusters is spent.

Apply the two-translate operation until the diameter reaches $`2H`$. At most $`O_{\tau,\beta,d}(n/\ell)`$ terms are needed from the high terms and the two end clusters, so all choices can be made disjoint. Before the last step the total increment is at most $`dQ/\ell+D+2`$, and the last shift is $`O_{\tau,\beta}(B)`$. Consequently the left endpoint is at most
```math
 \left(\frac{cd}{\lambda}+O_{\beta,d}(\tau)+o(1)\right)\frac{Bn}{\ell}.
```
This proves (10) as claimed by fixing $`\tau`$ sufficiently small first.

## 6. A bound for separated points

We record an elementary inequality. For $`u\gt0`$ write
```math
 F_u(x)=\min\{1/x,(2/u-1/x)_+\},\qquad x\gt0 .
```
If $`1\le x_1\lt\cdots\lt x_m\le R`$ with successive spacings at least 1, then as $`R\to\infty`$ for fixed $`u`$,
```math
 \sum_i F_u(x_i)\le\log(R/u)+\gamma+o(1)
 \tag{16}
```
uniformly in the points.

Omit zero contributions and write $`x`$ for the first remaining point if there is one. The sum of the full reciprocals is at most $`\log(R/x)+\gamma+O(1/R)`$ by comparison with $`x,x+1,\ldots`$ up to $`R`$. Indeed $`1/t-\log(1+1/t)`$ decreases with $`t`$ and the sum of these differences over the positive integers is $`\gamma`$. This suffices if $`x\ge u`$. For $`x\lt u\le2`$ the saving at the first point alone is $`2/x-2/u\ge\log(u/x)`$ by integration.

For $`2\lt u\le4`$ and $`x\lt u`$, bound the terms after the first by integrating $`1/t`$ from $`x+1/2`$ to $`R+1/2`$, using convexity on the disjoint unit intervals centered at those points. The excess over $`\log(R/u)`$ is at most
```math
 2/u+\log u-1/x-\log(x+1/2)+o(1)
 \le\log 2-3/20+o(1).
```
Here $`2/u+\log u\le1/2+\log4`$ and
```math
 1/x+\log(x+1/2)\ge1+\log 2+1/x-2/(x+1/2)\ge 1+\log 2-7/20
```
by $`\log v\ge1-1/v`$ and $`14x^2-33x+20\gt0`$.

For $`u\gt4`$, every positive superlevel set of $`F_u`$ in $`(0,R]`$ is an interval. It contains at most its length plus one of our points. Integration in the level gives, for $`R\ge u`$,
```math
 \sum_i F_u(x_i)\le\int_0^R F_u(t)\,dt+1/u
 =\log(R/u)+1-\log2+1/u .
```
Both $`\log 2-3/20`$ and $`5/4-\log 2`$ are less than $`\gamma`$, for instance by $`\gamma\ge H_{10}-\log 10-1/20`$ from the trapezoid bound for $`1/t`$. This proves (16).

## 7. Optimizing the upper bound

Pass further in (9) so that $`B/Q\to M\in[1,\infty]`$. Let $`\Omega`$ be the supremum of the numbers $`\lambda`$ of Section 5 over all further subsequences. At least one such number exists. Otherwise for any fixed $`r\gt1`$ all clusters with starts in $`[B,rB]`$ would have size $`o(n)`$ uniformly, giving $`T(rB)-T(B)=o(1)`$ apart from at most $`O(1)`$ for the cluster straddling $`B`$. This contradicts (6) and (7), which imply $`T(rB)-T(B)\ge\log r-O(1)`$ with an error independent of $`r`$.

For every such $`\lambda`$, apply (11) and Section 5 with $`s`$ decreasing to $`cd/\lambda`$. Taking $`r=1`$ shows that $`\Omega`$ is finite and that $`p\gt0`$ since otherwise $`d`$ could decrease to zero. Letting $`\lambda`$ approach $`\Omega`$ and $`d`$ decrease to $`p`$ gives
```math
 b_0\le \limsup_n T(rB)-\log r-\log\Omega
        +\log(cp)-(1-2a)p+O(1/r).
 \tag{17}
```
We now show
```math
 \limsup_{r\to\infty}\left(\limsup_n T(rB)-\log r-\log\Omega\right)
 \le\gamma-\log 2 .
 \tag{18}
```

Set $`G(v)=\min\{1,(\Omega v-1)_+\}`$. On every compact subinterval of $`(0,\infty)`$ the sizes at starts with $`z/B`$ in that interval satisfy
```math
 m_z/n\le G(z/B)+o(1)
 \tag{19}
```
uniformly. A violation by a fixed positive amount would give a convergent subsequence of positions and sizes with $`(1+\alpha)/\beta\gt\Omega`$. This uses $`m_z\le W=n+O(1)`$.

If $`M`$ is finite, write $`x=z/Q`$ and take $`u=2M/\Omega`$. The starts are at least 1 in the $`x`$ coordinate, with separation at least 1. There are boundedly many through $`rB`$ for fixed $`r`$, all within the range of (19). Their contributions are at most
```math
 Lm_z/z\le G(x/M)/x+o(1)=F_u(x)+o(1).
```
Inequality (16) with $`R=rB/Q`$, first letting $`n`$ and then $`r`$ tend to infinity, gives (18).

If $`M=\infty`$, keep first the starts in $`[\xi B,rB]`$ with $`0\lt\xi\lt r`$. In the coordinate $`v=z/B`$ their separation is at least $`Q/B`$ and each contributes at most $`(Q/B)(G(v)+o(1))/v`$. Comparing with the integral over disjoint intervals of length $`Q/B`$ gives an upper limit of $`\int_\xi^r G(v)\,dv/v`$. A cluster straddling $`\xi B`$ costs $`o(1)`$ for fixed $`\xi`$. Letting $`\xi`$ decrease to zero using (12) gives, for $`r\ge2/\Omega`$,
```math
 \limsup_n T(rB)\le \int_0^r G(v)\,\frac{dv}v
 =\log(r\Omega)+1-2\log 2 .
```
Since $`1-\log2\lt\gamma`$, this even gives a strict saving in (18).

Finally $`\log p-(1-2a)p\le-1-\log(1-2a)`$. Insert (18) in (17) and let $`a`$ decrease to zero. This proves (4) and completes (1) for a prescribed minimum. The same expansion holds for $`R_+(n)=\sup_{m\ge n}R(m)`$ because the explicit expression in (1) is eventually decreasing and the remainder is uniformly $`o(1/n)`$ for $`m\ge n`$.

## 8. Details of the initial reduction

Here we justify (2) for completeness, following TC, Sections 5–8. First $`h=o(n)`$. Fix a large integer $`K`$ and take the first $`K`$ terms $`P'`$ with last term $`y`$ and total $`S'`$. There are enough terms since $`w(A)\gt\log 2`$ for large $`n`$. The terms past $`S'`$ have counting function at most $`t/(K+1)`$ by translating these terms through $`t`$ by the successive partial sums of $`P'`$ starting at zero. The translates are disjoint since any equality would give a forbidden difference. All lie in $`(S',t+S']`$. Thus their weight is $`O(\log K/K)`$ by the sparse estimate.

For $`y\lt x\le S'`$ in $`A`$, subtract members of $`P'`$ in a fixed order starting with $`y`$, stopping once the remainder is below $`2y`$. The remainders belong to $`[y,2y)`$ and are distinct by the same difference argument. If a subtraction was necessary, $`x`$ is at least $`3/2`$ times its remainder. Thus with $`h_y=|[y,2y)\setminus A|`$ the weight in this range is at most
```math
 \tfrac23 w([y,2y))+\tfrac13 w(A\cap[y,2y))
 \le\log2+O(1/y)-h_y/(6y).
```
Each of the $`y-n`$ pairs $`(u,u+n)`$ in $`[y,2y)`$ has a missing member when $`y\gt n`$. Hence $`y-n\le2h_y`$. Comparing with the lower bound and charging the first $`K`$ terms at most $`K/n`$, then taking $`K`$ arbitrarily large, yields $`h=o(n)`$ since $`h\le y-n+h_y`$.

Next put $`P'=P\cap[n,\lfloor31n/20\rfloor)`$. For $`D\le t\lt D+n`$ the $`2h+2`$ choices of $`i`$ from $`\lfloor t/2\rfloor-h`$ through $`\lfloor t/2\rfloor+h+1`$ give $`i,t-i`$ strictly between $`n`$ and $`\lfloor31n/20\rfloor`$ for large $`n`$. At most $`2h`$ choices hit holes, at most one gives equality. Thus $`[D,D+n)\subset\Sigma(P'\setminus\{n\})`$. Adding $`n`$ supplies $`[D,D+2n)`$. Each unused member of $`P`$ is at most the length of this interval. Extend by all these members. Since
```math
 \sum P'\le ((31/20)^2-1)n^2/2+O(n)\lt \tfrac12\sum P
```
for large $`n`$, the extended interval goes past the midpoint. Complementing subsets gives $`[D,Q]\subset\Sigma(P)`$.

At this point $`D\lt3n`$, so (3) and the packing bound of Section 1 already hold with $`h=o(n)`$. We have $`L=cn+O(h+1)`$, $`W\sim n`$ and $`Q\sim cn^2`$. The coarse harmonic estimate gives
```math
 w(Z)\le\frac{\ell-\log\ell}{cn}+O(1/n)+O((h+1)\ell/n^2).
```
Compare the construction with (3) and this inequality. The term $`h/(6n)`$ forces $`h=O(1)`$ since $`\ell/n\to0`$. This gives all of (2).
