# The first translated layers at a fixed modulus

OpenAI Codex and Cinna Davis, 27 December 2026

Take the [model for a fixed block](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/CORRECTIONS.md). Write $`n`$ for the actual minimum of the continuation, $`D=d-1`$ for the largest allowed remainder and $`q=D+k`$, where $`k`$ maximizes $`\log(k+1)/(D+k)`$. Here $`d\ge2`$ is fixed. We have $`2\le k\le d`$. For the upper bound, the derivative of $`\log(x+1)/(D+x)`$ at $`d`$ is negative since
```math
 (2d-1)/(d+1)-\log(d+1)\lt0.
```
The left side is negative at 2 and nonincreasing for $`d\ge2`$. The numerator determining the sign of the derivative as $`x`$ increases is strictly decreasing.

Suppose $`A\cup Z`$ is admissible, $`A`$ is the part below $`(k+1)n+J`$ in the [packing lemma](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/PACKING.md), and $`A`$ has only $`O(1)`$ discrepancies from the model with a permitted residue of $`n`$. Take finite sets and use the following parameters from that lemma,
```math
 T_0=(k+1)n+J,\quad Q=D+\sum_{x\in A}x-T_0,\quad
 c=\frac{k(k+2)}{2q},\quad Q=cn^2+O(n),
 \qquad W=\frac{kn}{q}+O(1),\quad L=\frac QW .
```
Take $`W`$ to be an integer upper bound for the number of terms of $`Z`$ in any interval of diameter $`Q`$. Define $`\ell=\log n`$, $`m=\lceil k/2\rceil`$ and
```math
 \Gamma_k=\gamma+\log m-\frac{k+1}k(H_m-1),
 \qquad H_j=\sum_{i=1}^j1/i,
```
where $`\gamma`$ is Euler's constant.

**Proposition.** The reciprocal weight $`w(Z)`$ satisfies
```math
 Lw(Z)\le\ell-\log\ell+\log\frac{c}{k+1}-1+\Gamma_k+o(1).
 \tag{1}
```
In case of equality up to $`o(1)`$, for each fixed integer $`i\ge1`$ and $`0\lt\epsilon\lt1/2`$ we have
```math
 \frac{|Z\cap[(i-\epsilon)Q,(i+\epsilon)Q]|}{W}
 \longrightarrow\min\left(1,\frac{(k+1)i/m-1}k\right).
 \tag{2}
```
In particular when $`k\ge3`$ the first translated layer has a strictly smaller limiting size than a full layer. A construction attaining the bound will be given in the application.

## 1. The scale of the tail

We use the argument of [the third-term estimate without a prefix](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/THIRD.md), cited as **Third**. We describe the common steps and supply the changes required by the modulus.

Write $`\mathcal B=\Sigma(A)+[0,D]`$ for the available subset sums with remainders. The packing lemma gives $`[T_0,Q]\subset\mathcal B`$, with just $`O(1)`$ integers missing from $`\mathcal B`$ in $`[kn,Q]`$. Every term of $`Z`$ is greater than $`Q`$ and cannot be a sum of other distinct members of $`Z`$ plus a member of $`\mathcal B`$. Group $`Z`$ as in Third, Section 2, taking the least unused term $`z`$ and all unused terms through $`z+Q`$ as the next cluster. Its size $`m_z`$ is at most $`W`$. It lies in $`[z,z+T_0)`$ and all but $`O(1)`$ members are in $`[z,z+kn)`$ by the exclusion on differences. Starts have separation greater than $`Q`$.

Write $`T(t)=Lw(Z\cap[1,t])`$ and $`T=Lw(Z)`$. By the [harmonic estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/HARMONIC.md), it suffices to consider sequences on which $`T-\ell+\log\ell`$ converges to a finite number $`b_0`$. By Third, Section 2, there exist $`B\ge Q`$ and a fixed $`C_0`$ such that
```math
 T(B)=O(1),\quad X_0=C_0 Bn/\ell,\quad T-T(X_0)=o(1),\quad
 \int_B^{X_0}(1-\rho(t))\,\frac{dt}t=O(1),
 \qquad
 \rho(t)=\sum_z\frac{m_z}{W}\mathbf 1_{[z,z+Q)}(t).
 \tag{3}
```
After passing to subsequences we may assume $`B/Q\to M\in[1,\infty]`$. For fixed $`0\lt a\lt1/4`$ we can pass further to have
```math
 \ell\min_{n^aB\le t\le n^{1-a}B}\left(1-\frac{L|Z\cap[1,t]|}{t}\right)\to p\ge0
```
with $`p`$ finite. For any $`\delta\gt p`$ and $`s\gt0`$, suppose that on some further subsequence
```math
 [A_0,A_0+2H]\subset\mathcal B+\Sigma(Z\cap[1,CB]),
 \quad H=\left\lceil\frac Q2(1+\delta/\ell)\right\rceil,
 \quad A_0\le(s+o(1))Bn/\ell
 \tag{4}
```
for fixed $`C`$. Then for every fixed $`r\ge1`$ we have
```math
 b_0\le\limsup T(rB)-\log r+\log s-(1-2a)p+O(1/r).
 \tag{5}
```
Also
```math
 \lim_{\xi\downarrow0}\limsup_n T(\xi B)=0 .
 \tag{6}
```
These are Third, Sections 3–4. In those arguments take $`T_0`$ in place of the left endpoint of the initial interval of subset sums. The density and reflection bounds require only $`T_0=O(n)`$, $`Q\asymp n^2`$, $`W\asymp n`$, the packing and exclusions above, and the coarse harmonic estimate. In (4) a representation uses a single remainder. Adding later terms in reflection requires no further remainder. In proving (6), the increments from pairs in one cluster are less than $`T_0`$ and the first remaining terms still have counting function at most $`t/Q`$. Thus the same proof applies.

## 2. A nearly full cluster

Call a cluster $`V`$ with start $`v`$ full to tolerance $`\tau`$ if $`|V|\ge(1-\tau)W`$, where $`\tau\gt0`$ is small. All constants in this section and the next may depend on the fixed modulus and the bound for the number of discrepancies. We prove two estimates on $`[v,v+kn)`$.

* In every interval $`I`$ inside this range, $`|V\cap I|=|I|/q+O(\tau n+1)`$, with $`|I|`$ counting integer positions.
* A set of integers in $`I`$ of spacing at least $`d`$ that avoids $`\bigcup_{x\in V}[x-D,x]`$ has size at most $`|I|/q+O(\tau n+1)`$.

For this, apply the argument at equality in [the stability proof, Section 2](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-876-reciprocal-threshold/STABILITY.md). Choose $`k-1`$ distinct steps $`a_i=n+O(1)`$ in the first progression of $`A`$ and let $`s_i=\sum_{j\lt i}a_j`$. For $`X=1_V`$ and $`1\le b\le k`$, write
```math
 F_b(t)=\sum_{i\lt b}X(v+t+s_i)+
       \sum_{e=0}^D X(v+t+s_b+e)
       +\sum_{i\gt b}X(v+t+s_i+D).
```
Then $`F_b(t)\le1`$ by the forbidden differences. Summing over $`0\le t\lt n`$ and $`b`$ gives $`q|V|+O(1)`$ since the $`k`$ rows agree with consecutive intervals of length $`n`$ up to bounded endpoint errors. Thus for each $`b`$, $`F_b(t)=1`$ except at $`O(\tau n+1)`$ positions.

Subtract the identities for $`b=i,i+1`$. With $`u=v+t+s_i`$ this equates the two moving sums of length $`D`$ starting at $`u+1`$ and $`u+a_i`$ apart from the same order of exceptions. Each hit of $`X`$ gives a run of $`D`$ ones in the moving sum ending at that hit, with at least one zero between successive runs by the spacing $`D+1`$. Reading the right ends gives
```math
 X(u+1)=X(u+a_i)
```
with $`O(\tau n+1)`$ exceptions. Now choose $`a_i`$ and $`a_i+q`$ as alternatives, keeping the other steps fixed. Such choices exist since only boundedly many terms are missing. Comparing at the same $`u`$ gives $`X(x)=X(x+q)`$ on the next row apart from $`O(\tau n+1)`$ positions. Comparing at $`u+q`$ for the smaller step and $`u`$ for the larger gives the same conclusion on the current row. Since $`k\ge2`$, this covers all rows.

As $`q\lt2d`$, any two hits in $`q`$ consecutive positions force a failure of this periodicity at the earlier hit, by spacing from the later hit. Thus only $`O(\tau n+1)`$ sliding intervals of $`q`$ positions can have multiple hits. The total hit count over all such intervals inside $`[v,v+kn)`$ is $`q|V|+O(1)`$, so only $`O(\tau n+1)`$ of them are empty as well. This proves the first estimate by summing over the intervals inside $`I`$.

All gaps between consecutive hits other than those of length $`q`$ have total length $`O(\tau n+1)`$. Indeed gaps longer than $`q`$ give one empty interval per unit of excess, shorter gaps give multiple hits, and $`q`$ is fixed. The unoccupied ends also have length $`O(\tau n+1)`$. Between consecutive hits of gap $`q`$ the exclusions $`[x-D,x]`$ leave only $`q-d=k-1\lt d`$ consecutive free positions. At most one point of a set of spacing $`d`$ fits there. This proves the second estimate.

## 3. Translating between full clusters

Consider a choice of an early cluster $`U`$ on a further subsequence, with
```math
 z/B\to\beta\in(0,\infty),\qquad \alpha_n=|U|/W\to\alpha\gt0
```
where $`z`$ is its start. Choose $`\tau`$ sufficiently small in terms of $`\alpha`$ and $`d`$. Write $`y`$ for the $`\lceil\tau n\rceil`$-th member from the left and $`y'`$ for the same member counted from the right. Put $`w=(y'-y)/n`$. We have $`y/B\to\beta`$.

Let $`V,V'`$ be two distinct later clusters full to tolerance $`\tau`$, with starts $`v\lt v'`$, and let $`u`$ be a sum of one or more distinct members of $`U`$. Assume
```math
 |v'-v-u|\le(1-\tau)Q .
```
Set $`h=(v+u-v')/n`$. We claim
```math
 h\ge1-O(\tau+1/n).
 \tag{7}
```
When $`u=y`$ we have a second bound
```math
 w+h\ge 1+k\alpha_n-O(\tau+1/n).
 \tag{8}
```
The constants in both estimates are independent of the number of summands used from $`U`$.

First $`h\ge-O(\tau+1/n)`$. Otherwise, by the first estimate of Section 2, more than a bounded number of terms of $`V'`$ near its right end would have differences from $`v+u`$ in $`[kn,Q]`$. In detail, take the last $`C_1(\tau n+1)`$ positions of $`[v',v'+kn)`$, with $`C_1`$ sufficiently large, and suppose $`-hn\gt C_1(\tau n+1)`$. The differences are at most $`(1-\tau)Q+kn\le Q`$ for large $`n`$ with $`\tau`$ fixed. Only boundedly many such differences are outside $`\mathcal B`$.

To see the full unit in (7), take positions
```math
 x,x+1,\ldots,x+D\quad\text{in }V,\qquad
 x+D+u+s_i\quad(1\le i\le k)\quad\text{in }V'
```
where the notation means testing membership and the $`s_i`$ are as in Section 2. At most one of these $`d+k=q+1`$ tests can succeed. Any two hits would differ by a sum of distinct terms from $`U`$ and $`A`$ with a remainder in $`[0,D]`$. The common range of $`x`$ putting all positions in their respective intervals of length $`kn`$ has length at least $`(1-\max(h,0))n-O(\tau n+1)`$ when $`h\lt1`$, by the preliminary bound. On this range each test has density $`1/q`$ up to an error in its count of $`O(\tau n+1)`$ by Section 2. Hence the range has length $`O(\tau n+1)`$, proving (7).

For (8) we count the terms of $`U`$ between $`y`$ and $`y'`$. Above $`y+n`$ there are at most $`1/q`$ times the interval length plus $`O(1)`$ such terms. Indeed their differences from $`y`$ avoid $`A+[0,D]`$. In each model row, except for boundedly many holes, this excludes $`d`$ consecutive residues modulo $`q`$, leaving only $`k-1`$ consecutive residues. At most one hit is possible in each such group by spacing. Differences above $`kn`$ give only $`O(1)`$ further terms by the packing lemma.

For $`y\le x\lt y+n`$ in $`U`$, the integer $`v+x`$ must avoid $`[x'-D,x']`$ for every $`x'\in V'`$. Thus on the portion with $`0\le h+(x-y)/n\lt k`$, Section 2 bounds its count by $`1/q`$ times the length plus $`O(\tau n+1)`$. By (7) the uncovered portion has length at most
```math
 n\min\{1,(h+1-k)_+\}\le n(h-1)_+ .
```
On this portion we still have spacing $`d`$. Counting also the terms outside $`[y,y']`$, we obtain
```math
 k\alpha_n\le w+(q/d-1)(h-1)_++O(\tau+1/n)
 \le w+h-1+O(\tau+1/n)
```
since $`q/d-1=(k-1)/d\lt1`$. This proves (8).

## 4. The cost per unit of growth

Put $`\lambda=(1+k\alpha)/\beta`$. For each $`\delta\gt p`$ and $`s\gt c\delta/\lambda`$, we prove (4). Use the selection in Third, Section 5, with a large integer $`b`$ in place of the number of steps there. More explicitly, choose $`b`$ from a sufficiently long fixed list with successive ratios greater than $`2/\tau`$, starting with $`b\ge3/\tau`$ so large that $`\tau b y\ge5B`$. By (3) we can achieve
```math
 \int_{\tau b y}^{2by}(1-\rho)\,\frac{dt}t\le\tau^4
```
and can pass to a further subsequence with $`b`$ fixed. The total length here on which $`\rho\lt1-\tau`$ is at most $`2\tau^3by`$. Exclude also the two end strips of length $`\tau Q`$ in each cluster interval $`[v,v+Q)`$. In an interval of length $`\tau by`$ they cost at most $`2\tau(\tau by+2Q)`$ by separation. Averaging $`t`$ over $`[\tau b y,2\tau b y]`$ yields a choice for which all but $`O(\tau b)`$ indices $`0\le i\le b`$ satisfy
```math
 v_i+\tau Q\le t+i y\le v_i+(1-\tau)Q
```
for some start $`v_i`$ of a cluster full to tolerance $`\tau`$. Call such indices good. The clusters are distinct since $`y\gt Q`$, and later than $`U`$ for the chosen large $`b`$.

For good $`i\lt j`$ we have
```math
 |v_j-v_i-(j-i)y|\le(1-2\tau)Q.
 \tag{9}
```
For consecutive integers $`i,j=i+1`$ that are both good, use (8) to obtain
```math
 v_j-v_i\le y'-(1+k\alpha_n-O(\tau+1/n))n.
```
Across a gap of $`j-i\gt1`$ between successive good indices, take $`u`$ to be the sum of $`j-i`$ distinct terms of $`U`$ at most $`y`$. By (9) we can apply (7), since changing $`(j-i)y`$ to $`u`$ costs at most $`bT_0=o(\tau Q)`$. This gives $`v_j-v_i\le(j-i)y'`$ for large $`n`$. The total length of all such gaps is $`O(\tau b)`$.

Let $`i,j`$ now be the first and last good indices. By addition we have
```math
 v_j-v_i\le (j-i)y'-(1+k\alpha_n-O(\tau+1/n))b n.
```
Select one term from the cluster starting at $`v_j`$ as the smaller sum. For the larger, take one from the cluster starting at $`v_i`$ and $`j-i`$ distinct terms of $`U`$ at least $`y'`$. The difference $`g`$ between the two sums satisfies
```math
 (1+k\alpha-O(\tau)-o(1))b n\le g\le(1-2\tau)Q+O(bT_0)\le Q-T_0 .
```
The lower bound uses $`1/b\le\tau`$ to absorb the cost of moving to an arbitrary member at either end. The upper bound uses (9). The smaller sum is at most $`(1+2\tau)by+T_0`$, so the shift divided by $`g`$ is at most
```math
 \frac Bn(1/\lambda+O_{\beta,d}(\tau)+o(1)).
```
Starting with $`[T_0,Q]`$, take the union of its two overlapping translates and repeat with fresh terms as in Third, Section 4. To obtain diameter $`2H`$ we use only $`O(n/\ell)`$ terms with constants allowed to depend on the fixed parameters and $`\tau,b`$. Thus there are enough choices even from the top $`\lceil\tau n\rceil`$ terms of $`U`$. The last shift is $`O(B)`$ and before it the total increment is at most $`\delta Q/\ell+T_0+2`$. We obtain (4) by first choosing $`\tau`$ small enough.

## 5. The possible starts

If $`M`$ is finite we record a further restriction. Every limit of $`z/Q`$ for a cluster start with bounded $`z/Q`$ is a positive integer. Indeed suppose this limit lies strictly between $`j`$ and $`j+1`$. Far beyond $`z`$ there are $`j+1`$ successive gaps of starts all between $`Q`$ and $`(1+\epsilon)Q`$, for any fixed small $`\epsilon\gt0`$ and all sufficiently large $`n`$. To justify this, take the interval $`[bQ,X_0]`$ with fixed $`b`$ larger than the bounds for $`z/Q`$ and $`B/Q`$. If each group of $`j+1`$ gaps has a gap larger than $`(1+\epsilon)Q`$, every interval of length $`(2j+6)Q`$ there must have uncovered length at least $`\epsilon Q`$ for $`0\lt\epsilon\lt1`$. Otherwise the central portion is covered by successive cluster intervals with all intervening gaps at most $`\epsilon Q`$. Partitioning into such intervals contradicts (3) since $`X_0/Q\to\infty`$.

Consequently two of these later starts $`v,v'`$ would give
```math
 T_0\le v'-v-z\le Q
```
on taking $`\epsilon`$ sufficiently small. This is forbidden. Thus we may pass to a subsequence with a limiting fraction $`\alpha_i`$ for every positive integer $`i`$, counting terms in $`[(i-1/3)Q,(i+1/3)Q]`$ divided by $`W`$. There is at most one contributing cluster there for large $`n`$, and the limits are unchanged for any other fixed radius $`\epsilon Q`$ with $`0\lt\epsilon\lt1/2`$. We make this extraction before choosing $`a`$ and $`p`$ in Section 1.

Let $`\Omega`$ be the supremum of the efficiencies $`\lambda`$ in Section 4 over all further subsequences with positive finite $`\beta`$ and positive $`\alpha`$. As in Third, Section 7, this set is nonempty. Indeed by (3) and the packing estimate (7) of Third, $`T(rB)-T(B)\ge\log r-O(1)`$, ruling out uniformly negligible clusters of size $`o(n)`$ on every fixed multiple range. With $`r=1`$, (5) shows $`\Omega\lt\infty`$ and $`p\gt0`$ by using Section 4 and letting $`s`$ decrease to $`c\delta/\lambda`$ and $`\delta`$ decrease to $`p`$. For general $`r`$ this yields
```math
 b_0\le\limsup_n T(rB)-\log r-\log\Omega
          +\log c-1-\log(1-2a)+O(1/r),
 \tag{10}
```
using $`\log p-(1-2a)p\le-1-\log(1-2a)`$. On every compact range of $`z/B`$ inside $`(0,\infty)`$ the definition gives
```math
 m_z/W\le G(z/B)+o(1),\qquad G(v)=\min(1,(\Omega v-1)_+/k),
 \tag{11}
```
uniformly, by taking a further convergent subsequence in case of failure.

## 6. Maximizing over the first layers

For $`u\gt0`$ write
```math
 J_k(u)=\gamma+\log u-
 \sum_{1\le i\lt u}\frac{1-((k+1)i/u-1)_+/k}{i},\qquad
 I_k=1-\frac{\log(k+1)}k .
```
We will prove
```math
 I_k\lt\max_{u\gt0} J_k(u)=\Gamma_k,
 \qquad\text{with equality in the maximum only at }u=m.
 \tag{12}
```

First let $`M=\infty`$. On $`[\xi B,rB]`$ for fixed $`0\lt\xi\lt r`$ use (11). In the coordinate $`v=z/B`$ each cluster contributes at most $`(Q/B)(G(v)+o(1))/v`$ and the separation is at least $`Q/B`$. Comparing with the integral on disjoint intervals of length $`Q/B`$ and then using (6) at the lower end gives
```math
 \limsup_n T(rB)\le\int_0^r G(v)\,\frac{dv}{v}
 =\log(r\Omega)-\log(k+1)+I_k
```
for $`r\ge(k+1)/\Omega`$. Any cluster straddling the initial cutoff costs $`o(1)`$ for fixed $`\xi`$. In (10) let $`r\to\infty`$ and then let $`a`$ decrease to zero. Although $`\Omega`$ can depend on the subsequence used for $`a`$, it cancels before taking the latter limit. Thus (12) gives a strict saving in (1).

For finite $`M`$ we have
```math
 \Omega=M\sup_{i:\alpha_i\gt0}\frac{1+k\alpha_i}{i},
 \qquad u=\frac{(k+1)M}{\Omega}.
```
In particular the value is independent of $`a`$ and any further extraction. We have
```math
 \alpha_i\le G(i/M)=\min(1,((k+1)i/u-1)_+/k).
```
For any fixed $`r`$ with $`rM`$ nonintegral, $`T(rB)\to\sum_{i\lt rM}\alpha_i/i`$ by Section 5. Subtracting $`\log r+\log\Omega`$ and letting $`r\to\infty`$ gives at most $`J_k(u)-\log(k+1)`$, with a strict deficit if even one $`\alpha_i`$ is below its bound. This follows by comparing the sum with $`H_{\lfloor rM\rfloor}`$, allowing also a limit of $`-\infty`$. Now (10) as $`a`$ decreases to zero and (12) prove (1), and equality forces (2) on every extracted subsequence.

**Proof of (12).** The function is continuous. For $`u\le1`$ it is $`\gamma+\log u`$. Between successive positive integers it is strictly convex in $`\log u`$ since it has the form $`\log u+C+C'/u`$ with $`C'\gt0`$. Here the only breakpoints occur at $`u=i`$ and $`u=(k+1)i`$, and the interval $`(u/(k+1),u)`$ contains a positive integer when $`u\gt1`$ is nonintegral. It suffices to compare integers.

At an integer $`l\le k+1`$ the expression equals
```math
 J_k(l)=\gamma+\log l-\frac{k+1}k(H_l-1).
```
The sign of the difference to $`l+1`$ is the sign of $`(l+1)\log(1+1/l)-1-1/k`$. The midpoint and trapezoid bounds for $`1/t`$ put $`(l+1)\log(1+1/l)-1`$ strictly between $`1/(2l+1)`$ and $`1/(2l)`$. This gives the unique maximum at $`l=\lceil k/2\rceil`$ among these integers.

For the remaining comparisons put $`E_l=H_l-\log l-\gamma`$. We use
```math
 \frac1{2l}-\frac1{12l^2}\lt E_l\lt\frac1{2l}.
```
Indeed $`\frac1{2l}-E_l`$ is the sum of trapezoid errors from $`l`$ to infinity. The error on $`[j,j+1]`$ is less than $`1/(12j^2)-1/(12(j+1)^2)`$. With $`v=1/(2j+1)`$ the two quantities expand as $`\sum_{h\ge1}4h v^{2h+1}/(2h+1)`$ and $`\sum_{h\ge1}4h v^{2h+1}/3`$, respectively.

For an integer $`l\ge k+1`$ set $`s=l/(k+1)`$, $`j=\lfloor s\rfloor`$. Direct summation gives
```math
 k(J_k(l)-I_k)= H_j-\log s-\gamma+1-j/s-(k+1)E_l .
```
The function $`H_j-\log s-\gamma+1-(j+1/2)/s`$ on $`j\le s\lt j+1`$ is largest at $`s=j+1/2`$, with value $`H_j-\log(j+1/2)-\gamma`$. These values decrease in $`j`$ by the midpoint bound. Thus
```math
 k(J_k(l)-I_k)\le1-\gamma-\log(3/2)+\frac1{12(k+1)}.
```
On the other hand take $`l_0=\lceil(k+1)/2\rceil`$ and $`t=(k+1)/l_0\in[3/2,2]`$. The small-integer formula gives
```math
 k(J_k(l_0)-I_k)=1-\gamma+\log t-(k+1)E_{l_0}
 \gt1-\gamma+\log(3/2)-3/4 .
```
This is positive and strictly larger than the preceding bound, since $`\gamma\lt0.58`$ and $`\log(3/2)\gt0.40`$. This proves (12).
