# A lower bound everywhere and a bound on local excess

We prove the [theorem and its generalization](README.md) for an eventually nondecreasing function $`1\le f(x)\le\log x`$ with $`f(2x)=O(f(x))`$. In particular its values at arguments within any fixed factor are comparable for large arguments.

We follow [Asaka Astronage, *A thin asymptotic basis with sublogarithmic representation function*, v1, `2–6](https://hexagonmath.org/pdf/2612.00888v1#page=3). The table, the exponents in the prefix estimates and the carry correction are from that construction. We amplify one early plane and prove an extra geometric property to control the clustering of large counts.

## 1. A stage at scale $`M=p^{32}`$

Write $`u=f(M)`$, $`k=\lceil\sqrt u\rceil`$, with $`p`$ a large prime. Use $`V=(\mathbb F_p^2)^{16}`$, projection $`\pi_i`$ onto the first $`i`$ planes and the base-$`p`$ digit bijection $`E:V\to\mathbb Z/M\mathbb Z`$. Use the sixteen horizontal digits first, in order from the units place, and then the vertical digits. Let $`e`$ be the unit vector in the units place.

Take the three slopes of Astronage's Lemma 2.1. For clarity, if $`w`$ is a nonsquare outside $`\{-1,-3,-1/3\}`$, these are $`1,w,2w/(1+w)`$. Write $`\Gamma_c`$ for the union of the graphs $`y=ax^2+c`$ on those slopes. Every pair $`\Gamma_c,\Gamma_{c'}`$ has between one and eighteen ordered representations of every plane target. Indeed for horizontal sum $`h`$ the first two slopes paired together give, after removing the shifts, the values

```math
w h^2/(1+w)+(1+w)t^2.
```

The last slope paired with itself gives the same expression with $`t^2`$ replaced by $`w t^2`$ after rescaling the variable. Every slope sum is nonzero, so there are at most two roots per ordered slope pair. Any line meets $`\Gamma_c`$ in at most six points.

Form a table $`T\subset V`$ by requiring each successive plane to belong to such a row with shift depending only on the preceding planes. The first four shifts are zero. In plane two use instead the union of $`\Gamma_c`$ for $`0\le c<k`$. There are at most $`3pk`$ points in that plane. Each point belongs to at most three of the translates since for each slope its shift is determined. Consequently the plane-two self-count is between $`k^2/9`$ and $`18k^2`$. In every other plane the bounds apply for each pair of already chosen prefixes. By extending pairs one plane at a time, for every choice of the table functions,

```math
|T|\le 3^{16}k p^{16},\qquad
k^2/9\le r_T(v)\le18^{16}k^2
\quad(v\in V).
\tag{1}
```

Any line whose direction is nonzero in plane one meets $`T`$ in at most six points. So does any line constant through plane thirteen, by projecting onto its first varying plane. In either case earlier shifts are fixed and that projection is injective on the line.

## 2. Choosing coordinates with an extra line condition

Let $`P`$ be the set of earlier positive integers, assumed below $`(L+2)M`$ with $`|P|\le J k p^{16}`$, for fixed $`L,J`$ specified below. Take

```math
D=\{E^{-1}(a\bmod M):a\in P\},\qquad D^+=D+\mathbb F_p e.
```

There is an invertible linear map $`G`$ such that $`\pi_1Ge\ne0`$ and the following properties hold.

* Each fiber on $`D`$ of $`\pi_4 G`$ has size $`O(kp^8)`$.
* Each fiber on $`D`$ of $`\pi_i G`$ has size $`O(kp^a)`$ for the pairs

```math
(i,a)=(7,7),(8,6),(9,4),(11,2).
```

* Each fiber on **$`D^+`$** of $`\pi_{13}G`$ lies in an affine line, including empty and singleton fibers.

Here and throughout, constant bounds can depend on $`L,J`$. To check these assertions, choose a uniformly random linear endomorphism. On $`D`$, the expected sum of squares of the deviations of the depth-four fiber sizes from their mean is at most $`|D|`$ by counting collisions, since the projections of two distinct inputs coincide at that depth with probability $`p^{-8}`$. For any set $`S`$ the expected number of ordered noncollinear triples in common depth-$`i`$ fibers is at most $`|S|^3p^{-4i}`$, by independence on the two difference vectors. At depth thirteen with $`S=D^+`$ this is at most

```math
(Jkp^{17})^3 p^{-52}=O(k^3/p)=o(1).
\tag{2}
```

A random map is singular with probability at most $`1/(p-1)`$ by counting kernel lines, and $`\Pr(\pi_1Ge=0)=p^{-2}`$. By Markov's inequality we can avoid all these failures and keep the square deviation and the four triple counts on $`D`$ within a fixed large multiple of the displayed budgets simultaneously. The depth-four mean plus the square root of the deviation budget is $`O(kp^8)`$. A fiber of size $`m>2p`$ supplies at least $`m(m-1)(m-p)`$ noncollinear triples. For the four listed pairs we have $`4i+3a\ge48`$, giving the other size bounds. Absence of noncollinear triples proves the line condition.

All fiber conclusions pass to the corresponding reflected translates $`G(v-S)`$ under $`\pi_i`$.

## 3. Keeping the expected mixed count small

For $`v\in V`$ put $`W_v=G(v-D)`$. Let $`N_i(v)`$ count points of $`W_v`$ satisfying the first $`i`$ table conditions. We choose the shifts through plane thirteen so that simultaneously

```math
N_{13}(v)\ll k^2p^3.
\tag{3}
```

Here are the details of the adaptation of Astronage's Lemmas 4.1 and 4.2. There are at most $`(3p)^4 k`$ allowed prefixes at depth four. Thus $`N_4(v)\ll k^2p^{12}`$. Extend through the following blocks.

| Start | End | Bound on a starting fiber | Power of $`p`$ in the new count |
| --- | --- | --- | --- |
| 4 | 7 | $`O(k p^8)`$ | 9 |
| 7 | 8 | $`O(k p^7)`$ | 8 |
| 8 | 9 | $`O(k p^6)`$ | 7 |
| 9 | 11 | $`O(k p^4)`$ | 5 |
| 11 | 13 | $`O(k p^2)`$ | 3 |

Within a block of length $`b`$, choose an independent uniform vector of $`b`$ shifts per starting prefix. A passing point survives with probability at most $`(3/p)^b`$. For a row of the table with last column $`h`$, the input exponent is $`h+b`$, so the expected new count is at most $`\mu=C_0 k^2 p^h`$ for a fixed stage-independent constant at this step. The new count is a sum of independent contributions in $`[0,B]`$ with $`B=O(kp^h/p)`$. For such a sum $`Z`$, convexity on this interval gives

```math
\mathbb E\exp(Z/B)\le\exp((\exp(1)-1)\mu/B).
```

The probability of exceeding $`3\mu`$ is at most $`\exp(-\mu/B)`$, enough for a union bound over $`p^{32}`$ targets. Fix the choices one block at a time. This proves (3).

For the last three planes leave one independent uniform triple of shifts $`Z_q`$ per depth-thirteen prefix $`q`$. Each point counted in (3) now has probability at most $`(3/p)^3`$ of surviving, so the final mixed count on $`W_v`$ has expectation $`O(k^2)=O(u)`$.

## 4. Turning the table into integers

Let $`H\subset\mathbb Z/M\mathbb Z`$ consist of all $`\sum_{i=1}^{31}\epsilon_i p^i`$ with $`\epsilon_i\in\{0,1\}`$. It contains zero and has bounded size. For all digit words $`x,y`$ one has

```math
E(x)+E(y)=E(x+y)+h,\qquad h\in H ,
```

by removing each digit's independent overflow. Write $`U=G^{-1}T`$, $`C=E(U)-H`$, and take as the stage

```math
S=\{jM+[c]_M:1\le j\le L+1,\ c\in C\},
\qquad L=16\cdot 8^{32}.
```

Here $`[c]_M`$ is the representative in $`[0,M)`$. We have $`S\subset[M,(L+2)M)`$ and $`|S|\le Jk p^{16}`$ with $`J=(L+1)2^{31}3^{16}`$.

For each integer $`3M\le n<(2L+3)M`$, take the word target $`E^{-1}(n\bmod M)`$. By (1) there are at least $`k^2/9`$ ordered pairs $`x,y\in U`$ with that sum. Use the residues $`E(x),E(y)-h`$. Distinct pairs give distinct first residues. After accounting for a possible carry of one between the two ordinary representatives, the required row sum is between $`2`$ and $`2L+2`$ inclusive. Hence all these representations lift. Conversely, for any $`n`$ fix two corrections and an overflow. They specify a word target, and there are at most $`L+1`$ choices of lift for the first residue. Thus

```math
r_S(n)\ll u\quad\text{for all }n,\qquad
r_S(n)\ge u/9\quad(3M\le n<(2L+3)M).
\tag{4}
```

Every interval of at most $`p`$ consecutive integers contains $`O(1)`$ points of $`S`$, for *every* choice of shifts. For a fixed correction, adding it to the integers and decoding modulo $`M`$ gives at most two lines in direction $`e`$ since only the units digit varies within each aligned block of length $`p`$. The first-plane line bound applies after $`G`$ by $`\pi_1Ge\ne0`$.

## 5. What one realized row can do

Assume for now that $`P\cap[p,\infty)`$ has $`O(1)`$ members in every interval of length at most $`p^{1/32}`$. We verify this hypothesis below. Old summands below $`p`$ give only $`O(1)`$ representations at any target, by the short-interval bound on $`S`$.

For each $`n`$, overcount the remaining mixed representations by counting all choices

```math
a\in P,\quad a\ge p,\quad
b=jM+[E(x)-\rho]_M,\quad
1\le j\le L+1,\quad \rho\in H,\quad
Gx\in T,\qquad a+b=n .
```

Call this count $`R_n`$ and group its terms by $`q=\pi_{13}Gx`$. Each group depends on $`Z_q`$ alone. For a fixed correction $`\rho`$ and overflow $`h`$, putting $`d=E^{-1}(a\bmod M)`$ gives

```math
x=E^{-1}((n+\rho-h)\bmod M)-d .
\tag{5}
```

For fixed $`x,\rho,n`$ there are at most $`L+1`$ choices of $`j`$, each determining $`a`$. Applying (3) and the last-block expectation to (5) shows $`\mathbb E R_n=O(u)`$.

Fix an interval of at most $`p^{1/32}`$ integer targets, a prefix $`q`$ and any value of $`Z_q`$. For each $`\rho,h`$, the first word on the right of (5) moves on at most two lines in direction $`e`$. Thus the possible $`Gx`$ lie in at most two translates of $`-GD^+`$. At prefix $`q`$ each of those fibers lies on a line by (2). A line containing two such points has constant prefix through plane thirteen, so **at most six** of its points pass the table. For a singleton the bound is automatic.

There are therefore only boundedly many possible $`x`$ in this row for the **whole interval**. Each produces only boundedly many $`b`$. For each fixed $`b`$ the admissible $`a`$ are in a translate of the same interval, and our hypothesis on the earlier integers bounds their number. This proves both boundedness requirements of the [disjoint witness lemma](WITNESSES.md) with a constant independent of $`p`$.

Choose as lists all intervals in $`[M,2(L+2)M]`$ of length at most $`\min(p^{1/32},\exp(u))`$. There are fewer than $`M^3`$ for large $`M`$. Fix the last shifts by that lemma. With constants independent of the stage, on every such list,

```math
\sum_{\substack{n\in I\\ R_n>K_0 u}}R_n\log(R_n/u)\le C_0\log M.
\tag{6}
```

## 6. All stages and all integers

Choose primes successively in $`(b4^i,2b4^i]`$ for $`i\ge0`$, starting with a sufficiently large integer $`b`$, by Bertrand's postulate. Consecutive prime ratios lie between 2 and 8. At each step take $`P`$ to be the union of all earlier stages. The geometric growth and monotonicity of $`k`$ give $`|P|\le J k p^{16}`$ by summing the earlier bounds. The required upper endpoint for $`P`$ is automatic.

For the local hypothesis in Section 5, a window of length at most $`p^{1/32}`$ restricted to integers at least $`p`$ has endpoints within a factor two. Only boundedly many earlier stages can meet it, since their left endpoints grow geometrically and their right endpoints are a fixed multiple of the left ones. Each such stage uses a prime $`p'\ge (p/(L+2))^{1/32}`$. Partitioning the window into boundedly many intervals of length at most $`p'`$ proves the hypothesis using Section 4. This argument does not depend on the constant obtained in (6), so there is no circular choice.

Let $`A`$ be the union. The same geometric argument gives $`|A\cap[X,X+X^{1/32}]|\ll1`$. Summing stage sizes gives $`|A\cap[1,X]|\ll\sqrt{X f(X)}`$. For every large $`n`$ choose the last stage with $`3M\le n`$. Then $`n<3\cdot 8^{32}M<(2L+3)M`$, so (4) proves the lower bound using comparability of $`f`$. Summing that bound on $`[X/2,X]`$ gives the matching lower bound on size.

Finally, assign each ordered pair to the later of the first stages containing its two members. A contributing stage must have $`M\le n<2(L+2)M`$. Only a bounded number $`B_0`$ of stages can contribute anywhere in $`[X,2X]`$, and for each such stage $`M\asymp X`$ and $`u\asymp f(X)`$. By (4) and Section 5,

```math
r_A(n)\le C_1 f(X)+2\sum_{\text{contributing stages}} R_n .
```

Use $`R_n=0`$ outside a stage's target interval. Choose a sufficiently small constant $`c>0`$ so that $`\exp(c f(X))\le\min(p^{1/32},\exp(u))`$ for all these stages. This is possible since $`f(X)\le\log X`$ and $`p^{1/32}=M^{1/1024}`$. If $`r_A(n)>K f(X)`$ with $`K`$ sufficiently large, some stage has $`R_n\ge r_A(n)/(4 B_0)>K_0 u`$ and $`\log(R_n/u)\ge\tfrac12\log(r_A(n)/f(X))`$. Charge that target to one such stage. Apply (6) to the intersection with each stage's target interval and sum over the bounded list of stages. This proves the asserted local estimate.
