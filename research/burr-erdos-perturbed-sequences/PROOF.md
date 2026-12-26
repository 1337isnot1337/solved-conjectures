# Two questions of Burr and Erdős on perturbed sequences

OpenAI Codex and Cinna Davis · 26 December 2026

Stefan A. Burr and Paul Erdős ask both questions in the last paragraph before the references in *Completeness properties of perturbed sequences*, Journal of Number Theory **13** (1981), 446–455, <https://doi.org/10.1016/0022-314X(81)90036-6>. See Theorem 3.6 on p. 453 and the questions on p. 455 at <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=8> and <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=10>.

## 1. Statements

Write $`\varphi=(1+\sqrt5)/2`$ and $`\mathbb N_0=\{0,1,2,\ldots\}`$. For a sequence $`s=(s_n)_{n\ge1}`$ of positive integers let

```math
P(s)=\left\{\sum_{i\in I}s_i \ \middle|\ I\subseteq\{1,2,\ldots\},\ I\text{ finite}\right\}.
```

The indices must be distinct. Their values may agree. Including the empty sum gives zero and affects neither of the following properties. A sequence is **complete** if $`P(s)`$ contains every sufficiently large integer. It is **subcomplete** if $`P(s)`$ contains $`a+d\mathbb N_0`$ for some integers $`a\ge0`$ and $`d\ge1`$. For nonnegative integer bounds $`X=(X_n)`$, an $`X`$-perturbation has $`t_n=s_n+e_n`$ with $`e_n\in\{0,\ldots,X_n\}`$. A constant in place of $`X`$ gives the same bound at each index.

**Theorem 1.** For $`0\lt\beta\lt\varphi`$, put $`X_n=\lfloor\beta^n\rfloor`$. There exists a sequence $`s`$ with $`s_{n+1}/s_n\to\varphi`$ for which no $`X`$-perturbation is subcomplete **if and only if** $`\beta\le1`$.

We prove two more general assertions.

1. For each integer $`B\ge0`$ there is such a sequence for the constant bound $`B`$.
2. Fix a real $`p>1`$. Suppose $`X_n\ge\lfloor n^p\rfloor`$ for all sufficiently large $`n`$. Every sequence with $`s_{n+1}/s_n\to\varphi`$ has an $`X`$-perturbation for which $`r+d\mathbb N_0\subseteq P(t)`$ with $`0\le r\lt d`$.

Indeed $`0\lt\beta\lt1`$ gives zero bounds, and $`\beta=1`$ gives the unit bound. For every $`\beta>1`$, $`\beta^n`$ eventually exceeds $`n^2`$. Thus the second assertion also applies at and above $`\varphi`$, beyond the range of Theorem 3.6.

**Theorem 2.** There is a subcomplete sequence $`s`$ with $`s_n=o(2^n)`$ for which no 1-perturbation is complete. One example is $`s_n=3(F_{n+2}-1)`$, where $`F_0=0`$, $`F_1=1`$ and $`F_{n+2}=F_{n+1}+F_n`$. A second example allows the larger bounds $`X_n=\lfloor\varphi^n\rfloor`$. Both examples have successive ratios tending to $`\varphi`$.

## 2. Gaps at alternating sums

We use the argument of Burr and Erdős, Theorem 3.5 on pp. 452–453, with a gap of width $`J`$. See <https://users.renyi.hu/~p_erdos/1981-02.pdf#page=7>.

Suppose $`J\ge1`$ is an integer, $`t_1\ge J+1`$, $`t_2\ge t_1`$ and $`t_n\ge t_{n-1}+t_{n-2}`$ for $`n\ge3`$. Set $`U_0=0`$ and $`U_n=t_n+t_{n-2}+\cdots`$, ending at index 1 or 2. Then for every odd $`n`$,

```math
[U_n-J,U_n-1]\cap P(t)=\varnothing.
```

In fact $`G_n=t_{n+1}-U_n`$ satisfies

```math
G_0=t_1,\qquad G_1=t_2-t_1,\qquad
G_n=G_{n-2}+t_{n+1}-t_n-t_{n-1}\quad(n\ge2).
```

Hence $`G_n\ge J+1`$ for even $`n`$ and $`G_n\ge0`$ for odd $`n`$. Fix $`1\le j\le J`$. The integer $`U_1-j`$ lies strictly between 0 and the smallest term. For odd $`n\ge3`$, the target $`U_n-j`$ is less than $`t_{n+1}`$, hence less than every later term. Also

```math
U_n-j-\sum_{i\lt n}t_i
=U_n-j-U_{n-1}-U_{n-2}=G_{n-1}-j\ge1.
```

Any representation must use index $`n`$. Removing it would represent $`U_{n-2}-j`$, which proves the claim by induction.

## 3. A subcomplete sequence with no complete perturbation

Take $`b_1=1`$, $`b_2=2`$ and $`b_n=b_{n-1}+b_{n-2}+1`$ for $`n\ge3`$. Then $`b_n=F_{n+2}-1`$, and $`b_n\le 1+\sum_{i\lt n}b_i`$ for all $`n`$. This inequality ensures that the sums of each prefix fill the interval of integers from zero to its total. At each step the preceding interval and its translate by $`b_n`$ overlap or are adjacent. Consequently $`s=3b`$ satisfies $`P(s)=3\mathbb N_0`$. Its ratio limit is $`\varphi\lt2`$, so $`s_n=o(2^n)`$.

Every 1-perturbation has $`t_1\ge3`$, $`t_2>t_1`$ and

```math
t_n-t_{n-1}-t_{n-2}=3+e_n-e_{n-1}-e_{n-2}\ge1.
```

Section 2 with $`J=1`$ gives arbitrarily large missing integers. This proves Theorem 2 for the unit bound.

For the larger bound, start again with $`b_1=1`$, $`b_2=2`$, now setting

```math
a_n=\lceil\varphi^{n-4}\rceil,\qquad
b_n=b_{n-1}+b_{n-2}+a_n\quad(n\ge3),\qquad s_n=8b_n.
```

We have $`a_3=1`$, and $`b_i\ge\varphi^{i-1}`$ by induction. Thus $`a_n\le b_{n-3}`$ for $`n\ge4`$. The interval argument still applies and gives $`P(s)=8\mathbb N_0`$.

To check growth, for any recurrence of this form iteration gives

```math
b_n=F_{n-2}b_1+F_{n-1}b_2+\sum_{j=3}^n F_{n-j+1}a_j\qquad(n\ge2).
```

Here $`a_j=\varphi^{j-4}+O(1)`$. The initial and rounding terms contribute $`O(\varphi^n)`$. In $`F_k=(\varphi^k-(-1/\varphi)^k)/\sqrt5`$, the first term contributes $`\varphi^{n-3}/\sqrt5`$ for each $`j`$ in the sum. The other terms have absolute sum at most $`\varphi^{n-3}\sum_{k\ge1}\varphi^{-2k}/\sqrt5`$. Hence $`b_n\sim n\varphi^{n-3}/\sqrt5`$, giving the required limits.

For $`0\le e_i\le\lfloor\varphi^i\rfloor`$ we have $`t_1\ge8`$, $`t_2>t_1`$ and

```math
t_n-t_{n-1}-t_{n-2}
\ge 8a_n-\varphi^{n-1}-\varphi^{n-2}
\ge(8-\varphi^4)\varphi^{n-4}>0.
```

Section 2 proves incompleteness again.

## 4. Bounded perturbations can all fail to be subcomplete

To exclude every infinite progression we need arbitrarily large missing integers in **each** residue class for **each** modulus. We arrange this by choosing the increments of the odd alternating sums modulo successively larger integers.

Fix $`B\ge0`$. Start with $`s_1=B+4`$, $`s_2=4B+10`$. Partition the odd indices $`3,5,7,\ldots`$ in order into blocks of lengths $`D=1,2,3,\ldots`$. For $`n\ge3`$ take the least integer satisfying

```math
s_n\ge s_{n-1}+s_{n-2}+2B+2,
\qquad s_n\equiv1\pmod D\quad\text{if }n\text{ is odd in block }D.
```

There is no congruence at even indices. The surplus $`a_n=s_n-s_{n-1}-s_{n-2}`$ is positive and $`O(B+n)`$, since the congruence adds at most $`D-1`$. Apply the recurrence formula in Section 3 with $`s`$ in place of $`b`$. After division by $`\varphi^n`$ each summand is bounded by $`a_j\varphi^{-j}`$ since $`F_k\le\varphi^{k-1}`$ for $`k\ge1`$. This is summable and each fixed summand has a limit. The initial terms give a positive limit, so $`s_n/\varphi^n`$ tends to a finite positive constant.

For every $`B`$-perturbation we have $`t_1\ge B+4`$, $`t_2-t_1\ge2B+6`$, and $`t_n-t_{n-1}-t_{n-2}\ge2`$. Use Section 2 with $`J=B+1`$. Fix any modulus $`d\ge1`$ and take a block whose length $`D`$ is a multiple of $`d`$. At each odd index in this block,

```math
U_n-U_{n-2}=t_n\equiv1+e_n\pmod d,\qquad 1\le1+e_n\le J.
```

Starting at the odd alternating sum immediately before the block, form a walk on the integers with increments $`1+e_n`$ at the successive odd indices. Each new position $`v`$ agrees with $`U_n`$ modulo $`d`$. If the preceding position was $`u`$, every integer from $`u`$ through $`v-1`$ is congruent to a missing integer from $`U_n-J`$ through $`U_n-1`$. Over the block these intervals of the walk cover at least $`D`$ consecutive integers. Thus the actual missing integers meet every residue modulo $`d`$. Such blocks occur arbitrarily late and $`U_n-J\to\infty`$ along odd indices. This proves assertion 1 of Theorem 1.

## 5. Choosing a perturbation when a fixed power suffices

Suppose $`s_{n+1}/s_n\to\varphi`$ and $`X_n\ge\lfloor n^p\rfloor`$ eventually, for some fixed $`p>1`$. From that point on, use only the $`B_n=1+\lfloor n^p\rfloor`$ choices beginning at $`s_n`$. At the finitely many earlier indices use $`B_n=1`$.

The aim is to find a prefix with fewer holes in its sums than there are choices for each later term. A residue class will then have no holes in the prefix. We can preserve that class by making every later term a multiple of its modulus.

### 5.1. Greedy choices and the density of holes

For an auxiliary sequence $`t`$ put

```math
T_n=\sum_{i=1}^n t_i,\qquad P_n=P(t_1,\ldots,t_n),\qquad
H_n=([0,T_n]\cap\mathbb Z)\setminus P_n,\qquad h_n=|H_n|.
```

Start with $`T_0=0`$ and $`P_0=\{0\}`$. Complementing a subset of indices reflects both $`P_n`$ and $`H_n`$ about $`T_n/2`$. We have $`P_n=P_{n-1}\cup(t_n+P_{n-1})`$. With all earlier choices fixed, choose the smallest allowed $`t_n`$ minimizing

```math
R_n(u)=|H_{n-1}\cap(u+H_{n-1})|
\quad(s_n\le u\le s_n+B_n-1,\ u\in\mathbb Z).
```

Write $`R_n=R_n(t_n)`$. This counts the holes in the common part of the two intervals supporting the copies of $`P_{n-1}`$.

For any $`1\lt\lambda\lt\varphi`$, eventually $`s_{n+1}\ge\lambda s_n`$. Thus $`B_n=o(s_n)`$, and $`t_n/s_n\to1`$ uniformly over the choices at index $`n`$. Consequently

```math
\frac{t_{n+1}}{t_n}\to\varphi,\qquad
\frac{T_n}{t_n}\to\frac{\varphi}{\varphi-1}=\varphi^2,\qquad
T_n-t_{n+1}=t_n+o(t_n).
```

The middle limit follows by Stolz–Cesàro since eventually $`t_n`$ increases strictly and $`(T_n-T_{n-1})/(t_n-t_{n-1})\to\varphi^2`$. The same limits hold with $`s`$ in place of $`t`$. In particular $`t_{n+1}/T_n\to1/\varphi`$, so the intervals overlap from some point on.

There is an integer $`C\ge1`$ bounding every gap between successive elements of each $`P_n`$. Once the intervals overlap, a gap cannot increase. An open gap cannot cross an endpoint of either interval since all four endpoints are represented. It therefore lies in a single copy's interval, where the previous gap bound applies. Enlarge $`C`$ to cover the finite beginning.

Every block of $`C`$ consecutive integers contains a point outside $`H_{n-1}`$, including blocks extending outside $`[0,T_{n-1}]`$. For a fixed old hole $`x`$, the values $`x-u`$ run through $`B_n`$ consecutive integers. Eventually at least $`\lfloor B_n/C\rfloor\ge B_n/(2C)`$ of them are outside $`H_{n-1}`$. If $`x\lt s_n`$ they are all negative. Bounding the minimum by the mean over $`u`$ gives

```math
R_n\le q\,|H_{n-1}\cap[s_n,T_{n-1}]|,\qquad q=1-\frac1{2C}\lt1.
```

Let $`L_n=|H_n\cap[0,t_{n+1})|`$. Below $`t_n`$, holes at stage $`n`$ coincide with those at stage $`n-1`$. By reflection, for all large $`n`$,

```math
\begin{aligned}
h_n&=2L_{n-1}+R_n,
\\ h_n-L_n&=|H_n\cap[0,T_n-t_{n+1}]|=L_{n-1}+o(t_n).
\end{aligned}
```

The first identity counts the two exteriors and the overlap. The error in the second is at most $`|T_n-t_{n+1}-t_n|+1`$. Likewise the set counted in the mean bound reflects to the old holes in $`[0,T_{n-1}-s_n]`$. Its endpoint is $`t_{n-1}+o(t_n)`$. Below $`t_{n-1}`$, holes at stage $`n-1`$ agree with those at stage $`n-2`$. Hence $`R_n\le qL_{n-2}+o(t_n)`$, and

```math
L_n\le L_{n-1}+qL_{n-2}+o(t_n).
```

Divide by $`t_{n+1}`$. The upper limit $`\ell=\limsup L_n/t_{n+1}`$ lies in $`[0,1]`$ and satisfies $`\ell\le(\varphi^{-1}+q\varphi^{-2})\ell`$. Since $`\varphi^{-1}+\varphi^{-2}=1`$ and $`q\lt1`$, we have $`\ell=0`$. The second identity now gives $`h_n=o(T_n)`$.

### 5.2. Holes in short intervals

For every sufficiently large $`m`$ we have $`t_{m+1}\le3T_m/4`$ and $`t_{j+1}\le2t_j`$ for $`j\ge m+1`$. Put $`D_m=\lfloor T_m/4\rfloor`$. For any $`k\ge m`$, consider the tail sums $`Y=P(t_{m+1},\ldots,t_k)`$, with $`Y=\{0\}`$ if $`k=m`$. Their endpoints are 0 and $`T_k-T_m`$ and their successive gaps are at most $`t_{m+1}`$. Indeed the only possible increase in maximum gap comes from disjoint intervals when adjoining $`t_j`$. The separating gap would be

```math
t_j-\sum_{m\lt i\lt j}t_i.
```

This expression starts at $`t_{m+1}`$ and changes by $`t_{j+1}-2t_j\le0`$.

Every block of at most $`D_m`$ consecutive integers inside $`[0,T_k]`$ lies in some $`[y,y+T_m]`$ with $`y\in Y`$. Take the greatest $`y`$ at or below the left endpoint. If it is the last tail sum, the translated interval ends at $`T_k`$. Otherwise the block starts within $`3T_m/4`$ of $`y`$. As $`y+P_m\subseteq P_k`$ by disjointness of indices, the block contains at most $`h_m`$ holes.

For every sufficiently large $`m\le n-1`$, trim any interval of $`B_n`$ consecutive integers to $`[0,T_{n-1}]`$ and partition it into such blocks. It contains at most $`(B_n/D_m+1)h_m`$ old holes. In particular, averaging over $`u`$ as before gives

```math
R_n\le\left(\frac{h_m}{D_m}+\frac{h_m}{B_n}\right)h_{n-1}.
```

First fix $`m`$ and let $`n\to\infty`$, then let $`m\to\infty`$. Since $`h_m=o(T_m)`$, we have $`R_n\le\epsilon_n h_{n-1}`$ for some $`\epsilon_n\to0`$. When $`h_{n-1}=0`$ we may take $`\epsilon_n=0`$.

### 5.3. How holes outside the overlap persist

At any sufficiently late stage $`k`$ let $`A=T_k`$, $`b=t_{k+1}`$, $`c=t_{k+2}`$. Both $`A/b`$ and $`c/b`$ tend to $`\varphi`$, so

```math
A/2\lt b\lt A,\qquad c\lt2b,\qquad 2c\lt A+2b.
```

Outside the next overlap $`[b,A]`$, a hole has a unique parent in $`H_k`$. The possible children of $`x\in H_k`$ are $`x`$ if $`x\lt b`$, and $`x+b`$ if $`x>A-b`$. Count each hole in the overlap as a new root, without assigning it a parent.

If $`x\le A-b`$, it has only the lower child. That child stays on the lower side since $`A-b\le A+b-c`$. Induction shows that its subsequent descendants keep their distance from zero. By reflection a hole $`x\ge b`$ has one upper child and its descendants keep their distance from the right endpoint. Only $`A-b\lt x\lt b`$ gives two children. The next such middle interval $`(A+b-c,c)`$ has length $`2c-A-b\lt b`$, less than the separation of those children. At most one child can ever split again.

Thus one root has at most one descendant able to split at any given stage, and at most $`j+1`$ descendants after $`j`$ steps. Starting with all holes at stage $`n`$ as roots, for every fixed positive integer $`m`$ we obtain

```math
h_{n+m}\le(m+1)h_n+\sum_{i=1}^m(m-i+1)R_{n+i}.
```

Since the two intervals cover the new interval, each late step satisfies $`h_{k+1}\le2h_k`$. The sum is at most $`h_n\sum_{i=1}^m(m-i+1)2^{i-1}\epsilon_{n+i}=o(1)h_n`$ for fixed $`m`$. Eventually $`1+h_{n+m}\le(m+2)(1+h_n)`$. Iterating separately on each residue class modulo $`m`$ yields

```math
\limsup_{n\to\infty}(1+h_n)^{1/n}\le(m+2)^{1/m}.
```

Letting $`m\to\infty`$ gives $`1+h_n=\exp(o(n))`$.

### 5.4. Only finitely many overlap holes occur

To handle $`B_n`$ of polynomial size, count roots separately from their descendants. Fix $`k`$ so late that Section 5.3 applies thereafter and $`T_{i+1}\ge3T_i/2`$ for $`i\ge k`$. Count all holes at $`k`$ as roots and write

```math
M_j=h_k+\sum_{i=k+1}^j R_i\qquad(j\ge k).
```

At most $`8M_j`$ holes at stage $`j`$ lie in $`[T_j/10,9T_j/10]`$. To see this, follow one root. Once a descendant is on a permanent side at stage $`i`$, its later distance from that endpoint is constant and at most $`T_i`$. If $`i\le j-6`$, this is at most $`(2/3)^6 T_j\lt T_j/10`$. Only departures from the middle in the last six stages can contribute. Each split releases one child to a permanent side if the other stays in the middle. The last split may release both. Thus there are at most six such departures plus one extra child at the last split or one surviving middle descendant. A root already on a permanent side contributes at most one.

Now set $`m=\lfloor\log B_n/\log\varphi\rfloor`$. Then $`m\to\infty`$ and $`m\lt n`$ eventually. Since $`T_{m+1}/T_m\to\varphi`$, taking logarithms and averaging gives $`T_m=\varphi^{m+o(m)}`$. Thus $`D_m=n^{p+o(1)}`$, while Section 5.3 gives $`1+h_m=n^{o(1)}`$. The block estimate of Section 5.2 holds for every sufficiently large $`m\le n-1`$. With this moving choice, the fraction of old holes in any block of $`B_n`$ integers is at most

```math
q_n=(1+h_m)(1/D_m+1/B_n)=n^{-p+o(1)}.
```

Put $`A=T_{n-1}`$. For candidate $`u`$, reflection gives a bijection from overlap holes $`z`$ to ordered pairs of old holes

```math
(x,y)=(A-z,z-u),\qquad x+y=A-u.
```

Indeed the inverse is $`z=A-x=u+y`$. Uniformly in $`u`$, the ratio $`(A-u)/A`$ tends to $`1-1/\varphi\in(1/3,1/2)`$. Thus for all large $`n`$ the larger member lies between $`A/6`$ and $`A/2`$. At least one member belongs to the central interval just counted. For each fixed central member $`x`$, the other value $`A-u-x`$ runs through $`B_n`$ consecutive integers. It is an old hole for at most a fraction $`q_n`$ of the candidates. Allowing either order and taking the mean gives

```math
R_n\le 2\cdot 8M_{n-1}q_n,\qquad
M_n\le (1+16q_n)M_{n-1}.
```

Since $`p>1`$, the series $`\sum_n q_n`$ converges. The product of the factors in the last bound is finite, so the nondecreasing integers $`M_n`$ are eventually constant. Only finitely many roots occur. Each contributes at most $`n+1`$ holes at stage $`n`$, giving $`h_n=O(n)`$.

### 5.5. Preserving one residue class

Choose $`N`$ so large that $`d=h_N+1\le\lfloor N^p\rfloor`$ and, for every $`j>N`$,

```math
\lfloor j^p\rfloor\le X_j,\qquad
s_j+\lfloor j^p\rfloor\le\sum_{i\lt j}s_i.
```

The latter inequality depends only on the reference sequence, since $`\sum_{i\lt j}s_i/s_j\to\varphi>1`$. Among the $`d`$ residue classes at least one contains no hole in $`[0,T_N]`$. Its least nonnegative representative $`r`$ lies in this interval because $`0\in P_N`$ implies $`d\le T_N+1`$.

Keep the auxiliary prefix through $`N`$. Replace the entire tail by $`t_j=d\lceil s_j/d\rceil`$ and use $`T_j`$ for the new totals. The increase is at most $`d-1\le\lfloor j^p\rfloor`$, and $`t_j\le T_{j-1}`$. Every $`z\equiv r\pmod d`$ with $`T_{j-1}\lt z\le T_j`$ satisfies

```math
0\le z-t_j\le T_{j-1},\qquad z-t_j\equiv r\pmod d.
```

By induction the old indices represent $`z-t_j`$. Adjoin index $`j`$ once to represent $`z`$. The totals tend to infinity, so $`r+d\mathbb N_0\subseteq P(t)`$. This proves assertion 2 and completes the proof of Theorem 1.
