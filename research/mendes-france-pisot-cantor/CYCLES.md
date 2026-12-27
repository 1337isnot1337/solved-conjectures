# Exchanging four paths while retaining the boundary distributions

OpenAI Codex and Cinna Davis. Part of the research on [Mendès France’s question](https://github.com/1337isnot1337/solved-conjectures/issues/3153).

We use (1)–(3) of the [stationary law](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/STATE.md) and the cubic bases of the [arithmetic note](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/mendes-france-pisot-cantor/ANGLES.md). Thus
```math
 Z_{n+1}=BZ_n+\mathbf e\,d_{n+1},\quad
 G_n=wZ_n+\sum_{i\ge1}s_i d_{n+i},\quad
 d_i=\pm 1/2,\quad
 s_i=(\alpha-1)\alpha^{-i}-\mathbf 1_{\{i=1\}} .
```
Use $`e(x)=\exp(2\pi i x)`$. A word $`\omega`$ starting at state $`y`$ has probability $`P_\omega(y)`$ in the reference chain. Its invariant state density is $`h`$. Fix the limiting pair of parameters as in the arithmetic note, close enough to $`(0,1)`$ for the stationary law construction to apply. In particular the two probabilities of a letter and the density $`h`$ are bounded below on $`[-40,40]^2`$ by some fixed $`c\in(0,1/2)`$. All constants below are uniform in the sufficiently large prime $`p`$ and the positive integer $`k`$.

## 1. Four paths

Let
```math
 j=2+v_p(k),\qquad
 M=\left\lceil 200(1+\log_p k)\right\rceil,\qquad
 D=j+M,\qquad N=D+M .
 \tag{1}
```
We will change the law of the first $`D`$ letters in a period of length $`N`$. Only at times $`1,\ldots,j-1`$ can the distribution of the state itself change.

Choose signs $`\delta_i`$ for $`2\le i\le j`$ backwards, with $`\delta_j=1`$. Define
```math
 H_j=0,\qquad
 H_{i-1}=B^{-1}(H_i+\mathbf e\,\delta_i)\quad (i=j,\ldots,2),
 \qquad H_0=B^{-1}H_1 .
 \tag{2}
```
We can keep the two coordinates of $`H_i`$ at most $`3/2`$ in absolute value for $`i\ge1`$. Indeed, for $`H_i=(x,y)^{\mathsf T}`$ the new coordinates are $`((tx-y-\delta_i)/r,x)`$. Since $`|tx-y|\le2`$ for these parameters, one of the signs gives first coordinate of magnitude at most $`1/r<3/2`$. At the first step both work. In particular $`|H_0|\le 3\sqrt2`$ by (3) of the arithmetic note.

Choose a first letter $`a\in\{-1/2,1/2\}`$ and an index $`b\in\{0,1\}`$. The word $`\omega_{ab}`$ of length $`D`$ has first letter $`a`$, letters $`(-1)^b\delta_i/2`$ at $`2\le i\le j`$ and letter $`1/2`$ thereafter. The four words are distinct. Start its path at $`y+bH_0`$, for a parameter $`y`$ in the unit disk. For $`1\le n\le j`$ the resulting state is
```math
 Z_n^{ab}=B^n(y+H_0/2)+B^{n-1}\mathbf e\,a+(b-1/2)H_n .
 \tag{3}
```
This follows by (2). In particular, for each $`a`$ the two paths have the same state at $`j`$ and the same letters thereafter.

All these paths stay in the square of strict positivity through time $`D`$. By (3) and $`|B^n|\le2`$ for $`n\ge0`$ the Euclidean norm is at most 9 through time $`j`$, including the initial state. The fixed tail of $`m`$ extra letters contributes $`(I-B^m)(I-B)^{-1}\mathbf e/2`$, of norm at most 3. Thus the norm is at most 21 throughout.

## 2. The perturbed law

Use a nonnegative smooth probability density $`\chi`$ supported in the unit disk with
```math
 \int_{\mathbb R^2}\chi(y)e(m wB y)\,dy=0
 \qquad (m\in\mathbb Z\setminus\{0\}).
 \tag{4}
```
For instance convolve a fixed smooth density in the disk of radius $`1/2`$ with the uniform law of $`s(wB)^{\mathsf T}/|wB|^2`$ for $`-1/2\le s\le1/2`$. We have $`|wB|>1`$ near the limiting parameters. All derivatives of each fixed order of $`\chi`$ are bounded uniformly.

For a complex number $`z`$ with $`|z|\le1`$ put
```math
 f_z(y)=\chi(y)\Re\big(z e(-k wB y)\big),\qquad
 \sigma(a)=2a,\qquad
 \eta_k=c^{D+1}/(1+\sup\chi).
```
Change the probability of the four words by the following rule for the initial state $`x`$.
```math
 P^*_{\omega_{ab}}(x)
 =P_{\omega_{ab}}(x)+
    \eta_k\,\sigma(a)(-1)^b\,\frac{f_z(x-bH_0)}{h(x)} .
 \tag{5}
```
The added term is extended by zero off its support, which lies inside the smaller square where $`h\ge c`$. All other words of length $`D`$ keep their original probabilities.

These probabilities are nonnegative since each affected path has original probability at least $`c^D`$ where it is changed. The probabilities sum to one at each state by cancellation in $`a`$. Moreover, if the initial state has density $`h`$, the joint law of the state at time $`j`$ and the letters from $`j+1`$ through $`D`$ is unchanged. To see this, multiply the correction in (5) by $`h(x)\,dx`$ and substitute $`x=y+bH_0`$. At fixed $`a,y`$ the two values of $`b`$ have opposite signs and give identical state and tail data by (3). This verifies the second cancellation. In particular the state at time $`D`$ again has density $`h`$.

Apply this rule beginning at time zero, then use the reference transitions for $`M`$ letters, and repeat every $`N`$ steps. At each beginning choose the whole special word conditionally on the current state using (5), with the next period drawn by the same rule. Time $`N`$ has state density $`h`$. Thus we have a two-sided process invariant under shifts by $`N`$, by starting in $`h`$ at any period boundary and using consistent path laws. The states stay bounded almost surely. This follows also from bounded states at every boundary and the bound on powers of $`B`$ with bounded inputs. Hence the states agree with the series in (2) of the stationary law note. Averaging the $`N`$ shifts gives a stationary letter law $`\mu_{k,z}`$.

The reference process $`\mu_0`$ can equally be generated by this periodic scheme with no correction. For comparisons we average over times
```math
 -M\le n\le D-1 .
 \tag{6}
```
The time $`-M`$ is the end of the previous special word. Between $`-M`$ and 0 the reference transitions start in density $`h`$. From $`j`$ through $`N`$ the joint law of $`Z_j`$ and $`d_{j+1},\ldots,d_N`$ is also exactly the reference one, by the second cancellation. This statement excludes the incoming letter $`d_j`$. We do not need independence of adjacent periods.

## 3. The contribution at time one

Define $`G_n^{[L]}=wZ_n+\sum_{i=1}^{L-n}s_i d_{n+i}`$ for an absolute cutoff $`L\gt n`$. At time one use $`L=D`$. Let $`\ell\ge1`$ be an integer. The difference from the reference expectation of $`e(\ell G_1^{[D]})`$ in the process with the fixed period boundary, divided by $`N`$, equals
```math
 \begin{cases}
   \gamma_k z &\text{if }\ell=k,
 \\    0 &\text{if }\ell\ne k .
 \end{cases}
 \tag{7}
```
Here $`\gamma_k`$ is independent of $`z`$. We have
```math
 |\gamma_k|\gg
 \begin{cases}
 k^{-2}&\text{if }k\le p^{1/8},
 \\  k^{-27}&\text{if }k\gt p^{1/8}.
 \end{cases}
 \tag{8}
```

Indeed, substitute $`x=y+bH_0`$ in the four corrections after multiplying by the initial density. At time one the phase on the indicated path, before multiplication by $`\ell`$, is
```math
 wB y +w\mathbf e\,a + C_0 + b V ,
 \qquad
 V=wB H_0-\sum_{i=2}^j s_{i-1}\delta_i ,
```
where $`C_0`$ is the fixed future term for $`b=0`$. The integral of $`f_z(y)e(\ell wB y)`$ equals $`z/2`$ for $`\ell=k`$ and zero otherwise by (4). The second exponential from the real part has frequency $`\ell+k>0`$. At the surviving frequency the factor is
```math
 \gamma_k=
 \frac{\eta_k}{2N}e(k C_0)
 \big(e(k w\mathbf e/2)-e(-k w\mathbf e/2)\big)
 \big(1-e(k V)\big).
 \tag{9}
```

The formula for $`wB^n\mathbf e`$ in (4) of the stationary law note holds at all integer indices since the recurrence is invertible. By (2),
```math
 V=\sum_{i=2}^{j}(wB^{1-i}\mathbf e-s_{i-1})\delta_i
   =\delta_2-\sum_{i=2}^j T_{i-1}\delta_i ,
```
where $`T_m=\mathop{\mathrm{Tr}}(\alpha^{1-m}-\alpha^{-m})`$ as in the arithmetic note. Thus (4)–(5) of that note bound the two factors in (9), using $`|1-e(x)|\ge4\|x\|_{\mathbb Z}`$.

In the small range, $`D,N`$ are bounded absolutely. In the large range, $`p\lt k^8`$ and $`D,N\ll 1+\log_p k`$. Since $`c`$ is fixed, $`\eta_k/N\gg\exp(-C(1+\log_p k))\gg k^{-1}`$ for all sufficiently large $`p`$. The other factors have product at least a constant times $`p^{-3}k^{-2}\ge k^{-26}`$. These are (8).

## 4. A bound for very large frequencies

For every integer $`m\ge1`$, the sum of absolute values of any specified order-$`m`$ derivative in the initial state of the probabilities of all words of length $`D`$ under (5) is at most $`C_m k^m`$, uniformly in the initial state. This follows from (7) of the stationary law note for the unaltered terms. For the four corrections only the oscillatory factor costs powers of $`k`$, since $`h`$ is uniformly bounded below on their supports. A partial word obeys the same bound by summing over its continuations.

Starting at the beginning of the special word or anywhere in an ordinary segment, the probabilities of all future words of any given length satisfy the same derivative bound $`C_m k^m`$, independent of length. To check this, factor the word probabilities into conditional probabilities of complete or partial blocks, with ordinary letters treated as single blocks. Every block beginning $`i`$ steps after the starting time sees an affine state of derivative $`B^i`$. For each positive order $`h'`$ of differentiation assigned to this block the sum of absolute derivatives over its outcomes costs at most $`C_{h'}k^{h'}|B^i|^{h'}`$. Undifferentiated blocks have total probability one. Sum from last block to first as in (7) of the stationary law note and use $`\sum_{i\ge0}|B^i|\ll 1`$. No division by a conditional probability is needed.

At a time $`-M\le n\le0`$ integrate against the state density $`h`$ at $`n`$ and sum over the future words. At $`0\lt n\lt D`$ integrate against $`h`$ at zero, including the whole first word before passing to further blocks. In the first case the linear part of the phase in the initial state is $`\ell w`$ and in the second it is $`\ell w B^n`$. Its length is at least a constant times $`\ell\rho^D`$, also in the second case by the inverse-power bound in (3) of the arithmetic note. For fixed letters the other terms in the phase are constant in that state. Integration by parts $`m`$ times with the derivative bounds just proved, followed by letting the word length go to infinity, gives
```math
 \left|\int e(\ell G_0)\,d\mu_{k,z}\right|
 \le C_m \left(\frac{k^{5/4}}{\ell}\right)^m .
 \tag{10}
```
Here $`\rho^{-D}\ll k^{1/4}`$ since $`D\ll1+\log_p k`$ and $`\rho`$ is bounded below by a fixed positive number. This estimate also holds for $`\mu_0`$, by taking $`z=0`$.
