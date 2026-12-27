# Quantitative bounds and the difference-set exponent for Jin’s Question 7.1

For $`D\subseteq\mathbb N=\{0,1,\ldots\}`$ write $`D(t)=|D\cap[0,t)|`$, $`\bar d(D)=\limsup_{t\to\infty}D(t)/t`$, and $`\underline d(D)=\liminf_{t\to\infty}D(t)/t`$. Throughout $`h\ge 2`$ is an integer and $`B\subseteq\mathbb N`$ is a lower asymptotic basis of order $`h`$, meaning $`\underline d(hB)=1`$ (equivalently $`d(hB)=1`$), where $`hB`$ allows repetitions.

[Renling Jin’s Question 7.1](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=16) asks whether $`\bar d(A+B)\ge \bar d(A)^{1-1/h}`$ for every $`A\subseteq\mathbb N`$. Jin’s Theorem 1.9 proves only the qualitative strict inequality $`\bar d(A+B)\gt\bar d(A)`$ for $`0\lt\bar d(A)\lt 1`$. We prove four unconditional results toward Question 7.1, with no regularity hypothesis on $`A`$ or $`B`$:

1. **Order-two quantitative lower bound and convolution inequality:** for $`h=2`$ and $`\alpha=\bar d(A)\in(0,1]`$,
   ```math
    \bar d(A+B)\ \ge\ \sqrt{\frac{\alpha^2}{2(\alpha-\mu_1)}}\ \ge\ \sqrt{\frac{\alpha}{2-\alpha}},
   ```
   where $`\mu_1\in[\alpha^2/2,\alpha/2]`$ is the limiting first-moment integral of $`A`$ along prefixes attaining $`\alpha`$. For every $`0\lt\alpha\lt 1`$, $`\sqrt{\alpha/(2-\alpha)}\gt\alpha`$, and as $`\alpha\to 0`$ this achieves the conjectured exponent $`1/2`$ within a factor $`\sqrt 2`$. In the scaling limit, $`\frac12(\psi*\psi)(\tau)\ge\Phi(\tau/2)`$ everywhere on $`[0,\infty)`$.
2. **All-order quantitative lower bound:** for every $`h\ge 2`$ and $`0\lt\alpha\lt 1/h`$,
   ```math
    \bar d(A+B)\ \ge\ \frac{(h-1)^{1-1/h}}{h}\left(\frac{\alpha}{1-\alpha}\right)^{1-1/h}\ \gt\ \alpha.
   ```
3. **Exact Plünnecke exponent for the difference set:** for every $`h\ge 2`$ and $`A\subseteq\mathbb N`$,
   ```math
    \bar d\big((A-B)\cap\mathbb N\big)\ \ge\ \bar d(A)^{1-1/h}.
   ```
4. **Local Lebesgue density expansion:** along any scaling limit $`N_j\to\infty`$ with weak limit densities $`f`$ for $`A/N_j`$ on $`[0,1]`$ and $`\psi`$ for $`(A+B)/N_j`$ on $`[0,\infty)`$, we have $`\psi(x)\ge f(x)^{1-1/h}`$ for almost every $`x\in[0,1]`$, hence $`\bar d(A+B)\ge\int_0^1 f(x)^{1-1/h}\,dx`$.

The unrestricted inequality $`\bar d(A+B)\ge\bar d(A)^{1-1/h}`$ remains open.

## 1. Order-two quantitative lower bound and convolution inequality

We use the finite-box midpoint inequalities proved in [the midpoint manuscript](https://github.com/1337isnot1337/solved-conjectures/blob/f318390e8ae4e27916440ff1035fc3f8f593031f/research/bulinski-rectangular-density/MIDPOINTS.md) (equations (4) and (6)): for finite sets $`P,B\subseteq\mathbb N`$ and an integer $`M\ge 1`$,
```math
 \sum_{u\in P}|(u+2B)\cap[0,M)|\ \le\ \binom{|(P+B)\cap[0,M)|+1}{2},
 \tag{1}
```
and, for every integer $`t\ge 0`$ (taking $`F=\emptyset`$ in equation (4) there, counting unordered pairs with repetition),
```math
 |\{u\in P:t-2u\in 2B\}|\ \le\ |\{\{s,s'\}:s,s'\in P+B,\ s+s'=t\}|.
 \tag{2}
```

**Theorem 1.** *Let $`A,B\subseteq\mathbb N`$ with $`d(2B)=1`$ and $`\alpha=\bar d(A)\in(0,1]`$. Let $`N_j\to\infty`$ be any sequence with $`A(N_j)/N_j\to\alpha`$, and let*
```math
 \mu_1\ =\ \limsup_{j\to\infty}\frac{1}{N_j^2}\sum_{m=1}^{N_j}A(m).
```
*Then $`\alpha^2/2\le\mu_1\le\alpha/2`$ and*
```math
 \bar d(A+B)\ \ge\ \sqrt{\frac{\alpha^2}{2(\alpha-\mu_1)}}\ \ge\ \sqrt{\frac{\alpha}{2-\alpha}}.
 \tag{3}
```

**Proof.** Pass to a subsequence along which $`N_j^{-2}\sum_{m=1}^{N_j}A(m)\to\mu_1`$. Since $`\bar d(A)=\alpha`$, for every $`\varepsilon\gt 0`$ we have $`A(m)\le(\alpha+\varepsilon)m`$ for all sufficiently large $`m`$, giving $`\mu_1\le\alpha/2`$. On the other hand, for every $`1\le m\le N_j`$ we have $`A(N_j)-A(m)=|A\cap[m,N_j)|\le N_j-m`$, so $`A(m)\ge\max(0,A(N_j)-N_j+m)`$. Summing over $`1\le m\le N_j`$ gives
```math
 \sum_{m=1}^{N_j}A(m)\ \ge\ \sum_{r=1}^{A(N_j)}r\ =\ \frac{A(N_j)(A(N_j)+1)}{2},
```
whence $`\mu_1\ge\alpha^2/2`$.

Fix $`t\ge 1`$ and set $`M_j=\lfloor tN_j\rfloor\ge N_j`$, $`P_j=A\cap[0,N_j)`$. For any $`\varepsilon\in(0,1)`$, since $`d(2B)=1`$, there is $`K_\varepsilon\ge 1`$ such that $`|2B\cap[0,m)|\ge(1-\varepsilon)m`$ for all $`m\ge K_\varepsilon`$. For every $`u\in P_j`$, either $`M_j-u\ge K_\varepsilon`$ (giving $`|(u+2B)\cap[0,M_j)|=|2B\cap[0,M_j-u)|\ge(1-\varepsilon)(M_j-u)`$) or $`M_j-u\lt K_\varepsilon`$, which happens for at most $`K_\varepsilon`$ indices $`u`$. Summing over $`u\in P_j`$ and applying (1) with $`B\cap[0,M_j)`$ yields
```math
 \frac{((A+B)(M_j)+1)^2}{2}\ \ge\ \binom{|(P_j+B)\cap[0,M_j)|+1}{2}
 \ \ge\ (1-\varepsilon)\sum_{u\in P_j}(M_j-u)-K_\varepsilon^2.
```
Now each $`u\in P_j`$ lies in $`[0,m)`$ for exactly $`N_j-u`$ values of $`m\in\{1,\ldots,N_j\}`$, so
```math
 \sum_{u\in P_j}(M_j-u)\ =\ (M_j-N_j)A(N_j)+\sum_{m=1}^{N_j}A(m).
```
Dividing by $`M_j^2`$, letting $`j\to\infty`$, and then letting $`\varepsilon\to 0^+`$ gives
```math
 \frac{\bar d(A+B)^2}{2}\ \ge\ \frac{(t-1)\alpha+\mu_1}{t^2}
 \qquad\text{for every }t\ge 1.
 \tag{4}
```
Since $`\mu_1\le\alpha/2`$, the choice $`t^*=2(\alpha-\mu_1)/\alpha=2-2\mu_1/\alpha`$ satisfies $`t^*\ge 1`$. Evaluating (4) at $`t=t^*`$ gives
```math
 \bar d(A+B)^2\ \ge\ \frac{2(\alpha-\mu_1)}{(t^*)^2}\ =\ \frac{\alpha^2}{2(\alpha-\mu_1)}.
```
Using $`\mu_1\ge\alpha^2/2`$ gives $`2(\alpha-\mu_1)\le\alpha(2-\alpha)`$, proving (3). $`\square`$

Notice that for $`0\lt\alpha\lt 1`$, $`\frac{\alpha}{2-\alpha}-\alpha^2=\frac{\alpha(1-\alpha)^2}{2-\alpha}\gt 0`$, so (3) is strictly larger than $`\alpha`$ on the entire open interval $`(0,1)`$. Equality $`\mu_1=\alpha/2`$ recovers $`\bar d(A+B)\ge\sqrt{\alpha}`$.

### Scaling-limit convolution inequality and its analytic ceiling

For each $`j`$, let $`\Phi_j`$ and $`\Psi_j`$ be the piecewise-linear functions on $`[0,\infty)`$ obtained by linearly interpolating the values $`\Phi_j(m/N_j)=A(m)/N_j`$ and $`\Psi_j(m/N_j)=(A+B)(m)/N_j`$ at integers $`m\ge 0`$. Since $`A(m+1)-A(m)\in\{0,1\}`$ and $`(A+B)(m+1)-(A+B)(m)\in\{0,1\}`$, both $`\Phi_j`$ and $`\Psi_j`$ are 1-Lipschitz and nondecreasing, and differ from the step functions $`x\mapsto A(\lfloor xN_j\rfloor)/N_j`$ and $`x\mapsto (A+B)(\lfloor xN_j\rfloor)/N_j`$ by at most $`1/N_j`$. Passing to a subsequence $`N_j\to\infty`$, Arzelà–Ascoli gives uniform convergence on compact subsets of $`[0,\infty)`$ to 1-Lipschitz nondecreasing limits $`\Phi(x)`$ and $`\Psi(x)=\int_0^x\psi(y)\,dy`$, with $`0\le\psi\le 1`$ almost everywhere, $`\Phi(1)=\alpha`$, and $`\Psi(T)\le\bar d(A+B)T`$ for all $`T\gt 0`$.

**Proposition 1.** *Under $`d(2B)=1`$, for every $`\tau\ge 0`$,*
```math
 \frac12(\psi*\psi)(\tau)\ =\ \frac12\int_0^\tau\psi(y)\psi(\tau-y)\,dy\ \ge\ \Phi\left(\frac\tau 2\right).
 \tag{5}
```

**Proof.** Fix $`0\le\tau_1\lt\tau_2`$ and put $`T_1=\lfloor\tau_1 N_j\rfloor`$, $`T_2=\lfloor\tau_2 N_j\rfloor`$. Apply (2) with $`P=A\cap[0,\lfloor T_2/2\rfloor]`$ and $`B\cap[0,T_2]`$, and sum over $`T_1\le t\lt T_2`$:
```math
 \sum_{t=T_1}^{T_2-1}|\{u\in A:2u\le t,\ t-2u\in 2B\}|
 \ \le\ \sum_{t=T_1}^{T_2-1}|\{\{s,s'\}\subseteq A+B:s+s'=t\}|.
```
Interchanging summation on the left gives $`\sum_{u\in A,\,2u\lt T_2}|2B\cap[\max(0,T_1-2u),T_2-2u)|`$. Because $`d(2B)=1`$, for every $`0\le a\le b\le T_2`$ we have $`|2B\cap[a,b)|=b-a-o(T_2)`$ uniformly in $`a,b`$. Summing over at most $`\lceil T_2/2\rceil`$ values of $`u`$ gives an error $`o(N_j^2)`$, so the left side divided by $`N_j^2`$ equals
```math
 \frac{1}{N_j^2}\sum_{t=T_1}^{T_2-1}|A\cap[0,\lfloor t/2\rfloor]|-o(1)
 \ \longrightarrow\ \int_{\tau_1}^{\tau_2}\Phi\left(\frac\tau 2\right)\,d\tau.
```
On the right side, the number of unordered pairs with repetition equals half the number of ordered pairs $`(s,s')\in(A+B)^2`$ with $`T_1\le s+s'\lt T_2`$ plus half the $`O(N_j)`$ diagonal terms $`2s\in[T_1,T_2)`$. The counting measures $`\nu_j=N_j^{-1}\sum_{s\in A+B}\delta_{s/N_j}`$ converge vaguely to $`\psi(y)\,dy`$, so $`\nu_j\times\nu_j`$ converges vaguely to $`\psi(x)\psi(y)\,dx\,dy`$. Since the lines $`x+y=\tau_1`$ and $`x+y=\tau_2`$ have null product measure, the right side divided by $`N_j^2`$ converges to $`\frac12\int_{\tau_1}^{\tau_2}(\psi*\psi)(\tau)\,d\tau`$. Thus $`\int_{\tau_1}^{\tau_2}\frac12(\psi*\psi)(\tau)\,d\tau\ge\int_{\tau_1}^{\tau_2}\Phi(\tau/2)\,d\tau`$ for all $`0\le\tau_1\lt\tau_2`$. Since both integrands are continuous on $`[0,\infty)`$, (5) holds at every $`\tau\ge 0`$. $`\square`$

*Methodological limitation of (5).* Even combined with $`0\le\psi\le 1`$ and $`\Psi\ge\Phi`$ everywhere on $`[0,\infty)`$, the convolution inequality (5) alone (without Theorem 4 or further sumset structure) cannot yield $`\sup_{T\gt 0}\Psi(T)/T\ge\sqrt{\alpha}`$. Indeed, take the terminal-interval cumulative function $`\Phi(t)=\min(\alpha,\,(t-1+\alpha)_+)`$, fix any $`\eta\in(0,1/4)`$ and $`0\lt\alpha\le\eta^3/40`$, put $`a=1-\eta`$, $`c=\sqrt{\frac{2\alpha}{\pi(1-\eta)}}`$, $`x_0=c^2`$, and set
```math
 \psi^*(y)\ =\ \begin{cases}
  0, & 0\le y\lt a,\\
  \min\!\big(1,\,c(y-a)^{-1/2}\big), & y\ge a.
 \end{cases}
```
Since $`3\pi\gt 8`$, we have $`x_0\le\frac{8}{3\pi}\alpha\lt\alpha\lt\eta/2`$. For $`0\le\tau\le 2-2\alpha`$, $`\Phi(\tau/2)=0`$ so (5) is trivial. For $`\tau\gt 2-2\alpha`$, put $`s=\tau-2a=\tau-2+2\eta\gt 2(\eta-\alpha)\gt\eta\gt 2x_0`$. Then $`\frac{x_0}{s}\lt\frac{\alpha}{\eta}\le\frac{\eta^2}{40}\lt\frac{\eta^2}{36}`$, so substituting $`x=s\sin^2\theta`$ and using $`\arcsin t\le\frac{\pi}{2}t`$ on $`[0,1]`$ gives
```math
 \frac12(\psi^**\psi^*)(\tau)
 \ \ge\ \frac{c^2}{2}\int_{x_0}^{s-x_0}\frac{dx}{\sqrt{x(s-x)}}
 \ =\ \frac{c^2}{2}\left(\pi-4\arcsin\sqrt{\frac{x_0}{s}}\right)
 \ \ge\ \frac{c^2}{2}\left(\pi-\frac{\pi\eta}{3}\right)
 \ \gt\ \frac{c^2}{2}\pi(1-\eta)\ =\ \alpha\ \ge\ \Phi\left(\frac\tau 2\right).
```
Moreover $`\Psi^*(1)=2c\sqrt{\eta}-c^2\gt c\sqrt{\eta}\gt\sqrt{2/\pi}\,\alpha^{1/2}(40\alpha)^{1/6}\gt\alpha`$ (as $`c\lt\sqrt{\alpha}\lt\sqrt{\eta}`$). Since $`\Psi^*`$ is concave on $`[a,\infty)\supseteq[1-\alpha,1]`$ with $`\Psi^*(1-\alpha)\ge 0=\Phi(1-\alpha)`$ and $`\Psi^*(1)\gt\alpha=\Phi(1)`$, and $`\Psi^*`$ is nondecreasing, we have $`\Psi^*(t)\ge\Phi(t)`$ for all $`t\ge 0`$. Yet for every $`T\gt a`$ we have $`\Psi^*(T)\le\int_a^T c(y-a)^{-1/2}\,dy=2c\sqrt{T-a}`$, whence
```math
 \sup_{T\gt 0}\frac{\Psi^*(T)}{T}\ \le\ \max_{T\ge a}\frac{2c\sqrt{T-a}}{T}
 \ =\ \frac{c}{\sqrt{a}}\ =\ \frac{1}{1-\eta}\sqrt{\frac{2\alpha}{\pi}}.
```
For small $`\eta`$, this approaches $`\sqrt{2/\pi}\sqrt{\alpha}\approx 0.7979\sqrt{\alpha}\lt\sqrt{\alpha}`$. Closing the gap to $`\sqrt{\alpha}`$ therefore requires additional sumset structure beyond (5).

## 2. All-order quantitative bound without trimming

We recall Plünnecke’s truncated inequality ([Jin, Theorem 1.2](https://jinr.people.charleston.edu/research/plunnecke.pdf#page=3)): for nonempty finite $`A_0\subseteq[0,H]`$, any $`B\subseteq\mathbb N`$, and $`h\ge 2`$,
```math
 \frac{|(A_0+B)\cap[0,H]|}{|A_0|}\ \ge\ \left(\min_{\emptyset\neq A'\subseteq A_0}\frac{|(A'+hB)\cap[0,H]|}{|A'|}\right)^{1/h}.
 \tag{6}
```

**Theorem 2.** *Let $`h\ge 2`$, $`A,B\subseteq\mathbb N`$ with $`d(hB)=1`$, and $`\alpha=\bar d(A)`$. If $`0\lt\alpha\lt 1/h`$, then*
```math
 \bar d(A+B)\ \ge\ \frac{(h-1)^{1-1/h}}{h}\left(\frac{\alpha}{1-\alpha}\right)^{1-1/h}\ \gt\ \alpha.
 \tag{7}
```

**Proof.** Set $`T=\frac{h}{h-1}(1-\alpha)`$. Since $`\alpha\lt 1/h`$, we have $`T\gt 1`$. Choose $`N_j\to\infty`$ with $`A(N_j)/N_j\to\alpha`$, put $`H_j=\lfloor TN_j\rfloor`$, and set $`A_j=A\cap[0,N_j)`$. Fix $`\varepsilon\in(0,\alpha)`$. For all sufficiently large $`j`$, $`(\alpha-\varepsilon)N_j\le |A_j|\le(\alpha+\varepsilon)N_j`$.

For every integer $`z\in[0,N_j)`$, we have $`|A_j\cap[z,H_j]|=|A\cap[z,N_j)|\le\min((\alpha+\varepsilon)N_j,\,N_j-z)`$. Writing $`s=z/N_j\in[0,1]`$ and $`\alpha'=\alpha+\varepsilon`$, the ratio $`\min(\alpha',1-s)/(T-s)`$ increases on $`[0,1-\alpha']`$ and decreases on $`[1-\alpha',1]`$ (because $`T\gt 1`$), so its maximum occurs at $`s=1-\alpha'`$ and equals $`\alpha'/(T-1+\alpha')`$. Thus, for all sufficiently large $`j`$ and every $`z\in[0,N_j)`$,
```math
 \frac{|A_j\cap[z,H_j]|}{H_j-z+1}\ \le\ \frac{\alpha+\varepsilon}{T-1+\alpha+\varepsilon}+o(1).
```
At the same time, every $`z\in A_j`$ satisfies $`H_j-z\ge(T-1)N_j-1\to\infty`$ uniformly in $`z`$. Because $`d(hB)=1`$, for all sufficiently large $`j`$ and every $`z\in A_j`$,
```math
 |(z+hB)\cap[0,H_j]|\ =\ |(hB)\cap[0,H_j-z]|\ \ge\ (1-\varepsilon)(H_j-z+1).
```
For any nonempty $`A'\subseteq A_j`$, taking $`z=\min A'`$ gives $`|(A'+hB)\cap[0,H_j]|\ge|(z+hB)\cap[0,H_j]|`$ and $`|A'|\le|A_j\cap[z,H_j]|`$. Applying (6) on $`[0,H_j]`$ and dividing by $`H_j`$,
```math
 \frac{|(A+B)\cap[0,H_j]|}{H_j}\ \ge\ \frac{|A_j|}{H_j}\left(\frac{1-\varepsilon}{\frac{\alpha+\varepsilon}{T-1+\alpha+\varepsilon}+o(1)}\right)^{1/h}.
```
Letting $`j\to\infty`$ and then $`\varepsilon\to 0^+`$ yields
```math
 \bar d(A+B)\ \ge\ \frac{\alpha}{T}\left(\frac{T-1+\alpha}{\alpha}\right)^{1/h}
 \ =\ \alpha^{1-1/h}\frac{(T-1+\alpha)^{1/h}}{T}.
```
Substituting $`T=\frac{h}{h-1}(1-\alpha)`$ and $`T-1+\alpha=\frac{1-\alpha}{h-1}`$ gives the first inequality in (7). For the strict inequality, set $`g(\alpha)=\frac{(h-1)^{1-1/h}}{h}\alpha^{-1/h}(1-\alpha)^{-(1-1/h)}`$. Then $`(\log g)'(\alpha)=\frac{h\alpha-1}{h\alpha(1-\alpha)}\lt 0`$ on $`(0,1/h)`$ and $`g(1/h)=1`$, so $`g(\alpha)\gt 1`$ for all $`0\lt\alpha\lt 1/h`$. $`\square`$

## 3. Exact Plünnecke exponent for the difference set

**Theorem 3.** *Let $`h\ge 2`$ and $`A,B\subseteq\mathbb N`$ with $`d(hB)=1`$. Then*
```math
 \bar d\big((A-B)\cap\mathbb N\big)\ \ge\ \bar d(A)^{1-1/h}.
 \tag{8}
```

**Proof.** Put $`\alpha=\bar d(A)`$; the cases $`\alpha=0`$ and $`\alpha=1`$ are immediate (for $`\alpha=1`$, fix any $`b_0\in B`$ and use $`(A-b_0)\cap\mathbb N`$). Assume $`0\lt\alpha\lt 1`$, fix $`\varepsilon\in(0,\alpha/2)`$, and choose $`M_\varepsilon\ge 1`$ such that for all integers $`m\ge M_\varepsilon`$,
```math
 |A\cap[0,m]|\ \le\ (\alpha+\varepsilon)(m+1)
 \qquad\text{and}\qquad
 |(hB)\cap[0,m]|\ \ge\ (1-\varepsilon)(m+1).
```
Choose $`N_j\to\infty`$ with $`A(N_j)/N_j\to\alpha`$. For $`N_j\gt M_\varepsilon`$, define the reversed set
```math
 A_j^*\ =\ \{N_j-a:a\in A\cap[M_\varepsilon,N_j]\}\ \subseteq\ [0,N_j-M_\varepsilon].
```
Then $`|A_j^*|=|A\cap[0,N_j]|-O(M_\varepsilon)=(\alpha-o(1))N_j`$. For every $`z\in A_j^*`$, we have $`m=N_j-z\ge M_\varepsilon`$, so
```math
 |A_j^*\cap[z,N_j]|\ =\ |A\cap[M_\varepsilon,N_j-z]|\ \le\ |A\cap[0,m]|\ \le\ (\alpha+\varepsilon)(m+1),
```
and
```math
 |(z+hB)\cap[0,N_j]|\ =\ |(hB)\cap[0,m]|\ \ge\ (1-\varepsilon)(m+1).
```
Hence for every nonempty $`A'\subseteq A_j^*`$, setting $`z=\min A'`$ yields
```math
 \frac{|(A'+hB)\cap[0,N_j]|}{|A'|}\ \ge\ \frac{1-\varepsilon}{\alpha+\varepsilon}.
```
Applying Plünnecke’s truncated inequality (6) to $`A_j^*`$ and $`B`$ on $`[0,N_j]`$ gives
```math
 |(A_j^*+B)\cap[0,N_j]|\ \ge\ |A_j^*|\left(\frac{1-\varepsilon}{\alpha+\varepsilon}\right)^{1/h}.
```
Now $`y\in(A_j^*+B)\cap[0,N_j]`$ means $`y=N_j-a+b\in[0,N_j]`$ for some $`a\in A\cap[M_\varepsilon,N_j]`$ and $`b\in B`$, which is equivalent to $`N_j-y=a-b\in[0,N_j]`$. Therefore the bijection $`y\mapsto N_j-y`$ maps $`(A_j^*+B)\cap[0,N_j]`$ into $`(A-B)\cap[0,N_j]`$. Dividing by $`N_j`$, letting $`j\to\infty`$, and then letting $`\varepsilon\to 0^+`$ gives
```math
 \bar d\big((A-B)\cap\mathbb N\big)\ \ge\ \alpha\left(\frac{1}{\alpha}\right)^{1/h}\ =\ \alpha^{1-1/h}.
 \qquad\square
```

## 4. Local Lebesgue density expansion

Let $`N_j\to\infty`$ be a sequence along which the piecewise-linear 1-Lipschitz interpolants $`\Phi_j`$ and $`\Psi_j`$ of $`(m/N_j,A(m)/N_j)`$ and $`(m/N_j,(A+B)(m)/N_j)`$ (as in Section 1) converge uniformly on compact subsets of $`[0,\infty)`$ to $`\Phi(x)=\int_0^x f(t)\,dt`$ and $`\Psi(x)=\int_0^x\psi(t)\,dt`$, where $`f,\psi\in L^\infty_{\mathrm{loc}}([0,\infty))`$ take values in $`[0,1]`$.

**Theorem 4.** *Let $`h\ge 2`$ and $`d(hB)=1`$. Then $`\psi(x)\ge f(x)^{1-1/h}`$ for almost every $`x\in[0,\infty)`$. In particular, if $`N_j`$ attains $`\bar d(A)=\alpha`$, then*
```math
 \bar d(A+B)\ \ge\ \Psi(1)\ \ge\ \int_0^1 f(x)^{1-1/h}\,dx.
 \tag{9}
```

**Proof.** Let $`x_0\gt 0`$ be a common Lebesgue point of $`f`$ and $`\psi`$. If $`f(x_0)=0`$ then $`\psi(x_0)\ge 0=f(x_0)^{1-1/h}`$ trivially. Assume $`f(x_0)\gt 0`$, and fix $`\eta\in(0,\min(1/4,\,f(x_0)/4))`$ and $`\delta_1\in(0,f(x_0)/4)`$, so that $`f(x_0)-\delta_1-2\eta\gt 0`$. Choose $`\varepsilon\in(0,x_0)`$ small enough that
```math
 \frac{1}{2\varepsilon}\int_{x_0-\varepsilon}^{x_0+\varepsilon}|f(t)-f(x_0)|\,dt\ \lt\ \eta\delta_1
 \qquad\text{and}\qquad
 \frac{1}{2\varepsilon}\int_{x_0-\varepsilon}^{x_0+\varepsilon}\psi(t)\,dt\ \le\ \psi(x_0)+\eta.
```
Then for every $`u\in[x_0-\varepsilon,\,x_0+\varepsilon-2\eta\varepsilon]`$, we have $`x_0+\varepsilon-u\ge 2\eta\varepsilon`$, so
```math
 \frac{1}{x_0+\varepsilon-u}\int_u^{x_0+\varepsilon}f(t)\,dt
 \ \le\ f(x_0)+\frac{1}{2\eta\varepsilon}\int_{x_0-\varepsilon}^{x_0+\varepsilon}|f(t)-f(x_0)|\,dt
 \ \lt\ f(x_0)+\delta_1.
```
Set $`L_j=\lfloor(x_0-\varepsilon)N_j\rfloor`$, $`K_j=\lfloor(x_0+\varepsilon-2\eta\varepsilon)N_j\rfloor`$, $`R_j=\lfloor(x_0+\varepsilon)N_j\rfloor`$, and $`H_j=R_j-L_j\sim 2\varepsilon N_j`$. Define $`A_{0,j}=(A\cap[L_j,K_j])-L_j\subseteq[0,H_j]`$. By uniform convergence of $`\Phi_j\to\Phi`$ on $`[x_0-\varepsilon,x_0+\varepsilon]`$, for all sufficiently large $`j`$:

* $`|A_{0,j}|\ge(f(x_0)-\delta_1-2\eta)H_j`$;
* for every $`y\in A_{0,j}`$, putting $`z=L_j+y\le K_j`$, we have $`R_j-z\ge 2\eta\varepsilon N_j-1`$ and
  ```math
   \frac{|A_{0,j}\cap[y,H_j]|}{H_j-y+1}\ \le\ \frac{|A\cap[z,R_j]|}{R_j-z+1}\ \le\ f(x_0)+2\delta_1;
  ```
* because $`d(hB)=1`$ and $`H_j-y\ge R_j-K_j\to\infty`$ uniformly in $`y\in A_{0,j}`$,
  ```math
   |(y+hB)\cap[0,H_j]|\ =\ |(hB)\cap[0,H_j-y]|\ \ge\ (1-\eta)(H_j-y+1).
  ```

Applying Plünnecke’s truncated inequality (6) to $`A_{0,j}`$ and $`B`$ on $`[0,H_j]`$ (using $`y=\min A'`$ for any nonempty $`A'\subseteq A_{0,j}`$) gives
```math
 \frac{|(A+B)\cap[L_j,R_j]|}{H_j}\ \ge\ \frac{|(A_{0,j}+B)\cap[0,H_j]|}{H_j}
 \ \ge\ (f(x_0)-\delta_1-2\eta)\left(\frac{1-\eta}{f(x_0)+2\delta_1}\right)^{1/h}.
```
Letting $`j\to\infty`$, the left side tends to $`\frac{1}{2\varepsilon}\int_{x_0-\varepsilon}^{x_0+\varepsilon}\psi(t)\,dt\le\psi(x_0)+\eta`$. Letting $`\eta\to 0^+`$ and then $`\delta_1\to 0^+`$ yields $`\psi(x_0)\ge f(x_0)^{1-1/h}`$. By the Lebesgue differentiation theorem this holds for almost every $`x_0\gt 0`$, and integrating over $`[0,1]`$ gives (9). $`\square`$

## 5. Multi-interval equality examples at order two

The [order-two equality construction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/jin-upper-asymptotic-density/EQUALITY.md) uses a single terminal interval at each scale. Its mechanism extends immediately to $`r`$ equally spaced intervals for every integer $`r\ge 1`$, showing that equality in Question 7.1 at $`h=2`$ is not restricted to single intervals or to $`\{0,1\}`$-valued limiting profiles.

Fix $`0\lt\alpha\lt 1`$, $`b=1/\sqrt{\alpha}\gt 1`$, and an integer $`r\ge 1`$. With $`q_{i+1}=q_i^6`$, $`f_i=q_i^2`$, $`m_i=q_i^3`$ as in `EQUALITY.md`, set
```math
 L_i\ =\ q_i\left\lceil\frac{bm_i}{rq_i}\right\rceil,\qquad
 N_i\ =\ \lfloor b^2 m_i\rfloor,\qquad
 A_i\ =\ \bigcup_{s=0}^{r-1}\big[N_i-sL_i-\lfloor m_i/r\rfloor,\ N_i-sL_i\big).
```
For large $`i`$, $`L_i\sim (b/r)m_i\gt m_i/r`$, so the $`r`$ intervals of $`A_i`$ are disjoint and lie in $`[0,N_i)`$ because $`(r-1)L_i+m_i/r\sim \frac{r-1}{r}bm_i+\frac{1}{r}m_i\lt b^2m_i\sim N_i`$. Their prefix ratios at $`N_i-sL_i`$ are $`\frac{(r-s)/r}{b^2-sb/r}+o(1)\le 1/b^2+o(1)`$ (since $`b\gt 1\implies 1-s/r\le 1-s/(rb)`$), giving $`\bar d(A)=\alpha`$.

Define $`B`$ by the exact formula of `EQUALITY.md` with this $`L_i`$. Then $`2B=\mathbb N`$ as before. At scale $`i`$, for large $`i`$ we have $`\lfloor m_i/r\rfloor\ge q_i`$, so translating each piece $`[N_i-sL_i-\lfloor m_i/r\rfloor,\,N_i-sL_i)`$ by the progression $`\{0,q_i,\ldots,L_i-q_i\}`$ covers $`[N_i-sL_i-\lfloor m_i/r\rfloor,\,N_i-(s-1)L_i-q_i)`$ with no gaps, and adjacent pieces overlap at $`N_i-(s-1)L_i-q_i`$. Hence $`A_i+B_i`$ contains the full merged interval
```math
 [N_i-(r-1)L_i-\lfloor m_i/r\rfloor,\ N_i+L_i-q_i)
```
of length $`rL_i+\lfloor m_i/r\rfloor-q_i\sim (b+1/r)m_i`$, giving the lower bound $`\bar d(A+B)\ge\frac{b+1/r}{b^2+b/r}=\frac1b=\sqrt{\alpha}`$. Conversely, the progression plus $`B_{\lt i}`$ and the short intervals with $`j=0,1`$ map $`A_i`$ inside
```math
 [N_i-(r-1)L_i-\lfloor m_i/r\rfloor,\ N_i+L_i+f_i+q_i)
```
of length $`H_i=rL_i+\lfloor m_i/r\rfloor+f_i+q_i\sim (b+1/r)m_i`$, whose prefix ratio at its right endpoint tends to $`\frac{b+1/r}{b^2+b/r}=\frac1b=\sqrt{\alpha}`$. For $`j\ge 2`$, translating $`A_i`$ by $`[f_i+jL_i,f_i+jL_i+q_i)`$ aligns the $`r`$ intervals of $`A_i`$ along the $`L_i`$-grid, so only the rightmost piece $`s=0`$ extends past the preceding block, adding a single interval of length $`\lfloor m_i/r\rfloor+q_i`$ per step $`L_i`$, with asymptotic slope $`\frac{m_i/r+q_i}{L_i}\to\frac{1/r}{b/r}=\frac1b`$. The cross-scale error estimates from `EQUALITY.md` are unchanged ($`m_{i-1}/q_i\to 0`$, $`q_i/f_i\to 0`$, $`m_i/q_{i+1}\to 0`$), giving $`\bar d(A+B)=\sqrt{\alpha}`$ for every $`r\ge 1`$. Taking $`r=r_i=\lfloor\log q_i\rfloor\to\infty`$ keeps all estimates uniform ($`r_if_i/m_i\to 0`$, $`r_iq_i/m_i\to 0`$, $`q_i/L_i\to 0`$, and the periodic tails incur $`O(L_i+f_i+q_i)=o(N_i)`$ endpoint error on each fixed compact interval at the $`N_i`$ scale), producing a single pair $`(A,B)`$ with $`2B=\mathbb N`$, $`\bar d(A)=\alpha`$, $`\bar d(A+B)=\sqrt{\alpha}`$, and weak limiting profiles $`f(x)=\sqrt{\alpha}\,\mathbf 1_{[1-\sqrt{\alpha},\,1)}(x)`$ (nowhere $`1`$-valued) and $`\psi(x)=\mathbf 1_{[1-\sqrt{\alpha},\,1)}(x)+\sqrt{\alpha}\,\mathbf 1_{[1,\infty)}(x)`$.
