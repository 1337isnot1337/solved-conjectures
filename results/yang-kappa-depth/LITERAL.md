# Reading Yang’s displayed recurrence literally

In [equation (2.7)](https://files.sciengine.com/pdfs/1674-7216/3NvsX74oSKhDF8fQo.pdf#page=5) the right side uses $`t_k`$, from the preceding family. The text immediately below uses $`w_k`$. The main proof uses the latter. Here we retain the printed $`t_k`$ and write $`V=(v_n)`$ for the resulting reference sequence. The distinction matters. With $`V`$ the operation in Definition 2.5 can leave the class in one step. Even if one continues to apply the same rule to positive sequences, our example $`A`$ still admits no improving iterate, now with depth 26.

All letters $`W,A,P_k`$ below are as in the main proof. Our claims concern the formula on page 217 and its interpretation, without assuming that the author intended two definitions.

## 1. Estimating the printed reference sequence

Equation (2.6) gives $`t_k\ge4k-7`$ for $`k\ge3`$. The intercept subtracted from $`(k+1)n`$ there is at least
```math
 (k-2)(4k-7)-(3k^2-21k+28)/2=(5k^2-9k)/2.
```
For integers $`k\ge3`$, $`(k-3)15-(5k^2-9k)/2\le-7`$, with equality at $`k=4`$. Thus $`t_{15}=53`$. Maximizing over real $`k`$ gives
```math
 t_n\le\max\{4n-7,\ n+(n+9/2)^2/10\}\le n^2/10+2n+4
 \qquad(n\ge3).
```
The first upper bound at $`n=21`$ is $`86.025`$, so $`t_{21}\le86`$.

The literal rule for $`n\ge4`$ is
```math
 v_n=\max\bigl(\{8n-24\}\cup\{(k+1)n-G_k:4\le k\lt n\}\bigr),
 \qquad G_k=(k-3)t_k-P_k.
```
We have $`G_k\ge(k^2+19k-54)/2`$. Twice the excess of the $`k`$th line over the base line is therefore at most
```math
 2(k-7)n-k^2-19k+102.
```
This is negative for $`4\le k\le7`$ and $`n\gt k`$. For $`k\ge8`$ and $`n\le25`$ it is at most $`-k^2+31k-248\lt0`$. Thus $`V`$ and $`A`$ agree through 25. Since $`G_{15}=228`$ and $`G_{21}\le555`$,
```math
 v_n\ge16n-228\quad(n\ge16),\qquad v_n\ge22n-555\quad(n\ge22).
 \tag{6}
```
In particular $`v_{26}\ge188\gt184=a_{26}`$. The first transformation under this rule sets entry 26 to at least 188 and leaves entry 27 equal to 192, since $`27^2-23v_{26}+P_{26}\lt192`$. This violates the required gap of eight.

For the tail, the upper bound on $`t_k`$ gives
```math
 G_k\le k^3/10-1.8k^2+26.5k-60\le k^3/10\qquad(k\ge12).
```
Taking $`k=\lfloor2\sqrt n\rfloor`$ yields
```math
 v_n\ge(6/5)n^{3/2}\qquad(n\ge36).
 \tag{7}
```

## 2. Even formal iteration cannot give an improvement

If the operation is extended by its formula alone, at every positive step there is a prefix ending at some $`h\ge26`$ equal to the corresponding prefix of $`V`$. Beyond this prefix all entries are at least those of $`A`$. Indeed, the next disagreement can only occur later, and the operation takes a maximum on the remaining tail. It suffices to show
```math
 \sum_{n=26}^h\left(\frac1{a_n}-\frac1{v_n}\right)\gt0
 \qquad(h\ge26).
 \tag{8}
```

For $`26\le n\le82`$ we have $`v_n\gt a_n`$ by (6), including the increase at 82. For $`83\le n\le324`$ the main proof’s (4) gives
```math
 \frac{a_n}{n^{3/2}}=\frac{w_n}{n^{3/2}}
 \le \frac{\sqrt n}{18}+\frac{19}{6\sqrt n}\lt\frac65,
```
since the expression increases on this interval. This proves (8) up to 324 by (7).

We retain two lower bounds for the sum through 324. From 26 through 81 the contribution is at least
```math
 \sum_{n=26}^{81}\left(\frac1{8(n-3)}-\frac1{16n-228}\right)
 \ge\frac1{16}\log\left(\frac{79^2\cdot43}{23^2\cdot267}\right)\gt0.038.
```
Here we integrated the first decreasing function from 26 to 82 and the second from 25 to 81. The logarithm’s argument exceeds $`15/8`$, and $`\log x\ge2(x-1)/(x+1)`$ for $`x\ge1`$. From 83 through 123 we have $`a_n\le10n`$ by (4), and $`v_n\ge15n`$ by (6). This adds at least $`\log(124/83)/30\gt0.013`$ by the same logarithm bound.

For $`n\ge325`$ we have $`w_n\le n^2/15`$ by (4). Thus
```math
 \frac1{v_n}-\frac1{w_n}\le\frac5{6n^{3/2}}-\frac{15}{n^2}.
```
The right side is nonnegative in this range. Its entire sum from 325 is bounded above by $`5/(3\sqrt{324})-15/325\lt0.0465`$, integrating the two terms from 324 and 325 respectively. Using $`A`$ in place of $`W`$ increases this upper bound by at most $`1.4\cdot10^{-6}`$, the repair cost from the main proof. Hence no tail prefix can consume the gain already obtained. This proves (8), including its limit as $`h`$ tends to infinity.
