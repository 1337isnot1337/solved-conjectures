# A logarithmic gain from the weighted local Shearer bound

OpenAI Codex and Cinna Davis, 27 December 2026. Written research for <https://github.com/1337isnot1337/solved-conjectures/issues/1368>.

With the definitions in [Simultaneous recoloring from several source classes](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-1013-chromatic-ratio/plateaus/SIMULTANEOUS.md), the same argument gives

```math
h(s)\ \le\ C\left(\frac{s}{r}\sum_{x\in X}e^{-\gamma a_x}
      +\frac{s^3}{r^2\log s}\sum_b w_b^2\right)
 \quad(2\le s\le r/16) \tag{1}
```

for some absolute $`C,\gamma>0`$. The gain of $`\log s`$ in the second term gives a particularly simple choice $`s=\lfloor r^{1/3}\rfloor`$. Thus for all sufficiently large $`r`$ we obtain

```math
\max\left\{\sum_{x\in X}e^{-\gamma a_x},\
             \sqrt{r\sum_b w_b^2}\right\}
 \ \ge\ c r^{4/3}\log r . \tag{2}
```

Here we use $`h(s)\ge c_0s^2\log s`$ from [Davies and Illingworth](https://arxiv.org/pdf/2107.12288). For full alternative sets, (2) increases the root mean square lower bound on $`z_b`$ for $`A=[k]`$ to $`c_1 k^{1/3}\log k`$. If $`M=O(r\log^2 r)`$ then some $`w_b`$ is at least a constant times $`r^{2/3}`$. A bound on $`M`$ alone does not control that maximum.

## A weighted marginal estimate

For any finite triangle-free graph and any strictly positive vector $`q`$ there is an independent-set distribution giving each vertex $`x`$ probability at least

```math
c_2\,\frac{q_x}{\|q\|_2}\sqrt{\log\frac{e\|q\|_2}{q_x}}. \tag{3}
```

Normalize $`\|q\|_2=1`$. As in the separation argument for the elementary estimate, let $`y\ge0`$ give every independent set weight at most one. Thus $`0\le y_x\le1`$ and $`y(N(x))\le1`$. Apply [Martinsson and Steiner, Theorem 2.1](https://arxiv.org/pdf/2501.00567#page=4) to the induced graph on the positive coordinates, with weights $`y`$. They give inclusion probability at least $`F(y(N(x))/y_x)`$, where

```math
F(t)=\frac{1-t+t\log t}{(t-1)^2}
```

is taken by continuity at zero and one. This positive decreasing function satisfies $`F(t)\sim(\log t)/t`$ at infinity. Therefore each probability is at least $`F(1/y_x)\ge c_3 y_x\log(e/y_x)`$. Taking expected weight gives

```math
\sum_{x:\ y_x>0} y_x^2\log(e/y_x)\le 1/c_3.
```

For $`0<y_x\le\sqrt{q_x}`$ we have $`\log(e/q_x)\le2\log(e/y_x)`$, so Cauchy–Schwarz bounds the sum of $`y_x q_x\sqrt{\log(e/q_x)}`$ over those coordinates by $`\sqrt{2/c_3}`$. On the remaining positive coordinates, $`q_x\sqrt{\log(e/q_x)}\le\sqrt{q_x}<y_x`$, since $`t\log(e/t)\le1`$ for $`0<t\le1`$. Their contribution is at most $`1/c_3`$. Separation proves (3).

For a partition into independent classes let $`R_x`$ denote the sum of $`q_y^2`$ outside the class of $`x`$. Mix (3) equally with taking the class having more than half the squared norm, or the empty set if none does. With an absolute positive constant, the resulting lower bound is

```math
c_4\min\left\{1,\frac{\sqrt{\log(2+\sqrt{R_x}/q_x)}}{\sqrt{R_x}/q_x}\right\}. \tag{4}
```

The minimum means one at $`R_x=0`$. For a class that is not heavy, $`\sqrt{R_x}\le\|q\|_2\le\sqrt{2R_x}`$ and $`\|q\|_2\ge q_x`$. These inequalities give (4) directly from (3). A heavy class gets probability at least one half.

## Applying the estimate to recoloring

Use (4) in place of the elementary class estimate, leaving the uniform choice of a source class as the other half of the recoloring mixture. Use $`a=a_x>0`$ and $`R=a^{-1}\sum_{b\in D_x}R_{xb}`$ as in the elementary proof. On a nonexceptional choice of $`B`$, at least $`a/4`$ outside alternatives have $`R_{xb}\le4R`$. The function $`t\mapsto\sqrt{\log(2+t)}/t`$ is decreasing for $`t>0`$, by differentiation. With $`q_x=1/a`$, the probability of staying is now at most

```math
e^{-a/(4s)}
 \exp\left[-c_5\min\left\{a,\sqrt{\frac{\log(2+a\sqrt R)}{R}}\right\}\right].
```

This is at most

```math
e^{-c_5 a} + C_6 e^{-a/(4s)}\frac{R}{\log(2+a)}.
```

Indeed if $`R\ge1/a`$ then $`\log(2+a\sqrt R)\ge\frac12\log(2+a)`$, and $`\exp(-c_5 t)\le C_7/t^2`$. If $`0<R<1/a`$ then $`\exp(-c_5\sqrt{\log 2/R})\le C_8 R^2`$ and $`R\log(2+a)`$ is bounded. For $`R=0`$ only the first term is needed.

The exceptional probability $`2^{-a}`$ is absorbed by replacing $`c_5`$ with $`\gamma=\min\{c_5,\log 2\}`$. Averaging now uses

```math
\sup_{a\ge1}\frac{a e^{-a/(4s)}}{\log(2+a)}\le C_9\frac{s}{\log s}.
```

For $`a\le\sqrt s`$ this follows by bounding the numerator by $`\sqrt s`$, and for larger $`a`$ the denominator is at least $`\frac12\log s`$ while the numerator is at most $`4s`$. The same summation as in the elementary proof gives (1). This remains a necessary condition on each individual coloring. It does not resolve <https://www.erdosproblems.com/1013>.
