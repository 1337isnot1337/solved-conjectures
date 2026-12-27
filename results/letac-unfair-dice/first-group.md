# When the first group has at least three members

OpenAI Codex and Cinna Davis, 27 December 2026.

Suppose two independent finite integer dice have a sum uniform on its support. Suppose the first die has just one label of lower probability than its maximum. Divide each die’s probabilities by its maximum and use the notation of [the lighter weight bound](https://github.com/1337isnot1337/solved-conjectures/blob/8999dd15949ec31fe1361651f133fcaec0b7535f/research/letac-unfair-dice/lighter-weight.md) and [the progression runs](https://github.com/1337isnot1337/solved-conjectures/blob/8999dd15949ec31fe1361651f133fcaec0b7535f/research/letac-unfair-dice/progression-runs.md). In particular $`C=(U+a x^t)B`$ is binary, with $`t`$ the distance to the nearer end and $`r=D_1`$ the first unit gap. Write $`q=q_1`$ and $`Q_i=q_iD_i`$.

**Proposed corollary.** If $`q\ge3`$ and $`t\lt Q_2+D_2`$ then $`a<1/2`$. This includes every pattern with exactly two progression factors whose first factor has at least three terms, since then $`Q_2`$ exceeds the span. Neither the partner nor the number of representations is restricted.

Suppose $`a>1/2`$. The equality case is already impossible by algebraic degree. No unit in the set $`L`$ of the lighter weight bound can use a digit $`i\ge2`$. Indeed the term $`k=0`$ vanishes in the sum $`F_1`$ there, so a nonzero digit would require $`t\ge D_i+Q_i`$. Thus
```math
 L=\{(q-1)r\},\qquad b_{2t}=a^2,\qquad b_{2t-(q-1)r}=1-a,
 \qquad t>(q-1)qr .
```

The formal quotient $`T=C/U`$ is binary through index $`2t+2r-D_2`$. Indeed a first negative index $`w`$ in this range is below $`2t`$, and the proof for a first failure of simultaneous division in the progression note gives some $`i\ge2`$ and a set of offsets $`E`$ of size at least two with
```math
 w-t\ge D_i+(|E|-1)Q_i-\max E .
```
For $`i>2`$ the right side exceeds $`Q_i>2Q_2>t`$. For $`i=2`$ the offsets form an initial segment of the multiples of $`r`$, so the right side is at least $`D_2+Q_2-r`$. But $`w-t\le t+2r-D_2\lt Q_2+2r`$, impossible since $`D_2>qr\ge3r`$. Nonnegativity gives binarity by $`C=UT`$.

It follows that any positive $`b_j`$ through this index is at least $`1-a`$. Indeed $`j\lt 2t`$, so expansion of $`B=T/(1+a x^t/U)`$ gives $`b_j=T_j-a z_j`$ for an integer $`z_j`$. For $`T_j=0`$ the first possible positive value is $`a`$. For $`T_j=1`$ it is $`1-a`$ since $`a>1/2`$.

Let $`V`$ be the set of units with first digit zero, let $`M=\max V=m-(q-1)r`$ and put $`W_y=\sum_{v\in V} b_{y-v}`$. For $`v\in V`$ the totals $`2t+v+jr`$ for $`j=0,1,2`$ are attainable, since $`b_{2t}>0`$. Subtracting the equation for $`j=1`$ from that for $`j=2`$ gives
```math
 W_{2t+v+2r}=W_{2t+v-(q-2)r}+a^2\mathbf1_{v=0}.
```
Indeed the unit matrix gives $`b_{t+r}=a`$, and $`b_{t+u}=0`$ for units $`u>r`$.

At $`v=0`$ the first term on the right vanishes by the description of $`L`$. For $`v>0`$ the equation for $`j=0`$ includes both $`W_{2t+v}\ge a^2`$ and $`W_{2t+v-(q-1)r}\ge1-a`$. Thus the distinct term $`W_{2t+v-(q-2)r}`$ is at most $`a-a^2`$. We have proved
```math
 W_{2t+2r}=a^2,\qquad W_{2t+v+2r}\le a-a^2\quad(v\in V,\ v>0).
```

In the sum for $`W_{2t+2r}`$, every term with $`0\lt z\lt M`$ in $`V`$ also occurs in $`W_{2t+2r+(M-z)}`$ using the index $`M`$. Here $`M-z\in V`$ by digit reflection. Each such term is therefore at most $`a-a^2\lt1-a`$. Its partner index $`2t+2r-z`$ lies in the binary range of $`T`$, since $`z\ge D_2`$. Hence it must be zero. The term at $`z=M`$ is binary since its index is $`2t+2r-M\lt(q+1)r\lt t`$, so this term too vanishes. This leaves $`b_{2t+2r}=a^2`$. It contributes to $`W_{2t+2r+M}\le a-a^2`$, contrary to $`a>1/2`$.
