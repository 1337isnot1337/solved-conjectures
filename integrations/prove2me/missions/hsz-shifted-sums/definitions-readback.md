**P.** For natural $`e`$ this is the integer polynomial $`(1+X)^e`$, equal to $`1`$ for $`e=0`$.

**Q.** For natural $`e`$ this is the integer polynomial $`(1+X+X^2)^2(1+X)^{\max(e-5,0)}`$. For every $`e\le5`$, including zero, the last factor is $`1`$.

**deg.** For natural $`n`$ and $`a\in\mathbb N^n`$ this is $`\sum_{i=0}^{n-1}a_i`$, zero for the empty tuple when $`n=0`$.

**PureCounts.** For natural $`e`$ and integer polynomial $`p`$, put $`d=e`$. The requirement is that there exist a natural $`n`$ and a nonempty finite set $`F\subseteq\mathbb N^n`$ such that for each $`a\in F`$, every $`b\in\mathbb N^n`$ with $`b\le a`$ belongs to $`F`$, $`|a|\le d`$, and some $`b\in F`$ satisfies $`a\le b`$ and $`|b|=d`$, where order is coordinatewise and $`|a|=\sum_{i=0}^{n-1}a_i`$. For every natural $`j`$, including zero and indices above $`d`$, the coefficient of $`X^j`$ in $`p`$ must equal the integer count of $`a\in F`$ with $`|a|=j`$. The case $`n=0`$ gives just the empty tuple of degree zero and requires $`d=0`$. For $`d=0`$ only the singleton zero vector set qualifies.
