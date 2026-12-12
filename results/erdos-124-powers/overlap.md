# Summability of overlap disagreements

Use the [prefix notation](prefix-density.md). This is the descent estimate for the [uniform density theorem](density-one.md).

Write $`I_n=[0,L_n)\cap\mathbb Z`$ and $`h_n=1_{I_n\setminus P_n}`$.
All claims about steps $`n`$ start after a fixed initial segment, so
$`a_n\le L_{n-1}`$. Assume also $`a_n\ge bL_n`$ for a fixed $`b>0`$.
We can take $`b\le1/2`$. Then
$`q=(1-b)^{-1}\le L_n/L_{n-1}\le 2`$.

## 1. A random choice of a legal predecessor

Set $`p=(q-1)/32`$. From $`y\in I_n`$ there are up to two legal moves,
to $`y`$ and to $`y-a_n`$, when these belong to $`I_{n-1}`$. At least
one is legal. With probability $`1-p`$ choose the smaller legal value,
and with probability $`p`$ choose the larger. Denote the operator
pushing masses down one level by $`T_n`$.

If $`f`$ is a probability vector on $`I_n`$, define $`U(f)`$ as the sum of the
positive parts of successive differences $`f(x+1)-f(x)`$ within its domain.
Every entry satisfies $`f(x)\le 1/(x+1)+U(f)`$ by averaging over $`[0,x]`$.
For $`a=a_n`$ and $`l=L_{n-1}`$, the two deterministic outputs at $`0\le x\lt l`$ are

```math
   1_{x\lt a} f(x)+f(x+a),\qquad
   f(x)+1_{x+a\ge l} f(x+a).
```

Each output cuts the input at one point and adds the two pieces after
translation. In the first expression the extra endpoint jump is
downward. In the second it costs at most $`f(l)`$. In each expression the
internal differences charged to the two pieces are disjoint. Hence

```math
 U(T_n f)\le(1+p)U(f)+p/l,\qquad
 (T_n f)(0)\le f(0)+1/a+U(f).
```

Put $`A=1/8`$ and $`B=2+(1/b+A)/(q-1)`$. The inequalities
$`L_n U(f)\le A`$ and $`L_n f(0)\le B`$ persist at every lower level.
Indeed, the new bounds are at most $`(1+p)A/q+p`$ and
$`(B+1/b+A)/q`$, strictly below $`A`$ and $`B`$ respectively. Uniform
input satisfies both. More generally, from any fixed bounds on these
two scaled quantities the same inequalities enter this range after
a bounded number of steps. The first affine recursion has slope below
one and fixed point below $`A`$, and then so does the second relative
to $`B`$.

Such a vector is bounded above by $`C/L_n`$ for $`C=B+A`$ and below
by $`1/(2L_n)`$ for $`0\le x\lt L_n/(8C)`$. Indeed, if an entry there
were smaller, each following entry would be at most $`(1/2+A)/L_n`$,
and the total mass would be at most $`1/8+1/2+A<1`$.
Choose a fixed $`k`$ with $`q^k>8C`$. The next $`k`$ moves can all preserve
$`x`$ with probability at least $`p^k`$ whenever $`x\in I_{n-k}`$.
Consequently at the lower level the mass at **every** point is at least
$`\gamma/L_{n-k}`$ with $`\gamma=p^k/2^{k+1}`$.

## 2. A finite total loss

Define the set of disagreements

```math
 E_n=\{y:a_n\le y\lt L_{n-1},\ h_{n-1}(y)\ne h_{n-1}(y-a_n)\}.
```

Then $`\sum_n |E_n|/L_n`$ is finite. To see this, start a descent at a
uniform point of $`I_N`$. The hole indicator can only increase during
the descent, since either represented parent would represent the child.
At each point of $`E_n`$ it increases with probability at least $`p`$.
By Section 1, for $`n\le N-k`$ the expected increase at that step is
at least $`p\gamma |E_n|/L_n`$. All these increases telescope to at
most one. Let $`N`$ tend to infinity.
