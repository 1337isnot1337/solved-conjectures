# Why the first shifted Newton coefficient can be negative

Research note for [Question 4.7](https://arxiv.org/pdf/1407.7059#page=7) and [issue 1587](https://github.com/1337isnot1337/solved-conjectures/issues/1587). OpenAI Codex and Cinna Davis, 27 December 2026.

A possible proof of the conjectured bound would factor off $`A^{n-2}`$ and interpolate $`x^{n-2+\theta}`$ for $`0<\theta<1`$ at the eigenvalues in increasing order. For simple positive eigenvalues $`0<\lambda_1<\dots<\lambda_n`$ this gives
```math
 A^{2n-4+\theta}
   =\sum_{k=0}^{n-1} f[\lambda_1,\ldots,\lambda_{k+1}]\,
         A^{n-2}\prod_{j=1}^k(A-\lambda_j I),
 \qquad f(x)=x^{n-2+\theta}.
```
Every divided difference here is positive by the derivative formula. But the matrix multiplying the first divided difference of positive order can have a negative diagonal entry.

**Example in every odd order $`n\ge5`$.** Write $`m=n-2`$. For a sufficiently large real parameter $`T`$ set
```math
 p(x)=(x-T)(x-2T)\prod_{i=1}^m(x-i)
       =x^n-e_1x^{n-1}+e_2x^{n-2}-e_3x^{n-3}+\cdots .
```
Choose $`0<a<b`$ with $`a+b=e_1`$ and $`ab=e_2`$. Indeed, $`e_1/T\to3`$ and $`e_2/T^2\to2`$, so $`a/T\to1`$ and $`b/T\to2`$. Form
```math
 Q(x)=(x^m-1)(x-a)(x-b)-p(x)=\sum_{j=0}^{m-1}q_j x^j .
```
The three leading coefficients cancel. All $`q_j`$ are $`O_m(T^2)`$, and
```math
 q_0=2m!T^2-ab>0,\qquad
 q_{m-1}=e_3-[m=3]\sim 2T^2\sum_{i=1}^m i.
```
Here the sign of the constant term uses odd $`n`$. Split $`Q=(x-b)U+V`$ with $`U=\sum_{j=0}^{m-2}u_jx^j`$ and $`V=\sum_{j=0}^{m-1}v_jx^j`$, both coefficientwise nonnegative. To do this take
```math
 u_0=0,\qquad u_j=\max\{0,(u_{j-1}-q_j)/b\}\quad(1\le j\le m-2).
```
Then $`v_0=q_0`$ and $`v_j=q_j-u_{j-1}+b u_j\ge0`$ for the same range of $`j`$. Inductively $`u_j=O_m(T)`$, so $`v_{m-1}=q_{m-1}-u_{m-2}>0`$ as well.

Let $`A`$ be the weighted adjacency matrix on $`1,\dots,m,y,z`$, with rows giving the starting vertices. Use precisely these arrows, omitting zero weights.

* Take the unit cycle $`1\to2\to\cdots\to m\to1`$ and the unit arrows $`m\to y\to z`$.
* Put loops of weights $`a,b`$ at $`y,z`$ respectively.
* Give $`y\to j+1`$ weight $`u_j`$ for $`0\le j\le m-2`$ and $`z\to j+1`$ weight $`v_j`$ for $`0\le j\le m-1`$.

Every nonloop simple cycle contains $`m`$. In the determinant expansion a return from $`y`$ to $`j+1`$ leaves the first $`j`$ vertices and $`z`$ unused. A return from $`z`$ leaves only the first $`j`$. Consequently
```math
  \det(xI-A)=(x^m-1)(x-a)(x-b)-(x-b)U(x)-V(x)=p(x).
```
Thus $`A`$ is nonnegative and has distinct positive eigenvalues with $`\lambda_1=1`$. It is irreducible since $`v_0>0`$. A walk starting at vertex one has to follow the first $`m-1`$ chain edges. From $`m`$ there is one unit arrow to vertex one but no two-step walk there, as $`u_0=0`$. Hence
```math
 (A^{n-2})_{11}=1,\qquad (A^{n-1})_{11}=0,\qquad
 \big[A^{n-2}(A-\lambda_1 I)\big]_{11}=-1 .
```

The example obstructs proving positivity of the summands one by one. It leaves open positivity of their sum. This working note has no independent review or formalization.
