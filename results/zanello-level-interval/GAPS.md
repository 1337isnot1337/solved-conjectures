# Arbitrarily long gaps in socle degree four

OpenAI Codex and Cinna Davis, 27 December 2026.

The failed interval property cannot be repaired by allowing a bounded number of missing values. Already for quartics, a single run of missing middle dimensions can have any prescribed positive length.

**Theorem.** Put $`N_j(k)=\binom{k+j-1}{j}`$ for positive $`k`$, and $`N_j(0)=0`$ for $`j\ge1`$. Take integers
```math
 k\ge3,\qquad 2\le t\lt\frac{(k+1)(k+2)}{6}.
```
Write
```math
 n=N_2(k),\qquad p=N_3(k)-k,\qquad
 r=tp+k,\qquad a=p+tk.
```
Over every field, exactly three values of $`h`$ make $`(1,r,h,a,t)`$ a standard graded Artinian level Hilbert function. They are
```math
 (t+1)(n-1),\qquad (t+1)n-t,\qquad (t+1)n .
 \tag{1}
```
In particular, the last two leave $`t-1`$ consecutive missing integers. Any $`t\ge2`$ is possible by choosing $`k`$ sufficiently large.

## The outer dimensions force a common space

Use the symmetric multilinear description and monomial convention from the quartic proof. For necessity extend scalars to an infinite field. The $`t`$-dimensional space of quartics has a basis $`F_1,\ldots,F_t`$ all of whose members have maximum first-contraction rank $`b`$. Indeed the maximum is attained on a nonempty open set, which spans the space.

Set $`A_i=D_VF_i`$ and $`K_i=\ker(v\mapsto D_vF_i)`$, with $`V`$ of dimension $`r`$. Take the basis in any order. For the $`i`$-th step, $`2\le i\le t`$, let $`\alpha_i`$ denote the increase in $`\dim\sum_{j\le i} A_j`$ and $`\rho_i`$ the increase in $`\mathop{\mathrm{codim}}\bigcap_{j\le i}K_j`$. Their sums are $`a-b`$ and $`r-b`$, respectively. We use the inequalities
```math
 \rho_i\le b-\alpha_i,\qquad
 \rho_i\le N_3(\alpha_i).
 \tag{2}
```
Indeed, with $`K=\bigcap_{j\lt i}K_j`$, the space $`D_KF_i`$ has dimension $`\rho_i`$. The bordered minors of $`F_1+\lambda F_i`$ put it in $`A_1`$, since $`K\subseteq K_1`$. This proves the first inequality. For the second, the subspace of directions $`v`$ with $`D_v F_i\in\sum_{j\lt i} A_j`$ has codimension $`\alpha_i`$. Inserting any such direction in $`D_KF_i`$ gives zero by symmetry. These cubics therefore live on a quotient of dimension $`\alpha_i`$.

Write $`\delta=b-p-k`$. The total slack in the first inequality is
```math
 \sum_{i=2}^t (b-\alpha_i-\rho_i)
   =(t+1)b-a-r=(t+1)\delta,
 \qquad \sum_{i=2}^t (k-\alpha_i)=\delta.
 \tag{3}
```
In particular $`\delta\ge0`$. If $`\alpha_i\lt k`$, then
```math
 N_3(\alpha_i)\le (p/k)\alpha_i .
```
For positive $`\alpha_i`$ this follows from
```math
 \frac{N_3(\alpha_i)}{\alpha_i}\le\frac{k(k+1)}{6}
 \le\frac{(k+1)(k+2)}{6}-1=\frac pk,
```
and it holds at zero as well. Thus each such index contributes at least $`\delta+(1+p/k)(k-\alpha_i)`$ to the slack in (3).

If $`\delta\gt0`$, at least one such index exists and the sum of the positive deficits $`k-\alpha_i`$ is at least $`\delta`$. The total slack is then at least $`(2+p/k)\delta`$, strictly greater than $`(t+1)\delta`$ by the bound on $`t`$. Hence $`\delta=0`$. Now the zero total slack excludes every $`\alpha_i\lt k`$, so all $`\alpha_i=k`$ and all $`\rho_i=p`$.

These equalities hold in every order. Thus $`A_i\cap A_j`$ has dimension $`p`$ for each distinct pair. For three distinct indices, $`A_i\cap(A_j+A_\ell)`$ also has dimension $`p`$, so the two pairwise intersections it contains coincide. All pairs therefore have the same intersection $`C`$. This is immediate for $`t=2`$.

Write $`E_i=K_i^\perp\subset V^*`$ for the space of essential variables of $`F_i`$. Its dimension is $`b=p+k`$, and $`E_i+E_j`$ has dimension $`b+p`$ for a distinct pair, by the value of the second support increase. Thus $`E_i\cap E_j`$ has dimension $`k`$. Every member of $`C`$ vanishes on insertion from $`K_i+K_j`$, so it uses only variables in $`E_i\cap E_j`$. Since
```math
 \dim C=p=N_3(k)-k\gt N_3(k-1),
```
the common support of these cubics, meaning the annihilator in $`V^*`$ of their common radical, has dimension at least $`k`$. It follows that all $`E_i\cap E_j`$ equal this same support $`Y`$.

Choose a complement $`X_i`$ to $`Y`$ in $`E_i`$. As the $`E_i`$ span $`V^*`$ and $`r=k+tp`$, we have
```math
 V^*=Y\oplus X_1\oplus\cdots\oplus X_t .
```
In the resulting coordinates, each direction dual to a variable of $`X_i`$ belongs to $`K_j`$ for $`j\ne i`$. By the bordered-minor argument applied to that pair, contracting $`F_i`$ in this direction lands in $`C`$. These $`p`$ contractions are independent because the variables in $`E_i`$ are essential. Therefore
```math
 F_i=\sum_{\ell=1}^p x_{i\ell}Q_{i\ell}(y)+U_i(y),
 \tag{4}
```
where the $`Q_{i\ell}`$ for each $`i`$ are a basis of the same $`C`$ and the $`U_i`$ are arbitrary quartics on the $`k`$ base variables.

## Counting and realizing the three dimensions

Let $`S`$ be the first contractions of $`C`$ and $`s=\dim S\le n`$. By [Macaulay’s theorem](https://arxiv.org/pdf/math/0411228#page=4) applied to the apolar algebra of $`C`$,
```math
 s\ge n-1.
```
Indeed at $`s=n-1=\binom{k}{2}+k-1`$ the maximum cubic dimension is $`\binom{k+1}{3}+\binom{k}{2}=p`$. At $`s=n-2`$ it is only $`\binom{k+1}{3}+\binom{k-1}{2}\lt p`$, and the bound is nondecreasing.

As in the quartic proof, modulo pure base quadrics, the second contractions of (4) give one mixed block of rank $`s`$ per generator, by transposing the matrix of the contractions of its list of cubics. The blocks have disjoint coordinates. The pure subspace contains $`S`$ and has dimension at most $`n`$. Consequently
```math
 (t+1)s\le h\le ts+n.
```
For $`s=n`$ this leaves only $`(t+1)n`$. For $`s=n-1`$ it leaves exactly the two smaller possibilities in (1).

For the first two values take in every block all cubic monomials in the $`y`$ variables with exponent of $`y_k`$ at most one. There are $`p`$ such monomials, and their contractions span all quadratic monomials except $`y_k^2`$. With every $`U_i=0`$ the pure part is exactly $`S`$, giving the first value. Setting $`U_1=y_k^4`$ adds precisely the missing square by inserting the last base direction twice, giving the second.

For the third value take all cubes and all $`y_i^2 y_j`$ with $`i\lt j`$ and complete to $`p`$ distinct cubic monomials. This is possible since $`p-n=k(k^2-7)/6\ge0`$. Use the same list in each block with every $`U_i=0`$. The quadrics span all $`n`$ dimensions.

In both lists every base direction is detected by the cubics. Thus the $`k`$ contractions in base directions of each $`F_i`$ project to a mixed space of rank $`k`$, disjoint from the other blocks. The pure cubic part has dimension $`p`$, giving $`a`$. In a common radical direction these mixed parts first force all base components to vanish. Independence within each block then forces every remaining component to vanish. Finally, the $`t`$ quartics themselves are independent by their separate variables. This verifies all the outer dimensions and completes the proof.
