# A series whose signed Cesàro limits are exactly the even integers

**Theorem.** There exists a sequence $`a\colon\mathbb N\to\mathbb N`$ with $`a_0=0`$ and $`a_j\ge 1`$ for every $`j\ge 1`$ such that $`a_j=o(j)`$ as $`j\to\infty`$ and the Cesàro attainable set of $`a`$ is exactly $`\{2z:z\in\mathbb Z\}\subseteq\mathbb R`$.

## Terms and support

Here $`\mathbb N=\{0,1,2,\ldots\}`$, $`\mathbb Z`$ is the set of all integers, and the coefficients $`a_j=a(j)`$ are viewed as real numbers in sums, inequalities and limits. The series $`\sum_{j=1}^{\infty}a_j`$ starts at position $`1`$.

A real sequence $`b\colon\mathbb N\to\mathbb R`$ defines an L-series with parameters $`\delta\in\mathbb R`$ and $`n\colon\mathbb N\to\mathbb N`$ if and only if $`\delta>0`$, every $`n_i=n(i)`$ is positive, $`n_i<n_h`$ whenever $`i<h`$, and the following coefficient conditions hold. For every $`j\in\mathbb N`$, $`b_j\ge 0`$. For every $`i\in\mathbb N`$, $`b_{n_i}\ge\delta`$. At every index outside $`\{n_i:i\in\mathbb N\}`$, $`b_j=0`$. Thus the support, the set of indices with nonzero coefficients, starts at $`n_0`$.

The theorem requires precisely the L-series condition with $`b_j=a_j`$, $`\delta=1`$ and $`n_i=i+1`$ for every $`i\in\mathbb N`$. The support is the full set of positive integers, and only index $`0`$ lies outside it.

## Growth and signed limits

The condition $`a_j=o(j)`$ means that for every real $`c>0`$ there exists $`J\in\mathbb N`$ such that $`|a_j|\le c\,j`$ for every $`j\ge J`$. Equivalently, $`a_j/j\to 0`$ through positive integers.

For real sequences $`b`$ and $`\varepsilon`$ on $`\mathbb N`$, the Cesàro mean at a positive integer $`N`$ is the arithmetic mean of the first $`N`$ partial sums of $`\sum_{j=1}^{\infty}\varepsilon_j b_j`$,

$`C_N(b,\varepsilon)=\frac{1}{N}\sum_{k=1}^{N}\sum_{j=1}^{k}\varepsilon_j b_j.`$

Both endpoints of each sum are included. At $`N=0`$ the outer sum is empty and $`C_0(b,\varepsilon)=0`$ by the convention $`0/0=0`$.

The Cesàro attainable set of $`b`$ consists of the real numbers $`t`$ for which there exists a sequence $`\varepsilon\colon\mathbb N\to\mathbb R`$ satisfying $`\varepsilon_j\in\{-1,1\}`$ for every $`j\in\mathbb N`$, including the unused index $`0`$, such that $`C_N(b,\varepsilon)\to t`$. This means that for every real $`\eta>0`$ there exists $`M\in\mathbb N`$ such that $`|C_N(b,\varepsilon)-t|<\eta`$ for every $`N\ge M`$.

For the same sequence $`a`$ throughout, the asserted equality has two directions.

- For every integer $`z`$, some choice of signs gives $`C_N(a,\varepsilon)\to 2z`$. The signs may depend on $`z`$ and are fixed for all $`N`$.
- For every choice of signs and every real $`t`$, if $`C_N(a,\varepsilon)\to t`$, then $`t=2z`$ for some integer $`z`$. Convergence for every choice of signs is not required.
