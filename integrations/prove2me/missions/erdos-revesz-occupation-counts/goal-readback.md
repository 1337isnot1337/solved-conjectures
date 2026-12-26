# G2. Simultaneous comparison and the upper limit of scaled site counts

Use $`\mathbb N=\{0,1,\ldots\}`$. Give the space of Boolean sequences the countable product of the discrete fair-bit probability measures. Start at $`S_0=0`$ and take the step from time $`i`$ to $`i+1`$ to be $`+1`$ if bit $`i`$ is true and $`-1`$ otherwise. On each path define

$`C_n(k)`$ as the number of distinct sites visited exactly $`k`$ times in the list $`S_0,\ldots,S_n`$, including the initial and final times,

$`B_n`$ as the number of distinct undirected edges traversed exactly once among steps $`0\le i<n`$, identifying each edge by the smaller of $`S_i,S_{i+1}`$ and combining both directions,

$`A_n(k)=C_n(k)/(\log n)^2`$ as a real quotient.

All logarithms are natural. Counts and indices in real expressions are converted to reals. The conventions $`\log 0=0`$ and real division by zero giving zero make $`A_n(k)=0`$ at $`n=0,1`$.

There exists a single real constant $`C>0`$ such that for almost every path under the fair-bit measure **both** of the following assertions hold.

**1.** **Uniform comparison.** There exists $`N_0\in\mathbb N`$ such that for every $`n\ge N_0`$ and every integer $`1\le k\le n+1`$, setting $`w_{n,k}=(1+\log k)\log(n+2)`$, one has
```math
   \left|C_n(k)-\frac{B_n}{2}\right|
   \le C\left(\sqrt{B_n w_{n,k}}+w_{n,k}\right).
```
The threshold may depend on the path and works simultaneously for the entire indicated range of $`k`$.

**2.** **Simultaneous conclusions for growing ranges.** For every function $`R:\mathbb N\to\mathbb N`$ satisfying $`R(n)\ge1`$ for all $`n`$ and
```math
   \lim_{n\to\infty}\frac{\log R(n)}{\log n}=0,
```
the following two conclusions hold together.

For each real $`\varepsilon>0`$ there exists $`N_1\in\mathbb N`$ such that for every $`n\ge N_1`$ and every integer $`1\le k\le R(n)`$,
```math
     |A_n(k)-A_n(1)|<\varepsilon.
```

For every function $`r:\mathbb N\to\mathbb N`$ with $`2\le r(n)\le R(n)`$ for **every** $`n`$, and for each real $`\varepsilon>0`$, both of these statements hold.
There exists $`N_2\in\mathbb N`$ such that for all $`n\ge N_2`$,
```math
     A_n(r(n))<\tfrac{1}{16}+\varepsilon.
```
For every $`N\in\mathbb N`$ there exists $`n\ge N`$ such that
```math
     \tfrac{1}{16}-\varepsilon\lt A_n(r(n)).
```
These are the two bounds expressing $`\limsup_{n\to\infty}A_n(r(n))=1/16`$.

The same full-measure set of paths works for every admissible $`R`$ and $`r`$. The thresholds in the second assertion may depend on the path, the preceding functions and $`\varepsilon`$. No monotonicity is required of either function. The pointwise bounds on the functions include $`n=0`$, so if $`R(n)=1`$ even at one index, there is no admissible $`r`$ for that $`R`$. The uniform comparison to $`A_n(1)`$ still applies for such an admissible $`R`$.
