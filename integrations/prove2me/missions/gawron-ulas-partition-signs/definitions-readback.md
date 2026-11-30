**Multiplicities.** A multiplicity assignment is a function $p$ from the natural numbers to the natural numbers whose support $`\{j:p(j)\ne0\}`$ is finite. The assignment with every value zero has empty support.

**Weight.** For every finitely supported function $p\colon\mathbb N\to\mathbb N$, its weight is the natural number $\sum_{j:p(j)\ne0}(3j+1)p(j)$. The sum equals zero for empty support.

**Length.** For every finitely supported function $p\colon\mathbb N\to\mathbb N$, its length is the natural number $\sum_{j:p(j)\ne0}p(j)$. The sum equals zero for empty support.

**Restricted partitions.** For every natural number $n$, the restricted partitions of $n$ are the finitely supported functions $p\colon\mathbb N\to\mathbb N$ satisfying $\sum_{j:p(j)\ne0}(3j+1)p(j)=n$. The value $p(j)$ is the multiplicity of part size $3j+1$, so the objects encode unordered partitions. At $n=0$ there is exactly one such function, the assignment with every value zero.

**Finite type.** For every natural number $n$, the type of finitely supported functions $p\colon\mathbb N\to\mathbb N$ with $\sum_{j:p(j)\ne0}(3j+1)p(j)=n$ is equipped with a finite enumeration by injecting it into the functions from $`\{0,\ldots,n-1\}`$ to $`\{0,\ldots,n\}`$. The injection records $p(j)$ for each $j<n$, since these values are at most $n$ and all values at indices $j\ge n$ are zero. At $n=0$, the domain of each recording function is empty, and the sole partition has every multiplicity zero.

**Signed count.** For each natural number $n$, the signed count is the integer $\sum_p(-1)^{\sum_{j:p(j)\ne0}p(j)}$, summing once over each finitely supported $p\colon\mathbb N\to\mathbb N$ with $\sum_{j:p(j)\ne0}(3j+1)p(j)=n$. Thus it counts the assignments with even length minus the assignments with odd length. For $n=0$ the unique assignment has length zero and contributes one.
