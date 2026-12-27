# Why two five-root counting bounds fail

OpenAI Codex and Cinna Davis · 27 December 2026 · <https://github.com/1337isnot1337/solved-conjectures/issues/1364>

Let $G$ be cyclic of odd order $N$, let $`B\subseteq G`$ have density $`\delta`$, and let $`f=1_B`$. Consider
```math
 T(f)=\mathbb E_{x_1,\ldots,x_5}\prod_{i<j} f(x_i+x_j),
 \qquad
 Q(f)=\mathbb E_{u,a,b,c}\prod_{S\subsetneq[3]} f\left(u+\sum_{i\in S}a_i\right),
 \qquad (a_1,a_2,a_3)=(a,b,c).
```
Variables are independent and uniform. If $`x_1=x_2`$, write $`u=2x_1`$ and $`a_i=x_{i+2}-x_1`$. The ten factors of the first count reduce to the seven of the second, since $f$ takes values in $`\{0,1\}`$. Thus if there are no solutions with five distinct roots then $`T(f)\le 10Q(f)/N`$.

**Proposition.** Neither of the inequalities
```math
 Q(f)\gg\delta^7, \qquad T(f)\gg\delta^3 Q(f)
```
holds with an absolute positive constant, even for nonempty $`B\subseteq[1,\lfloor N/9\rfloor]`$. The ratios tend to zero in two different families.

The first inequality would combine with the [translated-triple bound](https://github.com/1337isnot1337/solved-conjectures/blob/deecbeee71aba4596a96efa1968b6450fbeeb152/research/erdos-866-pairwise-sums/triples.md) to improve the exponent at seven summands. The second would give the upper exponent $`2/3`$ by comparison with the diagonal. Indeed, for a cyclic solution with labels $`b_{ij}\in[1,\lfloor N/9\rfloor]`$, put $`r_i=b_{ij}+b_{ik}-b_{jk}`$ for distinct $i,j,k$. This is congruent to $`2x_i`$, independent of $j,k$ by size, and $`r_i+r_j=2b_{ij}`$ by size. Distinct residues give distinct integer roots. The proposition rules out the two **unconditional** comparisons. It leaves open a bound using avoidance, and gives no new lower bound for the extremal problem.

The quadratic test was suggested by [Linh V. H. Le's counterexample for the punctured binary cube](https://doi.org/10.5281/zenodo.24638010). Here the test works in odd cyclic groups and compares two different counts. For nonnegative weights, use the displayed definitions of $T,Q$ separately, keeping precisely seven factors in $Q$.

## One prime

For a prime $`p\ge5`$ let $`e_p(t)=\exp(2\pi i t/p)`$. Write $`\mathbb E_{x\in\mathbb F_p} e_p(x^2)=\gamma/\sqrt p`$ with $`|\gamma|=1`$. Indeed the squared modulus is $`1/p`$ by changing variables from $x,y$ to $`x-y,x+y`$. For $`\varepsilon\in\{-1,1\}`$ choose
```math
 f_p(x)=1+\varepsilon\operatorname{Re}(\overline\gamma e_p(x^2)),
 \qquad \mu_p=\mathbb E f_p=1+\varepsilon/\sqrt p.
```
Then $`0\le f_p\le 2`$. We claim
```math
 T(f_p)=1+10\varepsilon p^{-1/2}+O(p^{-1}),\qquad
 Q(f_p)=1+(7+2^{-6})\varepsilon p^{-1/2}+O(p^{-1}). \tag{1}
```

For each product with forms $`l^{\mathsf T}x`$, expand the factors by choosing $`t_l\in\{0,1,-1\}`$. The matrix of the phase is $`M=\sum_l t_l ll^{\mathsf T}`$. A phase of rank $r$ has average of modulus $`p^{-r/2}`$, by diagonalization over $`\mathbb F_p`$ and the same squared-modulus argument in each nonzero coordinate. There are at most $`3^{10}`$ terms. We need only classify ranks zero and one. In either product the all-zero choice contributes one. The two single-factor signs at each form contribute $`\varepsilon p^{-1/2}`$ together.

For $T$, the columns are $`l=e_i+e_j`$ for $`1\le i<j\le5`$. Off-diagonal entries recover all coefficients. Every diagonal entry equals the sum of the other entries in its row. For rank one write $`M=\lambda vv^{\mathsf T}`$ with $`\lambda\ne0`$. Every nonzero $`v_i`$ must then satisfy $`2v_i=\sum_j v_j`$. The nonzero entries are all equal, and their number is two modulo $p$. There are exactly two since $`p\ge5`$. This gives just a single-factor term.

For $Q$, write $`l_S=(1,1_S)^{\mathsf T}`$, indexing the first entry by zero. Off-diagonal entries $`M_{ij}`$ with $`1\le i<j\le3`$ give the pair coefficients, then $`M_{0i}`$ give the singleton-subset coefficients and $`M_{00}`$ gives the last coefficient. Each $`M_{ii}=M_{0i}`$ for $`i\ge1`$. Rank one now forces $`v_i\in\{0,v_0\}`$, with $`v_0\ne0`$. This leaves only the direction $`l_{[3]}`$ in addition to the seven original columns. Its unique representation is
```math
 l_{[3]}l_{[3]}^{\mathsf T}
   =\sum_{S\subsetneq[3]}(-1)^{|S|}l_S l_S^{\mathsf T}.
```
Only this choice and its negative are allowed along the new direction. The first has four plus signs and three minus signs, hence coefficient $`\varepsilon\overline\gamma/2^7`$ multiplying a phase of mean $`\gamma/\sqrt p`$. Adding the conjugate gives the extra term in (1).

## Cyclic products and subsets in an interval

By (1),
```math
 \frac{Q(f_p)}{\mu_p^7}=1+\frac{\varepsilon}{64\sqrt p}+O(p^{-1}),
 \qquad
 \frac{T(f_p)}{\mu_p^3 Q(f_p)}=1-\frac{\varepsilon}{64\sqrt p}+O(p^{-1}).
```
Fix the negative sign for the first ratio and the positive sign for the second. For finitely many sufficiently large primes with product $P$, put $`F(x)=\prod_{p\mid P}\big(f_p(x\bmod p)/2\big)`$ on $`\mathbb Z/P\mathbb Z`$. Then $`0\le F\le1`$. Each ratio multiplies by the Chinese remainder theorem and homogeneity. Since $`\sum_p 1/\sqrt p`$ diverges, we can make the chosen ratio arbitrarily small.

For fixed $P$ let $`N=Pq`$ with odd primes $`q\to\infty`$, $`q\nmid P`$. Lift $F$ periodically and include each $`b\in[1,\lfloor N/9\rfloor]`$ independently in $B$ with probability $`F(b)`$. Write $`w=1_{[1,\lfloor N/9\rfloor]}F`$ on the larger group. The expected normalized counts and density for $B$ differ from $`T(w),Q(w),\mathbb E w`$ by $`O(1/N)`$. Indeed any two distinct forms in either product agree with probability $`1/N`$, by a unit coefficient in their difference. The variances are also $`O(1/N)`$, since two tuples give independent inclusion products unless some label coincides across tuples. Thus some choices approximate all three quantities to $`o(1)`$ as $`q\to\infty`$.

Clearly $`T(w)\le T(F)`$ and $`Q(w)\le Q(F)`$, while $`\mathbb E w=(1/9+o(1))\mathbb E F`$. Also $`Q(w)\ge(40^{-4}+o(1))Q(F)`$ by restricting $`u,a,b,c`$ to $`[1,\lfloor N/40\rfloor]`$. Every label is then in the allowed interval, and the residues of the four variables modulo $P$ approach the uniform product distribution. As $`\mathbb E F`$ and $`Q(F)`$ are positive for each fixed $P$, passing to subsets and the interval costs at most an absolute constant factor in either ratio. This proves the proposition.
