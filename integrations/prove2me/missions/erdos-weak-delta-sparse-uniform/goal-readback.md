# Lower bound for sparse uniform families

Let $`\mathbb N=\{0,1,2,\ldots\}`$ and $`X_n=\{i\in\mathbb N:i<n\}`$. For **every** function $`k:\mathbb N\to\mathbb N`$ satisfying both
```math
 \lim_{n\to\infty}\frac{k(n)}{\log_2 n}=+\infty,
 \qquad
 \lim_{n\to\infty}\frac{\log_2 k(n)}{\log_2 n}=0,
```
the following assertion holds.

For every real $`\varepsilon>0`$ there exists $`N\in\mathbb N`$ such that for every natural number $`n\ge N`$ there exists a finite family $`\mathcal F\subseteq\mathcal P(X_n)`$ with all of these properties.

For every $`A\in\mathcal F`$, $`|A|=k(n)`$.

For every $`A,B,C\in\mathcal F`$, if $`A\ne B`$, $`A\ne C`$ and $`B\ne C`$, then
```math
  |A\cap B|\ne |A\cap C| \quad\text{or}\quad |A\cap C|\ne |B\cap C|.
```

$`\mathcal F\ne\varnothing`$.

The cardinality satisfies
```math
  (\sqrt{2}-\varepsilon)\sqrt{k(n)\,\log_2 n}
       \ \le\ \log_2|\mathcal F|.
```

The family has no repeated members. The prohibited equality concerns cardinalities alone, including the case of three zero intersection sizes. Triples with repeated members impose no condition. The threshold may depend on $`k,\varepsilon`$, and the family may depend on $`k,\varepsilon,n`$. The assertion is for every sufficiently large integer $`n`$. There is no monotonicity assumption on $`k`$ or upper restriction on $`\varepsilon`$.

## Conventions for the limits and inequality

Write $`u_n=k(n)/\log_2 n`$ and $`v_n=\log_2 k(n)/\log_2 n`$. The first limit means that for every $`M\in\mathbb R`$ there exists $`N_1\in\mathbb N`$ such that $`u_n\ge M`$ for all $`n\ge N_1`$. The second means that for every real $`\delta>0`$ there exists $`N_2\in\mathbb N`$ such that $`|v_n|<\delta`$ for all $`n\ge N_2`$.

Natural numbers in the real expressions are converted to reals. All logarithms are base two, all divisions are real, and square roots are nonnegative real square roots. At zero the formal conventions are $`\log_2 0=0`$ and $`x/0=0`$. Thus the sequences are defined even at $`n=0,1`$ and when $`k(n)=0`$. The first limit forces $`k(n)>0`$ eventually, so ordinary positive-argument logarithms suffice on the tail.
