# A congruence cover forced by small prime-sumset density

This argument applies to each base individually. Fix $1<A\le C\le B$ and write $u_i=\lfloor C^i\rfloor$. Fix $i_0$ large enough that these floors increase strictly for $i\ge i_0$ uniformly over $[A,B]$. For a large integer $X$, let $K=\lfloor\log(X/3)/\log C\rfloor$, use the indices $i_0\le i\le K$, and put $D=\lfloor K^{1/4}\rfloor$. Write $\delta_X$ for the proportion of integers up to $X$ in the prime sumset of #244. Fix any $s>0$.

**Inverse statement.** If $\delta_X$ tends to zero along a sequence, then at the corresponding cutoffs $K$ all but $o(K)$ of the floor powers lie in a union of residue classes $r_j\bmod d_j$, with squarefree $d_j\le D$, such that

```math
\sum_j d_j^{-s}=o(1).
```

The classes can have different moduli. Their list is allowed to depend on the base, on the cutoff and on $s$.

### A uniform short-divisor bound

For $0< h\le\exp(cK)$ the following estimate holds uniformly, with a constant depending only on $c$.

```math
\prod_{p\mid h}(1+1/p)
\ \ll_c\ \sum_{\substack{d\mid h,\ d\le D\\ d\ {\rm squarefree}}} \frac1d .
```

To see this, first omit the primes exceeding $y=K^{1/32}$. Those between $y$ and $K$ have bounded reciprocal sum by Mertens' theorem. At most $cK/\log K$ prime divisors can exceed $K$, and these also have bounded reciprocal sum. Thus the omitted factors cost a bounded multiplier.

For the remaining primes dividing $h$, sample a divisor by including each independently with probability $1/(p+1)$. Its law gives a squarefree divisor $d$ probability proportional to $1/d$. The expected logarithm is at most the sum of $(\log p)/p$ over primes up to $y$, which is $\log y+O(1)$ by the classical Mertens estimate. For large $K$ this is less than half of $\log D$. Markov's inequality retains at least half of the product weight on divisors at most $D$. This proves the bound, including $h=1$.

### The finite linear program

Give the singleton index $i$ cost $1/K$. For each squarefree $d\le D$, give each class of indices satisfying $u_i\equiv r\bmod d$ cost $d^{-s}$. Include $d=1$. Let $v$ be the minimum cost of a fractional cover of all the indices by these sets. The finite linear programming dual maximizes the sum of nonnegative numbers $t_i$ subject to

```math
t_i\le 1/K,\qquad
\sum_{i:\ u_i\equiv r\bmod d}t_i\le d^{-s}.
```

The maximum equals $v$, which is positive and at most one. Normalize an optimizer to weights $w_i=t_i/v$. Their sum is one. For every class its weight is at most $d^{-s}/v$.

For each positive integer up to $X$, let $F(n)$ be the sum of the weights of the shifts for which $n-u_i$ is prime. Since $u_i\le X/3$, the prime number theorem gives $\sum_{n\le X}F(n)\gg X/\log X$. The diagonal part of $\sum_{n\le X}F(n)^2$ is at most $\pi(X)/(Kv)$, since $\sum_iw_i^2\le\max_i w_i$. This is $O_{A,B}(X/(v\log^2 X))$.

For different indices the shift difference is nonzero and at most $X\le\exp(c_BK)$ for large $K$. The standard prime-pair upper-bound sieve for shifts of magnitude at most $X$ gives a bound $O(X/\log^2 X)$ times the product in the short-divisor estimate. A statement with this precise product appears in [Ding, Lemma 2.3](https://arxiv.org/pdf/2503.22700v5#page=6). For a fixed $d$ the total weight of ordered pairs congruent modulo $d$, even with the diagonal included, is the sum of the squared class weights. It is at most their maximum, hence at most $d^{-s}/v$. Summing the short divisors bounds the off-diagonal second moment by

```math
\ll_{A,B} \frac{X}{v\log^2 X}\sum_{d\ge1}\frac1{d^{1+s}}
=\frac{X}{v\log^2 X}\,O_{A,B,s}(1).
```

Cauchy–Schwarz on the support of $F$ now gives $\delta_X\gg_{A,B,s}v$. In particular a zero-density subsequence forces $v\to0$.

### Rounding the cover

Take an optimal fractional cover, with coefficient $\lambda_E$ on set $E$. Sample each set independently with probability $\min(1,v^{-1/2}\lambda_E)$. The expected total cost is at most $\sqrt v$. Each index is certainly covered if a set containing it is selected with probability one. Otherwise its probability of being missed is at most $\exp(-v^{-1/2})$, by its fractional covering constraint. The expected sum of cost and missed fraction therefore tends to zero. Some realization has both tending to zero. Delete the selected singletons. Their number is at most $K$ times the realized cost and hence is $o(K)$. The remaining congruence classes have precisely the asserted cost and coverage. The finitely many omitted initial exponents can also be charged to the missed indices.

The inverse statement is necessary for any counterexample. On its own it gives neither an example of such a base nor a way to exclude every such base.
