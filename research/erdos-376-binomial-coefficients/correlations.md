# Joint correlations of the three digit restrictions

This gives an exact second moment for translates of a finite approximation to Graham’s set. It also rules out persistent normalized pair correlations at large shifts before the first modular wrap. The underlying finiteness input is the classical S-unit theorem.

For each $p$ in $`P=\{3,5,7\}`$ put $h_p=(p-1)/2$ and $m_p=h_p+1$. Choose positive depths $k_p$ and put $q_p=p^{k_p}$ and $Q=\prod_{p\in P}q_p$. Let $A_p$ be the residues modulo $q_p$ all of whose first $k_p$ digits are between 0 and $h_p$. Let $A$ be their common inverse image in the residues modulo $Q$. Its size is $M=\prod_p m_p^{k_p}$ by the Chinese remainder theorem.

## Exact overlap at every shift

For an integer $d$, represent its residue modulo $q_p$ by the centered integer between $-(q_p-1)/2$ and $(q_p-1)/2$. Write $e_{p,j}$ for its balanced base-$`p`$ digits, between $-h_p$ and $h_p$, at positions $0\le j<k_p$. Then the proportion of $x$ in $A$ with $x+d$ in $A$ is

```math
C(d)=\prod_{p\in P}\prod_{j=0}^{k_p-1}
\left(1-\frac{\lvert e_{p,j}\rvert}{m_p}\right).
```

Indeed, subtract two allowed digit vectors in one base. The digit differences already belong to the balanced alphabet. This alphabet is a full residue system modulo $p$, so successive reduction and division by $p$ determines each balanced digit uniquely. All actual differences lie in the centered interval. For a given digit difference $e$ there are exactly $m_p-\lvert e\rvert$ ordered digit pairs. Multiplying and then using the Chinese remainder theorem gives the formula, including shifts beyond the shortest period.

Let $T$ be uniform modulo $Q$, and let $Z_H(T)$ count the integers $j$ with $0\le j<H$ and $T+j\in A$ modulo $Q$. Summing the diagonal and then the ordered pairs at offset $d$ gives

```math
\mathbb E Z_H=H\frac{M}{Q},\qquad
\mathbb E Z_H^2=\frac{M}{Q}
\left(H+2\sum_{d=1}^{H-1}(H-d)C(d)\right).
```

For $k_p=\lceil\log_p(2H+1)\rceil$, the expectation is between constant multiples of $H^\delta$, where $\delta=\log_3 2+\log_5 3+\log_7 4-2>0$. Each $q_p$ is comparable to $H$, and each factor $m_p^{k_p}/q_p$ is comparable to $H^{\log_p m_p-1}$. At $T=0$ the count is exactly the number of genuine simultaneous solutions in the window, including zero. An average over $T$ leaves this particular value undetermined.

## Uniform decay before wrap

For every positive $\varepsilon$ there exists $D$ such that for all depth triples and all shifts satisfying

```math
D\le \lvert d\rvert\le \tfrac12\min_{p\in P}(q_p-1),
```

we have $C(d)<\varepsilon$. This applies also to any pair of distinct primes from $P$, with the product and the minimum taken over the pair.

To prove this, write $w_p(d)$ for the number of nonzero digits of the ordinary finite balanced expansion of $d$. For distinct $p,q$ and fixed $B$, only finitely many nonzero integers have $w_p(d)+w_q(d)\le B$. Here is a proof for signed digits. Equate the two expansions and move all terms to the left. Partition the resulting terms into minimal nonempty zero subsums. There are finitely many coefficient lists and partitions with at most $B$ terms. Every block uses both bases. Within one base its largest term has absolute value at least $p^j$, whereas all lower terms together have magnitude at most $(p^j-1)/2$.

In a fixed block divide through by one term. The nondegenerate S-unit equation theorem gives finitely many lists of ratios of its terms, since all terms have prime factors in a fixed finite set, and minimality excludes vanishing proper subsums. A block of two terms has its ratio fixed directly. Each block contains a specified term from each side. Once their coefficients are fixed, the ratio determines $p^a/q^b$, hence determines $a,b$ by unique factorization. The ratios then determine all the other terms in the block. Thus only finitely many whole expansions occur. [Evertse–Schlickewei–Schmidt, Theorem 1.1](https://arxiv.org/abs/math/0409604)

Before wrap, the digits in the overlap identity are precisely the finite balanced digits of $d$, padded with zeros. Each nonzero digit contributes a factor at most $1-1/m_p$. Taking any two of the bases, their combined digit weight tends to infinity with $\lvert d\rvert$, so the product tends to zero uniformly as claimed. This is decay relative to the density of one hit. It supplies neither the rate nor the estimate at the particular translate $T=0$ needed for infinitude.

## Uniform bounds and moments at the matched depths

The Corso–Shmerkin slicing theorem gives, for every positive epsilon, a constant independent of the CRT translate such that

```math
\max_T Z_H(T)\ll_\varepsilon H^{\delta+\varepsilon}.
```

For a proof let $C_p\subset[0,1/2]$ be the compact set of real numbers with fractional base-$`p`$ digits between $0$ and $h_p$. This set has dimension $d_p=\log_p m_p$ and is forward invariant under multiplication by $p$ modulo 1. Each finite digit integer $a\in A_p$ gives $a/q_p\in C_p$ by padding the fractional expansion with zeros. Divide $0\le j<H$ at every point where $T+j$ wraps modulo one of the three $q_p$. Each modulus is bigger than $H$, so at most four intervals result. On each interval a hit gives a point $j/H$ in three sets of the form $(q_p/H)C_p+b_p$. The three slopes are at most 21 for $H\ge1$, because $q_p<p(2H+1)$. All these points have spacing at least $1/H$. By Corollary 1.17 of Corso and Shmerkin the covering number at scale $1/(2H)$ is $O_\varepsilon(H^{\delta+\varepsilon})$, uniformly in the three affine maps. The theorem requires only pairwise multiplicative independence, which holds for the three primes. Summing over the intervals proves the bound. [Corso and Shmerkin, Corollary 1.17](https://arxiv.org/abs/2409.04608)

For every fixed real $r\ge1$ it follows that

```math
\lim_{H\to\infty}\frac{\log\mathbb E[Z_H^r]}{\log H}=r\delta .
```

Indeed Jensen gives the lower bound $(\mathbb E Z_H)^r$, and the pointwise bound gives $\mathbb E[Z_H^r]\le(\max Z_H)^{r-1}\mathbb E Z_H$. Also, at least a fraction $\gg_\varepsilon H^{-\varepsilon}$ of translates have $Z_H(T)\ge\frac12\mathbb E Z_H$, since the contributions below that threshold account for at most half the mean. Thus even the sharp exponents of every fixed moment permit an exceptional count at $T=0$. There the same slicing estimate gives the unconditional upper bound $O_\varepsilon(H^{\delta+\varepsilon})$ for Graham's actual solutions.
