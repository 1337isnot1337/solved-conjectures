# Extremal upper density forces the ordinary primes

Let $M$ be the free multiplicative semigroup in [Erdős #951](https://www.erdosproblems.com/951), with $1$ included, and assume distinct elements are at least one apart. Write $N(X)=|M\cap[1,X]|$. Then

```math
\limsup_{X\to\infty}\frac{N(X)}{X}=1
```

if and only if the generators are exactly the ordinary primes. In particular, a genuinely noninteger system has a uniform positive proportional deficit in its count of generalized integers at all sufficiently large scales. This result uses the unit separation in #951; the separate Beurling question recalled by Erdős has its own hypotheses.

## A quantitative deficit for a noninteger multiplier

In fact let $M$ be any unit-separated sequence containing one and closed under multiplication by a fixed noninteger $\alpha>1$. Let $d_\alpha$ be its distance to the nearest integer. Then

```math
\limsup_{X\to\infty}\frac{N(X)}X
\le 1-\frac{d_\alpha}{\alpha(1+\alpha+d_\alpha)}.
```

Write $b_1=1\lt b_2<\cdots$ for the sequence and $e_i=b_{i+1}-b_i-1\ge0$. For $b_j\le X$, the sum of all $e_i$ with $i\lt j$ is $b_j-j\le X-N(X)$, since the subsequent gaps are at least one. Write $D=X-N(X)$. Each $\alpha b_i$ has an index $t_i$ in the sequence. Then

```math
\alpha(1+e_i)=t_{i+1}-t_i+\sum_{t_i\le h\lt t_{i+1}}e_h.
```

Consequently $d_\alpha\le\alpha e_i+\sum_{t_i\le h\lt t_{i+1}}e_h$. Adding this for consecutive $i$ with $b_{i+1}\le X/\alpha$ uses disjoint target index intervals and gives

```math
d_\alpha(N(X/\alpha)-1)\le(\alpha+1)D .
```

By separation $(X/\alpha,X]$ contains at most $X-X/\alpha+1$ points, so $N(X/\alpha)\ge X/\alpha-D-1$. Substitute and divide by $X$ for the result. Freeness and integer factorization were not needed here.

## The remaining integer systems

Suppose all generators are integers. Match each generator $g$ to a different prime $p(g)$ dividing it. Indeed every finite subcollection of independent generators has rank equal to its cardinality in integer prime valuations. Its union of prime supports therefore has at least that cardinality. Hall's theorem gives compatible choices on every finite subcollection; an infinite matching exists by compactness, since each generator has finitely many choices.

If some prime $p$ is unmatched, replacing every generator $g$ by its matched prime maps distinct products injectively to positive integers coprime to $p$ without increasing their size. This gives $\limsup N(X)/X\le1-1/p$. If every prime is matched but a generator $g$ is composite, keep that generator unchanged and replace each other generator by its matched prime. An upper bound for the number of products results by counting the labeled pairs $(k,n)$ with $k\ge0$, $p(g)\nmid n$ and $g^k n\le X$. Dividing by $X$ and summing the convergent geometric majorant gives

```math
\limsup_{X\to\infty}\frac{N(X)}X\le\frac{1-1/p(g)}{1-1/g}<1.
```

The only remaining system consists of all ordinary primes, and it has $N(X)=\lfloor X\rfloor$. The density criterion controls generalized integers, whereas the open comparison in #951 counts generators.

## When a common number field is forced

The fixed-field hypothesis in the [totally real extremal theorem](number-field-extremum.md) follows automatically if **each nonidentity product** is a totally positive algebraic integer with all conjugates other than its distinguished value at most one. Choose any $a>1$ in the system. For any product $b$ and any embedding of $\mathbb Q(a,b)$ fixing $a$, the conjugate $a^n\sigma(b)$ exceeds one for all sufficiently large $n$. The stated conjugate condition forces $a^n\sigma(b)=a^n b$, and hence $\sigma(b)=b$. Separability gives $b\in\mathbb Q(a)$. If this field has degree at least two, each other embedding sends $a$ to a positive number at most one. It must also send every $b$ to a number at most one: otherwise the conjugate $\sigma(a)\sigma(b)^n$ of $ab^n$ exceeds one for large $n$ and must equal $ab^n$. Equality at two successive large indices forces $\sigma(a)=a$, a contradiction. The extremal bound consequently applies to the whole semigroup. If $a$ is rational, the first argument already puts the entire system in $\mathbb Q$, giving ordinary integer generators.
