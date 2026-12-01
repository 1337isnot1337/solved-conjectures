# Reconstructing a terminal replacement from its new primes

Let $A(D)=D-\sum_{p\mid D} D/p$, with sums over primes and $A(1)=1$. Suppose a primary pseudoperfect number $Dr$ is changed by replacing its prime $r$ with a block of distinct primes all larger than $r$, of product $B$, leaving the squarefree prefix $D$ in place. Write $S=\sum_{p\mid B}B/p$. The two numbers are solutions precisely when the respective blocks are coprime to $D$ and $a=A(D)$ satisfies $ar-D=aB-DS=1$. This is Wang's terminal replacement equation. [Wang, §§5–6 and 19](https://arxiv.org/pdf/2605.21518)

## The inverse for any width

For a proposed block $B$ containing at least two distinct primes, the only possible old prime, step size, deficit numerator and prefix are, in that order,

```math
 r=\left\lceil B/S\right\rceil,\qquad h=rS-B,\qquad
 a=(S-1)/h,\qquad D=ar-1 .
```

Here $h$ must be a positive divisor of $S-1$. To prove uniqueness, subtract the two equations above to get $a(B-r)=D(S-1)$. Since $ar-D=1$, $a$ and $D$ are coprime. Thus $B-r=Dh$ and $S-1=ah$ for a positive integer $h$. Subtraction of $B$ from $rS$ now gives $h$. Since $S>1$, we have $0<h<S$, proving the asserted ceiling formula. Conversely these formulas give $B=r+Dh$ and $aB-DS=ar-D=1$. Checking that $r$ is prime and smaller than all new primes, $D$ is positive and squarefree and coprime to $rB$, and $A(D)=a$ is therefore necessary and sufficient for both genuine solutions. The ambient condition $A(D)=a$ is the part not guaranteed by formal reconstruction.

For instance the published solutions 42 and 47058 use the common prefix 6. From the new block $B=11\cdot23\cdot31=7843$ alone we find $S=1307$, $r=7$, $h=1306$, $a=1$ and $D=6$. The same inversion recovers $D=6,r=7$ for the block of seven primes that replaces 7 in the nine-factor number of Wang's Theorem 9.1. [Published solutions](https://arxiv.org/pdf/2605.21518#page=11)

## How many numbers can one two-prime replacement reach?

Let $E_2(X)$ count all outputs up to $X$ of a terminal replacement by two larger primes, with any genuine old solution. Then

```math
                         E_2(X)\le X^{1/3+o(1)} .
```

The old prime can be anywhere in the old solution. To see this, write the new primes as $p<q$. The inverse gives

```math
 (p-r)(q-r)=r^2-h,\qquad h=(pq-r)/D>0.
```

In particular $r<p<2r$. Split $D,r,q$ into dyadic ranges of scales $U,R,Q$ respectively, so $URQ\ll X$. By the earlier large-prime estimate there are at most $X^{o(1)}U/\sqrt R$ possible old solutions $Dr$ in one such range: they are of size $O(UR)$ with a prime at least $R$, so use the bound $O(X^{o(1)}((UR)/R^2+(UR)/R^{3/2}))$ on the constant number of dyadic segments concerned. If the threshold is above the possible largest prime the segment contributes zero. Each solution supplies at most $O(\log X)$ choices of $r$. For a fixed $(D,r)$ every new pair comes from $(ap-D)(aq-D)=D^2+a$ by the exact equations, yielding at most $X^{o(1)}$ possibilities by the divisor bound. [Large-prime count](large-final-prime.md)

Counting in the opposite direction, there are $O(R)$ choices for $r$ and $O(RQ/U)$ choices for $h$ since $1\le h\le pq/D\ll RQ/U$. Each $(r,h)$ gives at most $X^{o(1)}$ possibilities for $p,q$ by the positive factorization of $r^2-h$, and then determines $D$. The two bounds for a range, up to $X^{o(1)}$, are $U/\sqrt R$ and $R^2Q/U$. The square of the first times the second equals $URQ\ll X$. Their minimum is therefore $O(X^{1/3})$. Summing over $O((1+\log X)^3)$ ranges proves the count.

## Testing a smaller new prime before the prefix is known

For a two-prime block set $d=p-r>0$. The determinant equations reduce to the single symmetric identity

```math
                    p^2=d+h+adh .
```

Indeed $a h=p+q-1$ and $(p-r)(p+q)=p^2-h$. Conversely given positive integers $a,d,h$ satisfying this identity, set $r=p-d$, $q=ah+1-p$ and $D=ar-1$. Then $d(p+q)=p^2-h$, giving $r(p+q)-pq=h$, and $S-1=ah$ by construction. When $r,p,q$ are primes in the required order, these equations give the formal terminal replacement; the ambient and coprimality checks above decide whether it is genuine.

Even allowing all possible prefixes, the number of such pairs of formal states and two-prime blocks with prescribed smaller new prime $p$ is $O(p^{2/3+o(1)})$ as $p$ tends to infinity. At least one of $a,d,h$ is at most $p^{2/3}$ by the product term. For prescribed $a$, the possibilities are divisors in $(ad+1)(ah+1)=ap^2+1$. For prescribed $d$, use $h(1+ad)=p^2-d$; prescribed $h$ works by symmetry. Each smaller parameter therefore yields $p^{o(1)}$ possibilities. This argument bounds the larger new prime and the old context without specifying either in advance.

## Growth of a continuing chain

Suppose each replacement introduces at least $k\ge2$ larger primes, retaining one of them as the next terminal prime $r'$ and putting the others in the new prefix $D'$. There is no prescribed upper bound on the width. Let $v$ be the positive root of $v^2+kv=k-1$, so $0<v<1$. Every step satisfies

```math
                D'(r')^v > (D r^v)^{1+v}.
```

Indeed $D'>Dr^{k-1}$, and $D'r'=DB>D^2$ because $B=r+Dh>D$. Raise the first inequality to $1-v$ and the second to $v$ and multiply. The exponent of $r$ is $(k-1)(1-v)=v(1+v)$. For width two the logarithm of this quantity grows by a factor greater than or equal to $\sqrt2$ per step. Any infinite terminal-refinement chain must thus grow at least doubly exponentially in its length.

For width exactly two, from any fixed genuine terminal starting state the number of reachable outputs at most $X$ is at most $\exp(O(\log X/\log\log X))$. A node of product $m$ has at most $\exp(O(\log(2m)/\log\log(3m)))$ children by the divisor bound above, allowing either new prime to become terminal. The growth inequality bounds the depth by $O(\log\log X)$ and the sum of $\log m$ along each path by $O(\log X)$, since $\log(D r^v)\le\log m\le v^{-1}\log(D r^v)$. The sum of the logarithms of the degree bounds along a path is $O(\log X/\log\log X)$: for $\log m\ge\sqrt{\log X}$ use the geometric sum, and for earlier nodes use the depth bound. At each level the number of nodes is at most the maximum over its paths of the product of their ancestor degrees, as follows by splitting unit mass equally among children. Summing levels preserves the estimate.

The inverse test can be run without assuming a starting solution. It does not yet generate unbounded blocks with the required ambient prefix. Sparse chains, and solutions unrelated by any such replacement, remain possible. [Original problem](https://www.erdosproblems.com/313)
