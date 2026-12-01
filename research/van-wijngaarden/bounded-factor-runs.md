# Bounded gaps between terms with at least six prime factors

**Partial theorem.** There is an absolute integer $H$ such that every block of $H$ successive terms in every divisor-sum orbit starting at $n\ge2$ contains an integer $v$ with $\Omega(v)\ge6$. Here $\Omega$ counts prime factors with multiplicity. The same assertion holds for every finite sequence of integers $x_i\ge2$ satisfying $\sigma(x_i)\mid x_{i+1}$. In particular the lower density of the specified times along each actual orbit is at least $1/H$.

## A block with all primes greater than seven

Suppose for contradiction that $x_0,\ldots,x_{19}$ have all prime divisors greater than 7 and $\Omega(x_i)\le5$. Every term is odd. Since each of the first nineteen has odd divisor sum, each is a square. Its shape must be $p^2$, $p^4$, or $(ps)^2$ with distinct primes $p,s$ in the last case.

Put $F(t)=t^2+t+1$ and $G(t)=t^4+t^3+t^2+t+1$. Every prime $q>7$ dividing $F(p)$ is 1 modulo 3, and every prime $r>7$ dividing $G(p)$ is 1 modulo 5. Indeed the order of $p$ modulo that prime is respectively 3 or 5, since order 1 would force the prime to divide 3 or 5.

Suppose $p$ occurs to exact exponent 2 in $x_i$, where $i\le16$. Every $q\mid F(p)$ divides $x_{i+1}$. If it had exponent 2 there, then $3\mid F(q)\mid x_{i+2}$. Thus $q$ has exponent 4 and $x_{i+1}=q^4$. In particular $F(p)$ is a power of $q$. Nagell's solution of $x^2+x+1=y^b$ for positive integers with $b\ge2$ gives the sole solution $(18,7,3)$. Hence $F(p)=q$. If $x_i=(ps)^2$ this would give $F(p)=F(s)$, inconsistent with strict increase of $F$. This excludes the two-prime shape throughout indices 0 through 16. [Terai and Takakuwa, Lemma 2(1), citing Nagell](https://projecteuclid.org/journals/tokyo-journal-of-mathematics/volume-24/issue-2/On-a-Diophantine-Equation-Concerning-Eisenstein-Numbers/10.3836/tjm/1255958185.pdf#page=3)

Next suppose $x_i=q^4$ with $i\le15$. Each $r\mid G(q)$ divides $x_{i+1}$ and is 1 modulo 5. Its exponent there cannot be 4, since $5\mid G(r)$ would divide $x_{i+2}$. The two-prime shape has already been excluded at $i+1$, so $x_{i+1}=r^2$ and $G(q)\mid r^2$. For odd $q>7$ one has
```math
\left(q^2+\frac{q-1}{2}\right)^2\lt G(q)\lt
\left(q^2+\frac{q+1}{2}\right)^2 .
```
Four times the two positive differences, from left to right, are $7q^2+6q+3$ and $(q-3)(q+1)$. Thus $G(q)=r$.

Within the first two indices we now have a term $p^2$. Starting there the prime roots of successive square and fourth-power terms must run through $p,F(p),G(F(p)),\ldots$ for at least three successive pairs of steps. The following residues are obtained by substitution modulo 7.

| $p$ | 0 | 1 | 2 | 3 | 4 | 5 | 6 |
|---|---|---|---|---|---|---|---|
| $F(p)$ | 1 | 3 | 0 | 6 | 0 | 3 | 1 |
| $G(F(p))$ | 5 | 2 | 1 | 1 | 1 | 2 | 5 |

An initial 2 or 4 reaches 0 at the first $F$ step. Residues 1 and 5 reach 2 after one pair, and 3 and 6 reach 1 or 5 after one pair. Thus a prime in the block is divisible by 7, a contradiction.

## Removing the restriction on small primes

For $0\le C\le5$ we inductively construct $H_C$ such that every divisibility path of $H_C$ terms contains a term with $\Omega>C$. Take $H_0=1$. For the induction step suppose that $\Omega(x_j)\le C$ along a path. If $x_i$ contains a prime $p\le7$ and at least $H_{C-1}$ terms remain including $x_i$, start with $u_0=p^{v_p(x_i)}$. Given $u_t$, let $u_{t+1}$ be the product of the full prime powers in $x_{i+t+1}$ at the primes dividing $\sigma(u_t)$. At every step $u_t$ is a divisor coprime to its complementary factor in $x_{i+t}$. Hence $\sigma(u_t)\mid \sigma(x_{i+t})\mid x_{i+t+1}$, and the construction ensures $\sigma(u_t)\mid u_{t+1}$. All these integers are at least 2.

The constructed path of $H_{C-1}$ terms therefore contains a term with $\Omega(u_t)\ge C$. Since $u_t\mid x_{i+t}$ and $\Omega(x_{i+t})\le C$, this forces $u_t=x_{i+t}$. Its size is bounded in terms of $C$ alone. Indeed, $u_0\le7^C$ and
```math
u_{t+1}\le\sigma(u_t)^C\le (2^C u_t)^C .
```
The first inequality uses at most $C$ prime factors, all dividing $\sigma(u_t)$. The second uses $\sigma(u)/u\le 2^{\Omega(u)}$. With $L_C(w)=(2^Cw)^C$, set $B_C=L_C^{\circ H_{C-1}}(7^C)$. Since the original path is strictly increasing, $x_i\le x_{i+t}=u_t\le B_C$.

Set $H_C=B_C+H_{C-1}+20$. At most $B_C$ initial terms can be at most $B_C$. After discarding these and the final $H_{C-1}$ terms, a path of $H_C$ terms with $\Omega\le C$ would contain twenty consecutive terms without a prime factor up to 7. The previous argument excludes them. This completes the induction. Taking $H=H_5$ and partitioning each orbit into consecutive blocks gives the density assertion.

This establishes a common recurrence property for every orbit. It leaves open whether any two prescribed orbits share an integer. [Full conjecture](README.md)
