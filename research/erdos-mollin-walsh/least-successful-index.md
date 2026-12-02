# Least successful index on a Pell sequence

**Partial reduction for Erdős problem 364.** The deterministic closure and least-index approach already appear in the [ProofAtlas research packet](https://www.proofatlas.ai/collaboration/erdos-mollin-walsh-conjecture/). This note gives a direct proof, describes the primes at every divisor of a hypothetical least index, and identifies where the argument stops. No priority is claimed.

Fix a positive multiple $x$ of four. Write $T_j$ for the Chebyshev polynomial with $T_j(\cos t)=\cos(jt)$, and put $y_j=T_j(x)$. Call an odd index successful if $y_j-1,y_j,y_j+1$ are all powerful. This setting includes the full conjecture. The center $n$ of any powerful triple is divisible by four, since the triple avoids 2 modulo 4. Write $n^2-1=dv^2$ with $d$ squarefree. Then $d>1$ and the integer Pell solution $n+v\sqrt d$ is a positive power of the fundamental positive integer norm-one solution $x+u\sqrt d$. An even exponent gives odd trace coordinate $T_{2h}(x)=2T_h(x)^2-1$. At an odd exponent $j$, the linear coefficient of $T_j$ is $\pm j$ and its remaining terms are divisible by the cube of the variable. Thus an even center requires even $x$, with $v_2(n)=v_2(x)$.

## The forced indices

Start with $k=1$. At each step form the set $S$ of primes that occur exactly once in $y_k^3-y_k$. If $S$ is empty, stop. Otherwise replace $k$ by $k\prod_{p\in S}p$. This process stops if and only if the sequence has a successful odd index. In that event its final index $K$ is squarefree and divides every successful index.

To prove this, the three terms at $y=y_k$ are pairwise coprime, and two never occurs just once. For an odd multiplier $m$ the middle term has the exact lifting law

```math
v_p(T_m(y))=v_p(y)+v_p(m) \qquad (p\mid y,\ p\text{ odd}).
```

For a multiplier coprime to $p$ this follows from the linear coefficient. For multiplier $p$, its linear term has valuation $1+v_p(y)$ and the remaining terms have valuation at least $3v_p(y)$. Composition proves the formula.

For an outer prime use the identity $T_m(y)^2-1=(y^2-1)U_{m-1}(y)^2$, with $U$ the Chebyshev polynomials of the second kind. At $y\equiv\pm1\pmod p$ the second factor before squaring is congruent to $m$, since $m$ is odd. Thus a prime occurring once in $y^2-1$ persists exactly when $p\nmid m$. A previously absent outer prime can enter only to an even exponent. Old primes keep their location in the triple, since $T_m(0)=0$ and $T_m(\pm1)=\pm1$.

Consequently every successful multiple of $k$ must supply every prime of $S$ in its quotient by $k$. By induction each forced index divides any successful index. While the procedure continues the indices increase strictly, so they cannot all divide a fixed integer. Conversely a stopping index is successful by definition. Each selected prime is permanently raised above exponent one and is never selected again. This proves squarefreeness. After the first multiplication all subsequent primes in $S$ come from the middle term.

## Deleting one prime and describing the other divisors

Suppose the procedure stops at $K>1$. For each prime $\ell\mid K$, deleting $\ell$ leaves exactly one prime of exponent one at $y_{K/\ell}$, namely $\ell$. There must be a failure by leastness, and multiplying the index by $\ell$ preserves every other failure. If $\ell$ is in the middle at this predecessor then $v_\ell(y_K)=2$. Otherwise it is in an outer term, hence already occurred exactly once in $x^2-1$ by the square identity. Its final outer exponent is odd and at least three. For $\ell\ge5$ the exponent is exactly three: $U_{\ell-1}(\pm1)=\ell$, and $`U_{\ell-1}^{\prime}(1)=(\ell-1)\ell(\ell+1)/3`$ is divisible by $\ell$, as is the derivative at $-1$ by parity. Taylor expansion gives $U_{\ell-1}(y_{K/\ell})\equiv\ell\bmod\ell^2$. The derivative formula follows by differentiating the recurrence $U_{r+1}=2XU_r-U_{r-1}$ at one. In either location $\ell$ is absent from the squarefree part of $y_K$.

At every $j\mid K$ the complete list of primes occurring exactly once is as follows.

- Each outer prime $\ell$ identified by deletion occurs once exactly when $\ell\nmid j$.
- For each middle prime $\ell$ identified by deletion, let $a_\ell$ be its least positive middle index. It occurs once exactly when $a_\ell\mid j$ and $\ell\nmid j$.

Indeed no prime outside $K$ could be cured in passing from $j$ to $K$. For the middle assertion, reduce $z=x+\sqrt{x^2-1}$ in $\mathbb F_{\ell^2}$. A middle prime is coprime to $x^2-1$. The condition $\ell\mid y_j$ says $z^{2j}=-1$, so the order of $z$ is $4a_\ell$ and the possible indices are exactly its odd multiples of $a_\ell$. In particular $a_\ell\mid K/\ell$. The lifting law and $v_\ell(y_K)=2$ give $v_\ell(y_{a_\ell})=1$. The outer assertion follows from $U_{j-1}(\pm1)=j$ and the square identity.

Along the iteration, any middle prime $q$ newly occurring once after a multiplication has $a_q$ dividing the new index but not the preceding one. Otherwise it would already have occurred and its exponent could not drop. Hence some prime $p$ selected in the preceding step divides $a_q$. Frobenius fixes $z$ or exchanges $z$ with its inverse, so $4a_q$ divides $q-1$ or $q+1$. In particular $q\ge4p-1$. This bounds the growth of a chain **as long as a further prime occurs**. It leaves open whether the next set is empty and whether the fundamental index can already be successful.

For example, the first forced indices for $x=4,8$ are 15 and 7. Direct factorization gives $T_{15}(4)=2^2\cdot19\cdot61\cdot199\cdot1381\cdot10861$ and $T_7(8)=2^3\cdot29\cdot197\cdot2857$. All four neighbors of these two centers are powerful. These checks illustrate one iteration each.
