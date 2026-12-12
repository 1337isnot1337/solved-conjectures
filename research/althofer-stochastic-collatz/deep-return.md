# A gap between possible exit times leading to fast deep returns

**Partial estimate, without independent review or Lean verification.** This concerns issue [220](https://github.com/1337isnot1337/solved-conjectures/issues/220), [Althöfer's Prize 0](https://althofer.de/collatz-prizes.html) and Doumas–Papanicolaou [Remark 1](https://arxiv.org/pdf/1503.03658). The chain takes the odd part of $3x\pm1$ with independent fair signs. The conjecture is almost-sure absorption at one from every positive odd start. The following estimate does not establish absorption.

For $L\ge 2$ say that a point is deep at level $L$ if it is congruent to either sign of one modulo $2^L$. This includes the absorbing point. Begin at $s+2^{d+2}c$, where $s$ is a sign, $d\ge1$, and $c$ is positive and odd. At depth at least three the two moves keep the sign, multiply the coefficient by three, and reduce the exponent by one or two. Stop at the first time $T$ the total reduction reaches or passes $d$. Thus the exit is

```math
Y_T=s+2^e3^Tc,\qquad e\in\{1,2\}.
```

Condition on either value of $e$. For integers $L\ge16$ and $W\ge0$, call an exit successful if there exists **any** continuation reaching level $L$ while dividing out at most $W$ factors of two in total after exit. A continuation of length zero is allowed. Let $p$ be the largest conditional mass of an exit time.

**Theorem.** The conditional probability of success is at most

```math
(2W+2)(4/L+2p),\qquad p=O(d^{-1/2}).
```

In particular when $L\to\infty$ and $W=o(\min(L,\sqrt d))$, the success probability vanishes uniformly in the initial coefficient. No averaging over starting integers or future sign sequences is used.

**Separation.** The bound is trivial for $W\gt L/8$. Assume $W\le L/8$. If an exit time $T$ succeeds in $t$ moves with successive valuation sums $w_i$ and $w=w_t\le W$, put $w_0=0$ and denote the signs by $a_i$. Multiplying through by the accumulated power of two gives, for a target sign $b$,

```math
2^e3^{T+t}c\equiv D\pmod{2^{L+w}},
\qquad D=2^wb-3^ts-\sum_{i=1}^t 3^{t-i}a_i2^{w_{i-1}}.
```

Since $e\le2$, this integer $D$ cannot vanish. Here $t\le w$ and $w_i$ is the total number of halvings in the first $i$ moves. The geometric sum gives $\lvert D\rvert\le 2^{w+1}3^t$. For two successful times at distance at most $L/4$, write $m_i=T_i+t_i$, labeling the two witnesses so that $m_2\ge m_1$. Eliminating $c$ gives

```math
3^{m_2-m_1}D_1\equiv D_2\pmod{2^L}.
```

The absolute difference is at most $2^{W+2}3^{W+L/4}$ since $t_i\le W$. This is strictly below $2^L$ for $L\ge16$, using $\log_2 3\lt 8/5$. Thus the congruence is an equality. Taking three-adic valuations, both witnesses have a common value $u=m_i-v_3(D_i)$. The size bound yields

```math
T_i-(W+1)/\log_2 3\le u\le T_i+W.
```

Consequently $\lvert T_1-T_2\rvert\le2W+1$. The witnesses may use entirely different continuations.

**Probability.** The unnormalized masses at $T=j$ for $e=2$ and $e=1$ respectively are

```math
A_d(j)=2^{-j}\binom j{d-j},\qquad
B_d(j)=2^{-j}\binom{j-1}{d-j}.
```

The latter requires the last increment to be two. Both are unimodal by the consecutive ratio for $A_d$, namely $(j+1)(d-j)/(2(2j-d+1)(2j-d+2))$, and the identity $B_d(j)=A_{d-1}(j-1)/2$. The first exit type has probability $2/3+(-1/2)^d/3$ by the two-term renewal recursion, so both types have probability at least $1/4$. Since $j\ge d/2$, the maximal binomial mass bound gives $p=O(d^{-1/2})$.

Partition the integers into blocks of $M=\lfloor L/4\rfloor+1$ consecutive points. Each block has at most $2W+2$ successful times by separation. Each block maximum of the conditional mass function is at most its block average plus its total variation inside the block. The sum of these maxima is therefore at most $1/M+2p$ by unimodality, proving the theorem.

The estimate controls fast deep returns with an explicit halving budget. It allows returns after order $\sqrt d$ halvings even when the original excursion takes order $d$ moves. It provides no linear lower bound on the frequency of the contracting residue classes.
