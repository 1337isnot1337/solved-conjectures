# An increasing family with exactly one exceptional prime

For squarefree $n$ define its integer residual and normalized deficit by

```math
 A(n)=n-\sum_{p\mid n} n/p,\qquad
 \delta(n)=A(n)/n=1-\sum_{p\mid n}1/p .
```

The full Erdős problem asks for infinitely many $n>1$ with $A(n)=1$. The construction below achieves a power saving on the normalized deficit while satisfying the equation modulo every prime factor of $n$ except its greatest one. It permits arbitrarily many prime factors. A stronger version also enforces any prescribed external modulus at each stage.

**Theorem.** Start with any squarefree $D_0\ge2$ having positive deficit. For every $0<\eta<19/248$ there exists an infinite strictly increasing divisibility chain of squarefree multiples $N_j$ of $D_0$ such that

```math
 0<\delta(N_j)\lt N_j^{-\eta},
 \qquad
 \gcd\bigl(N_j,A(N_j)-1\bigr)=N_j/P^+(N_j).
```

Here $P^+(n)$ denotes the largest prime divisor. The only defective prime tends to infinity. The union of all the prime supports gives a convergent sum of distinct prime reciprocals equal to one.

If $D_0$ is even, then for **any** sequence of prescribed positive integers $M_j$ we can additionally force $A(N_j)\equiv1\pmod{M_j}$ throughout the chain, with any $0<\eta<95/1829$. In particular the residuals can tend to 1 in every fixed modulus while their size tends to infinity as ordinary integers. These are unconditional approximations to the full equation.

## Getting a small deficit before imposing congruences

For squarefree $D$ and a fresh prime $v$ there is an exact update $A(Dv)=vA(D)-D$. Also $A(D)$ is coprime to $D$ since it reduces to $-D/p$ at every $p\mid D$.

From any fixed starting prefix with positive deficit, first reach a prefix whose reciprocal deficit $x=1/\delta(D)$ exceeds every prime already used. If needed, inspect the consecutive primes above the largest current one, appending them until the first one whose addition would exhaust or overshoot the deficit. Such a prime exists by divergence of the tail of the prime reciprocal series. Leave it unused. At this point the reciprocal deficit is at least that prime.

Now append the least prime strictly greater than $x$. The new deficit is positive and its reciprocal is $xv/(v-x)$. For $x>1$, Bertrand's postulate (or its integer version with the floor) gives $v\le2x$, so the new reciprocal deficit is at least $v$. These steps can continue with distinct, increasing primes and $x$ becomes arbitrarily large. Baker, Harman and Pintz's prime-interval theorem yields $v=x+O(x^{\theta})$ with $\theta=21/40$, also when $x$ is itself prime, by applying the interval theorem just to its right. [Baker–Harman–Pintz](https://doi.org/10.1112/plms/83.3.532)

Write $t=\log x$. At each sufficiently late step,

```math
 t_{\rm new}\ge(2-\theta)t-O(1),\qquad \log v=t+o(1).
```

Consequently, along this sequence of prefixes with product $D$,

```math
 \log D\le\left(\frac1{1-\theta}+o(1)\right)t .
```

Indeed, sum $t_{\rm new}-t\ge(1-\theta)t-O(1)$ over the steps. Their number is $O(\log t)$ by the geometric growth of $t$ after a fixed initial segment. This estimate remains valid after any fixed starting prefix, with the asymptotic threshold allowed to depend on it.

## One last prime repairs every earlier prime

At a late prefix $D$, prescribe $q\equiv A(D)^{-1}\pmod D$. This is a unit class. It can be refined to a reduced class modulo $8D$ with least positive representative between $2D$ and $6D$: take an odd representative in that interval among the shifts by $D$. For even $D$ they are all odd, and for odd $D$ they alternate. Xylouris's admissible Linnik exponent $L=26/5$ gives a prime $2D<q\ll D^L$ in the refined class. [Xylouris](https://arxiv.org/abs/0906.2749)

For $N=Dq$, its residual $A(N)=qA(D)-D$ is one modulo $D$ and exceeds $D$. At $q$ we have $A(N)-1\equiv-D-1\not\equiv0\pmod q$ because $q>2D$. Thus the stated gcd equals $D$ exactly. Since $A(D)\ge1$ and $q>2D$, appending $q$ preserves positivity and only decreases the deficit. We have

```math
 \log N\le(1+L)\log D+O(1),\qquad
 \delta(N)\lt e^{-t}.
```

The desired estimate follows for any $\eta<(1-\theta)/(1+L)=19/248$. Repeat the construction starting from the whole $N$ just obtained. At each repetition an arbitrarily late prefix is available, so the same exponent works indefinitely. Since the deficits tend to zero, the increasing supports have reciprocal sum tending to one.

## Enforcing an arbitrary extra modulus

Let the current starting product be even and fix the desired modulus $M$ for this stage. In the greedy construction we may stop arbitrarily late at a prefix $D$ with either $3\mid D$ or $A(D)\not\equiv1\pmod3$. Indeed, when $A(D)=1\pmod3$ and $D=2\pmod3$, the next update cannot keep the residual equal to one, since that would require $v=0\pmod3$. When $D=1\pmod3$, keeping residual one requires $v=2\pmod3$, bringing the product to the preceding case. All these primes may be taken larger than 3.

Choose a reduced class for one additional prime $u$ so that for every $l\mid M$ both $Du+1$ and $A(D)u-D$ are units modulo $l$. At primes dividing $D$ this is automatic. The prime 2 divides $D$. At 3 outside $D$, take $u=D^{-1}\pmod3$. The second expression is nonzero by the stopping rule and $D^2=1\pmod3$. At every other prime there are at most two forbidden nonzero classes, which cannot exhaust the units. CRT combines the choices. By the prime number theorem in arithmetic progressions for this fixed modulus, for all sufficiently large $x$ there is a prime of this class in $[2x,3x]$. It is larger than all earlier prime factors.

Write $B=Du$ and $a=A(B)$. Then $a$ and $B+1$ are both units modulo $K=\mathop{\mathrm{lcm}}(B,M)$, by our choices and the squarefree prefix identity. Prescribe

```math
 q\equiv (B+1)a^{-1}\pmod K .
```

Apply the same refinement and Linnik bound with $K$ to get $2K<q\ll K^L$. Now $A(Bq)=aq-B$ is one modulo $K$, and $q$ is again the only defective prime of $Bq$. Both appended primes preserve positive deficit: after $u$ it is at least $1/(2x)$ and at least $1/B$ by integrality, while $q>2B$. The final deficit is at most $1/x$.

The additional prime costs $\log u=t+O(1)$. As the current $M$ and starting prefix are fixed while choosing the greedy stopping point, $\log K\le\log B+\log M$ yields

```math
 \log(Bq)\le (1+L)\left(1+\frac1{1-\theta}+o(1)\right)t .
```

This gives the second exponent. At each successive stage choose the stopping point late enough for that stage's modulus, prefix and the fixed $\eta$. Taking $M_j=j!$ gives convergence of the residuals modulo every fixed integer.

## The remaining scale

After a prefix $D$ with $A(D)>0$, an exact one-prime finish requires the particular quotient $(D+1)/A(D)$ to be a fresh prime. The repair argument can prescribe a unit residue class and get a prime exceeding $2D$. It does not give this quotient. In fact, if $qA(D)-D$ is positive and one modulo $D$, a deficit less than $1/q$ would force the integer residual below $D$, hence equal to one. The constructed residuals all exceed $D$. This is where a new argument is needed for problem 313. [Full problem and prior-art audit](README.md)
