# Smooth blocks with prescribed local carry conditions

**Scope.** A limitation of combining smooth consecutive integers with a finite set of local carry checks for [Erdős problem 727](README.md).

**Proposition.** Fix $`k\geq2`$, $`\epsilon>0`$, a finite set of primes $`S`$, and a prime $`q\notin S`$. There are infinitely many positive integers $`n`$ with the following properties.

- Every prime factor of $`(n+1)\cdots(n+k)`$ is at most $`n^\epsilon`$.
- For every $`p\in S`$, the square of the interval product divides $`\binom{2n}{n}`$ at the prime $`p`$.
- The square of the interval product fails to divide at $`q`$.

The construction uses one polynomial family that gives smoothness for every sufficiently large parameter. A single arithmetic progression of parameters enforces all the conditions at $`S`$. Within that progression the parameters can still force failure at $`q`$.

## A cyclotomic family

Use the coefficient construction of [Balog and Wooley](https://www.math.purdue.edu/~twooley/publ/1998%20consec.pdf), also developed in [Bober, Fretwell, Martin and Wooley](https://arxiv.org/abs/1710.01970). Choose pairwise coprime odd integers $`d_1,\ldots,d_{k-1}`$ with $`\varphi(d_j)/d_j\lt\epsilon`$. To do so, take finite products of disjoint groups of odd primes, using divergence of the sum of reciprocals of the odd primes. Put $`D=\prod_j d_j`$.

There is a positive integer $`C`$ such that $`C/j=a_j^{d_j}`$ with $`a_j`$ a positive integer for each $`1\leq j\leq k-1`$. Indeed, for every prime $`\ell\mid(k-1)!`$, choose $`v_\ell(C)`$ congruent to $`v_\ell(j)`$ modulo $`d_j`$ for each $`j`$ and at least the maximum of these valuations. The congruences are compatible by the Chinese remainder theorem. Take $`v_\ell(C)=0`$ at all other primes.

For positive integers $`t`$ put $`n(t)=Ct^D-1`$. The first shift is $`Ct^D`$. For the remaining shifts,

```math
n(t)+j+1=j\left[(a_jt^{D/d_j})^{d_j}+1\right]
=j\prod_{d\mid d_j}\Phi_{2d}(a_jt^{D/d_j})\qquad(1\leq j\leq k-1).
```

Here $`\Phi_m`$ is the cyclotomic polynomial. The degree in $`t`$ of each factor is at most $`D\varphi(d_j)/d_j\lt D\epsilon`$, since $`d_j`$ is odd and $`\varphi(d)\leq\varphi(d_j)`$ for $`d\mid d_j`$. Also choose the $`d_j`$ large enough that $`D\epsilon>1`$, which is necessary to bound the prime factors of $`t`$ in the first shift. This proves the claimed smoothness for all sufficiently large $`t`$.

## A progression that handles the finite set

For each $`p\in S`$, choose an integer $`b\geq0`$ such that $`s=v_p(C)+Db`$ exceeds every $`v_p(j)`$ for $`1\leq j\leq k-1`$. Within the parameter class $`t=p^b u`$ with $`u`$ a unit at $`p`$, set $`C_0=C/p^{v_p(C)}`$. Then

```math
n(t)=p^s(C_0u^D-1)+(p^s-1).
```

The exponent of the interval product at $`p`$ is $`s+v_p((k-1)!)`$, since $`p^s`$ divides $`n(t)+1`$ to order exactly $`s`$ and every other shift has valuation $`v_p(j)`$. The lowest $`s`$ digits of $`n(t)`$ are all $`p-1`$ and supply $`s`$ carries. It remains to force $`M=s+2v_p((k-1)!)`$ further carries.

Take an integer $`L>2v_p(D)`$ and let $`r`$ be the least nonnegative residue of $`C_0-1`$ modulo $`p^L`$. We require

```math
C_0u^D-1\equiv r+p^L(p^M-1)\pmod{p^{L+M}}.
```

This puts $`M`$ consecutive digits equal to $`p-1`$ above the first $`L`$ digits of $`C_0u^D-1`$, giving the further carries regardless of intervening digits. To solve the congruence let $`V=1+r+p^L(p^M-1)`$. The polynomial $`C_0u^D-V`$ at $`u=1`$ vanishes modulo $`p^L`$, and the derivative there has valuation $`v_p(D)`$. Hensel's lemma in the form $`v_p(f(1))>2v_p(f'(1))`$ gives a root in the units of $`\mathbf{Z}_p`$. Its residue modulo $`p^{L+M}`$ suffices. Thus one class of $`t`$ modulo $`p^{b+L+M}`$ enforces the obligation at $`p`$.

Combining the classes for $`p\in S`$ gives an arithmetic progression $`t\equiv R\pmod Q`$ with $`R>0`$ and $`Q`$ supported on $`S`$. If $`S`$ is empty, use $`Q=R=1`$.

## Failure within that progression

Since $`q\nmid Q`$, choose arbitrarily large integers $`a`$ for which $`q^a\equiv1\pmod Q`$. The parameters $`t=Rq^a`$ meet every prescribed condition. With $`C_*=CR^D`$ fixed, their values satisfy $`n(t)+1=C_*q^{Da}`$. Consequently $`2v_q(A_k(n(t)))\geq2Da`$, while each place contributes at most one carry and

```math
v_q(B(n(t)))\leq\lfloor\log_q(2n(t))\rfloor
\leq Da+\lfloor\log_q(2C_*)\rfloor.
```

For large $`a`$ the obligation at $`q`$ fails, as asserted.

## Consequence for the proof route

Arbitrarily strong power-scale smoothness and satisfaction of any prescribed finite set of primes are compatible with failure elsewhere. The obstructing prime here has large valuation in one shift. In an unrestricted interval of integers, [the prime-exponent estimate](prime-exponents.md) discards these large valuations on a density basis. For this thin cyclotomic family, that exclusion needs its own argument on the parameter, followed by control of the first-power prime obstructions.
