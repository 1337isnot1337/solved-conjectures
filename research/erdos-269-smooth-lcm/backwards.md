# A backwards divisibility obstruction for repeated least common multiples

[Target and source check](2026-12-11-screen.md) · [Erdős 269](https://www.erdosproblems.com/269)

This is a sufficient criterion for irrationality. It concerns the original series with multiplicities. It does not assume a denominator bound. The remaining problem is to construct the required blocks at unbounded scales.

## Statements

Let $p_1,\ldots,p_d$ be distinct primes, $b_i=\log p_i$, $B=\prod_i p_i$ and $d\ge2$. Write $S$ for the sum in the [original question](2026-12-11-screen.md). A jump is a positive time $r b_i$ with positive integer $r$. Its label is $i$. Write

```math
C_i(r)=\#\{u\in\mathbb Z_{\ge0}^{d}:u\cdot b\lt r b_i\}.
```

Take $s$ blocks of $m+1$ consecutive jumps with the **same** labels $j_0,j_1,\ldots,j_m$ in this order. In block $a$, jump $\ell$ occurs at $r_{a,\ell}b_{j_\ell}$. Take integer weights $w_a$ and put

```math
M_\ell=\sum_{a=1}^s w_a C_{j_\ell}(r_{a,\ell}),
\quad W=\sum_a |w_a|,
\quad Q=\prod_{\ell=1}^m p_{j_\ell}.
```

Let $X$ be the largest integer part of a jump time divided by $\log 2$, meaning $X=\max_a\lfloor r_{a,m}b_{j_m}/\log 2\rfloor$. Put $K(X)=(X+1)^d+4B(X+2)^{d-1}$.

**Proposition.** Suppose

```math
M_1=\cdots=M_m=0,\qquad p_{j_0}\nmid M_0.
```

Then $S$ cannot be rational with reduced denominator $DE$ if

- $D$ is coprime to $B$ and all prime factors of $E$ divide $B$,
- $E$ divides every running LCM just before the initial jump in each block,
- $D W K(X)\lt Q$.

In particular $S$ is irrational if such blocks and weights exist with the earliest initial time tending to infinity and $Q/(W K(X))$ tending to infinity. The weights, word and number of blocks can all vary.

## Proof

For $t\ge0$ set $L(t)=\prod_i p_i^{\lfloor t/b_i\rfloor}$ and let $N(t)$ count the nonnegative exponent vectors with $u\cdot b\le t$. Consider

```math
U(t)=N(t)+L(t)\sum_{u\cdot b>t}\frac1{L(u\cdot b)}.
```

This choice cancels the jumps at all smooth numbers other than prime powers. The set of times is locally finite and unique factorization makes the times distinct. At a prime power $t=r b_i$ the count increases by one, the LCM is multiplied by $p_i$, and the tail loses the corresponding term. Thus

```math
U(t)=p_i U(t^-)-(p_i-1)C_i(r).
```

Every denominator in the partial sum up to $t$ divides $L(t)$. If $S$ has reduced denominator $DE$, then $DU$ is integral wherever $E$ divides the LCM, including the left limits with the corresponding left LCM.

For the bound let $x=\lfloor t/\log 2\rfloor$. The count is at most $(x+1)^d$. In the shell

```math
t+k\log 2\lt u\cdot b\le t+(k+1)\log 2
```

there are at most $(x+k+2)^{d-1}$ choices for the first $d-1$ exponents and at most one for the last. Each ratio $L(t)/L(u\cdot b)$ is at most $B 2^{-dk}$. As $(x+k+2)/(x+2)\le(3/2)^k$, summing over $k\ge0$ bounds the normalized tail by $4B(x+2)^{d-1}$. This also proves convergence and $0\le U(t)\le K(x)$.

Let $V_\ell$ be the weighted sum of $U$ just after jump $\ell$ in the blocks and $V_{-1}$ the corresponding sum just before jump zero. The common label word gives

```math
V_\ell=p_{j_\ell} V_{\ell-1}-(p_{j_\ell}-1) M_\ell.
```

Hence $V_m=Q V_0$. Now $D V_0$ is integral with absolute value at most $D W K(X)/Q\lt1$, so $V_0=0$. The first jump equation implies

```math
p_{j_0}D V_{-1}=(p_{j_0}-1)D M_0.
```

The left side is divisible by $p_{j_0}$, while the right side is not. For the unbounded version every fixed $E$ eventually divides all initial LCMs, and every fixed $D$ eventually satisfies the strict bound.

## Removing one coordinate

The conditions can be certified without the $d$-dimensional counts. Define

```math
H_i(r)=\#\{(u_j)_{j\ne i}\in\mathbb Z_{\ge0}^{d-1}:
              \sum_{j\ne i}u_j b_j\lt r b_i\}.
```

Then $C_i(r+1)-C_i(r)=H_i(r+1)$ for $r\ge0$. Indeed, vectors counted at $r+1$ with positive $i$-th coordinate correspond bijectively to the old vectors by subtracting one. The strict inequality gives $C_i(0)=0$.

Pair each block $a$ with another block of the same word whose exponents on label $i$ are greater by $v_i\ge1$. The vector $v$ is common to all pairs. Use weights $c_a$ on the later blocks and $-c_a$ on the earlier blocks. For each label present let $k_{a,i}$ be its first exponent in the earlier block and set

```math
F_i(h)=\sum_a c_a H_i(k_{a,i}+h).
```

At occurrence number $z$ of label $i$, numbered from zero, the weighted count $M_\ell$ is exactly

```math
\sum_{h=z+1}^{z+v_i} F_i(h).
```

Consequently it suffices to have $F_{j_0}(1)$ nonzero modulo $p_{j_0}$ and every other $F_i(h)$ used in the displayed sums zero. Here the initial term is the only sum that uses $F_{j_0}(1)$. These are conditions on translated **lower-dimensional** counts, followed by one test modulo a single prime. The proof needs no approximation to $S$ itself.

[Cook's residue criterion](https://wcook04.github.io/practical-formal-verification/maths/papers/erdos269-running-lcm-reasoning-surface--complete.html) follows a single tail through a long interval, testing a growing modulus for each possible denominator. The proposition instead annihilates the future counts across several blocks. The obstruction is at the preceding jump. Finding just one finite example would still exclude only a finite range of denominators.

## Finite check for 2, 3 and 5

[The certificate](verify_blocks.py) pairs 109 blocks, with exponent shifts $(65,41,28)$. The first exponents at the earliest initial jump are $(505,319,218)$. It gives $M_0=-917$ at a jump of 2, followed by 80 exact zeros. The check computes $W=34360$, an upper bound $99390$ for $X$, and $Q=177689300187060633600000000000000000$.

Thus $D\le5260692298187387$ is excluded whenever $E$ divides $2^{504}3^{318}5^{217}$, with the coprimality convention above. This tests the obstruction on the actual repeated series. It does not prove irrationality. I used FLINT lattice reduction to find the signed coefficients. Verification uses only Python integers and rational bounds for logarithms. The two row counts are enclosed by rounding each logarithm outwards and summing the resulting floors by Euclidean reciprocity. Since unique factorization excludes a tie with a product of the other two primes, equality of the bounds certifies the strict count.

Run `python3 -I -O -B verify_blocks.py` in this folder.
