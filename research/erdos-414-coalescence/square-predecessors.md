# Many odd and even squares have a divisor-successor predecessor

**Partial theorem.** Let $h(n)=n+\tau(n)$. For each parity, the number of positive integers $s\le Y$ of that parity for which $h(n)=s^2$ for some $n$ is $\gg Y/\log Y$ for all sufficiently large $Y$. In the even case one may require $`s^2-n\in\{640,1440\}`$, and in the odd case one may require $`s^2-n\in\{1224,3400\}`$.

Li's Proposition 12.3 identifies a necessary condition for the dynamical square gate. Some deficit $j$ must satisfy $\tau(s^2-j)=j$. Using the single deficit 2 would require primes of the form $s^2-2$. We use two possible deficits for each parity so both outcomes of an almost-prime theorem give an exact equation. [Li, §12.1](https://arxiv.org/abs/2606.17926)

## The two scalings

Choose integers $g,u,v,d$ from the table. The last two entries are the divisor counts of fixed integers, calculated from the displayed factorizations.

| Parity of $s$ | $g$ | $u$ | $v$ | $d$ | $\tau(gu^2)$ | $\tau(gv^2)$ |
| --- | --- | --- | --- | --- | --- | --- |
| Even | $2^5 3^3\cdot5\cdot13^4$ | 2 | 3 | 160 | 320 | 360 |
| Odd | $3^9 5^2 11^{16}$ | 3 | 5 | 136 | 612 | 850 |

In both rows $2\tau(gu^2)=du^2$ and $4\tau(gv^2)=dv^2$. Suppose $Q=(x^2-d)/g$ is positive, coprime to $guv$, congruent to 3 modulo 4, and has at most two prime factors counted with multiplicity. If $Q$ is prime, then

```math
h(gu^2Q)=gu^2Q+2\tau(gu^2)=u^2x^2.
```

Otherwise $Q$ is a product of two distinct primes, since it exceeds 1 and is not a square. This gives

```math
h(gv^2Q)=gv^2Q+4\tau(gv^2)=v^2x^2.
```

It remains to supply many such $x$, even in the first row and odd in the second.

## Congruences and the sieve

For the even row impose $x\equiv8\pmod {16}$ and $x\equiv0\pmod5$. The 2-part of $x^2-160$ is exactly $2^5$. After division by 32 its residue modulo 4 is 1. The odd factor $g/32$ is 3 modulo 4, so the integral quotient $Q$ is 3 modulo 4. The 5-part of $x^2-160$ is exactly 5. For the two remaining primes 3 and 13 dividing $g$, the residue of 160 is respectively 1 and 4. For each such $p$, write $a$ for its exponent in $g$. A nonzero square root modulo $p$ of $d+g$ lifts to a root modulo $p^{a+1}$ by the simple-root form of Hensel's lemma. Impose this lifted residue on $x$. It makes $Q\equiv1\pmod p$.

For the odd row impose $x$ odd. The residues of 136 modulo 3, 5 and 11 are 1, 1 and 4. Impose the same simple-root lifts of $d+g$ at all three primes. They give an integral $Q$ prime to $g$. Since $g\equiv3\pmod4$ and $x^2-136\equiv1\pmod4$, this $Q$ too is 3 modulo 4. In each row all prime divisors of $uv$ already divide $g$.

The Chinese remainder theorem supplies a positive representative $x_0$ for each row, and we can use $x=x_0+Mt$ with $`M=4g\,\mathrm{rad}(2g)`$, a multiple of all the imposed moduli. Here $\mathrm{rad}$ is the product of the distinct prime divisors. Then

```math
G(t)=\frac{(x_0+Mt)^2-d}{g}
```

has integer coefficients and positive leading coefficient. Both 136 and 160 are nonsquares, so $G$ is irreducible over the rationals. It takes odd values. No prime dividing $M$ divides a value of $G$, by the congruences above. For any other prime, its reduction is a quadratic with nonzero leading coefficient, and that prime is at least 3. It cannot vanish at every residue. This also proves that the coefficients are relatively prime.

Iwaniec's theorem for irreducible primitive quadratics with positive leading coefficient, an odd constant term and no fixed prime divisor gives $\gg T/\log T$ positive integers $t\le T$ with $G(t)$ having at most two prime factors counted with multiplicity. The implied constant may depend on the polynomial. Omitting the bounded initial range takes care of positivity. [Iwaniec, *Inventiones Mathematicae* 47 (1978), pp. 171–188, theorem on p. 172](https://gdz.sub.uni-goettingen.de/download/pdf/PPN356556735_0047/LOG_0016.pdf) · [Kapoor, general quadratic proof](https://arxiv.org/abs/1910.02885)

In each row restrict $t$ so that both $ux$ and $vx$ are at most $Y$. The range has length comparable to $Y$ because all parameters are fixed. Each resulting root $s$ can occur at most twice, once per scaling. In the even row $x$ is even. In the odd row $x,u,v$ are all odd. This proves the stated bound separately for each parity.

**Dynamical consequence and limit.** These are actual incoming edges followed by parity changes at the squares. In the odd case the predecessor $n$ is odd. Consequently $h(2n)=2h(n)=2s^2$, and $h(2s^2)$ is divisible by 4, exhibiting entrances into and exits from the class of twice odd squares. For large $s$ the bounded-deficit predecessor belongs to the preceding square annulus, so the static exit set contains offset zero. The construction does not put the predecessor in the image of a still earlier frontier or on any specified infinite orbit. That is the remaining dynamical requirement.

[Exact coefficient and congruence checks](check_square_predecessors.py)
