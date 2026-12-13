# A sharp formula for twice an odd coefficient

Use the [notation and reductions](proof.md) for $`x+y=kz`$. Theorem 3 there deals with a coefficient divisible by a prime congruent to 3 modulo 4. We handle all remaining $`k=2h`$ with $h$ odd. Write $mX$ with a centered dot, $`m\cdot X`$, for dilation, and $X+X$ for the sum of two independent elements.

**Theorem 5.** Suppose $h\gt1$ and every prime factor of $h$ is congruent to 1 modulo 4. Define

```math
 r=\min_{p\mid h} v_2(p-1),\qquad
 q=\min\{p:p\mid h,\ v_2(p-1)=r\},
```

where the minima run over primes. Put $`f_0=1/2`$, $`f_i=(1-f_{i-1})/2`$, and $`a_i(n)=f_i(n-1)`$. Define

```math
 \lambda_r=\frac{q-a_{r-1}(q)}{2q},
 \qquad
 \lambda_i=\frac{a_i(h)+\lambda_{i+1}}{h}
 \quad (i=r-1,\ldots,0).
 \tag{6}
```

Then $`R_{2h}=\lambda_0`$, attained modulo $`h^r q`$.

For example, $R_{10}=57/125$ and $R_{50}=1532/3125$. For $h=25$, using the smallest valuation among the primes matters. The valuation of $h-1$ is 3, whereas $r=2$.

## Construction

Each $f_i$ has odd numerator and denominator $2^{i+1}$ in lowest terms. Every divisor of $h$ is 1 modulo $2^r$. Thus $a_i(n)$ is integral for $n\mid h$ and $0\le i\lt r$, and $a_{r-1}(q)$ is odd. We have

```math
 2a_i(n)+a_{i-1}(n)=n-1,\qquad
 a_i(uv)=v a_i(u)+a_i(v).
 \tag{7}
```

Let $L=h/q$ and $w_i=(-2)^i$. For $0\le i\lt r$ let $U_i\subset G_h$ consist of $w_i$ times the union of

* all classes reducing modulo $q$ to $`1,\ldots,a_i(q)`$, and
* $`q,2q,\ldots,a_i(L)q`$.

An interval with upper endpoint 0 is empty. Each $U_i$ has size $a_i(h)$, and $U_0$ chooses one member of each nonzero opposite pair in $G_h$.

Set $`m=(q-a_{r-1}(q))/2`$. Let $D_r$ consist of the integers with residues

```math
 w_r\cdot\{1/2,\,1/2+1,\,\ldots,\,1/2+(m-1)\}
 \pmod q
```

where $1/2$ is computed modulo $q$. Recursively let $D_i$ consist of all integers reducing into $U_i$ modulo $h$, together with $`h\cdot D_{i+1}`$. Then $D_i$ has density $\lambda_i$ and $D_0$ has period $h^r q$.

We claim $`(D_i+D_i)\cap(2\cdot D_{i-1})=\varnothing`$ for $i=r,\ldots,1$. At $i=r$, divide residues by $w_r$ modulo $q$. The sumset gives $1$ through $2m-1$, while the other side gives residues in $`\{0,-1,\ldots,-a_{r-1}(q)\}`$. At earlier steps divide by $w_i$ and consider the first digit modulo $q$. A positive contribution gives a sum between $1$ and $`2a_i(q)=q-1-a_{i-1}(q)`$, again impossible. If both contributions vanish, divide the multiples of $q$ by $q$ and use the same argument modulo $L$. Thus all three integers would be divisible by $h$. Dividing by $h$ contradicts the claim for $i+1$. Finally a sum in $D_0+D_0$ divisible by $h$ must use two multiples of $h$. The claim at $i=1$ proves freeness of $D_0$.

## The strict threshold

Use the comparison sequence

```math
 b_0=\frac{h}{2h+1},\qquad b_i=\frac{1-b_{i-1}}2.
```

It satisfies

```math
 b_i=f_i+\frac{(-1)^{i+1}}{2^{i+1}(2h+1)},\qquad
 h b_i=a_i(h)+b_{i+1}.
 \tag{8}
```

In particular $b_i\gt 1/4$ for all $i$. The function $`(n-a_{r-1}(n))/(2n)`$ is decreasing in positive $n$, so

```math
 \lambda_r\ge\frac{h-a_{r-1}(h)}{2h}
 = b_r+\frac{b_r}{2h}\gt b_r.
 \tag{9}
```

By (6) and (8), $`\lambda_i\gt b_i`$ all the way back to $i=0$.

Assume that a free set of density greater than $\lambda_0$ exists. It satisfies (2) of [Lemma 1](proof.md), since $`2h b_0=h-h/(2h+1)`$. Fill the non-self classes by that lemma. Then

```math
 \sigma=\frac{d(B)+d(C)}2\gt\lambda_1\gt b_1,
 \qquad d=\frac{a_0(h)+\sigma}h.
```

Choose $S$ of larger density from $B,C$ and write $\alpha=d(S)$, with $\gamma$ the other density and $\epsilon$ the corresponding shift for $S$. By Lemma 2, the non-self classes are full above a set $W_0$ of $a_0(h)$ nonzero residues modulo $h$. The remaining part of $A$ is $`h\cdot D`$ with

```math
 D=(2\cdot B)\cup (2\cdot C+1).
```

Let $J$ be the least positive period of $S+S$. Write $E=\pi_J S$ and $T=\pi_J A$. The estimate (3) and $`2\alpha+d\gt 2b_1+b_0=1`$ force

```math
 2|E|+|T|=J+1,\qquad
 (E+E+\epsilon)\ \sqcup\ T=G_J .
 \tag{10}
```

Indeed the sumset has size at least $2|E|-1$ and the two displayed sets are disjoint. Its stabilizer is trivial.

## When may a period omit a factor of $h$?

We record a counting observation for repeated use. Suppose $1\le i\le r$ and

```math
 2|E|+|T|=J+1,\qquad |E|/J\gt b_i,
```

where $T\subset G_J$ contains the image of all integers in $a_{i-1}(h)$ specified classes modulo $h$. Suppose $J$ is odd if $i\gt1$. If $h\nmid J$, then

```math
 J\mid h,\qquad v_2(J-1)=i,\qquad
 |T|=a_{i-1}(J)+1.
 \tag{11}
```

In particular this case is possible only for $i=r$ and $J\ge q$.

Indeed put $`g=\gcd(J,h)`$, $M=J/g$ and $L=h/g\gt1$. Those classes cover at least $`a_{i-1}(g)+1`$ residues modulo $g$ by (7), since $a_{i-1}(L)\gt0$. Each gives all $M$ positions above it modulo $J$. On the other hand, $`|T|\lt J b_{i-1}+1`$. Together these imply

```math
 M\big(1-f_{i-1}-(b_{i-1}-f_{i-1})g\big)\lt1.
```

For $i=1$ the parenthesis exceeds $1/2$. For $i\ge2$ it exceeds $3/8$ by (8), since $f_{i-1}\le1/2$ and $g\le h$. Thus $M=1$, using oddness in the second case. The two bounds force $|T|=a_{i-1}(g)+1$. As $J=g$ is odd, $|T|$ is even. So $a_{i-1}(g)$ is odd, which gives (11). All divisors of $h$ are 1 modulo $2^r$, and a divisor with valuation exactly $r$ after subtracting one must contain a prime with that property.

## Removing the parity ambiguity

Apply (11) at $i=1$ to (10). Since $r\ge2$, we have $J=hN$. Write $`t=|\pi_N D|`$, so $|T|=a_0(h)N+t$. Thus

```math
 2|E|+t=\frac{h+1}{2}N+1.
 \tag{12}
```

If $N$ were even, $t$ would be odd. The even and odd parts of $D$ project to disjoint parities. Each occupies at least $\gamma N/2$ positions, so $`\gamma\le(t-1)/N`$. Now (12) gives

```math
 (2h+1)\sigma\le 2h\alpha+\gamma
 \le\frac{h+1}2=(2h+1)b_1,
```

a contradiction. Hence $N$ is odd. Then $`\pi_N D`$ contains $`2\cdot\pi_N E+\epsilon`$, of size at least $|E|/h$. By (12) and $`|E|/J\gt b_1`$, we have $`t\lt |E|/h+1`$. Consequently

```math
 \pi_N D=2\cdot\pi_N E+\epsilon.
```

This turns the initial two sets $B,C$ into one finite set $E$ controlling both parts of (10).

## Descent

At stage $i$ we have an odd integer $J$, a subset $E$ of $G_J$ with $`|E|/J\gt\lambda_i`$, an integer $e$ and a set $W\subset G_h$ of $a_{i-1}(h)$ nonzero residues. We have (10) with $e$ in place of $\epsilon$, with $E+E$ having trivial stabilizer. Here $T$ is the image modulo $J$ of

* all integers reducing into $W$ modulo $h$, together with
* $`h\cdot(2\cdot E+e)`$, computed in $G_J$.

The preceding step gives precisely this at $i=1$.

For $i\lt r$ use (11) to write $J=hN$. Put $P=\pi_h E$. The translated sumset $P+P+e$ misses $W$, so has at most $`h-a_{i-1}(h)=2a_i(h)+1`$ elements. We have $`|P|\gt a_i(h)`$ by (6). If the stabilizer of $P+P$ has order $L\gt1$ and index $g=h/L$, (7) implies $`|\pi_g P|\ge a_i(g)+1`$. Kneser's theorem then gives

```math
 |P+P|\ge L(2a_i(g)+1)
 =2a_i(h)+1+(L-1)(1-2f_i)\gt2a_i(h)+1.
```

Hence the stabilizer is trivial, $|P|=a_i(h)+1$, and $P+P+e=G_h\setminus W$.

The residue 0 has a unique representation $x+x+e$ in this last sumset. In fact any representation using distinct residues of $P$ would cost at least $N$ positions in $E$ by reflection in a fixed element of $T$ over 0. This would leave at most $a_i(h)N$ elements. Two diagonals are impossible since $h$ is odd.

Take $0\le x\lt h$ and put

```math
 F=\{y\in G_N:x+hy\in E\},\quad
 e'=(2x+e)/h,\quad T'=2\cdot\pi_N E+e.
```

Above 0 the partition (10) reads

```math
 (F+F+e')\ \sqcup\ T'=G_N.
```

The sumset $F+F$ has trivial stabilizer, since a period would lift after multiplication by $h$ to a period of $E+E$, whose other residue classes modulo $h$ are full or empty. Thus $`2|F|+|T'|\le N+1`$. On the other hand

```math
 2|E|+a_{i-1}(h)N+|T'|=hN+1,\qquad
 |E|\le a_i(h)N+|F|.
```

By (7) equality holds throughout. This forces every class of $E$ over $`P\setminus\{x\}`$ to be full. It also gives $`|F|/N\gt\lambda_{i+1}`$. Since $J$ is odd, dilation by 2 maps these full classes onto full classes. Thus $T'$ consists of the image modulo $N$ of the classes over $`W'=2\cdot(P\setminus\{x\})+e`$ and of $`h\cdot(2\cdot F+e')`$. This gives the next stage with $N,F,e',W'$.

Finally let $i=r$. If $J=hN$, then $`|T|\ge a_{r-1}(h)N+1`$, so

```math
 \frac{|E|}{J}\le\frac{h-a_{r-1}(h)}{2h}\le\lambda_r.
```

Otherwise (11) gives $J\ge q$ and $`|E|/J=(J-a_{r-1}(J))/(2J)\le\lambda_r`$. Both contradict the stage hypothesis. This proves Theorem 5. $\square$
