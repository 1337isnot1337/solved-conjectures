# Periodic sets avoiding $`x+y=kz`$

Let $k$ be a positive integer. For a modulus $m\ge2$ let $r_k(m)$ be the maximum size of a subset of $\mathbb Z/m\mathbb Z$ in which the congruence $`x+y\equiv kz\pmod m`$ has no solution. Variables may repeat. Put

```math
 R_k=\sup_{m\ge2}\frac{r_k(m)}m.
```

We study [Ruzsa's Problem 2.8, p. 390](https://matwbn.icm.edu.pl/ksiazki/aa/aa72/aa7248.pdf#page=6) on attainment for this family. All moduli are allowed. Ruzsa asks about general linear equations.

## Reduction to two residue classes

We identify a set of residues with its periodic inverse image $A\subset\mathbb Z$. For our equation, avoidance of the congruence is equivalent to avoidance in this periodic set. One can add a multiple of the period to $x$ to turn any congruence into an equality. Write $d(X)$ for the proportion occupied by a periodic set in a period, $d=d(A)$, and $`\pi_j X`$ for its image in $`G_j=\mathbb Z/j\mathbb Z`$. We call $A$ free if it avoids the equation.

Fixing any $z\in A$, the sets $A$ and $kz-A$ are disjoint. Thus $d\le1/2$, with equality attainable for odd $k$ by taking the odd integers. For $k=2$ every element gives a solution.

From here on $k=2h\ge4$. Define

```math
 A_i=\{u\in\mathbb Z:i+ku\in A\},\qquad
 \alpha_i=d(A_i)\qquad(0\le i\lt k).
```

Use least nonnegative subscripts modulo $k$. Freeness is equivalent to

```math
 (A_i+A_{-i}+\epsilon_i)\cap A=\varnothing,
 \qquad \epsilon_0=0,\quad \epsilon_i=1\quad(i\ne0).
 \tag{1}
```

Write $B=A_0$ and $C=A_h$. These are the two classes paired with themselves.

**Lemma 1.** Suppose $A$ is free,

```math
 d\gt2/5,\qquad kd\ge h-5/8,
 \qquad\text{and either }kd\gt h-1/2\text{ or }7\nmid k.
 \tag{2}
```

Then $B,C$ are nonempty, both of density at most $1/3$. In each of the other $h-1$ opposite pairs exactly one class is occupied. We may replace $A$ with a free periodic set of at least the same density in which all these $h-1$ occupied classes are full, retaining nonempty $B,C$. If $k\ge6$ and $kd\gt h-1/2$, the replacement strictly increases density whenever one of those classes was incomplete.

*Proof.* Let $t_j=|\pi_j A|$. We have $t_j\ge jd$. Also $t_2=2$, since within either single parity the reflection $x\mapsto kz-x$ would give $d\le1/4$. For any occupied opposite pair (both members nonempty), let $j$ be the least positive period of its sumset in (1). Its image modulo $j$ has trivial stabilizer, so Kneser's addition theorem gives

```math
 |\pi_j A_i|+|\pi_j A_{-i}|\le j+1-t_j.
 \tag{3}
```

Here $j\ge2$ by (1). For $j=2,\ldots,14$ the lower bounds on $t_j$ from above are, in order,

```math
 2,2,2,3,3,3,4,4,5,5,5,6,6.
```

Consequently $`\lfloor(j+1-t_j)/2\rfloor\le j/3`$ and $`j+1-t_j\le3j/4`$. For $j\ge15$ these inequalities follow from $t_j\gt2j/5$. In particular $d(B),d(C)\le1/3$. Each other pair contributes at most one to $kd$, and at most $3/4$ if split between both classes.

Let $D$ be the sum over these other pairs of one minus their contribution. Then

```math
 0\le D=h-1+d(B)+d(C)-kd\le7/24,\qquad
 d(B)+d(C)-D\ge3/8.
 \tag{4}
```

Both $B,C$ must be occupied. No other pair can be empty, at most one can be split, and if $kd\gt h-1/2$ then $D\lt1/6$ rules out a split.

If there is a split, necessarily $7\nmid k$ and $k\ge6$ (for $k=4$ we have $4d\gt3/2$). By (3) its period satisfies $`t_j-1\le7j/24`$. The only possibilities are $j=4$ with $t_4\le2$ or $j=7$ with $t_7\le3$. Indeed $t_j\gt 2j/5$ already gives $j\le9$. Every other non-self pair has one class of relative density at least $23/24$. Such a class projects onto all residues modulo 7. If $4\mid k$, the images of the occupied classes together with their negatives cover $G_4$, so they must include both 0 and 2 and at least one odd residue. If $4\nmid k$, a class of relative density at least $23/24$ covers both residues of its parity modulo 4, while $0,h$ supply both parities. Each possibility contradicts the bound on $t_j$.

It remains to fill incomplete classes. Fix an occupied $i\ne0,h$ with missing fraction $`\delta=1-\alpha_i\gt0`$. In $S=B$ and $S=C$, with shifts $\epsilon=0,1$ respectively, consider the unordered residue pairs $`u+v+\epsilon=i`$ in $G_k$, including diagonals. There are $k+1$ pairs in total, since exactly one of the two involutions has two fixed points and the other has none.

If both positions in a pair are occupied in $S$, each has relative density at most $\delta$ within its residue modulo $k$. Indeed, fixing an element of one position, its shifted sum with the other must miss all elements of $A$ in class $i$, by (1). Delete one position of each such pair, at cost at most $\delta/k$ per pair in $d(B)+d(C)$. By (4), $`\max(d(B),d(C))\gt D\ge\delta`$, so some position of density greater than $\delta$ has an empty partner. The total cost is at most $\delta$. In the strict case of the lemma, more than two positions have density greater than $\delta$, since their number is at least

```math
 k\frac{d(B)+d(C)-2\delta}{1-\delta}
 \gt k\frac{1/2-\delta}{1-\delta}\gt 2
```

by $`\delta\le D\lt1/6`$. Their pairs are distinct and need no deletion.

Take the union of the prescribed deletions for all incomplete classes and then fill those classes. No new opposite pair appears. The retained portions of $B,C$ cannot create a sum in a newly filled class. This proves (1) and the claimed density comparison. The new $B,C$ remain nonempty by (4) and the upper bound $1/3$. $\square$

## The sumset of the occupied positions

After applying Lemma 1, let $U\subset G_k$ consist of the $h-1$ occupied non-self classes. Then

```math
 V=G_k\setminus U=\{0,h\}\cup(-U),
 \qquad V\cap(-V)=\{0,h\}.
```

**Lemma 2.** For $S=B,C$ with shift $\epsilon=0,1$ respectively, put $P=\pi_k S$. If $d(S)\gt1/4$, one of the following holds.

1. There is a divisor $j$ of $k$, $`j\equiv3\pmod4`$, with $`|\pi_j S|\le(j+1)/4`$.
2. We have $`h\equiv1\pmod4`$, $U$ is the full inverse image of a choice of one element of each nonzero opposite pair in $G_h$, and $`|\pi_h S|\le(h+3)/4`$.

*Proof.* Write $`Q=P+P+\epsilon\subset V`$. A pair of positions summing with shift to 0 or $h$ has relative densities adding to at most 1, counting a diagonal position twice. To see this, fix any element in the corresponding class of $A$, which is occupied, and use (1) and reflection. Thus a distinct pair loses at least one unit of relative density, and a diagonal at least half a unit.

Let $j$ be the index of the stabilizer of $Q$ in $G_k$, and $L=k/j$. The quotient sumset $\pi_j Q$ has at least $`2|\pi_j S|-1`$ elements by Kneser's theorem.

* If $L=1$, then $`2|P|-1\le h+1`$. For odd $h$, exceeding $k/4$ requires $|P|=(h+1)/2$, so $Q$ hits at least one of $0,h$ and loses at least half a unit. For even $h$, it requires $|P|=h/2+1$, so $Q$ hits both and loses at least one unit. Indeed either there is a distinct pair, or there are two different diagonals. Both contradict $d(S)\gt1/4$.
* If $L\ge3$, no self-opposite coset can lie in $Q$, since it would be contained in $V\cap(-V)$. Two opposite cosets are likewise impossible. Hence $`2|\pi_j S|-1\le\lfloor(j-1)/2\rfloor`$, so $`|\pi_j S|\le\lfloor(j+1)/4\rfloor`$, giving case 1.
* If $L=2$, then $j=h$. The only permissible self-opposite coset is $`\{0,h\}`$. Thus $`2|\pi_h S|-1\le\lceil h/2\rceil`$. If $h$ is odd this gives $`|\pi_h S|\le\lfloor(h+3)/4\rfloor`$. For $`h\equiv3\pmod4`$ this is case 1. For $`h\equiv1\pmod4`$ we need $`|\pi_h S|=(h+3)/4`$, forcing $Q=V$ and giving case 2. If $h$ is even, the only possible excess has $`h\equiv2\pmod4`$ and $`|\pi_h S|=(h+2)/4`$. The quotient sumset then hits 0. We need both lifts of every occupied position, since omitting one gives $`|P|\le h/2`$. A distinct pair giving 0 downstairs costs at least one unit upstairs. A diagonal gives two diagonals upstairs, also costing at least one unit. This again gives $`kd(S)\le h/2`$. $\square$

## The sharp value for a density-one family

**Theorem 3.** Suppose $k$ is even and has a prime factor congruent to $3$ modulo $4$. Let $p$ be the smallest such prime factor. Then

```math
 R_k=\frac12-\frac{p-1}{2kp}.
 \tag{5}
```

The value is attained modulo $kp$. Every extremal periodic set has $kp$ as a period.

*Proof.* In $G_p$ take $`T=\{0,\ldots,(p-1)/2\}`$. In each non-self pair of residues modulo $k$, choose one whose image lies in $T$ and fill that class. This is possible since $T\cup(-T)=G_p$. For $S=B,C$ with respective shifts $\epsilon=0,1$, take all integers in a block of $(p+1)/4$ consecutive residues modulo $p$, starting at $x$ with

```math
 2x+\epsilon=(p+1)/2\pmod p.
```

Both $0,h$ vanish modulo $p$, so $`\pi_p A\subset T`$. The shifted self-sums have residues from $(p+1)/2$ through $p-1$. This verifies (1), and $`kd=h-1+2(p+1)/(4p)`$.

Conversely a competitor with at least this density satisfies (2), since $k\ge6$. Apply Lemma 1. For each of $B,C$, Lemma 2 gives an upper bound of $`(p+1)/(4p)`$. Indeed in case 1 any $j$ congruent to 3 modulo 4 has such a prime factor, so $j\ge p$. In case 2 we have $h\ge3p$, since $p\mid h$ and $h/p$ is congruent to 3 modulo 4. In fact $h\gt3p$ unless $p=3$ and $h=9$. Even in that exceptional equality case, attaining $(h+3)/(4h)$ would require full fibers over $\pi_h S$, impossible since $Q=V$ in the proof of Lemma 2 hits both self classes.

Thus the construction is optimal. By strictness in Lemma 1, an optimizer already has full non-self classes. Equality for each of $B,C$ requires case 1 with $j=p$ and all the corresponding fibers full. This gives period $kp$. $\square$

Combining (5) with odd $k$ gives an exact value for a set of positive integers $k$ of natural density one. For completeness, $`\sum_{p\equiv3\bmod4}1/p`$ diverges. Subtract the logarithms of the Euler products of the Dirichlet beta function and the Riemann zeta function, in the order $`\log\zeta(s)-\log\beta(s)`$ for real $s\gt1$. This difference is $`2\sum_{p\equiv3\bmod4}p^{-s}+O(1)`$ as $s$ decreases to 1, and tends to infinity by the alternating series for $\beta(s)$ and the pole of $\zeta(s)$. Avoiding any finite list of these primes has density the product of $1-1/p$ over the list. These products tend to zero.

**Corollary 4.** We have $R_4=2/5$.

*Proof.* The residues $2,3$ modulo 5 work. A competitor of larger density satisfies (2). Lemmas 1 and 2 would give $4d\le1+1/4+1/4$, a contradiction. $\square$
