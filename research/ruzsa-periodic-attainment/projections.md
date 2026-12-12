# Projection bounds for Theorem 6

Continue from [the reduction and table](multiples-of-four.md). In particular $`P=R\cup\{a,b\}`$, the $u-1$ positions of $R$ are full in $B$, and $C$ is the full inverse image of $E$ of size $u$. Suppose $S\gt\tau$. We write

```math
 \eta=
 \begin{cases}
 1/(8q)&\text{in case 1},
 \\ 0&\text{in case 2},
 \\ 1/(2k)&\text{in case 3}.
 \end{cases}
```

All divisors of $k$ are odd and 1 modulo 4, twice such a number, or divisible by 4.

## 3. Two restrictions on periods

**Lemma 7.** If $j\mid k$ is twice an odd number and $`|\pi_j P|=(j+2)/4`$, then $j=2u$, $u$ is odd and $P$ is a full inverse image modulo $2u$. In particular $a,b$ are opposite.

*Proof.* Put $L=k/j$, an even number. In the occupied classes modulo $j$ there are just $L/2-1$ missing positions of $P$. Thus any two occupied classes sum to a full class, even on the diagonal. In particular $P+P$ contains the full class of a self-opposite element, because it contains $2a$. This class is contained in $V\cap(-V)$ by (14), forcing $L=2$. There are no missing positions. $\square$

**Lemma 8.** If $E+E+1$ has a nontrivial stabilizer in $G_k$, its index is $2u$, $u$ is even and $a,b$ are opposite.

*Proof.* Let $j$ be the index, $L=k/j$. Equality in the skew size bound of [Section 1](multiples-of-four.md) forces $j=4v$, $`|\pi_j E|=v`$ and all lifts of these positions to be occupied. In the quotient $`\pi_j(E+E+1)`$ is skew of size $2v-1$, by Kneser's theorem and the skew condition. Thus $N=\pi_j P$ has $N+N$ disjoint from its negative except possibly at $0,2v$. Indeed $P+P$ cannot meet $-(E+E+1)$, which is full on the opposite non-self classes in this quotient.

Since $|P|=u+1$, we have $|N|\ge v+1$. In fact $|N|=v+1$ and $N+N$ contains both $0,2v$. If aperiodic this follows from $`2|N|-1\le|N+N|\le2v+1`$. If the stabilizer has order greater than two, the image of $N+N$ modulo it is skew, impossible by the same skew size bound. For order two, the quotient of order $2v$ admits at most $v$ sum residues, since only the self-opposite coset over 0 is allowed. Hence $`2\lceil|N|/2\rceil-1\le v`$. This forces $|N|=v+1$, $v$ odd, and the quotient sumset contains 0, proving the assertion.

As in (14), at most two members of $N$ lie in $`\{0,v,2v,3v\}`$, and there must be two since both self-opposite sums occur. Above these two positions $P$ must have at least $L+1$ elements. One of the two positions therefore has more than $L/2$ lifts. Its self-sum fills an entire self-opposite coset, forcing $L=2$. If $a,b$ were adjacent the two positions would be $0,2v$, whose four lifts are exactly $F$. Only two are occupied, a contradiction. $\square$

## 4. Sums missing $B$

Suppose $T$ is $X$ or $Y$ and $T+T+l$ misses $B$, with integer shift $l$. Let $j$ be the index of the stabilizer of its image modulo $k$, and $L=k/j$. We have $j\gt1$ since $R$ is nonempty. Put $`t=|\pi_j P|`$ and $`r=|\pi_j R|`$. Then

```math
 2|\pi_j T|\le j+1-r,\qquad
 2d(T)\le \frac{j+1-t}{j}.
 \tag{16}
```

For the first inequality apply Kneser's theorem, noting that the sumset modulo $k$ is full above its image modulo $j$ and cannot meet $R$. To prove the second, let $b'$ count positions of $\pi_j P$ hit by the sumset modulo $j$. Only the images of $a,b$ can be hit. Thus $`2|\pi_j T|\le j+1-t+b'`$. A hit requires a loss of at least $1/2$ in the sum of relative densities of $T$ in its occupied classes modulo $j$, by reflection in a fixed element of $B$ in that class. If two different positions are hit, there is a loss of at least one, since a distinct pair costs one and two diagonals must use different positions. This gives (16).

We claim

```math
 d(T)\le 3/8+\eta.
 \tag{17}
```

* If $4\mid j$, then $t\ge j/4+1$ and (16) suffices.
* If $j$ is twice an odd number, an excess over $3/8$ requires $`t=(j+2)/4`$. By Lemma 7 this requires $L=2$ and odd $u$. The possible excess is at most $1/(2k)$, which is at most $1/(8q)$ in case 1.
* If $j$ is odd, $`t\ge(j+3)/4`$, so the possible excess is $1/(8j)$. If $`j\equiv5\pmod8`$, some prime factor is 5 modulo 8 and $j\ge q$. For $`j\equiv1\pmod8`$ and $L\gt4$ we have $`r\ge\lceil j/4-1/L\rceil=(j+3)/4`$. Rounding the first inequality in (16) gives $`|\pi_j T|\le3(j-1)/8`$. The same holds at $L=4$ unless $R$ is full above $(u-1)/4$ positions modulo $u=j$. In this exception the bound $1/(8j)=1/(2k)$ suffices.

The same proof of (16) works if $R$ is full modulo a divisor $m$ of $k$ and we take the sumset first modulo $m$, defining $j$ by the stabilizer there. In this use $\pi_j P$ still records both exceptional positions, and reflection still uses actual elements of $B$.

## 5. Sums missing $C$

Suppose $T+T+l$ misses $C$. If $j$ is the index of the stabilizer of the sumset modulo $k$, $L=k/j$, then

```math
 |\pi_k T|/k\le |\pi_j T|/j
 \le \frac1j\left\lfloor\frac{j+1-|\pi_j E|}{2}\right\rfloor.
 \tag{18}
```

This follows since $C$ is full above $E$. We claim that if $a,b$ are adjacent **or** $u$ is odd, the right side is at most $3/8+\eta$.

For odd $j$ use $`|\pi_j E|\ge(j+3)/4`$ and the same rounding and prime-factor argument as in (17). For $4\mid j$, excess over $3/8$ requires $`j\equiv4\pmod8`$ and $`|\pi_j E|=j/4`$. Thus $E$ is full over its image. Lemma 8 forces $j=k$ under our hypotheses, giving $u$ odd and excess at most $1/(2k)$.

It remains to treat $j$ twice an odd number. Excess requires $`|\pi_j E|=(j+2)/4`$. Now $L$ is even. The occupied classes are missing $L/2$ positions in total. Thus all sums of two occupied classes are full, except possibly a diagonal from one class containing just $L/2$ elements. The projection of $E+E+1$ modulo $j$ cannot be skew by the size bound in Section 1. Since the set upstairs is skew, the projection must have a self-opposite element arising from that exceptional diagonal. Its corresponding sumset in the kernel of order $L$ has at most $L/2$ elements by skewness. It also has at least $L/2$, by translation. Equality forces the exceptional class to be a coset of the subgroup of order $L/2$, because all its translates by its own elements coincide. Thus $E$ is periodic modulo $2j$. Lemma 8 now gives $2j=k$ under our hypotheses. Again $u$ is odd and the possible excess is at most $1/(2k)$.

In particular in case 3, whenever $`|\pi_k T|/k\gt3/8`$, the index in (18) is $k$ or $2u$ and $`|\pi_k T|\le(3u+1)/2`$.

## 6. Mixed sums missing $B$

The first two rows of the table now give $S\le3/4+2\eta$, proving the required upper bound for these rows in cases 1 and 2.

In the last row, $X+Y+1$ misses $B$. We first round $X,Y$ to full positions modulo $k$. On $\pi_k X,\pi_k Y$ form the bipartite graph of pairs with shifted sum in $P$. On every edge the two relative densities add to at most 1 by reflection. Thus the sum of their deficits from 1, over all vertices, is at least the maximum matching size. By the bipartite matching theorem we can delete a vertex cover of at most that cost. Equivalently, choose a uniform threshold $t$ in $(0,1)$ and keep the positions of relative density exceeding $t$ on the first side and $1-t$ on the other. This retains no edge and has expected total size $kS$.

Neither side can have more than $3u$ positions before rounding. Indeed it must avoid a translate of $-R$ for every element of the other side. A side with $3u+1$ positions would therefore force the other side into one coset of the stabilizer of $R$. That stabilizer has order dividing $`\gcd(4u,u-1)\le u`$ for $u\ge2$, whereas both $X,Y$ have density greater than $1/4$. Hence for a choice retaining at least $kS\gt3u$ positions in total, both sides survive. Fill the retained positions. This preserves the restrictions involving $C$, since $C$ was full modulo $k$, and now the mixed sum misses all of $P$ modulo $k$. We use $X,Y,S$ for the resulting sets and sum of densities.

For the index $j$ of the stabilizer of $`\pi_k(X+Y+1)`$, Kneser's theorem gives

```math
 S\le \frac{|\pi_j X|+|\pi_j Y|}{j}
 \le \frac{j+1-|\pi_j P|}{j}.
 \tag{19}
```

The case $4\mid j$ is impossible. For twice an odd number, Lemma 7 forces $j=2u$ and $u$ odd, with $S\le3/4+1/k$. This suffices in case 1. In case 3 both $X,Y$ are full modulo $2u$ because their total number of missing positions over the quotient is strictly less than one by (19).

For odd $j$, since $`|\pi_j P|\ge(j+3)/4`$, (19) shows that the total deficit in relative densities above the two projections is less than $1/4$. Each occupied position is therefore more than half full. Each self-sum modulo $k$ fills every class it meets modulo $j$, so both shifted self-sums modulo $j$ must miss $\pi_j E$. Apply (18) in this quotient, using the stabilizer indices dividing $j$ and the odd-index argument after (18). This gives $S\le3/4+1/(4q)$ in case 1, $S\le3/4$ otherwise, as required.

This proves cases 1 and 2. In case 3 we have reduced the last row to full sets modulo $2u$, and in the first two rows we have

```math
 k d(X),\ k d(Y)\le (3u+1)/2,\qquad
 k d(X),\ k d(Y)\gt(3u-1)/2+z_*,
 \tag{20}
```

using $S\gt\tau$ and the individual upper bounds. The [last digit argument](last-digit.md) will exclude all three rows.
