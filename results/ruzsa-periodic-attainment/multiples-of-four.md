# Multiples of four

Continue with the [notation of Lemmas 1 and 2](proof.md). This part proves the remaining case of attainment for $`x+y=kz`$. For a set of integers $S$ write $`S[i]=\{z:i+kz\in S\}`$. A full position $i$ of $S$ means $S[i]=\mathbb Z$. In finite groups, $[a,b]$ denotes the image of the integer interval, and a centered dot denotes dilation.

**Theorem 6.** Let $`k=4u`$, where $u\ge2$ and every odd prime dividing $u$ is 1 modulo 4. Define $\tau$ by the following rule, in order.

1. If a prime $`q\equiv5\pmod8`$ divides $u$, take the smallest such $q$ and put $`\tau=3/4+1/(4q)`$.
2. Otherwise, if $u$ is even, put $`\tau=3/4`$.
3. Otherwise take the smallest prime $`w\equiv9\pmod{16}`$ dividing $u$, with $w=u$ if there is none. Put $`z_*=(5w+3)/(16w)`$ and $`\tau=3/4+z_*/k`$.

Then

```math
 R_k=\frac12-\frac1{2k}-\frac{1-\tau}{k^2}.
 \tag{13}
```

A period $k^4$ suffices in every case.

We give the proof in three parts. Below we reduce to two variable positions and give the constructions. The [projection bounds](projections.md) prove the upper bound in cases 1 and 2 and restrict case 3. The [last digit argument](last-digit.md) finishes case 3.

## 1. The two variable positions

Suppose a free set has density greater than the right side of (13). This implies (2) of Lemma 1, since $k\ge8$, $7\nmid k$ and $\tau\ge3/4$. Apply that lemma. Let $P=\pi_k B$, $E=\pi_k C$ and $`F=\{0,u,2u,3u\}`$. We have

```math
 P+P,\ E+E+1\ \subset V,\qquad
 V\cap(-V)=\{0,2u\}.
 \tag{14}
```

Call a set **skew** if it is disjoint from its negative. If $x+y+e$ is 0 or $2u$, then $2x+e$ and $2y+e$ are negatives. Thus in (14) this can happen only in $P+P$, and then both inputs lie in $F$. In particular $E+E+1$ is skew. Also $`|P\cap F|\le2`$, as three such elements would put both $u$ and $3u$ into $V$.

Here are two useful size bounds. In $G_m$ for $m\mid k$, if $T+T+e$ is skew then $`|T|\le m/4`$. Indeed for a nonempty set, quotient by its sumset stabilizer to a group of order $j$. The image is still skew. By Kneser's theorem

```math
 2|\pi_j T|-1\le\lfloor(j-1)/2\rfloor,\qquad
 |\pi_j T|\le\lfloor(j+1)/4\rfloor\le j/4,
```

since no divisor is 3 modulo 4. If $4\mid m$ and $T+T$ is skew, we even have $`|T|\lt m/4`$. To see this, split $T$ into its even and odd parts and write their elements as $2x$ and $2y+1$ respectively. The two sets of parameters in $G_{m/2}$ have skew double sumsets with shifts 0 and 1 respectively, since their images under doubling in $G_m$ are contained in $T+T$. Each has size at most $m/8$. If $4\nmid m/2$ the inequality is strict by integrality. Otherwise apply induction to the even part.

Now $`R=P\setminus F`$ satisfies that $R+R$ is skew by (14) and the observation about $F$. Thus $|R|\le u-1$ and $|E|\le u$. The positions of $P$ in $F$ have relative density at most $1/2$ by reflection in a fixed element of $B$ or $C$. Since

```math
 k\big(d(B)+d(C)\big)\gt2u-1+\tau,
```

we must have $|R|=u-1$, $|E|=u$, and exactly two positions $a,b$ in $`P\cap F`$. Write

```math
 X=B[a],\qquad Y=B[b],\qquad S=d(X)+d(Y).
```

The following table lists all remaining restrictions from (1), besides (14). Each entry is a sumset that must miss the set named at the top of its column. In the first row let $`e=a/(2u)`$ and $`f=(b-u)/(2u)`$.

| Positions | Must miss $B$ | Must miss $C$ |
| --- | --- | --- |
| $`a\in\{0,2u\},\ b\in\{u,3u\}`$ | $X+X+e$ | $Y+Y+f$ |
| $a=0,\ b=2u$ | $X+X$ and $Y+Y+1$ | $X+Y$ |
| $a=u,\ b=3u$ | $X+Y+1$ | $X+X$ and $Y+Y+1$ |

We call the first row adjacent and the others opposite. These restrictions are sufficient since sums landing outside $`\{0,2u\}`$ already miss $A$ by (14).

**Filling the regular positions.** We can assume all positions in $R$ of $B$ and in $E$ of $C$ are full. In fact their total missing fraction $D$, summing one minus relative density, satisfies $`S-D\gt\tau`$. Thus each of $X,Y$ has density greater than $D$. For a missing fraction $\delta\gt0$ in one position to be filled, delete one side of every occupied residue pair producing that position in the table, using $X,Y$ modulo $k$. Each deleted position has relative density at most $\delta$ by fixing a partner and translating, as in Lemma 1.

For a mixed sum there are $k$ pairs. For one self-sum there are at most $k/2+1$. For two self-sums with consecutive shifts there are $k+1$ altogether, but at least one pair is inactive since a position of density greater than $\delta$ has no partner. The total cost in $S$ is at most $\delta$. Take the union of these deletions and perform all fillings. No new conflict is introduced, since each new element of $B$ or $C$ in a regular position is covered by these deletions, and regular positions produce no sums into 0 or $2u$ in (14). We still have $S\gt\tau$, and both variable positions remain occupied. We may now write

```math
 k^2 d=k(h-1)+2u-1+S,\qquad h=2u.
 \tag{15}
```

## 2. Constructions

In each construction we specify $P,E$ satisfying (14) with $V=P+P$ of size $2u+1$, containing $0,2u$ and one of each other opposite pair. Take all the non-self classes outside $V$ to be full in $A$. Fill the regular positions of $B,C$, and use the first row of the table to specify $X,Y$. Then (15) shows it suffices to attain $S=\tau$.

**Case 1.** Write $u=qv$, $g=(q-1)/4$ and $c=(q-1)/2$. For $P$ take all lifts of $[1,g]$ modulo $q$ together with $`q\cdot[0,v]`$. For $E$ take all lifts of $c+[1,g]$ together with $`c+q\cdot[0,v-1]`$. The nonzero residues of $P+P$ modulo $q$ are $[1,2g]$, all full. Above 0 it is $`q\cdot[0,2v]`$. The same holds for $E+E+1$ with $`q\cdot[1,2v-1]`$ above 0. This verifies (14). We have $a=0$, $b=u$, $e=f=0$. Take $X,Y$ to be full lifts modulo $q$ of intervals of length $(3q+1)/8$ starting at residues $x,y$ satisfying

```math
 2x=g+1,\qquad 2y=c+g+1\pmod q.
```

Their double sumsets are the complements of $\pi_q P$ and $\pi_q E$ respectively. The two lengths give the claimed $S$.

**Case 2.** Take $P=[2u,3u]$, $E=[0,u-1]$. Then $V=[0,2u]$ and $E+E+1=[1,2u-1]$. Here $e=f=1$. Take $X,Y$ to be full lifts modulo $k$ of intervals of length $3u/2$ beginning at $3u/2$ and $u/2$ respectively. Their double sumsets shifted by 1 are $[3u+1,6u-1]$ and $[u+1,4u-1]$ modulo $k$, as required.

**Case 3.** All prime factors of $u$ are 1 modulo 8. Write $w=8n+1$, $u=wv$, $c=4n$. Take

* all lifts of $[1,2n]$ modulo $w$ together with $`w\cdot[2v,3v]`$ for $P$,
* all lifts of $c+[1,2n]$ together with $`c+w\cdot[0,v-1]`$ for $E$.

The sumsets in (14) both cover $[1,4n]$ modulo $w$ fully. Above 0 they give $`w\cdot[0,2v]`$ and $`w\cdot[1,2v-1]`$ respectively. Thus $a=2u$, $b=3u$, $e=f=1$.

Set $`s=(3u-1)/2`$ and initially $`t=(c+u-1)/2`$. For $X$ use all lifts of $s+[-3n,-1]$ modulo $w$, together with the positions modulo $k$ in

```math
 s+w\cdot[0,(3v-1)/2].
```

All positions are full except $s$, where we put $X[s]=Z$ to be chosen below. For $Y$ use all lifts of $t+[-3n,-1]$ together with the full positions $`t+w\cdot[0,(3v-1)/2]`$, with the modification below if $n$ is even.

In $X+X+1$ any use of a lift from the negative interval gives a residue from $[2n+1,8n]$ modulo $w$. The remaining sums give positions from $`w\cdot[3v,6v-1]`$ modulo $k$, hitting $P$ only at $3u$ via $s+s+1=3u$. Likewise $Y+Y+1$ avoids $E$, since its sums in class $c$ modulo $w$ are in $`c+w\cdot[v,4v-1]`$. It remains to make $Z+Z$ miss $Y$.

* If $n$ is odd, take $Z$ to be all lifts of an interval of length $(5n+1)/2$ modulo $w$, starting at $z$ with $`2z=t+1\pmod w`$. Its sumset avoids $`\pi_w Y=t+[-3n,0]`$.
* If $n$ is even, the choice of $w$ implies $v=1$. Increase $t=6n$ by $u$ to make it odd. In $Y$ take the full positions $t,t+2u$ modulo $k$ in place of $t,t+u$. This still makes $Y+Y+1$ miss $E$, since the sums over $c$ now have digits 1 and 3 in base $u$. Choose $z$ with $`2z=t+u\pmod{2u}`$. Take $Z$ to consist of the single class $z$ modulo $2u$ and all lifts of $z+[1,5n/2]$ modulo $u$. The sums reduce to $t+[1,5n]$ modulo $u$ or to $t+u$ modulo $2u$, both missing $Y$.

In both cases $`d(Z)=(5n+1)/(2w)=z_*`$. There are $(3u+1)/2$ positions each in $X,Y$, with the one reduction from full density to $`z_*`$ in $X$. Thus $`S=3/4+z_*/k`$. Here $Z$ has period dividing $k$, so $X$ has period $k^2$, $B$ has period $k^3$ and $A$ has period $k^4$.

The upper bound continues in [the projection argument](projections.md).
