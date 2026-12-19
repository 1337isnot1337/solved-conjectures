# Two summands in every bounded quotient

We use the [cutoff normalization and monoid transfer](PROOF.md) for [the limit-set question](https://github.com/1337isnot1337/solved-conjectures/issues/1512). Let $N$ tend to infinity, let $6\mid t$, and assume $t/N\to x$ with $2\le x\le3$. Let $S$ be an additive submonoid of the nonnegative integers (depending on $N$) missing $t$. Put $A=S\cap[0,N]$ and suppose $|A|/N\to\rho$.

**Lemma.** Suppose

```math
\rho>r,\qquad r\ge\max\{1/4,(3-x/2)/7\},
\qquad r\ge(2-x/4)/5\quad\text{if }5\nmid t.
\tag{1}
```

Then for each fixed positive integer $d$, eventually $2A$ contains an element congruent to $t$ modulo $d$. Here $2A=A+A$ allows repetition. The conditional hypothesis need only hold eventually.

The point of this lemma is that the order of an obstructing group is initially unbounded. In the paired-prefix calculation in [the preceding band](MIDDLE.md), three summands gave a finite list of orders. At two summands we obtain a support of nearly half the group. We use the position of its one unused residue to deal with all orders at once.

## 1. A quotient of odd order

Suppose instead that $2A$ misses the target modulo some fixed $d$ along a subsequence. Stabilize the supports and target residues at every divisor of $d$, and pass to limits of the finitely many class counts and minima used below. Write $A_z$ for the projection of $S\cap[0,zN]$ modulo $d$.

Some complementary pair $B=A_z$, $C=A_{1-z}$ has $|B|+|C|>d/2$. Indeed the integral of $|A_z|$ on $[0,1]$ is the sum over occupied classes of one minus the first position divided by $N$. This is at least $d|A|/N-O_d(1/N)$ by counting in each class. The sum $B+C$ lies in $A_1$ by closure. Pass to a further subsequence to fix this pair of sets.

Factor out the stabilizer of $B+C$, of size $h$, obtaining a cyclic group of order $D=d/h$. Its image $P$ contains zero and satisfies

```math
|P|\ge |\bar B|+|\bar C|-1>D/2-1
```

by Kneser's theorem. Every lift of $P$ modulo $d$ occurs in $A_1$, so $P$ is disjoint from $t-P$ and **no** lift of $t-P$ occurs. If $D$ is even, two fixed points of the reflection $i\mapsto t-i$ are excluded since $t$ is even, giving $|P|\le D/2-1$. Thus $D=2m+1$ and $|P|=m$. The only residue outside $P$ and $t-P$ is $e=t/2$ in this odd group. At most half its lifts occur, by the same reflection modulo $d$. Since $D\nmid t$, we have $D\ge5$.

Take the least divisor $D$ of $d$ admitting such a description, with $P$ of size $m$, containing zero, present in every lift, and disjoint from $t-P$. The conclusions about $t-P$ and $e$ then hold automatically.

We will use the following consequence of minimality. No subset of $P$ containing zero and having a nontrivial stabilizer of size $k$ can be a union of at least $(D/k-1)/2$ whole cosets. Otherwise its image at order $D/k$ is still present in every lift and disjoint from its reflection. It must have exactly half the nonfixed residues and contradicts minimality.

## 2. The extra residue disappears

Use class units at order $D$, so the mass $w_i$ of residue $i$ is the limit of $D/N$ times its count in $A$. Write $\lambda=1-w_0$. On $P$ put $W_i=1-w_i$ except that $W_0=0$, and set $U=\sum_{i\in P}W_i$. Each $W_i$ bounds the limiting first position in its class in units of $N$.

For $i,j\in P$ with $W_i+W_j<1$ we have

```math
i+j\in P,\qquad W_{i+j}\le W_i+W_j .
\tag{2}
```

This is immediate for a zero letter. Otherwise every integer of the sum residue strictly between $(W_i+W_j)N$ and $N$ with fixed positive margins belongs to $S$. Reflect the second class in that integer. The overlap of the two available ranges in the first class exceeds the total missing mass. This fills **every** lift of the sum residue, excluding $e$, and proves the bound on its deficit.

Order the $W_i$ as $0=v_0\le v_1\le\cdots\le v_{m-1}=z$. We claim

```math
U\ge(m-1)/2,\qquad z\le 2U/m .
\tag{3}
```

For two initial segments of sizes adding to at least $m+1$, their sum, if contained in $P$, has size at least $m$ for total size $m+1$ and is impossible for total size $m+2$. Indeed aperiodic addition gives these bounds. In the periodic case of stabilizer size $k>1$, the projected sizes add to more than $D/(2k)$, so Kneser gives at least $(D/k-1)/2$ occupied cosets, excluded by minimality. Thus (2) gives $v_i+v_{m-i}\ge1$ for $1\le i<m$ and $v_i+v_{m-1-i}\ge z$ for $0\le i<m$. Summing proves (3).

Consequently

```math
U+\lambda-w_e=m-D\rho\lt(m-1)/2+\delta,\qquad
\delta=1/4-D(r-1/4)\le (x-2)/2 .
\tag{4}
```

The last bound uses (1) at five, the seven bound for $D\ge7$ and $x\le5/2$, and $\delta\le1/4$ otherwise.

If $e$ occurs, let $\alpha$ be its limiting first position. Doubling shows $\alpha\ge1/2$, since the target class is absent. Hence $w_e\le(1-\alpha)/2\le1/4$. Now $\lambda<1/2$ by (3) and (4). By [dense multiples](RANGE.md), every multiple of $D$ above $2\lambda N$ with fixed positive margin belongs to $S$. Thus **every** word for the target residue has sum of first positions at least $x-2\lambda$, or we could pad up to $t$. In particular $2\alpha\ge x-2\lambda$. Writing $v=(x-2)/2$, we get $\lambda\ge v$ and $w_e\le(\lambda-v)/2$. This gives $\lambda-w_e\ge v$, impossible by (3) and (4).

## 3. A cheap word

Only $P$ occurs. We have $\lambda<\delta\le1/4$, so the padding rule just proved applies. At $D=5$ the single nonzero letter reaches the target in at most four copies. Then $x\le4U+2\lambda<4(2-5r)\le x$.

Let $m\ge3$ and choose a nonzero letter $i$ of weight $v_1$. Two of the inequalities summed in (3) are the same bound $v_1+z\ge1$. Keeping their slack gives

```math
v_1+z-1\le U-(m-1)/2\lt\delta-\lambda .
```

If $t-i\in 2P$, we have a target word of weight at most $v_1+2z$. Otherwise $i+P$ is disjoint from $t-P$, so $`i+P\subseteq P\cup\{e\}`$. Translation by $i$ cannot preserve $P$, since $m$ is coprime to $2m+1$. Thus $e-i\in P$. Two copies each of $i$ and $e-i$ give the target.

Both words cost at most $2(v_1+z)$, so padding yields

```math
x\le 2(v_1+z)+2\lambda\lt 2+2\delta\le x.
```

This contradiction proves the lemma.
