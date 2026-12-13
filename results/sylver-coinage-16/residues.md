# From fixed responses to a restriction on the gcd

This proves the general part of the [classification](README.md). Suppose a position $S$ with even gcd $g$ admits the two-round strategy in that statement. Write $S=gK$ with $K$ a numerical semigroup, meaning an additive submonoid of the nonnegative integers with finite complement. Let $m$ be the least positive element of $S$. In particular $S$ contains all sufficiently large multiples of $g$. For a set $A$ of extra generators write $S[A]$ for the enlarged monoid.

## Why a pairing is forced

For every sufficiently large safe gap $x$, the strategy gives $y=f(x)$ with $S[x,y]$ a P-position. Neither $x$ nor $y$ can generate the other over $S$. Legality gives one direction. In the other direction, if $S[x,y]=S[y]$, the opponent could have won immediately by choosing $y$ at $S$.

The replies tend to infinity. Indeed, fix $y$. Two different moves $x<x'$ receiving that reply cannot be congruent modulo $m$. Otherwise the P-position $S[x',y]$ would admit $x$ as a move to $S[x,y]$. Legality follows from $x<x'$ and $x\notin S[y]$.

Thus for large $x$ the opponent can also start with $y$. Set $z=f(y)$. If $x$ remained legal after $y,z$, the fixed reply $y$ to the next move $x$ would be illegal. Hence $x\in S[y,z]$. Adjoining $z$ to $S[x,y]$ would now give $S[y,z]$, so $z$ cannot be legal there either. The two monoids coincide. Since $x\notin S[y]$ and $z\notin S[y]$, generating each from the other over $S[y]$ gives $x=z$.

We therefore have disjoint pairs covering all but finitely many safe gaps. All subsequent arguments use sufficiently large entries, so we discard the finitely many pairs meeting the exceptions or cutoff. Two properties will be important.

1. Adjoining one whole pair removes other pairs only in their entirety. Otherwise the remaining member could be played and would have no legal prescribed reply.
2. **If a third round is prescribed**, the same holds for the union of any two whole pairs. If the second was removed by the first, the assertion already follows. Otherwise both can be completed in turn, and the third reply gives the assertion.

## A bound independent of the proposed strategy's growth rate

The differences between partners are bounded. To prove this, take a pair $x<y$ with $y-x>m$ and $x$ large. Then $z=y-m>x$ is a gap. Let $w$ be its partner. Adjoining $z,w$ generates $y$, hence also $x$. As $z>x$, this forces $x\in S[w]$ and $w<x$. Either $x-w$ is a positive member of $S$ or $x\ge2w$. For $x\ge2m$ both give $x-w\ge m$. Thus

```math
z-w=(y-x)+(x-w)-m\ge y-x.
```

A gap exceeding $m$ between partners consequently descends to an at least equally large one with smaller first member. The finitely many pairs with small first member and the bound $m$ suffice. Call a uniform bound $B$.

The smaller members, called starts below, eventually form a union of residue classes modulo $m$. Indeed, given a large start $x$ with partner $y$, the number $x+m$ is also a gap since $g$ does not divide $x$. It differs from $y$ by incomparability. Its partner lies in $S[x,y]$. Below $x+m$ the only new elements possible are $x$ and $y$, already paired to each other. So $x+m$ is a start.

## Pairing the residues

For all large entries the partner residue modulo $g$ depends only on the entry residue. Here is the propagation argument. Fix a positive multiple $C$ of $g$ large enough that every multiple of $g$ from $C$ on belongs to $S$. Suppose a large $x$ of residue $r$ is paired to $y$ of residue $s$. For every multiple $h$ of $g$ in $[C,2C]$, the partner of $x+h$ belongs to $S[x,y]$. The displacement bound permits only one copy of $x$ or $y$ in its representation, so it has residue $r$ or $s$.

If $r=s$, iteration gives that same residue for all partners in class $r$ far enough out. The steps in $[C,2C]$ generate every multiple of $g$ from $C$ onward. If pairs within class $r$ do not occur arbitrarily far out, start beyond the last one. Then every step propagates $s$. Thus the nonzero residues have an involution $\tau$, allowing fixed residues. Include zero among the fixed residues and call their set $D$.

For $s=\tau(r)\ne r$ we need a little more. There is a single integer $\delta_r$ such that $f(x)=x+\delta_r$ for all large $x$ in residue $r$. First, $f(x+m)$ must be in $f(x)+S$ by the same one-copy argument, so $f(x+m)\ge f(x)+m$. The bounded differences $f(x)-x$ eventually stabilize on each class modulo $m$.

Let $i$ run over the $m/g$ lifts of $r$ modulo $m$, with stabilized differences $d_i$. The paired lifts $\pi(i)=i+d_i$ modulo $m$ permute these lifts onto the lifts of $s$, by inversion. For classes $i,j$ over the same residue write $a_{ij}$ for the least member of $S$ congruent to $j-i$ modulo $m$. Apply the one-copy argument at a sufficiently large $x$ in lift $i$ and at $x+a_{ij}$. It gives

```math
a_{\pi(i)\pi(j)}\le a_{ij}+d_j-d_i.
```

Inversion gives the reverse inequality. On summing over $j$ the two sums of least representatives agree, as the same differences modulo $m$ occur. This makes each $d_i$ equal to the average $g\sum_j d_j/m$, proving the assertion.

## The fixed residues

For each nonzero $r\in D$, the starts in class $r$ occupy exactly half its lifts modulo $m$. In fact the start set is eventually periodic as proved above, and in any long interval its count in that class differs from half the class count by a bounded amount. Only pairs crossing an endpoint can affect this difference. Write $A_r$ for the set of starting lifts.

Already with **two rounds**, there must be a nonzero fixed residue since there are $g-1$ nonzero residues. For any such $r$, all its nonzero multiples are fixed. Indeed, complete a large pair with start $x$ in this class. For $1\le k$ below the additive order of $r$, the first element in class $kr$ is $kx$. A nearby partner cannot use fewer than $k$ copies of pair entries. This would give residue zero or a residue $jr$ with $1\le j<k$, already fixed by induction. More than $k$ copies are too large. Thus the partner also has residue $kr$, and $kx$ is a start.

The fixed residues therefore include $t=g/2$. Otherwise all nonzero fixed residues have odd order and occur in distinct opposite pairs, contradicting their odd count. The [two-generator proof](columns.md) uses only the results up to this point.

## What a third prescribed round forces

Now impose the three-round condition with any finite number of generators. The set $D$ is a subgroup of the cyclic group of order $g$. In detail, suppose $r,s$ are nonzero fixed residues with $r+s\ne0$. For $r\ne s$, take starts $x,y$ in those classes, both within a bounded distance of a large common value, and complete both pairs. The first number produced in class $r+s$ is $x+y$. Near that value a partner can use at most two entries. Using one entry, or two from the same pair, would give one of the residues $r,s,2r,2s$, already fixed and distinct from $r+s$. Hence the partner of $x+y$ also has residue $r+s$ and must be larger. For $r=s$ use one pair with start $x$ and the first number $2x$ in class $2r$. In each case this gives a fixed residue. In the distinct case we can prescribe both lifts, giving

```math
A_r+A_s\subseteq A_{r+s}.
```

As $D$ contains $t$, its order is even. We claim $D$ has order two. Otherwise every nonzero $r\in D$ has a nonzero $s\in D$ different from $r,-r$. Each translate of $A_s$ by an element of $A_r$ equals $A_{r+s}$ by the half counts. Thus all differences of $A_r$ stabilize $A_s$. In the group of lifts of zero the stabilizer has size at least $m/(2g)$ and is proper, so it is the index-two subgroup. This forces each $A_r$ to lie in a single class modulo $2g$.

Now choose $r\in D$ different from zero and $t$. Large starts $x,x'$ in residues $r,r+t$ give starts $2x,2x'$ in the same nonzero class $2r$ but in opposite classes modulo $2g$. This contradiction proves $`D=\{0,t\}`$.

## Eliminating other orders

If $2r=t$ and $s=\tau(r)$, then $2s=t$. Otherwise completion of a large pair $x,y$ in classes $r,s$ produces $2x$ in class $t$. The only nearby members of that class in $S[x,y]$ lie in $2x+S$, since $r+s\ne t$ as well. The partner of $2x$ would be comparable with it, which is impossible.

Suppose now that $r$ is different from zero and $t$ and that $2r\ne t$. The same holds for its partner residue. It cannot be paired to $t-r$, since then $x+y$ would be the sole two-entry sum of its pair in class $t$, giving the same comparability contradiction.

We are left with two disjoint residue pairs, one containing $r$ and the other containing $t-r$. Choose large $x,y$ in these respective classes within bounded distance of each other. The two pairs are

```math
(x,x+\delta_r),\qquad (y,y+\delta_{t-r}).
```

None of their four classes doubles to $t$, and neither pair sums to $t$ modulo $g$. Thus the first new element in class $t$ has the form $x+y+c$, with $c$ the least of the fixed offsets for mixed sums of that residue. This element is a start because its partner must lie in the same class and in the enlarged monoid. As $x,y$ vary, $x+y+c$ runs through **every** sufficiently large integer in class $t$. Indeed we can split each required sum within $2g$ of an equal split with the prescribed residues. This contradicts the half count in class $t$.

Every residue other than zero and $t$ must therefore satisfy $2r=t$. There are at most two such residues, giving $g\le4$. This proves the three-round assertion.
