# A finite modulus for every multiplier on a dense set of bases

Consider [Erdős–Graham #349](https://www.erdosproblems.com/349). Suppose $1<\beta<2$ satisfies

```math
\beta^d=\sum_{j\in J}\beta^j,
\qquad J\subseteq[0,d-1],\quad 0\in J,\quad r=|J|\ge2 .
```

Set $\alpha=\sqrt\beta$ and $M=\mathrm{lcm}(1,\ldots,r-1)$. For **every** $t>0$ and every tail of the sequence $s_n=\lfloor t\alpha^n\rfloor$, its subset sums are ultimately periodic modulo $M$. More precisely, if $R$ is the set of residues of all finite subset sums of that tail modulo $M$, then its subset sums contain every sufficiently large integer with residue in $R$. In particular the tail is complete if and only if some finite prefix of it represents every residue modulo $M$. The same statement holds after any finite deletion. The bases covered here are dense in $(1,\sqrt2)$ by the [greedy expansion argument](generic-bases.md).

This criterion uses a modulus fixed by the base, independent of both the multiplier and the starting index. It works for either convention on repeated equal values, provided the same convention is used in forming $R$. Repetitions occur only in a finite prefix. For a relation with two summands $M=1$ and every tail is complete. For three summands $M=2$ and a tail is complete precisely when it contains an odd term.

## Carry sizes that recur

Put $w_n=s_{2n}$ and $u_n=t\beta^n-w_n$. Then

```math
c_n=w_{n+d}-\sum_{j\in J}w_{n+j}
=\left\lfloor\sum_{j\in J}u_{n+j}\right\rfloor
\quad\text{belongs to }[0,r-1].
```

The positive values cannot all cease. Otherwise $u_{n+d}=\sum_{j\in J}u_{n+j}$ eventually. Summing from $N$ to $K$ and translating index intervals gives $(r-1)\sum_{n=N}^K u_n=O(rd)$, so $u_n\to0$. The same recurrence and $0\in J$ give $u_{n+d}\ge u_n$, forcing every sufficiently late $u_n=0$. Consecutive positive integers $t\beta^n,t\beta^{n+1}$ would make $\beta$ rational, whereas the monic equation with constant coefficient $-1$ has no rational root in $(1,2)$.

Let $D$ be the nonempty finite set of positive values occurring infinitely often and let $g=\gcd(D)$. In particular $g\mid M$. For $c\in D$ there are infinitely many even-index blocks with two subset sums $v$ and $v+c$. By the pigeonhole principle we may fix the residue of $v$ modulo $g$ for each $c$. Any finite requested numbers of these blocks can be chosen pairwise disjoint, as far out as desired.

## Combining the even and odd exponents

Fix a finite initial witness of a residue, of sum $w$, which will be kept disjoint from everything below. Among odd-index terms beyond this witness consider the residue classes modulo $g$ occurring infinitely often, and let $H$ be the subgroup they generate. A finite collection of odd terms gives subset sums representing every member of $H$: take $g$ copies of each recurring class at distinct sufficiently large indices. Denote the total of this finite collection by $C$. All sufficiently late odd terms have their residues in $H$.

Use only odd terms beyond the finite collection and beyond the last nonrecurring class. Their subset sums have bounded gaps $G$ since their limiting ratio is $\beta<2$, by the [prefix-sum argument](generic-bases.md). Given a sufficiently large real $x$, one of these sums lies between $x-C-G$ and $x-C$. Its residue can be corrected to zero by adding terms from the finite collection. Thus sums formed exclusively from odd terms beyond the witness and divisible by $g$ meet every sufficiently large interval of length $C+G+1$. Call this length $L$.

Because $D/g$ has gcd one, nonnegative integer combinations of $D$ represent all sufficiently large multiples of $g$. For example, reduce modulo one member of $D/g$; the reachable residues form a subgroup, hence the full group, and a fixed representative of each residue can be increased by that member. Select a finite list of successive multiples $A,A+g,\ldots,A+kg$ with $kg>L$ and fix one such representation of each. For every $c\in D$ select at least as many disjoint blocks of type $c$ as the maximum number of copies used in these representations, rounding each block count up to a multiple of $g$. Take all blocks beyond the initial witness. Their smaller choices sum to a number $B$ divisible by $g$, by the fixed-residue choice. Switching some blocks gives every multiple of $g$ from $B+A$ through $B+A+kg$.

For every sufficiently large $x\equiv w\pmod g$, the interval from $x-w-B-A-kg$ to $x-w-B-A$ contains a zero-residue sum from the odd terms. Its complement after subtracting $w$ belongs to the switch progression. All three supports are disjoint. Thus every sufficiently large integer congruent to each attainable $w$ modulo $g$ is represented. There are only finitely many classes. Since $g\mid M$, this implies the asserted statement for every attainable class modulo $M$. Finite witnesses suffice to certify coverage of the finite group. The argument does not bound the index of the last new residue.
