# What the residues of consecutive primes prove

Write $P(x)=\sum_{n\ge2}x_n2^{1-n}$, so $P(1)=1$. For $n\ge2$ let $e_n$ be zero when $p_n$ is one modulo four and one when it is three modulo four. Let $A_n$ indicate a transition from zero to one in $(e_n,e_{n+1})$ and $B_n$ a transition from one to zero. Then $1,P(A),P(B)$ are linearly independent over the rationals. In particular the residue bit of the current prime and the low bit of the current half-gap give two independent dyadic sums modulo rational numbers.

## Proof

Shiu's theorem gives arbitrarily long runs of both values of $e_n$. Each run ends because the other class occurs infinitely often. This is the only prime-pattern input. [Shiu, *Strings of congruent primes*](https://doi.org/10.1112/S0024610799007863)

Take integers $u,v$, at least one nonzero, and put $z_n=u A_n+v B_n$ and $M=\max(|u|,|v|)$. Suppose $P(z)$ is rational with denominator $d$. For the tails $T_k=\sum_{j\ge0}z_{k+j}/2^{j+1}$ we have $T_2=P(z)$ and $T_{k+1}=2T_k-z_k$. All tails lie in $d^{-1}\mathbb Z$ and have absolute value at most $M$.

Choose the transition whose coefficient has absolute value $M$. It occurs after arbitrarily long runs of its starting symbol. Choose one with $L$ loop edges before the transition and $2^L>dM$. If the run starts at $k$, the loop weights vanish, so $T_k=2^{-L}T_{k+L}$. The lattice bound forces $T_k=T_{k+L}=0$. But the first term of $T_{k+L}$ has magnitude $M/2$. The subsequent terms have total absolute value strictly below $M/2$, since there is at least one later loop with zero weight. This contradiction proves the independence.

For $h_n=(p_{n+1}-p_n)/2$ write $h_n=2v_n+b_n$ with $b_n$ zero or one. We have $b_n=A_n+B_n$ and $e_{n+1}-e_n=A_n-B_n$. The shift identity $P((e_{n+1})_n)=2P(e)-e_2$ gives $P(e)=e_2+P(A)-P(B)$. The two coefficient vectors $(1,1)$ and $(1,-1)$ are independent, so $1,P(b),P(e)$ are independent as well.

## Implication for the original series

Let $x_n=\lfloor p_n/4\rfloor$. The exact decompositions $p_n=4x_n+1+2e_n$ and $h_n=2v_n+b_n$ give

```math
4P(x)+1+2P(e)=2S-2,\qquad 2P(v)+P(b)=S-5/2.
```

If $S$ were rational, $1,P(x),P(v)$ would therefore be linearly independent over the rationals. In particular, both coarse quotient series would be irrational. This explains why proving irrationality of the discarded bits alone leaves a gap in the argument for $S$. The unproved step in the [three-state reduction](three-state-test.md) is to control the interaction of the low bit with later gaps on actual prime ranks.

A related consequence applies to rounding by any fixed modulus $q$. If a rational-valued function $F$ on the reduced residue classes modulo $q$ is nonconstant, its dyadic sum along the primes is irrational (omit the finitely many exceptional primes). Subtract its maximum and clear denominators. Runs in a maximizing class give arbitrarily many zero digits. Every tail is strictly negative since a class with a smaller value recurs. The same lattice argument contradicts rationality. For pairwise coprime moduli $q_i\ge3$, the Chinese remainder theorem makes every nonzero rational linear combination of the least-residue functions nonconstant on the units modulo their product. Consequently the dyadic sums of those least residues, together with one, are linearly independent. This uses a fixed finite set of moduli in each relation.
