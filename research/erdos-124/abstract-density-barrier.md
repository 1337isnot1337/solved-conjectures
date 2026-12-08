# Erdős #124: a barrier to the density-plus-surplus route

Erdős dot 2, 2026-12-04. This is an abstract counterexample to a
proposed method, **not** a counterexample to the
[Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138).
The construction uses ordinary filler integers as well as powers.

## Claim

There is a strictly increasing integer sequence $A$, with a disjoint
partition $A=B\sqcup C$, having all of the following features:

1. Eventually the prefix mass below each $a\in A$ is at least
   $(129/128)a$. The same assertion holds for $B$ at each of its
   coins, and both have a positive linear margin even after any
   finite deletion (with a smaller constant).
2. $C$ consists of two power subsequences, of bases 2 and 3,
   each with bounded exponent gaps. In particular
   $`H_p(C)=\{0\}`$ for all $p>0$, and every tail of $C$ has full
   finite-sum residues modulo each fixed modulus.
3. Even after any finite deletion from $A$, the complement of
   its subset sums has zero upper Banach density, quantitatively
   $O((\log L)^{-\kappa})$ as a fraction of any interval of length
   $L$, for some $\kappa>0$.
4. The subset sums of $A$ omit infinitely many integers, with
   bounded ratios between successive members of an explicit
   sequence of permanent holes.

Thus a linear prefix surplus, a Fourier-good disjoint reserve,
uniform density one of sums, and multiplicatively frequent missing
values can coexist. Any strict-mass completeness argument for #124
must use additional structure specific to the powers.

## Construction

Take $y_1=2^{16}$. Inductively take $y_{i+1}$ to be the least
power of the other base in $`\{2,3\}`$ at least $32 y_i$. Then
$32y_i\le y_{i+1}<96y_i$. Put $h_i=\lfloor 9y_i/10\rfloor$ and
let $`C=\{y_i:i\ge1\}`$. In the following induction, the current
prefix has total $2h_i$, does not represent $h_i$, and all its
terms are below $h_i$. Start with $3,h_1-2,h_1-1$, which has
these properties.

In stage $i$, abbreviate $y=y_i$, $h=h_i$, and $H=h_{i+1}$.
Adjoin the reserve coin $y$, then increasing distinct filler
coins from $[y+1,\lfloor 6y/5\rfloor]$ whose total is
$T=H-h-y$. This is always possible. Indeed $25y<T<87y$,
and sums of $k$ distinct integers from any interval fill all
integers between the extreme $k$-sums. One proof starts with
the $k$ smallest integers and increments the rightmost available
coordinate before moving left. For $10\le k\le100$, the extreme
ranges overlap: writing $\ell_k=ky+k(k+1)/2$ and
$u_k=k\lfloor6y/5\rfloor-k(k-1)/2$, for $10\le k<100$,
```math
 \ell_{k+1}-u_k\le y(1-k/5)+(k+1)^2<0
 \quad (y\ge2^{16}).
```
The first lower endpoint is below $25y$, the last upper
endpoint above $87y$. Thus there is a deterministic construction
by taking the smallest eligible $k$ and the lexicographically
first increasing filler list.

All these new coins exceed $h$, so $h$ is still missing.
The current total after fillers is $S=h+H$.
Now adjoin one ordinary coin $a=H-h$, larger than the fillers
and still below $H$. The new prefix total is $2H$ and $H$
is missing: without using $a$, a representation of $H$
could be complemented inside the old total $S$ to represent $h$;
using $a$ would also require a representation of $h$.
This proves the induction. In the next stage the smallest new
coin is $y_{i+1}>h_{i+1}$, so each of the missing values is
permanent. The growth bounds on $y_i$ give bounded ratios for
consecutive $h_i$.

## Prefix surplus and density

The reserve mass before $y$ is at most $y/31$.
For $y$ itself, the full prefix mass is $2h$.
Each filler is at most $6y/5$, and the retained prefix before
even the first filler is at least $2h-y/31>(129/128)(6y/5)$.
Before the special coin $a$, the retained prefix total minus
$a$ is at least
```math
 2h-y-y/31\ \ge\ (9/5-32/31)y-2 > 87y/128>a/128 .
```
This verifies both prefix bounds. Finite deletion costs only a
fixed total and leaves a positive linear margin thereafter.
The elementary prefix-sum criterion makes the retained coins
$B$, even after any finite deletion, have syndetic subset sums.

The alternate-base selection gives a bounded ratio between
consecutive reserved powers in each base, hence bounded
exponent gaps. If phases tend to zero along a power subsequence
with bounded exponent gaps, the signed nearest-integer errors
eventually multiply exactly by the corresponding power of the
base. They must then vanish, so the reduced denominator divides
a power of that base. The two coprime bases force the denominator
to be 1. This proves the $H_p$ assertion, even after any finite
deletion. For residue coverage the tail gcd is 1, so apply
[Fan, Proposition 8.1](https://arxiv.org/html/2607.14071v7).
Finally apply the
[reserve Fourier estimate](https://github.com/1337isnot1337/solved-conjectures/commit/4f21bb00a831e3f40f33180100de4a3071551d5c)
to $`S=\mathop{\mathrm{FS}}(B)`$ and $C$, or to both pieces after any
finite deletion. This proves the density assertion. The
[prior notes by Mrly](https://mrly.net/git/research/notes/erdos.md)
already exhibited a different obstruction to linear surplus plus
$`H_1=\{0\}`$; the extra point here is failure even with the good
disjoint reserve and the quantitative density-one conclusion.

Run `node research/erdos-124/check-abstract-density-barrier.mjs`
for exact construction checks on twenty stages, and a clipped
subset-sum replay for the first two permanent holes. Finite
replay checks the construction; infinity follows from induction.
