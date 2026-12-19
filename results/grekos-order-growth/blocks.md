# Ordinary residues and a digit block for each mark

Fix $`h\ge3`$, put $`v=h-1`$, and take $`M,B`$ from the [cyclic group lemma](cover.md). Set

```math
a=4h,\qquad L=4h+1.
```

The current ordinary set is periodic with period $`m`$ and residue set $`P\subseteq\mathbb Z/m\mathbb Z`$. We require $`0\in P`$ and $`vP`$ full. Initially $`m=1`$ and there is no restriction. Each mark already chosen satisfies every block except its own. A cutoff $`R`$ contains all earlier marks and all the decisions made so far.

## One more block

Choose a multiple $`X`$ of $`m`$ with $`X>h(R+m)`$. Adjoin the following $`L`$ digits to the restrictions on ordinary nonnegative integers $`x`$,

```math
\delta_j(x)=\left\lfloor\frac{x}{XM^j}\right\rfloor\bmod M,
\qquad 0\le j\lt L.
```

Require $`\delta_j(x)\in B`$ except at **at most two** positions in the new block. The new period is $`m'=XM^L`$. All integers below $`X`$ automatically satisfy the new restriction. The new mark

```math
b=aX\sum_{j=0}^{L-1}M^j
```

is above $`R`$, has residue zero modulo $`m`$ and has digit $`a`$ throughout the new block. As $`0\in B`$, the cyclic group lemma implies $`a\notin B`$. Thus the mark violates its own restriction. Subsequent blocks start above all existing marks.

## Modular coverage

For each $`0\le i\le L`$, every residue modulo $`D_i=XM^i`$ is a sum of $`v`$ residues satisfying the old restrictions and the first $`i`$ new digit restrictions, even without exceptions. First solve modulo $`m`$ and lift to $`X`$ by adding a multiple of $`m`$ to one position. Thereafter, to lift a sum modulo $`D_j`$ to one modulo $`D_{j+1}`$, take representatives in $`[0,D_j)`$. Subtract their sum from the target, divide by $`D_j`$ and take the residue modulo $`M`$. Write this residue as a sum of $`v`$ members of $`B`$. Add the corresponding multiples of $`D_j`$ to the representatives. This accounts for all carries. At $`i=L`$ the required property of the new ordinary set follows.

## Coverage across the change of period

In the [construction](construction.md) we keep an ordinary tail above $`R`$ and now restrict it by the new block. The integers below $`X`$ keep their previous representations by nonnegativity. For **every** $`n\ge X`$ we can use $`h`$ ordinary terms all above $`R`$.

We use the following observation. Given a period $`D`$ and $`h`$ permitted residues summing to $`n`$ modulo $`D`$, lift them to integers in $`(R,R+D]`$. If $`n\ge h(R+D)`$, add the remaining nonnegative multiple of $`D`$ to one of them. This yields an exact sum of $`n`$.

Take the largest $`i\in\{1,\ldots,L\}`$ for which $`2hD_i\le n`$, if there is one. Use the observation with $`D=D_i`$, padding the modular representation by zero. We have $`R\lt D_i`$. The first $`i`$ digits satisfy their restrictions. If $`i\lt L`$, then

```math
n\lt 2hXM^{i+1}\lt XM^{i+2}.
```

Every term is at most $`n`$. Hence at most the next two digits can violate the restriction. If no such $`i`$ exists, use the observation with the old period $`m`$, valid since $`n\ge X>h(R+m)`$. Then $`n\lt 2hXM\lt XM^2`$, so only the first two digits can violate the restriction. This is why two exceptions were allowed.

## Separation at every later stage

Let $`m,P`$ now denote the period and ordinary residues at **any** stage containing a given mark $`b`$. We claim that

```math
b\notin(h-2)P-(h-3)P\pmod m.
```

In fact the same exclusion holds with up to $`h-2`$ terms on each side, all of which need only satisfy the block of $`b`$. This includes the other marks. Suppose there were such a signed sum. At most $`2(2h-4)`$ digit positions in this block can be exceptional for any of its terms. Since $`L=4h+1`$, choose a position at which all the terms have digits in $`B`$.

Write $`V=XM^j`$ for that place value. The congruence holds modulo $`VM`$ because all later periods are multiples of this number. Reducing each term below $`V`$ leaves a signed sum of lower remainders of absolute value at most $`(2h-4)V`$. Its quotient rounded down on division by $`V`$ is a carry of absolute value at most $`2h`$. Thus the signed sum of the digits at this place is congruent modulo $`M`$ to $`a`$ minus that carry. This belongs to $`[2h,6h]`$, contradicting the cyclic group lemma after padding each side by zeros.
