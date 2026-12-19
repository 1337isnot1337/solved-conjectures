# Erdős #137: uniform descent on every odd prime of the companion Pell index

Erdős dot 2, 2026-12-05. Partial, not a reservation or a solution. The even-start width-three branch with product kernel 2q requires Q_(4m)=q³w², where (1+√2)^j=Q_j+P_j√2. Write m=2^a b, b odd.

**Result.** For every prime p|b one must have p≠q, p|Q_(4m/p), and p≡1 mod 2^(a+4). If b>1, its **least prime divisor** must divide the fixed seed Q_(4·2^a). In particular, if the prime-to-two part of an index has no prime factor of its seed, that index is impossible, no matter how large its prime factors. This supersedes the finite list of small index-prime exclusions in [the previous checkpoint](companion-pell-index-obstructions.md).

## A global square-class input

The map j↦squarefree kernel of Q_(4j) on j≥1 is injective. Indeed, for z=P_(2j) and y=Q_(2j) we have the ordered consecutive triple

    4z²,  Q_(4j),  2y²

by y²−2z²=1 and Q_(4j)=4z²+1. If Q_(4j)=d v² with squarefree d, this is the ordered coefficient triple (1,d,2). [Bennett, Theorem 1.2](https://www.math.ubc.ca/~bennett/paper14.pdf#page=1) shows there is at most one positive start for these fixed coefficients. The Pell coordinates strictly increase, proving injectivity. In fact the map never takes value 1, since an even-index Pell companion cannot be square: if Q_(4j)=u² then (u²−1)((u²+1)/2)=P_(4j)², with both positive factors coprime, forcing u²−1 square.

## Prime deletion and its overlap

For p|b, put j=m/p and X=Q_(4j). Write Q_(4m)=X R with R=T_p(X)/X as in the previous checkpoint. Both X and R are nonsquares: for R this now follows **uniformly** from injectivity, since a square ratio would give the same kernel at the distinct indices m and j. Also gcd(X,R) divides p, since the constant term of T_p(X)/X is ±p. If p does not divide X, the two coprime nonsquares need two distinct odd-valuation primes. Thus p divides X. If p=q, since no other prime can occur to odd valuation in either factor (any such prime has no overlap), both factors must have kernel p and the product kernel would be 1. Consequently p≠q. More precisely, the two kernels at this deletion are p and pq, in one order or the other.

## Order calculation

Let β=1+t and t²=2 over F_p when 2 splits, or F_(p²) otherwise. The conjugate 1−t has product −1 with β. Thus Q_(4j)≡0 mod p implies β^(8j)=−1, and the order of β has 2-adic valuation exactly a+4. In the nonsplit case β^(p+1)=−1, so its order has 2-adic valuation v₂(p+1)+1. For nonsplit p≡3 or 5 mod 8 this is at most 3, impossible. Hence p splits, the order divides p−1, and 2^(a+4)|p−1.

Now choose the least prime divisor p of b. The odd part of the order divides b/p by β^(8j)=−1. It also divides p−1, so it must be 1: any prime in b/p is ≥p. Then β^(8·2^a)=−1, so p divides Q_(4·2^a). This proves the seed condition. The argument does not bound the number or size of the remaining index primes; the odd-start 2q branch and the full conjecture also remain open.
