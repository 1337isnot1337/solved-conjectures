# Prime powers forced into the difference

**Partial theorem.** Suppose $`x<y`$ start matching positive-integer blocks of length $`k\ge2`$. Put $`d=y-x`$. Then

```math
2^{\lfloor\log_2 k\rfloor}\mid d,\qquad
\mathop{\mathrm{lcm}}(1,\ldots,\lfloor k/2\rfloor)\mid d.
```

Every prime up to $`k`$ also divides $`d`$ by the elementary common-support condition. The two conclusions above control the *exponents* of the primes in $`d`$. In particular, if the smaller start is odd in a hypothetical length-three match, then $`4\mid d`$ as well.

For a position $`n`$ in the smaller block write $`Q(n)=(n+d)/n`$. Every prime dividing the numerator or denominator of this rational number divides $`d`$. All the ratios are positive.

## The power of two

Let $`e=v_2(d)\ge1`$. There cannot be two positions in the block of valuation exactly $`e-1`$ that are $`2^e`$ apart. On dividing those positions and their partners by $`2^{e-1}`$ we get odd integers $`A,A+2`$ opposite $`B,B+2`$, with matching supports and $`B-A\equiv2\pmod4`$.

Take the positive squarefree parts $`u`$ of $`AB`$ and $`v`$ of $`(A+2)(B+2)`$. Both are 3 modulo 4. They are coprime since their prime supports divide the coprime odd numbers $`A`$ and $`A+2`$, respectively. At any prime of $`u`$ the numbers $`A+2`$ and $`B+2`$ have the same nonzero residue, so $`v`$ is a nonzero square modulo that prime. Likewise $`u`$ is a nonzero square modulo every prime of $`v`$. Their two Jacobi symbols would both be one, contradicting quadratic reciprocity.

Any interval of $`2^{e+1}`$ consecutive integers contains two such positions, since they form one residue class modulo $`2^e`$. Thus $`k<2^{e+1}`$, proving the first claim. For an odd-starting triple with $`e=1`$, the first and third positions already supply the forbidden pair.

## The least missing prime power

We use the rational Hilbert product formula. For an odd prime $`q`$, the symbol of two $`q`$-adic units is one. If one argument is a unit with nonsquare residue, its symbol with an element of odd valuation is minus one. A square argument always gives one. A unit congruent to one modulo $`q`$ is a square locally for odd $`q`$; a unit congruent to one modulo eight is a square at two. The real symbol of two positive arguments is one. [Sutherland, Lecture 10, Hilbert symbols and reciprocity](https://math.mit.edu/classes/18.782/2013fa/LectureNotes10.pdf)

Suppose the least prime power failing to divide $`d`$ is $`M\le k/2`$. Its prime is odd by the first claim. Write $`M=p^{e+1}`$ and $`d=p^e c`$ with $`p\nmid c`$. Since $`p\le k`$, we have $`p\mid d`$ and $`e\ge1`$.

In the smaller block choose $`n`$ of valuation exactly $`e+1`$ at $`p`$. This is possible because $`k\ge2M`$ gives two consecutive multiples of $`M`$, at most one divisible by $`pM`$. From $`n`$ there is room on at least one side for all steps $`mp^e`$ with $`1\le |m|\le p-1`$ on that side. The nonzero residue classes of $`m`$ occur once there. The map $`m\mapsto 1+c/m`$ ranges over every residue except one (the value 1), so choose $`m`$ for which its value is a quadratic nonresidue. Put $`n'=n+mp^e`$.

At $`p`$, the ratio $`Q(n)`$ has valuation minus one. The ratio $`Q(n')`$ is a unit with residue $`1+c/m`$. Thus their Hilbert symbol is minus one at $`p`$. We verify that it is one everywhere else.

- At an odd prime $`q\ne p`$ outside $`d`$, both ratios are units by matching support.
- At an odd prime $`q\mid d`$, $`q\ne p`$, put $`b=v_q(m)`$. If $`b=0`$, then $`b<v_q(d)`$. If $`b>0`$, then $`q^{b+1}\le q\lvert m\rvert\lt p^2\le M`$, so minimality of $`M`$ again implies $`b<v_q(d)`$. Since $`v_q(n'-n)=b`$, at least one of $`n,n'`$ has valuation at most $`b`$. Its ratio is congruent to one modulo $`q`$.
- At two, let $`b=v_2(m)`$. The power $`2^{b+3}`$ is at most $`8(p-1)\le2p^2\le k`$. Hence it divides $`d`$ by the first claim. At least one of $`n,n'`$ has 2-adic valuation at most $`b`$ and its ratio is congruent to one modulo eight.
- Both ratios are positive at the real place.

The product of all symbols would be minus one. This contradicts Hilbert reciprocity, so every prime power through $`\lfloor k/2\rfloor`$ divides $`d`$.

## Scope

The result prescribes divisibility of a hypothetical difference. It does not produce an absolute bound on the block length: the difference may be a multiple of every prime power in the required range. The earlier lower bounds for the *size* of the difference and the new divisibility requirement can hold simultaneously. [Balasubramanian, Shorey and Waldschmidt, equations (1.3) and (1.4)](https://doi.org/10.1007/BF01952052)
