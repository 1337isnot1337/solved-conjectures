# A cyclic EA(512)-additive (511, 7, 1)-design

The construction is NHLOCAL’s, developed with OpenAI ChatGPT (GPT-6.2). This is the repository’s exposition; [`check_steiner_511.py`](check_steiner_511.py) checks every claim below by direct computation.

## Definitions

A $(v,k,1)$-design is a set of $v$ points with a family of $k$-element blocks such that every pair of points lies in exactly one block. Following Buratti, Galici, Montinaro, Nakić and Wassermann, a design is **$`G`$-additive** if its points are elements of an abelian group $G$ and every block sums to $0$ in $G$. It is **cyclic** if some automorphism permutes all the points in a single cycle. EA(512) is the elementary abelian group of order 512, the additive group of $\mathbb F_{512}$.

**Theorem.** There is a cyclic EA(2⁹)-additive (511, 7, 1)-design.

## The construction

Let $\mathbb F_{512}=\mathbb F_2[X]/(X^9+X^4+1)$ and let $\alpha$ be the class of $X$. The powers $\alpha^0,\dots,\alpha^{510}$ are distinct and $\alpha^{511}=1$, so $\alpha$ is primitive and every nonzero element is $\alpha^e$ for a unique $e\in\mathbb Z/511$. Identify a block with its set of exponents. Let

```math
A=\{0,8,439,187,462,230,60\},\qquad B=\{0,76,97,265,318,500,423\},\qquad H=\{0,73,146,219,292,365,438\}.
```

The points are the $511$ nonzero elements of $\mathbb F_{512}$. The blocks are:

- the translates $2^jA+t$ for $0\le j<9$ and $t\in\mathbb Z/511$;
- the translates $2^jB+t$ for $0\le j<3$ and $t\in\mathbb Z/511$;
- the $73$ cosets $H+t$.

Here $2^jA$ multiplies every exponent by $2^j$ modulo $511$. The twelve sets $2^jA$ and $2^jB$ are the **base blocks**. There are $12\cdot 511+73=6205$ distinct blocks, each with $7$ points.

## Proof

**Zero sums.** Direct arithmetic in $\mathbb F_{512}$ gives $\sum_{a\in A}\alpha^a=\sum_{b\in B}\alpha^b=0$. Translating exponents by $t$ multiplies a block by $\alpha^t$, and multiplying exponents by $2$ applies the Frobenius map $x\mapsto x^2$. Both maps are additive, so they preserve zero sums. The set $`\{\alpha^h:h\in H\}`$ is the subgroup of order $7$ of $\mathbb F_{512}^\times$, the set of roots of $x^7-1$. Its sum is minus the coefficient of $x^6$ in $x^7-1$, which is $0$. So every block sums to zero in EA(512).

**Every pair in exactly one block.** The $12$ base blocks have $12\cdot 7\cdot 6=504$ ordered differences $x-y$ modulo $511$. These are exactly the $504$ residues outside $H$, each once. Take two points $\alpha^x\ne\alpha^y$ and put $d=y-x$. If $d\notin H$, then $d$ is the difference $b'-b$ of exactly one ordered pair in exactly one base block, and the unique block containing both points is that base block translated by $x-b$. If $d\in H$, then both points lie in the coset $H+x$, and in no translate of a base block. Hence every pair lies in exactly one block. As a count, $6205\cdot\binom72=130305=\binom{511}2$.

**Cyclicity.** Multiplication by $\alpha$ adds $1$ to every exponent. It maps every block family above to itself and permutes the $511$ points in one cycle. So it is an automorphism of order $511$ acting regularly on the points, and the design is cyclic. The block set is also invariant under the Frobenius map, which multiplies exponents by $2$.

This proves the theorem. The checker verifies each step independently of the arguments above: the primitivity of $\alpha$, the difference count, $6205$ distinct blocks, all $6205$ zero sums, all $130305$ pairs covered once, and invariance under multiplication by $\alpha$ and under squaring.

## Remarks

- Only the $73$ cosets of $H$ are subspaces (with $0$ removed). So the design is not a 2-analog of a (9, 3, 1)-design. This agrees with the source’s Theorem 5.3, which shows that such a 2-analog cannot be cyclic.
- The binary $q$-Steiner system $S_2[2,3,9]$ remains open; this construction does not bear on it.
