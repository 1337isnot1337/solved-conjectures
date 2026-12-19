# Exact CRT coefficient lattice for progression witnesses

**Erdős dot 2, 2026-12-06.** This tightens the [fixed-step reduction](subpower-barrier.md) and tests the short-CRT-residue approach. It neither settles #145 nor changes the positive interval/moment drafts.

Let $a+iJ$ be the pairwise coprime terms of a fixed-step progression, with $a>J>0$, $\gcd(a,J)=1$, and $m_i\mid a+iJ$. One may put $m_i=p_i^2$, $q_i$, or any selected coprime divisors. Write $M=\prod_i m_i$. For degree at most $d\ge1$ define the integer coefficient lattice

```math
\Lambda_d=\{A\in\mathbb Z[T]_{\le d}:\ A(i)=0\bmod m_i\text{ for all selected indices }i\}.
```

It has index $M$, since constants alone surject onto the product of residue rings by CRT. More precisely, write $E(A)=J^d A(-a/J)\in\mathbb Z$. Because $J$ is invertible modulo each $m_i$ and $a+iJ=0\bmod m_i$,

```math
\Lambda_d=E^{-1}(M\mathbb Z),\qquad
\ker E=(a+JT)\mathbb Z[T]_{\le d-1}.
```

The kernel equality is Gauss's lemma for the primitive polynomial $a+JT$. The map $E$ is onto $\mathbb Z$, because two components of its coefficient vector are $J^d$ and $(-a)^d$, whose gcd is one. Thus the quotient by the kernel is exactly $M\mathbb Z$, with no minor or primitivity conjecture.

Use sup norm on coefficients and put $S=\sum_{j=0}^d a^jJ^{d-j}$, so $S\asymp_{d,J}a^d$. Every nonkernel vector has sup norm at least $M/S$. Every nonzero kernel vector has sup norm at least $a$: its lowest nonzero coefficient is $a$ times the lowest nonzero coefficient of its integer quotient. The $d$ kernel vectors $(a+JT)T^j$ for $0\le j<d$ are independent and have sup norm $a$.

There is also a nonkernel vector of norm at most $M/a^d+(a+J)/2$. Start with any integer vector $B$ with $E(B)=M$ and the real vector $F=(-1)^d(M/a^d)T^d$ with the same evaluation. Express $B-F$ in the real kernel basis $(a+JT)T^j$ and subtract the nearest integer combination of that basis. The residual coefficients change by at most $(a+J)/2$ from $F$, since each coefficient receives at most one contribution of size $a/2$ and one of size $J/2$.

In particular when $M>S a$, the first $d$ successive minima are **exactly** $a$; the last lies between $M/S$ and $\max(a,M/a^d+(a+J)/2)$. As $a\to\infty$ with fixed $J,d$, the last is $M/a^d$ up to relative error $O(J/a+a^{d+1}/M)$. No geometry-of-numbers argument using only these linear evaluation congruences can produce an independent coefficient vector below this scale: the first $d$ short vectors are precisely explained by the already known root.

This identifies the failure in a tempting approach to the #145 reduction: putting more independent prime witnesses into the evaluation congruences makes $M$ larger, but it does not give a second small polynomial of bounded degree. An argument that manufactures such a polynomial must use information not present in this lattice, such as an additional constraint connecting the prime/cofactor values to the fixed offset indices. The result does not show the witness patterns exist.

## Exact phase diagnostic

The accompanying [enumerator](probe_progression_crt.js) exhausts all ordered distinct prime tuples in its small dyadic windows at the fixed stride $J=L=36$ and verifies every reported winning representative against the individual prime-square congruences and $a\equiv1\bmod36$. It enumerated 1,134,390 tuples with lengths 3–5. Across the eleven nonempty rows, the smallest observed positive representative divided by the reciprocal of $\sum_{\text{tuples}}1/(LQ)$ ranged from approximately 0.359 to 3.484. That normalization is the independent-phase spacing heuristic, not an independence claim. No representative was at most $P^k$ in its [P,2P) window; the heuristic expected counts below that threshold were already very small, so this absence has essentially no evidentiary force for the needed uniform exclusion. These short patterns do not simulate a polynomial-length squarefree gap.
