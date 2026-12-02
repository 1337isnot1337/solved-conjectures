# Exact equal divisor sums in prescribed residue classes

**Partial theorem.** Given any 50 arithmetic progressions of positive integers, there are two indices and infinitely many distinct common values of $\sigma$ on those two progressions. More generally, for every $h\ge2$ there is a finite $k(h)$ such that among any $k(h)$ progressions some $h$ have infinitely many common divisor sums. One can take $k(2)=50$. Under Dickson's conjecture for pairs of linear forms, **any two** prescribed progressions have infinitely many common divisor sums. In each construction the starts at a common value can be taken distinct.

Take a common multiple $M$ of the progression moduli and choose one representative $m_i\ge2$ from each. Put $Y=\prod_i\sigma(m_i)$ and $e_i=Y/\sigma(m_i)-1+MY$. Choose distinct primes $u_i\equiv1\pmod{MY}$ coprime to $m_i$, successively large enough that the divisor sums $S_i$ below are distinct. Dirichlet's theorem supplies these primes and all $e_i$ are positive. Set $b_i=m_i u_i^{e_i}$. Then $b_i\equiv m_i\pmod M$ and

```math
S_i=\sigma(b_i)\equiv\sigma(m_i)(e_i+1)\equiv Y\pmod{MY}.
```

Write $S_i=Yc_i$, so every $c_i\equiv1\pmod M$. Let $C=\prod_i c_i$ and $d_i=C/c_i$. These are distinct positive slopes, all 1 modulo $M$. Use the linear forms

```math
P_i(t)=d_i(Mt+2)-1.
```

At every prime dividing $M$ all the forms are 1. At any other prime one can choose $Mt+2\equiv0$ so all the forms are units. Thus the forms are jointly admissible, and pairwise determinants are nonzero since the $d_i$ are distinct. Ford's Lemma 2 gives $k(h)$ for which some fixed $h$ of the forms are simultaneously prime infinitely often, with $k(2)=50$. Dickson's two-form conjecture would give the same conclusion for any prescribed pair. [Ford, Lemma 2 and Appendix A](https://www.ford126.web.illinois.edu/wwwpapers/phink.pdf) · [Dickson, 1904](https://oeis.org/wiki/File:A_new_extension_of_Dirichlet%27s_theorem_on_prime_numbers.pdf)

For sufficiently large such $t$, each prime $P_i(t)$ exceeds $b_i$. Hence the starts $b_iP_i(t)$ belong to the prescribed progressions and all selected indices have the exact common successor

```math
\sigma(b_iP_i(t))=S_i(P_i(t)+1)=YC(Mt+2).
```

The affine functions $b_iP_i(t)$ are pairwise distinct as polynomials: equality of the leading coefficients would give $b_i d_i=b_j d_j$, whereupon equality of the constants would give $b_i=b_j$ and $d_i=d_j$. Thus their values are distinct for sufficiently large $t$, and the common successors grow without bound.

**Consequence.** A discrete-valued orbit invariant can assume at most 49 distinct values at its points of continuity in the congruence topology. Otherwise choose a progression on which the invariant is constant around each of 50 points with different values. Two of these progressions have a common successor, contradicting invariance. Conditionally on Dickson's conjecture the bound is one. These statements construct starts in given neighborhoods. Whether two given integers themselves have a common iterate remains [open](README.md).
