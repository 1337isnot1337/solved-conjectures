# A three-state test on the next half-gaps

Write $h_i=(p_{i+1}-p_i)/2$ for $i\ge2$ and $b_i=h_i\bmod2$. The following consequence of the carry recurrence asks about one binary label and a feature taking just three values, for every rank. The number of feature values is independent of the length used to approximate the tail and of a hypothetical denominator. Only the first two future half-gaps need their low bits.

For an integer $L\ge2$ set

```math
W_{n,L}=\frac{h_{n+1}}2+\frac{h_{n+2}}4+
  \sum_{j=2}^{L-1}\frac{h_{n+1+j}-b_{n+1+j}}{2^{j+1}},
\qquad
c_{n,L}=\left\lfloor\frac32 W_{n,L}\right\rfloor\bmod3.
```

**Proposition.** Take $L(n)=\lceil4\log_2(n+2)\rceil$ and write $c_n=c_{n,L(n)}$. If the prime series is rational, there exist positive integers $t,n_0$ and a function $D$ from rank classes modulo $t$ and the three feature values to $`\{0,1\}`$ such that

```math
b_n=D(n\bmod t,c_n)\qquad(n\ge n_0).
```

Consequently it would prove irrationality to show that for each $t$ there are arbitrarily late pairs of ranks in the same class modulo $t$, with equal $c_n$ and opposite $b_n$. One such pair per cutoff suffices. The earlier [scalar minority criterion](https://erdosproblems.ai/wiki/research/prime_binary_new_attack/prediction_overlap) retains a dyadic scalar with up to $2^{L+1}$ values. Here the price for the three-value feature is conditioning on the starting rank modulo the unknown period.

## Proof

Use $U_i=\sum_{j\ge0}h_{i+j}/2^{j+1}$ and $f_i=U_i-\lfloor U_i\rfloor$. As in the [block argument](two-candidate-blocks.md), rationality of $S$ makes $f_n$ eventually periodic and

```math
b_n\equiv\lfloor 2f_n\rfloor-\lfloor U_{n+1}\rfloor\pmod2.
```

The omitted low bits have total weight strictly below $1/4$. The remaining tail is nonnegative, so

```math
0\le U_{n+1}-W_{n,L}\lt \tfrac14+2^{-L}U_{n+L+1}.
```

The prime number theorem gives $p_i\ll i^2$, hence $U_i\ll (i+1)^2$ by summing a geometrically weighted quadratic. With the specified $L(n)$, the final term is eventually less than $1/12$. Modulo two, the feature puts $W_{n,L}$ in a half-open arc of length $2/3$ starting at $2c_{n,L}/3$. Extending it to the right by $1/3$ thus puts $U_{n+1}$ in the fixed half-open arc

```math
[2c_{n,L}/3,\ 2c_{n,L}/3+1)\pmod2.
```

This arc contains exactly one of $f_{n+1}$ and $f_{n+1}+1$ modulo two, since they are opposite points. Its choice determines $\lfloor U_{n+1}\rfloor\bmod2$. At a fixed eventual rank phase both $f_n$ and $f_{n+1}$ are fixed, proving the assertion.

For the shorter choice of a common $L$ on a dyadic block of indices, $2^{-L}U_{n+L+1}\ge1/12$ occurs on only $O(2^{-L}\log N)$ of the starts in $[N,2N)$ if $L+1\le N$. This follows from the mean-tail estimate in the block argument. In that version one must beat the exceptional count.

**Limit of the deduction.** The prime number theorem in progressions controls individual prime residues. Shiu gives arbitrarily long strings in one reduced class. Neither assertion describes the joint distribution of $b_n$ and $c_n$ at equal rank phases. That joint occurrence is the unproved step. [Shiu](https://doi.org/10.1112/S0024610799007863)

For a direct check on actual primes, take every rank from 65,536 through 131,071. With the guard above, the counts for low bits zero and one were respectively (9,594, 12,413) in state zero, (9,400, 12,470) in state one, and (9,294, 12,365) in state two. Subdivision by rank modulo 2, 8, 31 or 64 gave 28,288 minority labels in each case. These counts concern one finite interval. The [checker](three_state_check.py) also verifies the semicircle calculation on 4,080 exact rational test inputs.
