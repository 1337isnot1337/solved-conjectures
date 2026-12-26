# Power gain at squared logarithmic uniformity

For every real base $`b>1`$ there exist a real $`c>0`$ and a natural number $`N`$ such that for every natural number $`n\ge N`$ there exists a finite family $`\mathcal F`$ of subsets of $`X_n=\{i\in\mathbb N:i<n\}`$ satisfying the following three conditions.

**1.** For every $`A\in\mathcal F`$,
```math
      |A|=\left\lfloor(\log_b n)^2\right\rfloor_{\mathbb N}.
```

**2.** For all $`A,B,C\in\mathcal F`$, it is forbidden to have simultaneously
```math
      A\ne B,\quad A\ne C,\quad B\ne C,\qquad
      |A\cap B|=|A\cap C|=|B\cap C|.
```

**3.** The size bound is strict,
```math
      n^{\,2+c}<|\mathcal F|.
```

The exponent increment $`c`$ may depend on $`b`$ and is fixed before choosing $`n`$. The threshold $`N`$ may depend on $`b,c`$, and the family may vary with $`n`$. The assertion covers all sufficiently large $`n`$ for each fixed base.

## Conventions

Here $`\mathbb N=\{0,1,2,\ldots\}`$. For positive $`n`$, $`\log_b n=\ln(n)/\ln(b)`$, with the formal value $`\log_b 0=0`$. Square the real logarithm first, then take the natural-number floor, the greatest natural number at most that nonnegative square. The power $`n^{2+c}`$ is a real power of the real value of $`n`$, compared with the cardinality converted to a real. Nonemptiness follows from the strict bound without a separate hypothesis.

The family is a set, so copies of a member cannot increase its size. The forbidden configuration depends only on the three pairwise intersection sizes. Their equality is forbidden even when the intersections are different sets or when all three are empty. Repeated choices of a member are unrestricted.
