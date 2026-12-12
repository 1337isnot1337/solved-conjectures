# A parity test on disjoint binary supports

Adopt the [notation and hypotheses of Theorem 3](README.md#binary-fields-at-the-first-possible-valuation). Thus $`n=2r+1`$, $`r\ge1`$, $`g=2^{r+1}`$. Let $`m=2^n-1`$ and use representatives in $`[0,m-1]`$. Write $`\mathrm{wt}`$ for binary digit sum. Define
```math
 \mathcal K=\{(i,j): 1\le i,j\lt m,\ i+dj\equiv0\pmod m,\quad
              \mathrm{wt}(i)+\mathrm{wt}(j)=r+1\}.
```

**Criterion.** If some pair $`(\alpha,\beta)`$ is the coordinatewise disjoint union of two members of $`\mathcal K`$ in an odd number of unordered ways, the spectrum must be symmetric. Here union and disjointness refer to the supports of the binary digits separately in each coordinate. This criterion presupposes three values. It does not certify three-valuedness.

**Proof.** If the spectrum is asymmetric, [Theorem 3](README.md#binary-fields-at-the-first-possible-valuation) gives $`u+v\equiv0\pmod4`$. Since $`G(a)`$ takes values $`0,u,-v`$, one must have
```math
 G(a)^2\equiv uG(a)\pmod4
 \qquad(a\in F^\times).
```

Work in the unramified extension of the 2-adic integers with residue field $`F`$. Denote the Teichmüller character by $`\omega`$ and write $`e=d^{-1}\bmod m`$. Expand $`G(a)=\sum_{i=0}^{m-1}b_i\omega(a)^i`$. Since $`m`$ is odd, this expansion and its inverse both preserve congruences modulo four. The constant coefficient is $`w/m`$, which is even. For $`i\ne0`$ let $`j=-ei\bmod m`$. Substitution in the sum gives
```math
 b_i=\frac{\tau(\omega^{-i})\tau(\omega^{-j})}{m g},
 \qquad \tau(\chi)=\sum_{x\in F^\times}\chi(x)\psi(x).
```
Indeed, summing first over the spectral argument gives the factor $`\omega(x)^i\tau(\omega^{-i})`$ for nonzero $`x`$, and then we substitute $`x^d`$. These Gauss sums are fixed by the unramified Frobenius because squaring permutes $`F`$ and preserves $`\psi`$. Hence they lie in $`\mathbb Z_2`$. By the Stickelberger valuation in [Katz, Langevin, Lee and Sapozhnikov, proof of Lemma 2.9](https://arxiv.org/pdf/1608.04047#page=7),
```math
 \nu_2(b_i)=\mathrm{wt}(i)+\mathrm{wt}(j)-(r+1).
```
In particular the odd coefficients correspond exactly to $`\mathcal K`$.

At the specified pair $`(\alpha,\beta)`$, both coordinates are positive. Neither can have all $`n`$ digits present, since the other has at least two digits and the total is $`n+1`$. The relation $`\alpha+d\beta\equiv0\pmod m`$ holds. Thus $`\nu_2(b_\alpha)=r+1\ge2`$.

The coefficient of $`\omega^\alpha`$ in $`G^2`$ is the cyclic convolution at $`\alpha`$. A diagonal term cannot come from an odd coefficient because doubling rotates digits without changing their weight. A pair of distinct indices contributes zero modulo four unless both coefficients are odd, in which case the unordered contribution is two modulo four. Two such indices summing to $`\alpha`$ force the corresponding second coordinates to sum to $`\beta`$ modulo $`m`$. The total binary weight is preserved, so there are no carries in either coordinate. Indeed a carry, including one around the cyclic boundary, reduces the number of digits equal to one. Thus these pairs are exactly the disjoint unions in the statement. The square has coefficient two modulo four whereas $`uG`$ has coefficient zero. This is a contradiction.

## Finite check

Run `python3 check.py` in this directory. The [script](check.py) enumerates invertible exponents in odd binary degrees three through thirteen up to Frobenius and inversion. Both operations preserve the minimum in Lemma 2.9 and the parity test, by a digit rotation and a swap of coordinates respectively. For every orbit at valuation $`r+1`$ the script finds an odd disjoint union. There were 1, 2, 5, 10, 24 and 29 such orbits in order of increasing degree. The check tests the combinatorial condition without assuming that the exponents are three-valued. It gives no conclusion beyond the tested range unless the criterion is separately verified.
