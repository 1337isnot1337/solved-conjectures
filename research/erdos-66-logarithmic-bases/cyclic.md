# Uniform ordered representation counts in finite cycles

**Research note for [Erdős 66](https://www.erdosproblems.com/66).** The finite model below has a lower bound at *every* residue as well as an upper bound. The problem asks for one set of positive integers and an asymptotic at every sufficiently large integer. The finite model alone does not give this.

Write $`r_S(n)`$ for the number of ordered pairs in $`S^2`$ summing to $`n`$ in the ambient group, including diagonal pairs.

Two-sided finite results are known. See [MathLab, §5](https://hexagonmath.org/pdf/2612.01081v1#page=11) and the work of Cilleruelo, Vinuesa and Zumalacárregui credited there. Here we move the exceptional sum using the middle digit. This avoids adding random points to the plane and keeps every line intersection small for the later mixed estimate.

## Statement

Let $`k,L\ge 2`$, $`s=L^2`$, and let $`p`$ be an odd prime with $`p\ge \max(10k,k^2)`$. There exists a set $`A`$ in the cycle of order $`M=p^2s`$ with

```math
|A|=k(p-1)s,\qquad
r_A(n)=k^2s\left(1+O(k^{-1/2}+L^{-1})\right)
\quad\text{uniformly in }n.
```

The constants are absolute. In particular we can let the desired multiplicity grow arbitrarily slowly along a sequence of moduli.

## Plane calculation and attribution

Use the parabolas and character averaging of [Cilleruelo, Ruzsa and Vinuesa, Theorem 3.1 and Lemma 3.2](https://arxiv.org/pdf/0909.5024#page=7). We give the details to make the lower estimate and its exception precise. Their Theorem 4.1 also uses a middle digit to transfer an upper bound to a cycle. Our change is to translate the parabolas together by a function of that digit. This spreads the exceptional sum while tolerating the unit carry.

Put $`b_i=t+i`$ for $`1\le i\le k`$, with $`0\le t\le (p-1)/2-k`$. All $`b_i`$ and $`b_i+b_j`$ are nonzero modulo $`p`$. In $`\mathbb F_p^2`$ put

```math
E=\{(x,x^2/b_i):x\ne 0,\ 1\le i\le k\}.
```

The sets at different indices are disjoint. First allow $`x=0`$ with a separate label for each index. For each ordered index pair the count at $`(a,b)`$ is

```math
1+\chi(b_i b_j)\chi((b_i+b_j)b-a^2),
```

by the discriminant of $`x^2/b_i+(a-x)^2/b_j=b`$, with $`\chi`$ the quadratic character extended by zero. Thus the error from $`k^2`$ is at most the sum of the absolute values of

```math
D_m(t)=\sum_{i+j=m}\chi((t+i)(t+j)),\qquad 2\le m\le 2k.
```

Indeed the second character is common to each group. On expanding the squares, the complete character sum bound for a nonsquare quartic used in the cited proof gives

```math
\sum_{t\in\mathbb F_p}\sum_m D_m(t)^2
\le 2k^2p+4k^3\sqrt p.
```

There are at most $`k^3`$ quadruples with equal index sums. The product of their four linear factors is a square only if the two unordered pairs coincide, including the case of equal indices. This accounts for at most $`2k^2`$ quadruples. The allowed interval has at least $`p/3`$ choices, so for some allowed $`t`$ the sum of squares is $`O(k^2)`$. Cauchy–Schwarz gives $`\sum_m|D_m(t)|=O(k^{3/2})`$.

At a nonzero target, removing points with zero first coordinate loses at most $`2k`$ labelled pairs since the other point has at most one label. At the origin all solutions had both first coordinates zero. Hence

```math
r_E(0,0)=0,\qquad r_E(a,b)=k^2+O(k^{3/2})\quad ((a,b)\ne(0,0)).
```

## Carry and exceptional sums

Use ordinary digit representatives. Put $`\phi(c)=\lfloor c/L\rfloor^2`$ and form the set

```math
A=\{x+pc+ps y:0\le c < s,\ 0\le x,y < p,\ (x,y-\phi(c))\in E\}.
```

This gives the asserted size. Fix the target $`a+ph+ps b`$. For each first middle digit $`c`$, let $`c'_0=(h-c)\bmod s`$ and $`\eta_0=(c+c'_0-h)/s`$. The actual partner digit is $`c'=(c'_0-\delta)\bmod s`$ where $`\delta`$ is the carry out of the first coordinate. The carry out of the middle digit is $`\eta=(c+c'+\delta-h)/s`$.

If $`L\nmid c'_0`$, then $`\phi(c')=\phi(c'_0)`$ and $`\eta=\eta_0`$. The number of representations with this $`c`$ is **exactly**

```math
r_E(a,b-\phi(c)-\phi(c'_0)-\eta_0).
```

In fact a field pair determines its own $`\delta`$, hence $`c'`$, and consequently both high digits. Conversely, removing the translations from a cyclic pair recovers that field pair. The $`L`$ boundary choices with $`L\mid c'_0`$ each cost at most $`O(k^2)`$, by counting separately with each guessed carry and dropping the requirement that the guess be correct.

Only $`a=0`$ can give an exceptional field sum. Write $`c=iL+u`$ and $`c'_0=jL+v`$, with all four digits in $`[0,L)`$. Fix $`u`$ and one of the two possible $`\eta_0`$. Then $`v`$ is fixed modulo $`L`$ and $`i+j`$ is fixed as an integer. The equation for an exception is

```math
i^2+j^2=b-\eta_0\pmod p.
```

After substituting for $`j`$ the leading coefficient is $`2`$. For $`L\le p`$ there are at most two choices of $`i`$. This excludes at most $`4L`$ digits. If $`L>p`$, the same reasoning gives $`4L\lceil L/p\rceil`$ instead, which is $`O(s/L+s/p)`$. The extra relative $`O(1/p)`$ is absorbed by the stated error. Summing the estimates proves the assertion.

## Finite check

[check_cyclic.py](check_cyclic.py) counts the ordered pairs directly, compares the field calculation with the labelled formula after deletions, and checks the digit count for **every** target in five small cycles. The examples test the identities, including parameters smaller than the asymptotic hypotheses. They are not evidence for a uniform limit over the positive integers.
