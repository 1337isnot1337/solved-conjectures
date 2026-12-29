# Entire functions that are bounded on a set and bounded away from zero off it

## Question

L. A. Rubel asked the following. It is Problem 2.54 in [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200) by Hayman and Lingham.

> Let $`E`$ be a closed set in $`\mathbb C`$, with the following properties: (1) there exists a transcendental entire function $`f(z)`$ that is bounded on $`E`$; and (2), there exists a transcendental entire function $`g(z)`$ that is bounded away from 0 on the complement of $`E`$. For each such set $`E`$, must there exist one transcendental entire function that is simultaneously bounded on $`E`$ and bounded away from 0 on the complement of $`E`$?

## Answer

[Sakari Toppila, Theorem 2 (1983)](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1) gave a negative answer. We give another construction.

**Theorem.** There is a closed set $`E\subset\mathbb C`$ with the properties (1) and (2) such that every entire function that is bounded on $`E`$ and bounded away from 0 on $`\mathbb C\setminus E`$ is constant.

So the answer is no. The set $`E`$ is a closed sector together with a sequence of extremely small discs on the opposite half-line.

## 1. The set

Let $`S=\{0\}\cup\{z:|\arg(-z)|\le\pi/4\}`$. Its complement is the sector $`W=\{z\ne0:|\arg z|\lt3\pi/4\}`$. For $`n\ge1`$ let

```math
x_n=4^n,\qquad\delta_n=\exp(-x_n^n),\qquad D_n=\{z:|z-x_n|\le\delta_n\},\qquad E=S\cup\bigcup_{n\ge1}D_n .
```

The discs $`D_n`$ are disjoint, lie in $`W`$ and have radii at most $`e^{-4}\lt\frac1{50}`$. Every bounded set meets only finitely many of them. So $`E`$ is closed.

*Property (1).* Let $`P(z)=\prod_{n\ge1}(1-z/x_n)`$ and $`f(z)=e^zP(z)`$. This is a transcendental entire function. We have $`\log|P(z)|\le\sum_n\log(1+|z|4^{-n})=o(|z|)`$ as $`z\to\infty`$. So there is a constant $`K_1`$ with $`|P(z)|\le K_1e^{|z|/2}`$ for all $`z`$.

On $`S`$ we have $`\mathop{\mathrm{Re}}z\le-|z|/\sqrt2`$, so $`|f(z)|\le K_1`$. Now let $`z\in D_n`$. The function $`P(\zeta)/(\zeta-x_n)`$ is entire. The maximum principle on the disc $`|\zeta-x_n|\le1`$ gives $`|P(z)|\le\delta_nK_1e^{(x_n+1)/2}`$. So $`|f(z)|\le K_1\exp(2(x_n+1)-x_n^n)`$, and this is bounded in $`n`$. So $`f`$ is bounded on $`E`$.

*Property (2).* Let $`g(z)=\prod_{n\ge0}(1+z2^{-n})`$. This is a transcendental entire function. Let $`z\in W`$ and $`t_n=|z|2^{-n}`$. The distance of $`-1`$ from the closure of $`W`$ is $`\frac1{\sqrt2}`$, so $`|1+z2^{-n}|\ge\frac1{\sqrt2}`$ for every $`n`$. If $`t_n\ge2`$, then $`|1+z2^{-n}|\ge t_n-1\ge1`$. At most two of the numbers $`t_n`$ lie in $`[\frac12,2)`$. The numbers $`t_n\lt\frac12`$ are, in this order, less than $`\frac12,\frac14,\frac18,\dots`$, and for them $`|1+z2^{-n}|\ge1-t_n`$. So

```math
|g(z)|\ge\frac12\prod_{j\ge1}(1-2^{-j})\gt0\qquad(z\in W).
```

Since $`\mathbb C\setminus E\subset W`$, the function $`g`$ has property (2).

## 2. No single function

Let $`h`$ be an entire function with $`|h|\le C`$ on $`E`$ and $`|h|\ge c`$ on $`\mathbb C\setminus E`$, where $`C\gt c\gt0`$. We show that $`h`$ is constant.

Let $`v=\log|h/c|`$ and $`A=\log(C/c)`$. The function $`v`$ is nonnegative and harmonic on the open set $`\mathbb C\setminus E=W\setminus\bigcup_nD_n`$. By continuity $`|h|\ge c`$ also holds on the boundaries of $`S`$ and of the discs $`D_n`$. So $`h`$ has no zeros there, and $`0\le v\le A`$ there. Let $`N_n`$ be the number of zeros of $`h`$ in $`D_n`$, counted with multiplicity.

**Step 1.** *$`N_n=0`$ for all large $`n`$.*

*Proof.* Let $`n\ge2`$. For $`\delta_n\le\varrho\le x_n/2`$ let $`I(\varrho)`$ be the mean of $`v`$ over the circle $`|z-x_n|=\varrho`$. The closed disc of radius $`x_n/2`$ around $`x_n`$ lies in $`W`$ and does not meet $`D_j`$ for $`j\ne n`$. So all zeros of $`h`$ in it are in the interior of $`D_n`$. By Jensen’s formula

```math
I(x_n/2)=I(\delta_n)+N_n\log\frac{x_n}{2\delta_n}\ge N_n\log\frac1{\delta_n}=N_nx_n^n .
```

We compare this with the value at $`ix_n`$. Consider the fixed domain

```math
Q=\{z:0.3\lt|z|\lt3.9,\ |\arg z|\lt3\pi/4,\ |z-1|\gt\tfrac14\}.
```

It is connected, and it contains the circle $`|z-1|=\frac12`$ and the point $`i`$. The scaled discs $`x_n^{-1}D_j`$ do not meet $`Q`$. Indeed $`x_n^{-1}D_n`$ lies in $`|z-1|\le\frac14`$, for $`j\lt n`$ all points of $`x_n^{-1}D_j`$ have absolute value less than $`\frac14+\frac1{50}`$, and for $`j\gt n`$ they have absolute value more than $`4-\frac1{50}`$. So $`z\mapsto v(x_nz)`$ is a nonnegative harmonic function on $`Q`$. By Harnack’s inequality in $`Q`$ there is a constant $`K_2`$ that does not depend on $`n`$ with $`I(x_n/2)\le K_2v(ix_n)`$.

The fixed domain $`\{z:\frac12\lt|z|\lt5,\ \frac\pi4\lt\arg z\lt\frac{3\pi}4\}`$ contains $`i`$ and $`4i`$ and does not meet any scaled disc $`x_n^{-1}D_j`$, since the points of $`D_j`$ have argument less than $`\frac\pi4`$ in absolute value. Harnack’s inequality in this domain gives a constant $`K_3\ge1`$ with $`v(ix_{n+1})\le K_3v(ix_n)`$ for all $`n\ge1`$. Together

```math
N_n\,4^{n^2}=N_nx_n^n\le K_2K_3^{n}\,v(4i)\qquad(n\ge2).
```

For large $`n`$ this is only possible if $`N_n=0`$. ∎

**Step 2.** *$`h`$ is bounded.*

*Proof.* Choose $`n_0\ge2`$ with $`N_n=0`$ for $`n\ge n_0`$, and put $`\varrho=x_{n_0}/2`$. For $`n\ge n_0`$ the function $`v=\log|h/c|`$ is harmonic in a neighbourhood of $`D_n`$. By the minimum principle it is nonnegative on $`D_n`$, and $`v\le A`$ on $`D_n`$ because $`|h|\le C`$ on $`E`$. So $`v`$ is a nonnegative harmonic function on

```math
W_\varrho=\{z\in W:|z|\gt\varrho\} .
```

It is continuous on the closure. On the two boundary rays $`v\le A`$. On the arc $`|z|=\varrho`$ it is bounded. So $`v\le A'`$ on the boundary of $`W_\varrho`$ for some $`A'\ge A`$.

With the branch of $`\zeta=(z/\varrho)^{2/3}`$ that is positive for $`z\gt0`$ the domain $`W_\varrho`$ is mapped onto $`\{|\zeta|\gt1,\ \mathop{\mathrm{Re}}\zeta\gt0\}`$, and $`w=\zeta-1/\zeta`$ maps this domain conformally onto the half-plane $`\mathop{\mathrm{Re}}w\gt0`$. A nonnegative harmonic function on a half-plane that is continuous on the closure and has bounded boundary values is the sum of $`k\mathop{\mathrm{Re}}w`$, with a constant $`k\ge0`$, and the Poisson integral of its boundary values. So

```math
k\mathop{\mathrm{Re}}w(z)\le v(z)\le k\mathop{\mathrm{Re}}w(z)+A'\qquad(z\in W_\varrho).
```

At the points $`z=x_n`$ with $`n\ge n_0`$ we have $`v(x_n)\le A`$, while $`w(x_n)\to+\infty`$. So $`k=0`$ and $`v\le A'`$ on $`W_\varrho`$. Hence $`|h|\le ce^{A'}`$ on $`W_\varrho`$. On $`S`$ we have $`|h|\le C`$, and $`h`$ is bounded on the compact set $`|z|\le\varrho`$. ∎

By Liouville’s theorem $`h`$ is constant. This proves the theorem. ∎

## Remarks

1. *Why it works.* Each disc $`D_n`$ alone is harmless: a function that is bounded on $`S\cup D_n`$ can have a zero in $`D_n`$, as $`f`$ does. A function that is also bounded away from 0 outside $`E`$ would have to be very large around $`D_n`$ if it had a zero in $`D_n`$, since $`D_n`$ is so small. Harnack’s inequality excludes this for large $`n`$. Without zeros the small discs force the function to be bounded on the whole half-line.
2. *The set $`S`$ alone.* The function $`g`$ of Section 1 is not bounded on $`S`$. But for $`S`$ in place of $`E`$ there is a single function with both properties. Take the Mittag-Leffler function $`E_{3/2,1}`$. For $`\mu=7\pi/8`$, [the expansions (6.10) and (6.11) of Haubold, Mathai and Saxena](https://arxiv.org/pdf/0909.0230v2#page=7) give $`E_{3/2,1}(z)=\frac23\exp(z^{2/3})+O(1/|z|)`$ for $`|\arg z|\le\mu`$ and $`E_{3/2,1}(z)=O(1/|z|)`$ for $`\mu\le|\arg z|\le\pi`$ as $`|z|\to\infty`$. The real part of the principal power $`z^{2/3}`$ is nonnegative on $`\overline W`$ and nonpositive on $`S`$. Thus the function is bounded on $`S`$ and bounded away from zero near infinity on $`\overline W`$. For each of its finitely many zeros $`a`$ in $`\overline W`$, including any on the boundary rays, multiply by $`(z+1)/(z-a)`$ once per multiplicity. The poles cancel, and the rational factor tends to 1 at infinity. The resulting transcendental entire function is still bounded on $`S`$ and is bounded away from zero on all of $`\overline W`$ by compactness on the remaining bounded part.

## Source

- W. K. Hayman and E. F. Lingham, [*Research Problems in Function Theory*](https://arxiv.org/pdf/1809.07200), 2018, Problem 2.54. The survey’s update overlooks the earlier solution.
- Sakari Toppila, [*Solutions of problems of Miller and Rubel*, Theorem 2](https://www.acadsci.fi/mathematica/Vol08/vol08pp369-370.pdf#page=1), Ann. Acad. Sci. Fenn. Ser. A I Math. 8 (1983), 369–370.
