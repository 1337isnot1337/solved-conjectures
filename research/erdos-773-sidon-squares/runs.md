# Long arithmetic runs in arbitrary selections of square roots

Let $`A\subseteq[1,N]\cap\mathbb Z`$ and $`q,L`$ be positive integers. In each residue class modulo $`q`$, split $`A`$ into maximal runs with step $`q`$. Let $`M_L`$ be the number of elements in runs of **at least** $`L`$ terms, summed over all classes. A collision means two distinct unordered pairs of roots with equal sums of squares. We count a collision on four distinct roots by its underlying four-set.

## Two bounds

**Run bound.** For square-Sidon selections, uniformly in $`1\le q\le N`$ and $`\exp(100(\log\log N)^2)\le L\le N`$,

```math
 M_L \ll \frac{q}{\varphi(q)}\,\frac{N}{L}
 \tag{1}
```

once $`N`$ is sufficiently large. For arbitrary selections in the same range, if $`M_L`$ exceeds a sufficiently large absolute constant times the right-hand side, there are at least

```math
 c\,\frac{M_L^2 L}{N}\left(\frac{\varphi(q)}{q}\right)^2
 \tag{2}
```

four-set collisions in those runs.

**Logarithmic bound.** For fixed $`0\lt\varepsilon\lt1`$ and $`0\lt\delta\lt1/2`$, if $`\alpha=M_L/N\ge L^{-1/2+\delta}`$ and $`L\ge N^\varepsilon`$, there are at least

```math
 c_{\varepsilon,\delta}\,\alpha^4 N^2\log L
 \tag{3}
```

four-set collisions in the runs for sufficiently large $`N`$. The [rotation proof](rotations.md) gives the logarithm even when the step exceeds the square root of the ambient length.

For example a periodic selection on $`[N,2N]`$ at any period $`q\le N^{1-\varepsilon}`$ consists of runs of length at least $`\lfloor N/q\rfloor`$. Thus (1) limits its density to $`O(q^2/(N\varphi(q)))`$ if its squares are Sidon. At density $`N^{-o(1)}`$, (3) gives $`\alpha^4N^2\log N`$ as a lower bound. Apply the bounds with ambient endpoint $`2N`$ and a slightly smaller $`\varepsilon`$. The [earlier periodic theorem](periodic-masks.md) allows even the sparsest masks at smaller moduli. Neither periodicity nor alignment of runs in different classes is required here.

## Proof of (1) and (2)

Put $`U=\lfloor L/8\rfloor`$ and take

```math
 D=\{u: U/2\lt u\le U,\ (u,q)=1\}.
```

For each positive integer $`h`$ let $`S_h`$ consist of the $`u\in D`$ for which $`hu`$ occurs in a run of length at least $`L`$, at least $`U`$ steps from each end. Write $`s_h=|S_h|`$. Then $`h\le2N/U`$ whenever $`s_h>0`$.

In any such run of length $`l`$ and for any $`u\in D`$, the middle $`l-2U`$ terms include at least $`\lfloor(l-2U)/u\rfloor\gg l/U`$ multiples of $`u`$, by coprimality. Thus

```math
 \sum_h s_h \gg M_L |D|/U .
 \tag{4}
```

For any two $`u\lt v`$ in $`S_h`$ the pairs

```math
 (hu-qv,\ hv+qu),\qquad (hu+qv,\ hv-qu)
 \tag{5}
```

are in the selected runs and have the same squared norm $`(h^2+q^2)(u^2+v^2)`$. They differ as unordered pairs since the very largest entry is $`hv+qu`$. Thus $`s_h\le1`$ in the strong Sidon case, where equal summands are allowed. We obtain $`M_L\ll N/|D|`$ when $`D`$ is nonempty.

For a count on four distinct roots, omit the pairs with $`h(v-u)=q(v+u)`$. These are the only possible repetitions, since the first pair is strictly ordered and any overlap between the two pairs would force equality of the unordered pairs. At each $`h`$ at most $`s_h`$ choices are lost, since $`u`$ determines at most one $`v`$. Each ordered quadruple from (5) recovers $`u,v`$ from the differences across the two pairs and then recovers $`h`$. A four-set costs at most 24 orderings. When $`M_L|D|/N`$ exceeds a sufficiently large absolute constant, Cauchy–Schwarz in (4) therefore gives

```math
 \#\{\text{four-set collisions}\}
 \gg \sum_h s_h^2
 \gg \frac{M_L^2 |D|^2}{N U}.
 \tag{6}
```

Here is the uniform estimate for $`D`$. Put $`T=\log\log N`$. There are at most $`\log N/\log 2`$ distinct primes in $`q`$, so their reciprocal sum is at most $`2T`$ for large $`N`$ by comparison with a harmonic sum. Also $`\varphi(q)/q\ge e^{-4T}`$. Use the odd Bonferroni truncation at the first odd $`k\ge 20T`$. The omitted density is bounded in absolute value by

```math
 \sum_{j>k}(2T)^j/j! \ll (e/10)^k=o(e^{-4T}).
```

The error from rounding the counts of multiples in the retained terms is at most $`(1+\log N/\log 2)^k\le e^{30T^2}`$ for large $`N`$. Hence $`|D|\gg L\varphi(q)/q`$ uniformly in the stated range, proving (1) and (2).

## A consequence for every shift

If $`m=|A|`$ and the squares are Sidon, then uniformly over $`1\le q\le N`$,

```math
 |A\setminus(A+q)|\gg \frac{m^2}{N}\frac{\varphi(q)}{q}.
 \tag{7}
```

Assume $`m>0`$. By [Croot, Mao, Pohoata, Sheffer and Yip, Corollary 1.2](https://arxiv.org/abs/2606.17487v2), $`N/m\ge\exp(c\log N/\log\log N)`$ for some absolute $`c>0`$ and large $`N`$. Thus $`L=\lceil C N q/(m\varphi(q))\rceil`$ exceeds the threshold of (1). Taking the absolute constant $`C`$ large gives $`M_L\le m/2`$, also true if $`L>N`$. Each shorter run gives a distinct first term in the set difference. This proves (7) for large $`N`$, and reducing its constant covers the remaining finite range.

By [Behrend](https://pmc.ncbi.nlm.nih.gov/articles/instance/1078964/pdf/pnas01693-0039.pdf), even a set with no three-term progressions can have size $`N^{1-o(1)}`$. A restriction on long runs alone cannot decide the [unrestricted exponent question](README.md).

[Checks and sources](rotation-checks.md) · [Issue 1230](https://github.com/1337isnot1337/solved-conjectures/issues/1230)
