# A normal reference can miss slow binary power sums

For a binary word $`v`$ let $`v(z)=\sum_{i<n}v_i z^i`$, with bits indexed in increasing order of the powers. Write $`Y_n(z)`$ for the number of values taken by the $`2^n`$ binary words, and $`I_n(v,z)`$ for minus the natural logarithm of the probability of the particular value $`v(z)`$ under independent fair bits. A normal binary sequence has limiting frequency $`2^{-h}`$ for every prescribed string of $`h`$ consecutive bits.

There is one computable normal sequence $`v`$ with the following property. Fix **any** nontorsion algebraic unit $`\beta`$ with logarithmic Mahler measure $`H=\ln M(\beta)<\ln2`$. On infinitely many dyadic intervals $`X<p\le2X`$, a proportion at least $`c_\beta>0`$ of the primes have a multiplier $`x`$ of order greater than $`\sqrt p`$ satisfying, at the original width $`n=\lceil\log_2p\rceil`$,
```math
             I_n(v,x)=n\ln2,\qquad
             \ln Y_n(x)\le (H+o_\beta(1))n.                                 \tag{1}
```
Here $`v`$ in $`I_n`$ means its prefix of length $`n`$. The prescribed word has a unique representation at every one of these marks. Lehmer's explicit Salem unit has $`M=1.17628\ldots`$, so its dyads give a ratio of prescribed surprisal to log support at least $`\ln2/\ln(1.17628\ldots)-o(1)>4`$. If Lehmer's conjecture fails, this same fixed sequence has $`I_n(v,x)=n\ln2`$ and $`\ln Y_n(x)=o(n)`$ on at least $`X^{1-o(1)}`$ high-order prime examples in infinitely many dyads. [Lehmer's Salem polynomial](when-random-interleaved-power-progressions-first-collide.md)

For comparison, normality does give an upper bound when the complex source is held fixed. At any fixed block length $`h`$, the probability of a given full endpoint is at least the product of the probabilities of its successive block endpoints, since the blocks are independent. A normal word has the uniform limiting frequencies of the aligned $`h`$-blocks (equivalently, it is normal in base $`2^h`$). The possible incomplete block costs at most $`h\ln2`$. Consequently $`\limsup_n I_n(v,\beta)/n\le H_h(\beta)/h`$, where $`H_h`$ is the Shannon entropy of the $`h`$-bit endpoint. The fixed-source lattice count below then gives an upper bound $`H`$ upon taking $`h\to\infty`$. In (1) the finite marks instead come from radicals of growing degree.

## Constructing the reference

List all monic irreducible integer polynomials of nontorsion units so each occurs infinitely often. Such a list is computable by factoring and testing cyclotomicity. Start with any fixed nonempty binary prefix of length at least four. At the next step let $`N`$ be its length and let $`P`$ be the next polynomial on the list. Put $`K=\mathbb Q[T]/(P)`$ and denote the class of $`T`$ by $`\beta`$. Take the first prime $`d\ge N^2+2`$ for which $`P(T^d)`$ is irreducible. For all sufficiently large primes $`d`$ this holds: otherwise a proper factor of $`T^d-\beta`$ over $`K`$ gives a root product $`u\in K`$ with $`u^d=\beta^j`$ for $`0<j<d`$. Bézout would give a $`d`$-th root of $`\beta`$ in $`K`$, impossible for unbounded $`d`$ by Northcott's theorem. Thus the new multiplier $`\alpha`$ with $`\alpha^d=\beta`$ has degree $`d`$ over $`K`$. [Full-degree radicals and independent coordinates](the-exact-size-exponent-of-a-forward-trap-at-radical-roots.md#minimum-entropy-and-the-coordinate-decomposition)

Extend the previous prefix to a word $`W`$ of length $`d`$. Fill its new part by repeating a binary de Bruijn cycle of order $`m=\max(1,\lfloor(\log_2 N)/2\rfloor)`$, starting at a specified origin. One can take the lexicographically first cyclic word with each $`m`$-bit pattern occurring exactly once cyclically; existence follows from an Euler tour on the directed graph of overlapping $`(m-1)`$-bit strings. Its period is $`2^m\le\sqrt N`$.

Choose a rational linear functional $`f:K\to\mathbb Q`$ with $`f(1)>0`$ and $`f(\beta^j)\ne0`$ for $`0\le j<d`$. Searching integer coefficient vectors in the power basis finds one, since finitely many proper hyperplanes cannot cover the open half-space. Form the new prefix of length $`n=d^2`$ from $`d`$ rows of length $`d`$. Row $`j`$ is $`W`$ when $`f(\beta^j)>0`$ and the bitwise complement of $`W`$ otherwise, for $`0\le j<d`$. The first row is $`W`$, so all prefixes nest. The searches and bit operations define a single computable infinite sequence.

For normality fix a pattern length $`h`$. Eventually $`h\le m`$. On any initial piece of the repeated de Bruijn cycle, the count of any $`h`$-bit pattern differs from its uniform prediction by $`O(2^m+h)`$: every complete cyclic period gives the exact frequency. The previous prefix occupies at most $`N/d`$ of $`W`$. Therefore the frequency errors on whole rows tend to zero uniformly, including complemented rows. The junctions between complete rows add at most $`h/d`$ to the frequency error. In particular every completed stage has vanishing error. For any intermediate prefix of length between $`N`$ and $`d`$, the old part has this vanishing error and the extra discrepancy is $`O(2^m+h)=o(N)`$. After a full row, any last partial row of length at least $`N`$ obeys that same prefix estimate or its complemented version; a shorter one contributes at most $`N/d`$. This proves normality at all prefix lengths.

## Why the selected word is unique

Write the radical coordinates as $`\sum_{i<d}z_i\alpha^i`$ with $`z_i\in K`$. On coordinate $`i`$ take the functional $`f`$ if $`W_i=1`$ and $`-f`$ if $`W_i=0`$, then sum these functionals. At site $`i+dj`$ its value on $`\alpha^{i+dj}`$ is $`(2W_i-1) f(\beta^j)\ne0`$. The unique bit word maximizing this linear functional takes precisely the sites with positive value. That word is exactly the constructed prefix, so its endpoint has probability $`2^{-n}`$. This works with complex conjugates of arbitrary arguments.

For fixed $`\beta`$, one has $`\ln Y_d(\beta)\le dH+O_\beta(\ln(2d))`$. Indeed all sums belong to the lattice $`\mathbb Z[\beta]`$ in its conjugate embeddings; the coordinate at $`\sigma`$ is bounded by $`d\max(1,|\sigma\beta|^{d-1})`$. Enlarge this box by a bounded fundamental cell and take its volume, counting complex coordinates twice. The $`d`$ independent radical coordinates give
```math
      \ln Y_{d^2}(\alpha)=d\ln Y_d(\beta)
                       \le d^2H+O_\beta(d\ln(2d)).
```

Now fix a listed $`\beta`$ with $`H<\ln2`$ and use its infinite subsequence of stages. Take $`X=2^{d^2-1}`$. Every prime in the dyad has $`n=d^2`$. If a signed polynomial $`F`$ of width $`n`$ is nonzero at $`\alpha`$, its nonzero integral norm has magnitude at most
```math
        n^{d[K:\mathbb Q]}\exp((n-1)H)\lt X
```
for all sufficiently large stages on this subsequence. Here $`M(\alpha)=M(\beta)`$ by the full radical degree. Thus the complete word partition, including the unique maximizing word, is preserved by every degree-one reduction in the dyad.

A fixed positive proportion of the dyadic primes split in the normal closure of $`K`$. After removing a vanishing proportion of all primes in the dyad, their reductions $`y`$ of $`\beta`$ have order greater than $`\sqrt{2X}`$ by the norm sieve and Ford's shifted-divisor estimate. Brun–Titchmarsh also removes only a vanishing proportion by excluding $`p\equiv1\pmod d`$. At each remaining prime the $`d`$-th power map is bijective, so the unique root $`x^d=y`$ has the same order. Its evaluation defines a reduction of $`\mathbb Z[\alpha]`$, since $`P(T^d)`$ is the monic minimal polynomial. This proves (1) with a proportion depending only on the fixed $`\beta`$. [High-order reductions and the moving radical sieve](how-large-a-forward-affine-trap-must-be-at-moving-radical-roots.md#preserving-the-freely-chosen-digits-at-a-prime)

If units $`\beta_j`$ with $`H_j\to0`$ exist, select progressively later stages from each of their infinite subsequences. Take the $`j`$th dyad large enough that the support error per digit is at most $`1/j`$ and the positive proportion for this particular unit gives at least $`X^{1-1/j}`$ primes. The reference sequence was fixed before choosing the units or the dyads.
