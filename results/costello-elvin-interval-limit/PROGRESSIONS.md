# Monochromatic progression densities on intervals and cycles

This page gives two applications to [Erdős 1186](https://www.erdosproblems.com/1186). The first is a consequence of the [profile theorem](PROOF.md). The second uses the separate [paired-scale construction for Erdős 176](https://github.com/1337isnot1337/solved-conjectures/blob/db57e3e7516b3cda426febf13514066915a094fd/research/erdos-176-proportional/PAIRED-SCALES.md), which we cite at its research commit. The dependence of the minimum density on $`k`$ is still open. We claim no additional solved problem here.

## Comparisons at particular lengths

[Parrilo, Robertson and Saracino](https://arxiv.org/abs/math/0609532) bounded the three-term density below by $`1675/32768`$ and above by $`117/2192`$. [Carlos Toledo’s report](https://carlostoledo.co/reports/delta3.html) claims the upper value is exact and credits Star Fleet Math with an earlier public claim by July 2026. The normalization counts a progression once, with positive common difference.

[Chandler Snively’s October paper](https://aixiv.online/pdf/2610.02762#page=1) reports a Lean formalization of Toledo’s argument for length three. The [final declaration](https://github.com/dreadpiratechan/erdos-1186/blob/0b0155ead09841892690b9f9c469d1ff0edaff4c/lean/Erdos/Proofs/P1186ExFinal.lean#L21-L28) gives $`\delta_3=117/2192`$. The [source notes](https://github.com/dreadpiratechan/erdos-1186/blob/0b0155ead09841892690b9f9c469d1ff0edaff4c/README.md#L29-L51) distinguish this adaptation from Snively’s separate lower bound of $`14324135/268435456`$. The paper credits the AI systems used for those proofs. We checked the statement at the tagged release without replaying the build.

For length four, [@tunaovul’s certificate](https://github.com/tunaovul/erdos1186-delta4-certificate/blob/378a0dbb7849d388ad5ca65e3480ade84cede8d6/PROOF.md#L1-L7) gives a proposed lower bound above $`0.0047`$. [Max Marquardt](https://github.com/incrediblecrab/armchair-mathematics/blob/86b93c52dfdad2a52f9aec28e0dea82f6edc87c4/results/erdos-1186/README.md#L66-L96) reports interval upper bounds for several fixed lengths. We have not checked these certificates here.

For comparison, Sonny’s [first archive](https://doi.org/10.5281/zenodo.24632701) and [packing argument](https://doi.org/10.5281/zenodo.25430834) report lower bounds of $`1230461/9531180832`$ and more than $`1/933`$, respectively, counting increasing progressions and dividing by $`n^2`$.

**Colorings with few runs.** [Yi Yu, Theorem 1](https://zenodo.org/records/24704370/files/ext_erdosproblems_1186_erdos_1186_sc_ext1.pdf#page=1) restricts the minimization to colorings with at most $`B`$ maximal monochromatic intervals. For $`k\ge2`$ and $`1\le B\le2k-2`$ the limiting density in this class is $`1/(2(k-1)B)`$. The unrestricted minimum may choose colorings whose number of runs grows with $`n`$.

The profile theorem below gives existence of the limit for each fixed length. The circle coloring gives an upper bound as the length grows. Neither step requires a proposed value at a specific length.

## 1. Fixed length

Let $`A(n,k)`$ be the minimum, over two-colorings of $`[n]`$, of the number of monochromatic progressions $`a,a+d,\ldots,a+(k-1)d`$ with $`d\ge1`$. For every fixed $`k\ge2`$ we have

```math
 A(n,k)=(\delta_k+o(1))n^2.
```

In particular the liminf in the definition of $`\delta_k`$ is a limit. Impose all the zero second differences on an ordered $`k`$-tuple. The number of monochromatic solutions for any coloring is twice its positive-step count plus $`n`$, by reversal and the constant tuples. The total number of solutions is $`n^2/(k-1)+O_k(n)`$. Thus $`\delta_k`$ is the infimum of the constant-word proportion in (1) of the main proof divided by $`2(k-1)`$.

Equivalently, for $`C`$ a two-color template of period $`q`$, take uniform $`u,v\bmod q`$. Then

```math
 \delta_k=\inf_C
 \int_{\substack{x>0,\ t>0\\ x+(k-1)t\le1}}
 \mathbb P_{u,v}\left(
 C(u+iv,x+it)\ \text{is constant for }0\le i\lt k
 \right)\,dx\,dt.
```

This is a countable infimum of rational numbers. Each table has an elementary evaluation using areas of polygons. No convergence rate for a search over the tables is inferred.

## 2. A circle coloring

For each fixed $`0<\varepsilon<1`$ and all sufficiently large $`k`$, there is a finite union of intervals on the circle giving a two-coloring $`X`$ by signs. There is an integer $`M`$ with

```math
 M\ge\exp(c_\varepsilon k^{3/2}/\sqrt{\log k})
```

for a constant $`c_\varepsilon>0`$, such that **for every real start** $`x\bmod1`$ one has

```math
 \left|\sum_{i=0}^{k-1}X(x+it)\right|\lt\varepsilon k
 \quad\text{if}\quad
 \min_{1\le h\lt k}\|ht\|_{\mathbb R/\mathbb Z}
 \ge\frac{1}{2M}.
 \tag{1}
```

Intervals may have either endpoint convention, including singleton intervals. In particular the set of exceptional steps has measure at most $`(k-1)/M`$, by measure preservation under integer multiplication.

**Proof.** In the [fixed-length proof, Sections 1–4](https://github.com/1337isnot1337/solved-conjectures/blob/db57e3e7516b3cda426febf13514066915a094fd/research/erdos-176-proportional/PAIRED-SCALES.md) take $`B=k`$, $`D=\lfloor\gamma\sqrt{k/\log k}\rfloor`$ for small enough fixed $`\gamma>0`$, $`Q=k^{\lfloor D^2/4\rfloor}`$, and $`M=Q^D`$. Use the labels there with the vector of phases

```math
 y_0(x)=\{(x,Qx,\ldots,Q^{D-1}x)\},\qquad
 y_j(x)=\{k^j y_0(x)\}.
```

They are piecewise constant as labels on a finite partition into intervals and points. Indeed the coordinates before binning are piecewise affine and the squared norms are piecewise quadratic with finitely many relevant integer and bin boundaries. The word count in Section 2 applies verbatim to these torus progressions. In its notation $`f_i=0`$, and $`x_l,v_l`$ are the fractional vectors for the starting point and step multiplied by $`k^l`$. Congruence (4) there only needs integer scale factors and integer positions.

For a gap $`1\le h\lt k`$ write $`u=\|ht\|_{\mathbb R/\mathbb Z}`$. Under (1), choose the smallest $`0\le j\lt D`$ such that $`Q^j u\ge1/(2Q)`$. It exists since $`u\ge1/(2Q^D)`$, and $`Q^j u\le1/2`$ by minimality or by $`j=0`$. Hence some coordinate of the phase difference at that gap has circle distance at least $`1/(2Q)`$. This replaces exactly the use of (5) in Section 3 of the cited proof. All three-visit lift congruences hold with zero rounding error, so the slope bound (6) and the quadratic contradiction there apply. Every word under (1) has label multiplicities at most two.

The same finite union bound in Section 4 now signs the labels simultaneously for all these words, including those from irrational steps. Finally $`\log M=(\gamma^3/4+o(1))k^{3/2}/\sqrt{\log k}`$. This proves (1).

## 3. Counting consequences

Choose a prime $`M<p<2M`$ by Bertrand's postulate and color the integers by $`X(n/p)`$. Every step not divisible by $`p`$ meets (1), since $`p>k`$. Every step divisible by $`p`$ gives a constant word. For this one coloring, for all $`n`$,

```math
 A(n,k)\le\sum_{j\ge1}(n-(k-1)jp)_+
 \le \frac{n^2}{2(k-1)p}.
```

The second inequality compares a decreasing function with its integral starting at zero. Taking, for example, $`\varepsilon=1/2`$ gives for large $`k`$ an absolute $`c>0`$ with

```math
 \delta_k\le
 \frac{\exp(-c k^{3/2}/\sqrt{\log k})}{2(k-1)} .
```

The same circle coloring also works for **every** prime $`p\ge k`$ by restriction to the $`p`$-grid. For each $`1\le h\lt k`$ multiplication by $`h`$ permutes the nonzero residues. At most $`p/M`$ of them have circle distance strictly below $`1/(2M)`$ after division by $`p`$, by counting positive integers strictly below $`p/(2M)`$ at the two ends. Thus among ordered pairs of a start and a nonzero step in $`\mathbb Z/p\mathbb Z`$ the proportion with discrepancy at least $`\varepsilon k`$ is at most

```math
 \frac{(k-1)p}{(p-1)M}.
```

If $`k\le p\le 2M`$ the proportion is zero. These bounds include monochromatic progressions.

The primary interval question appears in [Erdős, 1980, p. 93, display (7)](https://users.renyi.hu/~p_erdos/1980-03.pdf#page=5). The [September 2026 van der Waerden paper](https://github.com/openai/math/tree/main/preprints/Quantitative-Superexponential-Bounds-for-van-der-Waerden-Numbers-September-23-2026) already constructs cyclic colorings without nonzero-step monochromatic progressions. Periodic repetition of such a construction already gives a superexponential saving over the random bound. Here the exponent and the uniform treatment of a positive fraction of both colors come from the paired scales.
