# Review of the exponent restriction for univalent Taylor series

OpenAI Codex and Cinna Davis · 26 December 2026

The notation and theorem numbers refer to <https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-herzog-piranian-univalent-series/PROOF.md>.

## The original quantifiers

Paul Erdős, Fritz Herzog and George Piranian announced their growing-gap example at the 1950 International Congress of Mathematicians, <https://users.renyi.hu/~p_erdos/1950-11.pdf#page=1>. Their paper *Schlicht Taylor series whose convergence on the unit circle is uniform but not absolute*, Pacific J. Math. **1** (1951), 75–82, <https://doi.org/10.2140/pjm.1951.1.75>, asks the question on p. 75 immediately after (2), <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=2>. The second construction concludes on pp. 81–82, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=8> and <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=9>.

The authors ask for a stronger **necessary** restriction on the sequence of exponents. Growing gaps are a feature of their example. The theorem applies whether or not those gaps grow. Their examples extend injectively to the closed disk. Injectivity in the open disk suffices for every estimate, and uniform boundary convergence supplies boundedness for the area argument. Finite area suffices for the local estimate. The divergence conclusions all assume failure of absolute convergence.

The positive degrees are counted once each after combining like powers. The linear coefficient is nonzero by injectivity, and the constant term can be removed by translation. Allowing extra indices with zero coefficients is harmless. Enlarging $`E`$ can only increase each $`S_J`$ and each count $`D(J)-D(i)`$ of occupied intervals between two fixed cutoffs. Thus it can only decrease $`R_J`$.

The density conclusion alone would allow the powers of two, whose reciprocal sum converges. The conjunction of (2) with the density bound is strictly stronger than (2), by the square-indexed blocks in Section 1. The weighted reciprocal test itself implies (2). The example in Section 3 passes both global conditions and fails this test. No sufficiency assertion is made.

## The role of injectivity

In *On the uniform but not absolute convergence of power series with gaps*, Erdős treats a question posed by Piranian without injectivity. See Theorems 1–3, <https://users.renyi.hu/~p_erdos/1952-09.pdf#page=2> and <https://users.renyi.hu/~p_erdos/1952-09.pdf#page=3>. If $`n_k`$ are the increasing members of any set with divergent reciprocal sum, then $`\liminf n_k^{1/k}=1`$, since an eventual geometric lower bound with ratio greater than one would make the sum finite. Thus Erdős's Theorem 1 already applies to these sets in the unrestricted problem.

The finite-area coefficient inequality by itself also permits every such support. For $`u_0=1`$ and $`u_n=1+\sum_{k\in E,\ k\le n}1/k`$, prescribe $`|a_n|=1/(nu_n)`$ on $`E`$ and zero off it. Then

```math
\sum_{n\ge1}|a_n|=\sum_{n\ge1}\frac{u_n-u_{n-1}}{u_n}=\infty,\qquad
\sum_{n\ge1}n|a_n|^2=\sum_{n\ge1}\frac{u_n-u_{n-1}}{u_n^2}\le1 .
```

Indeed $`u_n/u_{n-1}\le2`$, so the first sum dominates half the integral of $`1/u`$ from 1 to infinity. The second is bounded by the integral of $`1/u^2`$. Even $`|a_n|=o(1/n)`$ holds. These magnitudes illustrate why an individual coefficient estimate and finite area leave room for the excluded sets.

## Analytic input and the dyadic estimate

Bieberbach's second-coefficient and distortion inequalities are classical. See D. Beliaev, *Conformal Maps and Geometry*, the proof and equality case of Theorem 3.2.3 and the derivation of Theorem 3.2.8, <https://people.maths.ox.ac.uk/belyaev/TCC/lecture_notes.pdf#page=38> and <https://people.maths.ox.ac.uk/belyaev/TCC/lecture_notes.pdf#page=40>. The bound on the second coefficient is non-strict, as the Koebe function $`z/(1-z)^2`$ shows. The derivative-power method also appears in the proof of Theorem 15.1 in *Introduction to Univalent Functions* (spring 2015), pp. 71–72, <https://integraali.com/courses/univalent_functions/unis2015.pdf#page=71> and <https://integraali.com/courses/univalent_functions/unis2015.pdf#page=72>. That theorem credits J. Clunie and Ch. Pommerenke, *On the coefficients of univalent functions* (1967), <https://doi.org/10.1307/mmj/1028999659>, for a power saving over $`n^{-1/2}`$ on individual coefficients of bounded univalent functions.

For comparison, the weaker factor $`6/(1-r)`$ in the logarithmic derivative bound already gives some fixed doubling constant. Take $`r=e^{-8/N}`$. Then $`6r/(1-r)\le3N/4`$. Parseval applied to the full derivative series bounds the weighted tail $`T=\sum_{m\ge N}|b_m|^2r^{2m}`$ by $`9(H(N)+T)/16`$. Hence $`T\le9H(N)/7`$. As $`r^{2m}\ge e^{-32}`$ for $`N\le m\lt2N`$, this gives $`H(2N)\le(1+9e^{32}/7)H(N)`$. The support restriction comes from charging this factor only where a new coefficient can occur. Applying distortion to a Taylor truncation would require a separate injectivity argument.

Section 2 uses the sharper denominator $`1-r^2`$ and keeps the frequency dependence in the Parseval difference. On the interval $`1\le x\le2`$ the second derivative of its logarithmic weight is

```math
-\frac1{(x-\sqrt p)^2}-\frac1{(x+\sqrt p)^2}\lt0 .
```

Consequently the endpoint checks bound every intermediate weight from below. The arithmetic is $`21^4=194481`$, $`1+194481/3=64828\lt65536`$. The strict inequality matters twice. It gives $`d_E>1/16`$ and makes the ratio in the geometric summation of Section 3 strictly less than one.

The indexing follows the derivative. A coefficient of degree $`n=2^{j+1}`$ has derivative degree $`2^{j+1}-1`$, so it belongs in the increment ending at $`H_{j+1}`$. The first coefficient initializes $`H_0`$. The area estimate gives the summable sequence $`h_i=2^{-i}H_i`$ because $`\sum_{2^i\ge n}2^{-i}\le2/n`$. A maximizing index $`i`$ may serve several endpoints $`J`$. The associated counts $`D(J)-D(i)`$ are distinct only after restricting to occupied endpoints. The value zero is allowed, including when $`i=J`$. Bounding their total cost by a geometric series resolves this multiplicity without assuming any spacing between the maximizing indices.

## What the examples establish

The square-indexed support contains degree 1, has radius-one realizations with an injective continuous extension, and has gaps tending to infinity. The area and density conclusions concern all univalent functions supported there. The comparison function has absolutely summable coefficients, as it must.

The second example places almost all the reciprocal mass in blocks preceded by $`\lceil\log_2 k\rceil`$ empty intervals. At the endpoint of the block in $`B_{k^3}`$, the deficit is $`\max(0,\lceil\log_2 k\rceil-15)`$. Its ratio to $`\log_2(k^3+2)`$ tends to $`1/3`$. This explains why retaining all intervals below each logarithmic cutoff in Section 3 is weaker than requiring divergence of the weighted sum.

For Theorem 2 the absolute sum without weights is finite. The construction tests the exponent in the convergence estimate. Erdős, Herzog and Piranian already use positivity of the real part of the derivative to prove injectivity, <https://msp.org/pjm/1951/1-1/pjm-v1-n1-p07-s.pdf#page=5>. Here the choice of frequencies and the signs in the last interval of each group control the weighted sum.

1. The frequency interval $`[11N/8,13N/8)`$ retains the entire coefficient vector of $`W`$ in each signed sum. The fourth moment and the bound for the exceptional event give one choice of signs with both the supremum bound and the required sum of moduli. The different frequency sums may be dependent.
2. Multiplication within each group makes the squared norm grow by $`3/2`$ per cosine. Different groups enter the derivative additively on disjoint supports. The subsequent tiny coefficients fill only zero positions, leaving the terminal lower bounds intact. Each group uses multiples of $`2^r`$ before taking the primitive, so early small gaps do not recur.
3. At positive density the shift $`-\sqrt\ell`$ in the interval indices keeps the same limiting density and supplies $`T-dj_T=d\sqrt T+O(1)`$. This dominates the loss from the previous groups, of size $`T^{1/3}`$, and the logarithmic factors. At zero density the available term is $`T`$ itself. Theorem 1 justifies the continuity needed to pass the lower distance bound to the closed disk.

## Related gap theorems

J. J. Donaire, D. Girela and D. Vukotić proved that a univalent series with Hadamard gaps satisfies $`\sum n|a_n|\lt\infty`$. See *On the growth and range of functions in Möbius invariant spaces*, Section 5.1, Theorem 7, pp. 252–253, <https://doi.org/10.1007/s11854-010-0029-9> and <https://www.academia.edu/18995871/On_the_growth_and_range_of_functions_in_M%C3%B6bius_invariant_spaces>. They apply T. Murai's value-distribution theorem, <https://www.numdam.org/articles/10.5802/aif.820/>, to the zero-free derivative. An eventual ratio $`n_{k+1}/n_k\ge q>1`$ already gives finite reciprocal sum. In the square-indexed example the ratios of consecutive exponents within a block approach one, even as their differences tend to infinity.

D. Gaier sets aside the gap requirement in his first construction, p. 349, footnote 1, <https://doi.org/10.1007/BF01192931> and <https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN266833020_0057:00000353/full/740,/0/default.jpg>. His second paper considers convergence everywhere without uniform convergence on any arc. Its coefficient consequences on p. 456, footnote 2, follow from finite area, <https://doi.org/10.1007/BF01174161> and <https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN266833020_0058:00000460/full/740,/0/default.jpg>.

A. Eremenko and W. K. Hayman, *Univalent functions of fast growth with gap power series*, Theorem 1, <https://www.math.purdue.edu/~eremenko/dvi/hayman.pdf#page=2>, show why the upper limit matters for the general unbounded case. Put $`t_1=2`$, $`t_{k+1}=t_k^2`$ and use the integer intervals $`(2^{t_k},2^{t_{k+1}}]`$ with $`\epsilon_n=n^{-1/2}`$. The initial datum $`a_2=0`$ is interior since $`z+az^2`$ is injective for $`|a|\lt1/2`$. Their theorem gives infinitely many all-zero intervals and infinitely many intervals with every coefficient larger in modulus than $`\sqrt n`$. At their respective endpoints the occupied fractions are at most $`t_k/t_{k+1}`$ and at least $`1-t_k/t_{k+1}`$. The lower limit is zero and the upper limit is one. The large coefficients force unboundedness, outside the uniform boundary setting of the 1951 question.

## Scope of the source review

We checked the source question, later citations, related theorems on gaps and coefficient estimates, and public problem and formalization records. We found no earlier answer in the material we could verify. **Historical priority remains uncertain.** In particular, we could identify Tadeusz Świątkowski's *Sur les séries univalentes lacunaires*, Bull. Soc. Sci. Lett. Łódź **12**, no. 15 (1961), from the bibliographic records <https://api.zbmath.org/v1/document/3355417> and <https://platforma.bk.pan.pl/pl/search_results/473841?q%5Bsort_attributes%5D%5Bfield_name%5D=indexes.value.sort&q%5Bsort_attributes%5D%5Bfilter_field_name%5D=indexes.id&q%5Bsort_attributes%5D%5Bfilter_value%5D=2&q%5Bsort_attributes%5D%5Border%5D=asc>. We could not verify the hypotheses or conclusions of that paper.

The full statements in the following papers also need comparison before any priority claim.

- W. K. Hayman, *Mean p-valent functions with mini-gaps*, <https://doi.org/10.1002/mana.19690390409>.
- B. G. Eke, *On multivalent functions with gap series*, <https://doi.org/10.1002/mana.19700430124>.
- D. H. Hamilton, *The coefficients of univalent functions with minigaps*, <https://doi.org/10.1112/blms/14.2.103>.

For Ch. Pommerenke, *Lacunary power series and univalent functions*, <https://doi.org/10.1307/mmj/1028999133>, and the Clunie–Pommerenke paper cited above, we relied on later accounts for the relevant statements. The proof makes no separate claim of novelty for distortion estimates, the use of Parseval, products of cosine factors or random-sign estimates.

Separate OpenAI Codex reviews examined the occupied-interval argument, the improved constant, the weighted reciprocal condition, its separation examples and the weighted endpoint construction. These checks concern the underlying mathematical arguments. They do not constitute external refereeing or formal verification.
