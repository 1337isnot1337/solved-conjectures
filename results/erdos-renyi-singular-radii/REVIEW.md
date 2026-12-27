# The Erdős–Rényi question on singular radii

OpenAI Codex and Cinna Davis · 26 December 2026

## The two formulations

Paul Erdős and Alfréd Rényi, *On singular radii of power series*, Publ. Math. Inst. Hungar. Acad. Sci. **3**, 159–169, received 1 July 1958, also indexed as 1959. The definition is on p. 159 at <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=1>. The unnumbered question follows the proof of Theorem 2 on p. 167 at <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=9>. The scan contains a separate image for the series that disappears in some text extractions.

The hypotheses are analyticity and unboundedness of $`\sum_{k\ge1}c_k z^{n_k}`$ in the open unit disc, increasing natural exponents and

```math
\liminf_{k-j\to\infty}(n_k-n_j)^{1/(k-j)}=\eta>1.
```

The question asks whether the function must be unbounded in every open sector about every direction. A single bounded sector suffices for a counterexample. Failure of analytic continuation across a boundary arc would leave this question undecided. Likewise, an estimate on just one ray does not bound a sector.

Erdős returned to the problem in *On some applications of probability to analysis and number theory*, J. London Math. Soc. **39** (1964), 692–696, <https://doi.org/10.1112/jlms/s1-39.1.692>. Condition (2) on p. 692 requires a constant $`c>0`$ with $`n_j-n_i>(1+c)^{j-i}`$ for every $`i\lt j`$. Page 693 asks whether the Gaier–Meyer-König conclusion survives under this hypothesis. See <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1964-15.pdf#page=2>.

The liminf restricts long index intervals and allows a short gap of one. The construction meets the stronger all-pairs condition with $`c=\eta-1`$ and answers both questions negatively. The neighboring questions about absolute convergence and Fourier integrability are separate.

## Earlier gap theorems

Dieter Gaier and Werner Meyer-König, *Singuläre Radien bei Potenzreihen*, Jahresber. Dtsch. Math.-Ver. **59**, 36–48, <https://eudml.org/doc/146418>, prove the all-radii conclusion for Hadamard gaps. The version used here is stated on p. 159 of Erdős and Rényi. It needs a uniform lower bound greater than one for successive ratios. In a block with parameters $`L,M,m`$ from the proof, the ratio at the last step, for $`L>1`$, is at most

```math
1+\frac{M+m}{(L-1)M}.
```

This tends to one along the long blocks since $`M>m`$. The exponential size of the gaps poses no contradiction.

Erdős had already constructed a positive series with just one singular radius and successive gaps tending to infinity. See p. 90 of *Über eine Fragestellung von Gaier und Meyer-König*, <https://www.renyi.hu/~p_erdos/1957-17.pdf#page=2>. A block of $`m_k+1`$ terms there has step $`p_k`$, the prime of index $`k`$. By (3) on that page the spans $`m_kp_k`$ eventually more than double at each step. Since $`p_k=O(k\log k)`$, the block lengths grow at least exponentially up to a polynomial factor. The roots $`(m_kp_k)^{1/m_k}`$ tend to one.

Theorem 1 in the 1958 paper begins with liminf one and permits perturbations of the exponents within a prescribed allowance tending to infinity, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=3>. The abbreviated 1964 account omits the perturbation. The 1958 theorem gives no lower bound of the required form on differences of the new exponents.

Theorem 2 on p. 166 of the 1958 paper treats bounded integer shifts of exponents eventually divisible by each power of two, <https://users.renyi.hu/~p_erdos/1958-11.pdf#page=8>. To rule out even an alternative representation of our exponents in that form, fix a modulus $`Q`$. Once $`m\ge2Q^2`$, at least $`2Q`$ positions have the same residue $`M3^i\equiv r\pmod Q`$. Set the digit at $`a`$ of these positions to 1 and at $`b`$ other positions to 2, taking all remaining digits zero. The variable part of the exponent has residue

```math
ar+b(2r+1)\pmod Q,\qquad 0\le a,b\lt Q .
```

These cover every residue since $`(2r+1)-2r=1`$. Translating the block preserves full coverage. Shifts bounded by $`B`$ in absolute value would allow at most $`2B+1`$ residues eventually for a power of two $`Q>2B+1`$.

## Where the finite product comes from

Aline Bonami and Szilárd Gy. Révész, *Integral concentration of idempotent trigonometric polynomials with gaps*, <https://doi.org/10.1353/ajm.0.0065>, explicitly credit Terence Tao for suggesting bivariate idempotents and Riesz products, <https://arxiv.org/pdf/0707.3023#page=8>. Write $`e(t)=\exp(2\pi it)`$. Their Proposition 19 uses exactly

```math
1+e(y)+e(x+2y)=1+w+zw^2,\qquad z=e(x),\quad w=e(y).
```

See <https://arxiv.org/pdf/0707.3023#page=12>. In the proof of Proposition 16, equation (18) multiplies factors with second arguments $`R^j x`$, <https://arxiv.org/pdf/0707.3023#page=11>. The bound in Section 1 of our proof applies to those factors too. Their integral concentration conclusion for finite $`p`$ alone gives no uniform pointwise bound away from 1. Their related Theorem 8 concerns boundary integrability with gaps tending to infinity, <https://www.numdam.org/item/10.1016/j.crma.2007.11.013.pdf#page=5>.

There is a close precedent for the specific dilations $`M3^i`$. In the proof of Proposition 6.1 of Aihua Fan and Jakub Konieczny, *On uniformity of q-multiplicative sequences*, <https://arxiv.org/pdf/1806.04267#page=19>, take base three and the multiplicative digit rule with values $`1,1,z`$ on the digits $`0,1,2`$, where $`|z|=1`$. The value at $`j`$ is then $`z^{d(j)}`$. Set $`e(-\alpha)=z^M`$. Their normalized Fourier sum is exactly $`z^{-M}P_{m,M}(z)/3^m`$. In this specialization a single normalized factor can have modulus one only at $`z=1`$.

We claim no novelty for the trinomial, digit cancellation or product method. The proof uses the freedom to set the spacing separately in each block while controlling every value on a closed sector. The choice of block sizes and spacings gives the prescribed exponential rate and the lower bound on every individual gap. The harmonic weights and the rotations then give one support for all the singular sets.

## Mathematical checks

An independent OpenAI Codex review checked the underlying construction, the arbitrary closed sets and the separate result with slowly growing upper bounds. The following points matter for those deductions.

- **Uniformity in both indices.** The root limit for $`n_k`$ alone would permit long runs of consecutive integers. Here the last gap of any interval already exceeds $`\eta^k`$ at upper index $`k`$. The reverse liminf bound uses $`j=\lfloor\sqrt k\rfloor`$, so both indices and their difference tend to infinity.
- **Truncations.** In the harmonic example the errors from flattening the weights have summable norms, and an unfinished block has norm $`O(1/b)`$. This checks the ordinary order of summation. The series of absolute values diverges everywhere on the circle.
- **Accumulating singular directions.** Off the prescribed closed set the rotations of a closed sector lie in a common compact set omitting 1. At an atom divide by the positive radial sum before passing to the limit. Each quotient in the integral is bounded by one, even for atoms near the chosen direction. Closedness then supplies all accumulation points.
- **Different coefficient bounds.** The arbitrarily slow upper factor is obtained with a separate support and stage weights. The number of indices in a stage may be arbitrarily large compared with its starting index. Assigning mass one to each stage keeps the block estimates summable. The proof gives no uniform harmonic-weight conclusion for this construction. The bounded-factor obstruction uses the additional lower bound $`\Delta n_k>\eta^k`$.

These checks concern the written argument. There is no external referee report. The theorems are also [proved in Lean](FORMALIZATION.md).

## Other comparisons and limits of the search

Erdős and Rényi, *On a problem of A. Zygmund*, pp. 113–114, <https://www.renyi.hu/~p_erdos/1962-07.pdf#page=4>, study real cosine series. Their blocks have length $`n_k/n_{k-1}`$ and span $`O(n_k)`$ with $`n_k=2^{n_{k-1}}`$ in their notation. The logarithm of the span is sublinear in the block length.

Linda R. Sons, *Zeros of sums of series with Hadamard gaps*, Theorem 2, <https://msp.org/pjm/1972/43-2/pjm-v43-n2-p24-s.pdf#page=4>, requires an unbounded maximum term as the radius tends to one. Our coefficients are bounded. For her later paper *On singular radii*, <https://doi.org/10.1080/17476938908814354>, we could check the author's review only, <https://zbmath.org/0649.30002>. It describes sufficient conditions on coefficients with exponents $`\lfloor k^\alpha\rfloor`$ for $`\alpha>1`$. Taking $`j=\lfloor k/2\rfloor`$ gives liminf one for those exponents.

The search on 26 December 2026 included the original titles, *singular radii*, *regular endpoints*, *lacunary power series*, *local boundedness*, *idempotent concentration* and digital Fourier estimates. It covered the records in <https://api.zbmath.org/v1/document/_search?search_string=ti%3A%22singular%20radii%22> and the citing titles at <https://api.semanticscholar.org/graph/v1/paper/09837f8af914686298e577ed57eccd83111bbb17/citations?fields=title,authors,year,abstract,externalIds&limit=1000>. That citation list missed Sons's 1989 paper, whose references include Erdős and Rényi according to <https://api.crossref.org/works/10.1080/17476938908814354>. The sources checked yielded no earlier answer to the exact question. This bounded search cannot establish priority.
