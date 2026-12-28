# Review of the aggregate power-sum inequality

## Source and reading

P. Erdős, *Problems and results on polynomials and interpolation*, in *Functions, Series, Operators* (Budapest, 1980), Colloq. Math. Soc. János Bolyai 35 (1983), 485–495, part I, item 3. The relevant display is **(2) on printed p. 488**. The scan, including the line across the page break, was checked visually. The page references below give the PDF page numbers in their fragments.

- On p. 487 the sequence is infinite and $`|z_j|=1`$ for all $`j`$. The supremum defining $`B_k`$ has no printed subscript. The absolute value encloses the prefix sum. Page image SHA-256 `290509d2ad6a229c35e613b1b9a0a792a825d9c6d9d182f3602012c2358a33c1`. <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=3>
- On p. 488 the sentence continues by allowing $`B_k`$ to be infinite for every $`k`$. This identifies the prefix length as the free index of the supremum. Page image SHA-256 `ba9bdd9b1aacf0309669be94a5442d1267d30d406239104eea007c552da2930c`. <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=4>

The hashes refer to the embedded JPEG streams, objects 21 and 27, from the opening to the closing JPEG marker. The source review recorded SHA-256 `6a9f2327fedbd5215789c4c29986b19fcfc4df45f6b0f7e49a5639f2f7262cce` for <https://users.renyi.hu/~p_erdos/1983-24.pdf>.

Renaming the bound index $`m`$, the definition and question are

```math
B_k=\sup_{m\ge1}\left|\sum_{j=1}^m z_j^k\right|,
\qquad
\sum_{k=1}^n B_k>c n\log n. \tag{2}
```

There is no threshold on $`n`$ in (2). The proof gives one absolute $`c=1/(2\pi)`$ for every sequence and every integer $`n\ge1`$, using natural logarithms. No distinctness or distribution hypothesis is needed. A change of logarithm base rescales the coefficient. Erdős gives the rotation example for sharpness in order. The assertion about openness immediately above the square-root bound refers to his individual linear conjecture.

## Nearby problems and prior work

**Products.** Display (1) on p. 487 uses $`A_j`$ for a maximum of a product on the unit circle. We use $`L_k`$ for the limit superior of the prefix moduli to avoid this clash. The same-title article from 1980 also discusses products, <https://www.renyi.hu/~p_erdos/1980-31.pdf#page=2> and <https://www.renyi.hu/~p_erdos/1980-31.pdf#page=3>.

**Individual frequencies.** On p. 488 Erdős credits J. Clunie and independently I. Kátai with a square-root lower bound. See his references on p. 489, <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=5>, Clunie’s bibliographic record <https://doi.org/10.1112/jlms/s1-42.1.133> and Kátai’s summary <https://real.mtak.hu/196525/1/cut_MATFIZ_17_1_1967_pp85_-_88.pdf#page=4>. The attribution to Clunie follows Erdős and later reports. The review did not obtain Clunie’s full text. Infinitely many large entries alone cannot force (2). A numerical sequence equal to $`k`$ at powers of two and one elsewhere has sum at most $`3n`$ through $`n`$. This example tests the inference only.

The linear prediction just above (2) concerns infinitely many $`k`$ with $`B_k>c_2 k`$. The related question at <https://www.erdosproblems.com/987> includes whether $`L_k=o(k)`$ is possible. B. Alexeev, M. Putterman, M. Sawhney, M. Sellke and G. Valiant prove that one sequence satisfies $`B_k=O(\sqrt{k\log(2k)})`$ for every $`k`$. Their $`A_k`$ denotes our $`B_k`$. They credit an internal OpenAI model. See *Short proofs in combinatorics, probability and number theory II*, <https://arxiv.org/pdf/2604.06609#page=1> and Theorem 3.1, <https://arxiv.org/pdf/2604.06609#page=8>. Their upper bound rules out the linear prediction and is compatible with (2).

**Common times.** Erdős attributes (3)–(5) on p. 488 to V. T. Sós. They concern large exponents at specified times and counts of exponents at a common time. The scan omits modulus bars in (3) and (4). Even interpreting the thresholds as bounds on moduli, the uniform upper bound just cited excludes arbitrarily high frequencies exceeding a fixed positive linear threshold for that sequence. None of these thresholds occurs in (2).

**Fixed tuples.** Display (6) on p. 488 changes to a finite tuple and an extremum over powers. The questions on p. 489 concern a total at a fixed final length under different modulus restrictions. See <https://users.renyi.hu/~p_erdos/1983-24.pdf#page=5> and J. Nistal and Codex (OpenAI), *The total modulus of the first power sums*, <https://conjectures.nist.al/papers/erdos-1983-total-power-sum/paper.pdf#page=1>. With all $`n`$-th roots taken once, the total at length $`n`$ is just $`n`$. The first $`n-1`$ sums vanish and the last equals $`n`$.

## Methods and dependencies

The finite argument uses the singular values of a difference matrix. Compare J. Matoušek, A. Nikolov and K. Talwar, *Factorization Norms and Hereditary Discrepancy*, Proposition 4.1, <https://arxiv.org/pdf/1408.1376#page=16> and <https://arxiv.org/pdf/1408.1376#page=17>. Here a free additive constant gives a rectangular difference matrix. The proof needs entrywise positivity of the inverse square root on the row space to combine its trace with the Fejér kernel.

Related earlier bounds for triangular sign matrices are due to J. Forster, N. Schmitt, H. U. Simon and T. Suttorp, <https://doi.org/10.1023/A:1022905618164>, section 6, also discussed at <https://proceedings.mlr.press/v37/neyshabur15.pdf#page=3>. One can recover the logarithmic order from the half-interval margin bound, with a loss in the coefficient. Evaluating the Fejér kernel at ratios of the points gives a large diagonal and a lower bound on every other entry. Summing increments over a short block and subtracting the midpoint across each diagonal jump gives the required triangular signs. The finite proof derives the logarithm directly.

For the weighted minimum, see the Hermite interpolation method of V. A. Yudin developed by H. Cohn and A. Kumar, <https://arxiv.org/pdf/math/0607446#page=24> and <https://arxiv.org/pdf/math/0607446#page=26>. The precise circle interpolation data appear through the quadrature and Hermite formulas of Boyvalenkov, Dragnev, Hardin, Saff and Stoyanova, <https://arxiv.org/pdf/1503.07228#page=11> and <https://arxiv.org/pdf/1503.07228#page=12>. In the prefix problem the polynomial acts on differences of indices. Its values on the roots of unity give the sharp lower bound. For attainment we must also choose an initial segment that cancels a prescribed shift. Komarov’s Theorem 1.1, <https://arxiv.org/pdf/1807.06499#page=2>, implies that such a segment can be chosen with all its points distinct. Our elementary construction allows repetitions. No priority is claimed for these general methods.

```text
Difference matrix spectrum and entrywise positivity
  + Fejér kernel on the first n powers
  -> weighted bound on root mean squares
  -> omitted weights and a harmonic sum estimate
  -> finite estimate (F)
       -> zero centers -> finite maxima -> Erdős (2)
       -> translated centers -> tail suprema -> limsup bound

Quadratic irrational rotation -> matching order for one sequence

Polygon interpolation -> contraction on differences
  + Fejér kernel and sampling at roots of unity
  -> finite estimate (T) -> weighted lower bounds
  + rotation and finite moment correction -> exact minima (W)
  -> two choices of polygon size -> asymptotic infima (U)
```

The paths to (2) and (W) are independent. The first needs no limiting argument. Neither proof assumes a result about discrepancy, sign matrices or spherical energy.

## Checks on the proof

- In (F) the matrix $`P`$ is entrywise nonnegative by a convergent series of nonnegative matrices. Positive definiteness alone would leave the off-diagonal signs undetermined. The kernel is nonnegative before any off-diagonal terms are dropped.
- The centered block includes the empty prefix, whose value after centering is $`-b_k`$. For a block after $`t`$, the choice $`b_k=-S_t(k)`$ restores the original prefixes. Sending $`t`$ to infinity retains a fixed positive margin over $`n\log n`$ in (F). At $`n=1`$ the right side in (2) is zero and $`B_1\ge1`$.
- Separate maxima need not coincide in time. For $`z_j=i^{j-1}`$, the pairs of moduli at frequencies one and two in a period are $`(1,1),(\sqrt2,0),(1,1),(0,0)`$. Thus the sum of suprema is $`\sqrt2+1`$ and the supremum of the sum is two.
- In (T) the extreme prefix indices are $`0`$ and $`N`$. There are $`N-2q+4`$ usable rows, including one at $`N=2q-3`$. The sampling calculation subtracts $`P(0)`$ from $`q p_0`$ and gives $`2D_q`$ before the kernel’s factor two is canceled.
- For $`q=2`$, $`P=1/2`$ and $`D_2=1/4`$. Start with the conjugate unit points having real part $`-1/4`$ and then alternate $`1,-1`$. The initial pair sums to $`-1/2`$. This gives $`L_1=1/2`$ and $`B_1=1`$. In particular (W) cannot hold verbatim for $`B_k`$.
- In (U) the larger polygon for the upper bound avoids counting both endpoint singularities in full. The optimizing sequences may vary. No equality classification, fixed-sequence optimum or optimal coefficient for the original suprema is needed.

## Review record and limits

On 26 December 2026 two separate OpenAI Codex reviews examined the same candidate with SHA-256 `dafc93d4225383075a995d6443d9180fbcaaa971154f62c8d5f7d773f1037fdb`. One checked the original Fourier proof and derived the finite matrix argument used here. The other checked the weighted theorem, including the multiplier, cutoff range, signs of the correction and order of limits. The present exposition adapts those arguments. Two further independent OpenAI Codex reviews checked the finite manuscript at SHA-256 `1b292c33393f0184c86a1c7e9fb1b52afb7a61514b8b5bcc110ba787558be008` and the weighted manuscript at SHA-256 `fc7b732241e83be7b04825c62a2df577cc472d0953b1261fc1c53778a9d9fdb2`. The latter then received attribution edits and a clarification about irrational rotations. These reviews preceded the [finite Lean proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/FORMALIZATION.md) and the [Lean proof of the two limsup results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-aggregate-power-sums/README.md#external-lean-proof-of-the-mission-goal). There is no external referee report or numerical input to the argument.

The initial search and a separate historical review compared the cited papers, problem lists, adjacent questions, repository records and indexed preprints. The search included the 1983 title and page, Clunie and Kátai, maximal prefix and Weyl sums, triangular matrices and regular polygon energy. Examples of records checked include Hayman and Lingham, problem 7.21, <https://arxiv.org/pdf/1809.07200#page=167>, and the formal statement for problem 987, <https://raw.githubusercontent.com/google-deepmind/formal-conjectures/main/FormalConjectures/ErdosProblems/987.lean>. The search identified no earlier proof of the precise aggregate statement in those sources. Forward citation lists were incomplete and some catalogue requests timed out. This is a bounded comparison, with no claim that the question remained open continuously from 1983 or that this proof has priority.

The work was coordinated under <https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8088897506>. The earlier reservation and release are recorded at <https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8088673282> and <https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-8088796974>. These entries record work assignments only.
