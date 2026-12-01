# How many low-bit strings survive the local congruence tests?

For each even gap write $g=4v+2b$ with $`b\in\{0,1\}`$. Fix a vector of $k$ consecutive quotients $v$. A bit string determines the offsets of the $k+1$ positions from the first, which has offset zero. Call a string admissible if those offsets miss at least one residue class modulo each prime. Every block of primes greater than $k+1$ has admissible offsets. The quantity below concerns allowable patterns. It gives no count of their occurrences among prime gaps.

**Proposition.** Let $F_1=F_2=1$ be the Fibonacci numbers. Among all quotient vectors of length $k$, the maximum number of individually admissible bit strings is exactly $F_{k+3}-1$. If the union of the offsets measured from the common first position must itself be admissible, the maximum is exactly $F_{k+2}$. Both maxima are attainable with the same prescribed quotient continuation of any length $L$, and with diameter $O((k+L+2)(\log(k+L+2))^8)$.

## The upper bound uses only the prime three

Translate an admissible string so that its positions avoid zero modulo three. Track the current position in the two remaining residues. From either state the two choices of the next bit give increments $4v$ and $4v+2$ modulo three. As $v$ varies modulo three, the three transition matrices, in a fixed ordering of the two states, are

```math
\begin{pmatrix}1&1\\0&1\end{pmatrix},\qquad
\begin{pmatrix}1&0\\1&1\end{pmatrix},\qquad
\begin{pmatrix}0&1\\1&0\end{pmatrix}.
```

Start the counting row at $(1,1)$ to allow either initial state. Each step either swaps its coordinates or adds one to the other, retaining one old coordinate. If their sorted values are at most $(u,w)$, with $u\le w$, the new sorted values are at most $(w,u+w)$. After $k$ steps their sum is at most $F_{k+3}$. If a swap occurs, only $k-1$ or fewer additions act on the sorted counts, giving at most $F_{k+2}$ paths. If no swap occurs, each gap has exactly one bit choice giving increment zero modulo three. The word consisting of these choices is counted from both starting states. Thus at most $F_{k+3}-1$ distinct words survive in either case.

For a jointly admissible family normalized at offset zero, use the same omitted residue and the same starting state for all words. The sorted initial counts are now $(0,1)$, giving at most $F_{k+2}$ paths.

## The construction attains the rate for all primes at once

First build increasing even centers $x_0,\ldots,x_{k+L}$ whose residues modulo four repeat $0,0,2,2$. Require all center spacings to exceed two and the union of all pairs $`\{x_i,x_i+2\}`$ to be admissible. Here is a short construction with the stated diameter.

Let $s=105$. Use the four centers $0,4s,6s,10s$ as a template, together with the translate by two of these four points. The eight distinct offsets form a set $D$ that misses a residue modulo every prime: the residues mod $2$ are even, those mod $3,5,7$ belong to $`\{0,2\}`$, and every larger prime exceeds eight.

Set $r=\lceil(k+L+1)/4\rceil$. For each odd prime $\ell\le8r$ choose one forbidden residue uniformly and independently. At each translate $4j+D$ the probability that all eight points survive equals

```math
\prod_{3\le\ell\le8r,\ \ell\ {\rm prime}}
  \left(1-\frac{\nu_\ell(D)}{\ell}\right)
\gg (\log(2r))^{-8},
```

where $\nu_\ell(D)$ counts the occupied classes. All the finitely many small-prime factors are positive. For large primes use $\nu_\ell(D)\le8$, the convergent reciprocal-square sum and Mertens' theorem for primes. Linearity of expectation gives a choice retaining at least $(10s+4)r$ translates among the first $O(r(\log(2r))^8)$ indices. Greedily keeping a translate and discarding later ones whose starts are within $10s+2$ leaves at least $r$ disjoint, ordered templates with space between their pairs. Every retained point avoids the forbidden classes. Their union over the $r$ selected templates has at most $8r$ points, so each larger prime misses a class as well. All points are even. Taking the first $k+L+1$ centers gives the required sequence, with the same residue pattern across template boundaries.

Start at $x_0$ and at center $i$ select $x_i+2e_i$, where $`e_i\in\{0,1\}`$. Relative to the all-zero path, the gap changes by $2(e_{i+1}-e_i)$. At base gaps divisible by four allow $e_{i+1}\ge e_i$. At base gaps congruent to two modulo four allow $e_{i+1}\le e_i$. Exactly these transitions keep the quotient $v$ unchanged. The two types alternate, starting with the first type. From $e_0=0$ the count after the first step is $(1,1)$ and alternating additions give $F_{k+2}$ paths after $k$ steps. Distinct paths from this fixed start have distinct gap vectors and hence distinct bit strings. Holding $e$ constant for the next $L$ steps extends every prefix without changing any quotient. Subtracting the fixed starting position preserves admissibility. This attains the joint maximum.

For the individual maximum allow both $e_0=0$ and $e_0=1$. Alternating additions starting at $(1,1)$ give $F_{k+3}$ paths. Two paths have identical gaps only when the differences of their state sequences are constant. The only distinct such pair consists of the two constant paths. Thus $F_{k+3}-1$ distinct strings remain, each inheriting admissibility from the union of centers and their translates by two. Each path can again continue with a constant state. Normalizing paths with different initial states translates their offsets by different amounts, which accounts for the distinction between the two maxima.

## Implication for the irrationality argument

Even with a common future vector of coarsened gaps, local admissibility permits exponentially many arrangements where rationality predicts two candidates for most actual starts of a fixed index phase. The modulus-three upper bound also shows that a model which allocates one unrestricted independent bit per gap assigns weight to impossible strings.

The prime-tuples conjecture for fixed admissible systems would give infinitely many occurrences of each of the finitely specified strings as consecutive primes. To see this, force every unselected integer strictly between the first and last chosen offsets to be composite by assigning it a separate prime larger than the diameter plus two. The Chinese remainder theorem gives a progression of translates. At primes dividing its modulus none of the selected linear forms vanishes; at every other prime the admissibility of the selected offsets is preserved by an invertible change of variable. Discard the finitely many translates at which a blocked composite candidate equals its assigned divisor. This argument gives neither control of starting ranks modulo a prescribed period nor a bound on the unprescribed tail. Both affect the [two-candidate bound](two-candidate-blocks.md).
