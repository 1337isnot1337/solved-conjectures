# Komornik’s upper gap conjecture

**Partial theorem.** Form all finite sums of powers of a real number $`q>1`$, starting with the zeroth power and using integer digits from 0 through $`m\ge1`$. List the distinct sums in increasing order. Throughout $`1\lt q\le\sqrt{m+1}`$, the consecutive gaps tend to zero if and only if $`q`$ is not a Pisot number.

The new case is a non-Pisot base whose square is Pisot. For example, the gaps tend to zero for binary digits at the square root of the golden ratio. The [proof](square-pisot.md) separates even and odd powers. More generally, for a Pisot number $`1\lt\beta\le m+1`$ and the corresponding digit set of sums $`X`$, the gaps in $`X+\lambda X`$ tend to zero for positive $`\lambda`$ outside $`\mathbb Q(\beta)`$. Inside the field the distinct points are uniformly separated.

**Almost every binary base up to 1.543689…** Let $`\kappa`$ be the positive root of $`q^3(q-1)=2`$. The [sparse remainder argument](sparse-remainders.md) proves that the gaps also vanish for Lebesgue-almost every $`q`$ in $`[\sqrt2,\kappa]`$. For each base with vanishing gaps, every point strictly between 0 and $`1/(q-1)`$ has a binary expansion containing every finite binary word.

**Every interior point without exact overlaps.** If $`1\lt q\lt(1+\sqrt5)/2`$ and distinct binary words of the same length give distinct finite sums, then **every** $`x\in(0,1/(q-1))`$ has a binary expansion containing all finite words. This includes all rational and transcendental bases in the interval. The [proof](universal-expansions.md) bounds how much a porous set grows when translated by finitely many shifts. It gives approximation after a bounded choice of rescalings. The gap conjecture requires approximation at the original scale.

**What remains open.** [Akiyama and Komornik, Section 7, Question (2)](https://arxiv.org/pdf/1103.4508v1#page=14) asks for vanishing binary gaps for every non-Pisot base below the golden ratio. The pointwise assertion is still open on the exceptional set at or below $`\kappa`$ and above $`\kappa`$ up to the golden ratio.

**Lean status:** none. The proofs are written and author-checked. The finite checks cover [three sample nets](check-squares.py), [five signed words](check-sparse.py) and [the translation and branching examples](check-universal.py). See the [source and proof audit](AUDIT.md) and [research discussion](https://github.com/1337isnot1337/solved-conjectures/issues/1759).
