# Systems of arcs joining two punctures of a sphere

**Status: partial result, not a full resolution.** Written proof, with a finite computation for the cases $`k=4,5,6`$. Independent review is pending. No Lean verification.

Let $`N_k(n)`$ be the largest number of pairwise non-homotopic simple arcs that join two fixed punctures of an $`n`$-punctured sphere and pairwise cross at most $`k`$ times. [Przytycki](https://arxiv.org/abs/1402.1570) proved that such systems have order of magnitude $`n^{k+1}`$ and wrote that no explicit formula was even conjectured. With prescribed ends the exact value was known for $`k\le2`$ (Przytycki for $`k=1`$, [Douba](https://arxiv.org/abs/1906.06145) for $`k=2`$).

**Result.**

1. $`N_k(n)\ge\binom{n+k-2}{k+1}`$ for all $`k\ge0`$ and $`n\ge3`$.
2. Equality holds for all $`n`$ if $`k\le6`$. For $`k=4,5,6`$ the proof uses an exact computer enumeration.
3. Equality holds for all $`k`$ if $`n=4`$, where the value is $`k+2`$.
4. For every fixed $`k`$ the difference between the two sides is $`O_k(n^{k-1})`$, so the leading constant is $`1/(k+1)!`$. The same leading constant holds on every fixed closed orientable surface with $`n`$ punctures.

**Not proved.** Equality for all $`k`$ and $`n`$. The proof reduces it to bounds $`a_j(k)\le\binom k{j-1}`$ for $`3\le j\le k-1`$, one finite problem for each pair $`(j,k)`$. These bounds were also found to hold for $`j=3`$, $`k\le10`$ and for $`(j,k)=(4,7)`$.

**Files.** [PROOF.md](PROOF.md) contains the full argument. `bash checks/run.sh` reruns all computations in about two minutes, and [checks/output.txt](checks/output.txt) is its output.

**Method.** Deleting a puncture maps arcs to arcs. The fibres of this map are trees, and intersection numbers are quasi-convex along paths in these trees. This bounds the size of a system by a sum over families of paths that run through some of the punctures. Such families are bounded by an exact count on the 4-punctured sphere, by replacing punctures with crosscaps, and by enumeration.

**Prior work.** The search covered the papers that cite Przytycki, Smith and Przytycki, Bar-Natan and Douba, arXiv, DataCite, web search, and the project's list of other venues. It found no exact value or sharp constant for $`k\ge3`$ with prescribed ends. OpenAlex is still to be checked. For $`k\ge3`$ the known lower bounds are constructions with leading term $`\binom{n-2}{k+1}`$ (Przytycki, and [Girão, Illingworth, Scott and Wood](https://arxiv.org/abs/2401.10615)). The known upper bound is $`(k+2)!\,(n-2)^{k+1}`$, from Przytycki's Theorem 1.5 as quoted by [Hubard and Parlier](https://arxiv.org/abs/2403.15261). So the ratio between the bounds was of order $`(k+2)!\,(k+1)!`$ for large $`n`$, and it now tends to $`1`$.

Tracking issue: https://github.com/1337isnot1337/solved-conjectures/issues/3295
