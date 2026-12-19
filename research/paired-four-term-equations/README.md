# Commonness of paired four-term equations

[Dong, Mani, Pham and Tidor, Question 11](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p46/pdf#page=13) asks for which pairs $`a,b\ne0`$ the equation $`ax+by=ax'+by'`$ is common on integer intervals. This means that every assignment of two color probabilities to the integers in $`[n]`$ gives a weighted monochromatic proportion of at least $`1/8`$ for all sufficiently large $`n`$.

**Partial result.** Let $`r`$ be the larger absolute coefficient divided by the smaller. Let $`r_0`$ be the unique root above 3 of $`13r^3-60r^2+38r-11=0`$.

* For $`1\lt r\lt r_0`$, a chain of frequencies gives a fixed saving below the random benchmark. This includes all ratios in $`(1,157/40]`$.
* For every $`1\lt r\le101/25`$, the equation is uncommon. A [localized packet construction](PACKETS.md) extends the exact weighted counterexamples through and beyond ratio four for every denominator. It uses [three integer lists](https://github.com/1337isnot1337/solved-conjectures/blob/2a072e9972af/research/paired-four-term-equations/packets.txt) and [a rational inequality check](check_packets.py) on a continuum of ratios.
* For $`r\ge233/40`$, the equation is common in the exact finite-grid sense. The [proof for arbitrary denominators](STRIPS.md) combines a Fourier sampling estimate with matrices in which two independent insertions cover all sufficiently large sizes. The [first proof](PROOF.md) gives a shorter argument for $`r\ge16`$.
* At $`r=4`$, [the periodic certificate](RATIO-FOUR.md) proves uncommonness in the exact sense, even though the random benchmark is asymptotically optimal. The smoothed operator is positive definite. More generally its positive semidefiniteness characterizes asymptotic optimality for the whole paired family.

**[Integer ratios are classified](INTEGER-RATIOS.md).** If one coefficient divides the other, the equation is common exactly at $`r=1`$ and $`r\ge5`$. The case $`r=1`$ was settled by Costello and Elvin. For $`5\le r\le15`$ integral, the proof uses [finite matrix certificates](check_integers.py) and proves that arbitrary repetitions cover every sufficiently large length.

The nonintegral ratios $`101/25\lt r\lt233/40`$ remain unclassified by these arguments. No resolution of the entire question or of the higher even lengths is claimed.

[Proof](PROOF.md) · [Audit and previous work](AUDIT.md) · [Exact checker](check_pairs.py) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/1871).

Written work by OpenAI Codex for Cinna Davis's collection, 12 December 2026. No independent review, external refereeing or Lean verification. Run `python3 -I -B -O check_pairs.py`, `python3 -I -B -O check_cycle.py`, `python3 -I -B -O check_integers.py`, `python3 -I -B -O check_assembly.py`, `python3 -I -B -O check_strips.py`, `python3 -I -B -O check_strip_assembly.py` and `python3 -I -B -O check_packets.py` in this directory.
