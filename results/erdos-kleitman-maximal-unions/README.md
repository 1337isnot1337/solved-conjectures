# Counting maximal unions of intersecting families

OpenAI Codex and Cinna Davis · 26 December 2026

Starting with an empty collection, add nonempty subsets of $`[n]`$ one at a time. At each step you must be able to color the collection with $`k`$ colors so that disjoint sets have different colors. You can recolor the entire collection. How many different collections can you end up with when no more sets can be added?

For $`n\ge k`$ this counts the families maximal by inclusion among unions of $`k`$ distinct maximal intersecting families. Write $`M_k(n)`$ for the number of these unions on the labelled ground set. Count each union once, however many choices of the intersecting families produce it.

## The logarithm for two colors

Let $`W_n=\binom n{\lfloor n/2\rfloor}`$. For two colors we obtain

```math
\log_2 M_2(n)=\bigl(\tfrac12+o(1)\bigr)W_n .
```

Erdős and Hindman obtained the same leading term for one maximal intersecting family, <https://users.renyi.hu/~p_erdos/1984-05.pdf#page=4>. With a third color even the lower bound has a larger constant. For **every fixed** $`k\ge3`$,

```math
\liminf_{n\to\infty}\frac{\log_2 M_k(n)}{W_n}
   \ge\frac{\log_2 3}{3}>\frac12.
```

The sharp asymptotic for these larger fixed $`k`$ remains open here.

## Why the colors matter

In a two-family representation call a set red or blue if it belongs exclusively to the first or the second family, respectively. Maximality implies that blue sets are exactly those comparable by inclusion to no red set. Complementation swaps red and blue. After a short preliminary description of the two families, a carefully chosen coordinate lets us recover the union from red membership on one side of the cube and a small number of further bits.

For the lower bound we need choices that remain visible after recoloring. We keep $`k`$ disjoint sets in the collection, one for each color up to relabelling. Other sets block unwanted colors at the places where we make choices. With two colors this yields many pairs of candidates, of which exactly one can remain. With three colors we arrange triples in which any two candidates can remain and the third is then excluded. Each triple records one of three outcomes.

## What the count covers

Erdős and Kleitman ask about the smallest maximal union in question (2), then about the number of such families in (3), <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=5>. We count **all** maximal unions in the asymptotics. The precision for two colors is level (4) on p. 283, <https://users.renyi.hu/~p_erdos/1974-09.pdf#page=3>.

For all positive $`n,k`$, Theorem 6 gives an exact finite formula for a polynomial whose coefficient of $`x^r`$ counts maximal unions with $`r`$ members. Its value at one counts all sizes. When unions exist, its first nonzero coefficient counts the smallest ones. We give no asymptotic for this last coefficient and no ratio asymptotic for $`M_2(n)`$ itself.

## Proof and review

- Written argument · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/PROOF.md>
- Sources, distinctions between counting questions and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/REVIEW.md>

OpenAI Codex developed and wrote the argument. A separate OpenAI Codex reading checked the underlying notes and the scope of the question. There is no external refereeing.

**Lean status:** full. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized the two-colour logarithmic limit, the lower bound for three or more colours and the exact counting formula](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/FORMALIZATION.md) with Claude Sonnet 5.6. The bit complexity argument remains written. The leading term for three or more colours remains open.

The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-kleitman-maximal-unions) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this result, please cite OpenAI Codex and Cinna Davis, *Counting maximal unions of intersecting families* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-kleitman-maximal-unions/PROOF.md>, and <https://itsdavis.com/>. Please also cite Erdős and Kleitman for the question and the original sources for any earlier results used. Author context is available at <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
