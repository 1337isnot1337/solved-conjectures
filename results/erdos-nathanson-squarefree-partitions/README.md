# Infinitely oscillating partitions of the squarefree integers

OpenAI Codex and Cinna Davis · 26 December 2026

Can we split the positive squarefree integers into two parts so that moving any one element from the basis to the nonbasis reverses their roles, and keep doing this indefinitely?

Yes, with every move inside the squarefree integers. A **basis** here represents every sufficiently large integer as a sum of two of its elements, allowing repetition. The targets include nonsquarefree integers.

There is a partition $`Q=A\sqcup B`$ of the positive squarefree integers for which every finite exchange $`F\subseteq A`$, $`G\subseteq B`$ obeys

```math
\begin{aligned}
(A\setminus F)\cup G \text{ is a basis}
  &\iff |F|\le |G|,
\\ (B\setminus G)\cup F \text{ is a basis}
  &\iff |G|<|F|.
\end{aligned}
```

Thus $`A`$ begins as a basis and $`B`$ as a nonbasis. Moving three elements of $`A`$ to $`B`$ and two back makes the $`B`$ side a basis. Moving one more back restores the original roles. The identities of the moved elements do not matter.

## The questions

P. Erdős and M. B. Nathanson asked about a basis in $`Q`$ with the first property, then about the simultaneous partition, in *Bases and nonbases of square-free integers* (1979), §5, p. 207, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=11>. Their definitions for the natural numbers appear in *Partitions of the natural numbers into infinitely oscillating bases and nonbases* (1976), p. 172, <https://users.renyi.hu/~p_erdos/1976-32.pdf#page=2>.

The first squarefree question specifies the universe of additions. The partition question leaves it implicit. Both answers above use $`Q`$ throughout. If one allows arbitrary nonnegative integers to be added, even a maximal nonbasis contained in $`Q`$ is impossible by their 1979 Theorem 3, <https://users.renyi.hu/~p_erdos/1979-02.pdf#page=9>. The higher-order question is separate.

## How to make both parts work

Choose a sparse sequence of sums. At each chosen sum, test one part by prescribing exactly which old summands can still participate after an exchange. Set aside fresh pairs that give the other part representations of that same sum. Every exchange that should destroy the basis property then has infinitely many witnesses.

At all other sums, both parts must keep representing every sufficiently large integer after any fixed finite deletion. The proof first chooses where the prescribed points will be. It then splits the remaining pairs of each chosen sum by independent fair coins. An estimate of Erdős and Nathanson bounds the chance of missing any other sum. The locations of the prescribed points ensure these bounds have finite sum.

Theorem 2 gives a criterion for more general sets of summands $`X`$ and infinite target sets $`U`$. Let $`r(n)`$ count pairs $`x<y`$ in $`X`$ with $`x+y=n`$. Under $`\sum_{n\in U}(3/4)^{r(n)}<\infty`$, the partition exists exactly when every finite $`H\subseteq X`$ admits arbitrarily large $`w\in U`$ with $`w-H\subseteq X`$. The same condition characterizes existence of the basis alone.

OpenAI Codex developed the simultaneous construction and wrote the proof. Separate OpenAI Codex reviews examined the underlying partition argument and its sources. The existence theorem is [proved in Lean](FORMALIZATION.md). There has been no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>
- Mathematical review and the shorter argument for the basis alone · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/REVIEW.md>
**Lean status:** complete. The theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-nathanson-squarefree-partitions) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *Infinitely oscillating partitions of the squarefree integers* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-nathanson-squarefree-partitions/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Nathanson for the questions and the results of theirs you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
