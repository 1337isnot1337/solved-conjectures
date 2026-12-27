# When does a saturated set determine a unique additive partition?

OpenAI Codex and Cinna Davis · 26 December 2026

Split the positive integers into two classes. The split **avoids** a set $`S`$ if no two distinct members of one class have a sum in $`S`$. Call $`S`$ **saturated** if some split avoids it and no split avoids any enlargement by a missing sum $`m\ge3`$. The sums 1 and 2 impose no conditions. Interchanging the classes gives the same partition.

Alladi, Erdős and Hoggatt ended their 1978 paper with two questions. Does saturation force uniqueness? Evans answered **no** in 1981 with a saturated set admitting exactly two partitions. The final, conditional question asks which saturated sets do give uniqueness. See p. 211 at <https://users.renyi.hu/~p_erdos/1978-16.pdf#page=11> and Evans's construction on pp. 244–245 at <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=6> and <https://mathweb.ucsd.edu/~revans/Additive.pdf#page=7>.

**Criterion.** Start with $`S\cup\{1,2\}`$. Whenever $`u\lt v\lt2u`$ are present, insert $`2u-v`$. Include all integers obtainable by finitely many such steps. A saturated set determines a unique partition exactly when every consecutive pair $`u,v`$ in the resulting set with $`u\ge2`$ satisfies

```math
v\lt2u.
```

For example, consider $`S=\{1,2,6,7,13,19,25,\ldots\}`$, where the terms from 7 onward increase by six. The gap from 2 to 6 looks too large. But 6 and 7 give 5, then 5 and 6 give 4, and 4 and 5 give 3. The resulting list passes the test.

In fact the partition is given by repeating $`000111`$ from position 1. For a sum $`6j+1`$ the two residues lie in opposite classes, and at 6 the only exception would be the excluded pair $`3+3`$. The missing sums 3, 4 and 5 occur among the first three zeros. Each larger missing sum is $`6j+x+y`$ with $`j\ge1`$ and $`1\le x,y\le3`$, so the distinct positions $`x`$ and $`6j+y`$ are both zeros. The gap test gives uniqueness for every infinite avoidable set. Thus this partition is the only one that could avoid an enlargement, and the missing sums show that $`S`$ is saturated.

Chow and Long already counted the partitions from the number of connected components of the additive graph, <https://timothychow.net/add.pdf#page=14>. The proof here finds the least vertex of every component directly from the gaps. It applies Fischler's overlap lemma to component labels and shows that every free choice in the closed list extends indefinitely. A separate rule tracks color differences to characterize avoidability and saturation. The review also derives the gap formula from earlier work on words with prescribed periods.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews examined the mathematics and prior work. The theorems were later [verified in Lean](FORMALIZATION.md). The proof has no external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alladi-erdos-hoggatt-additive-partitions/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alladi-erdos-hoggatt-additive-partitions/REVIEW.md>
**Lean status:** complete. The written theorems are [proved in Lean](FORMALIZATION.md). The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/alladi-erdos-hoggatt-additive-partitions) states the main one with a proof placeholder.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *When does a saturated set determine a unique additive partition?* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/alladi-erdos-hoggatt-additive-partitions/PROOF.md>, and <https://itsdavis.com/>. Please credit Alladi, Erdős and Hoggatt for the question, Evans for the counterexample, and the original authors for the results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
