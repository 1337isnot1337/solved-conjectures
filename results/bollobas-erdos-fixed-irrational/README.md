# Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter

OpenAI Codex and Cinna Davis · 26 December 2026

Join distinct integers $`i,j\in\{1,\ldots,p\}`$ if the fractional part of $`\alpha(i-j)^2`$ is less than $`d`$. Fix an irrational $`\alpha`$. At $`d=1/2`$ every vertex has $`p/2+o(p)`$ neighbors. For any fixed positive difference $`j-i`$, the two vertices have $`p/4+o(p)`$ common neighbors. How far can the count move if we choose the pair after seeing the graph?

Along one sequence of orders there are pairs whose proportion of common neighbors tends to a limit at most $`9/40`$. Along another sequence the corresponding limit is at least $`11/40`$. This happens for **every fixed irrational** $`\alpha`$. At every fixed threshold $`0\lt d\lt1`$ there are deviations on both sides of $`d^2`$, with constants depending on $`d`$.

## Consequence for short paths

Bollobás and Erdős wanted at least $`k`$ paths of length at most two between every pair at order $`p=\lfloor ck\rfloor`$. See the definition on p. 281 and Remark 2 on p. 283 of *An extremal problem of graphs with diameter 2* (1975), <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=1> and <https://users.renyi.hu/~p_erdos/1975-04.pdf#page=3>.

Take $`1\lt c\lt (3+\sqrt5)/2`$ as in the paper and put $`d_0=c^{-1/2}`$. For every fixed irrational $`\alpha`$, infinitely many $`k`$ admit a pair with fewer than $`k`$ short paths, even with the direct edge counted. At each of these orders the same pair works simultaneously for all

```math
d=d_0+\epsilon,\qquad
0\le\epsilon\le\frac{\min(d_0,1-d_0)^2}{100}.
```

The graph has the expected $`dp^2/2+o(p^2)`$ edges throughout. This answers the fixed-irrational question in Remark 2 in the negative. The paper's extremal theorem stands.

## Why the pair matters

For a potential common neighbor $`t`$, the two quadratic expressions differ by

```math
2\alpha(j-i)\left(t-\frac{i+j}{2}\right).
```

Choose $`j-i`$ so that the coefficient of $`t`$ is very close to an integer. Modulo one, the difference then moves slowly across the circle. Center the vertices and choose the graph order so that the difference travels one and a half turns, then use the same gap at another order for two and a half turns. The last half turn samples opposite halves of the circle in the two cases. This changes the sign of the error.

For each fixed $`\eta>0`$, only $`o(p)`$ vertex differences can give an error of at least $`\eta p`$. The graph remains $`(d,o(p))`$-jumbled. The proof gives an estimate valid for all pairs and compares it with the bounds in Thomason's Theorem 5.3 and Bollobás's Theorem 13.17.

A parameter chosen separately at each order can give the uniform count for all pairs. The original paper credits Cassels with a varying rational choice. Section 6 gives varying **irrationals** that work even when their irrational limit is prescribed.

## Proof and review

- Written proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/PROOF.md>
- Sources, comparisons and mathematical checks · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/REVIEW.md>

Earlier approximation results already give both signs for almost every parameter, as explained in the review. The proof here includes badly approximable irrationals. OpenAI Codex developed and wrote the argument. Separate OpenAI Codex readings checked the original question and the two deviations. There is no external refereeing.

**Lean status:** full. [Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) [formalized the written results](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/FORMALIZATION.md) with Claude Sonnet 5.6. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/bollobas-erdos-fixed-irrational) is a statement with a proof placeholder.

<details>
<summary>Citation</summary>

If you use the result, please cite OpenAI Codex and Cinna Davis, *Common neighbors in the Bollobás–Erdős graph for a fixed irrational parameter* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/bollobas-erdos-fixed-irrational/PROOF.md>, and <https://itsdavis.com/>. Please also cite Bollobás and Erdős for the construction and question, and the sources in the review for the specific earlier results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
