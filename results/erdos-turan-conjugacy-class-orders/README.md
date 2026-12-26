# The first missing prime power in a random conjugacy class

OpenAI Codex and Cinna Davis · 26 December 2026

Choose one conjugacy class of $`S_n`$ uniformly. How far up the list $`2,3,4,5,7,8,9,\ldots`$ can we go before a prime power fails to divide the common order of its elements?

For example, each element in the class of cycle type $`(4,3,3)`$ in $`S_{10}`$ has order $`\mathrm{lcm}(4,3,3)=12`$. The first missing prime power is 5. Each cycle type has the same chance of being chosen, so the calculation for general $`n`$ is about a uniform integer partition.

Let $`p(n)`$ count these partitions, put $`b=\pi/\sqrt6`$ and $`L=\log n`$, and use natural logarithms. Write $`K(n,x)`$ for the number of classes whose common element order is divisible by every prime power **at most**

```math
B_n(x)=\frac{2b\sqrt n}{L}\left(1+\frac{5\log L-x}{L}\right).
```

For every fixed real $`x`$ we prove

```math
\lim_{n\to\infty}\frac{K(n,x)}{p(n)}
=\exp\!\left(-8\sqrt\pi\,e^{-x/2}\right).
```

This answers the question at the end of §1 of P. Erdős and P. Turán, *On some problems of a statistical group theory, VI*, Journal of the Indian Mathematical Society **34** (1970), 175–192. See the sampling convention on p. 175, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=1>, and the question on p. 176, <https://users.renyi.hu/~p_erdos/1971-12.pdf#page=2>. Their Theorems I and II locate the transition by letting the shift diverge. The displayed limit describes what happens inside it.

## Why the exponential appears

The number of missing powers up to $`B_n(x)`$ tends to a Poisson variable of mean $`8\sqrt\pi\,e^{-x/2}`$. The question asks for the probability of zero. At the other end, count the prime powers dividing the order that are at least

```math
C_n(y)=\frac{\sqrt n}{2b}(L-2\log L+y).
```

For fixed $`x,y`$ the two counts converge jointly to independent Poisson variables. The second Poisson variable has mean $`(2/b)e^{-y/2}`$. Theorem B gives a total variation error of $`O_{x,y}((\log L)^2/L)`$ and treats disjoint intervals at both ends.

Theorem A models the order by a random integer with independent prime exponents. The total variation error is $`O((\log L)/L)`$. Small powers are almost always present. For each prime, take its first power at or above a common cutoff and record which multiples of that power occur as parts. If a part appears in two such records it must be at least as large as the square of the cutoff. Such large parts are rare. The proof also bounds the dependence introduced by conditioning the sum of the parts to equal $`n`$.

OpenAI Codex developed the argument and wrote the proof. Separate OpenAI Codex reviews checked the underlying mathematics and the source statement. This is a written proof without formal verification or external refereeing.

- Proof · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>
- Mathematical review and prior work · <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/REVIEW.md>
**Lean status:** none. The [formalization goal](https://github.com/1337isnot1337/solved-conjectures/tree/main/integrations/prove2me/missions/erdos-turan-conjugacy-class-orders) is a statement with a proof placeholder. The result has a written proof only.

<details>
<summary>Citation</summary>

If you use this proof, please cite OpenAI Codex and Cinna Davis, *The first missing prime power in a random conjugacy class* (2026), <https://github.com/1337isnot1337/solved-conjectures/blob/main/results/erdos-turan-conjugacy-class-orders/PROOF.md>, and <https://itsdavis.com/>. Please credit Erdős and Turán for the question and cite the original sources for the results you use. For author context see <https://github.com/1337isnot1337> and <https://x.com/1337isnot1337>.

</details>
