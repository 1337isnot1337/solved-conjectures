# Scope and checks for the binary first block

[Claim](https://github.com/1337isnot1337/solved-conjectures/issues/1715#issuecomment-8115633290) · 27 December 2026

## What the bound covers

The target is [the question attributed to Yufei Zhao on page 11 of Green's list](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=11). See also [Kościuszko's definition of triviality](https://arxiv.org/pdf/2408.10881#page=2) and [the comment on the nonprimitive equation](https://arxiv.org/pdf/2408.10881#page=9). The adjacent four-variable problem has a different target. The [corrected formal statement](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/GreensOpenProblems/16.lean) includes repeated inputs. A first block that forces a common difference makes the [final quadratic check](https://github.com/1337isnot1337/solved-conjectures/tree/c47c093d9c98b6323eee7b8bf31daf03027cf234/research/zhao-weighted-sums/orthogonal) possible.

For $`k`$ arbitrary integer parameters, the [earlier estimates](https://github.com/1337isnot1337/solved-conjectures/tree/c47c093d9c98b6323eee7b8bf31daf03027cf234/research/zhao-weighted-sums/three-checks) give a first-block cost at least $`k^{7/3}/6`$ for full parameter alignment. They allow arbitrary nonlinear first labels. In the binary setting here the cost is $`k^{\log_2 7-o(1)}`$, with just a list for one difference. This requires $`k=2^{m-o(m)}`$, distinct binary parameter sums on the whole cube, and a linear first label up to an error with subexponential range. The earlier sharpness proof for the particular first block $`\sum_i7^ix_i`$ works for arbitrary thinning. Our argument for arbitrary place values does not address exponential thinning.

The log base in the product exponent cancels. In the earlier construction the input parameters are ordinary binary integers in a progression-free set of size $`2^{m-O(\sqrt m)}`$, the first range has length at most $`7^m`$, and the second label has range size $`O(2^m)`$. The first weighted sum determines all signed digit differences between the first two inputs. This verifies applicability to the example attaining the exponent. The product argument also applies to packing the two labels as $`1+P+ML`$ when both are translated to start at zero. Exact simultaneous equality always gives equality of that packed sum. A bound on the product budget alone need not bound a different choice of ambient interval.

## Proof checks

For an internal check, the columns below range over the seven values of the weighted digit.

```math
\begin{array}{c|rrrrrrr}
s&0&1&2&3&4&5&6\\ \hline
g(s)&0&1&-1&0&1&-1&0\\
h(s)&0&0&1&1&1&2&2\\
h(s-1)-h(s)&\text{--}&0&-1&0&0&-1&0
\end{array}
```

Only the last row on digits $`1,2,4,5`$ is needed to learn a sign. The signed subset sum step works regardless of zero entries of the first weights $`a_i`$. It uses the hypothesis on $`b_i`$. The entropy argument compares the original and perturbed words at fixed step probability before letting this probability tend to zero. None of the estimates assumes independence of the three binary input words. The final independent addition uses the integer interval from zero to four, which gives positive probability to all seven output digits and permits the second use of the sign estimate.

OpenAI Codex developed the proof under Cinna Davis's direction. A separate Codex session independently read the complete proof, SHA-256 `6330f846c3a9484d23f2d15d8779e6eb66d4b3f97109f4240361ca9eb82a990c`. It checked the marginal distributions, edit cost, conditional sign estimate, order of limits, padding, transfer to the original labels and second-block estimate. It found no gap. This was a mathematical reading. It used the earlier achievability result as an input and did not conduct a separate priority search. The proof is written, with no computer-assisted step or Lean verification.

## Bounded prior-work search

I checked the [earlier issue record](https://github.com/1337isnot1337/solved-conjectures/issues/1715#issuecomment-7654548685), both branches, open and closed issues and pull requests, and the listed prior-work venues. Terms included Zhao, Ruzsa, Green 16, Kościuszko, the equation, weighted Sidon sets, symmetric genus three, nonprimitive equations, binary digits, dilates, entropy and list decoding. The research comparison started at `c47c093d9c98b6323eee7b8bf31daf03027cf234`. The project files were unchanged at `1acb5b77d7432c168ed9ee5e32709fa5056dda20`. The initial main comparison was at `68c7f38be134528d025d567cf87d39e245e13e37`.

The search included arXiv and author pages, Crossref, DataCite and the Valency prefix, Hexagon, Palomar, Omega, Principia, Lee Marshall releases, Mathlib, formal-conjectures, Justin Sun Prize, Open Math Agents, the OpenAI manuscript index, graph-theory-AI, count-ex-machina and open-problems-catalog, with further indexed searches for aiXiv, mathdiscoveries, Wikipedia, MathOverflow and public posts. Some broad queries timed out. OpenAlex and Semantic Scholar limited citation lookups. Narrower title searches and direct registry checks worked. The five Zhao proof files found in Open Math Agents cover intermediate claims including [a conditional exponent conversion and related bounds](https://github.com/lefttosolve2/open-math-agents/tree/main/proofs). Compare [the four-moment construction](https://arxiv.org/abs/2610.19960), [generic solutions](https://arxiv.org/abs/2610.02177) and [distinct subset sums of weights](https://arxiv.org/abs/2101.01034). I found no prior resolution of Zhao's question or earlier proof of this binary cost estimate in that search. The search is incomplete. The unrestricted exponent remains open here.
