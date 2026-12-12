# A weighted local lemma

[Transversal theorem](PAIR.md) · [Step lemma](STEP.md) · [Application](REPLACEMENTS.md)

Here is the partial resampling argument we use, following [Harris and Srinivasan](https://arxiv.org/abs/1406.5943). We include the details to specify the dependence rule for certificates covering one event.

Take finitely many independent finite-valued variables and finitely many bad events. For each event give a finite collection of certificates. Each certificate $`C`$ has a support of variables, exact required values on that support, and weight $`w_C\ge0`$. Distinguish different occurrences even if their requirements agree. Whenever an event holds, the sum of weights of its satisfied certificates must be at least one. A certificate need not imply the event. Let $`p_C`$ be the probability of its requirements in the product distribution.

**Lemma.** Suppose supports have size at most $`m`$ and

```math
\sum_C w_Cp_C\le \frac1{10(m+1)}
```

both for the certificates of each event and for the certificates using each particular variable. Then all bad events can be avoided.

**Proof.** While some bad event holds, take the first such event in a fixed order. Choose a satisfied certificate of it proportionally to weight, and resample precisely its variables. Its conditional selection probability is at most its weight. Use an independent table of successive random values for each variable, starting with its initial value, and independent randomness for certificate choices. Empty supports are allowed.

Two labels are related if they share a variable or belong to the same event, in particular if they are identical. For a step of this procedure put its certificate label at a root. Scan preceding steps backwards, attaching the label of a scanned step to a deepest related node if one exists and otherwise skipping the step. Break ties by a fixed rule. The children have distinct labels since any two related nodes in the resulting tree have different depths, the earlier one deeper.

For any fixed such labeled tree the probability of its appearance is at most the product of $`w_Cp_C`$ over its nodes. Indeed all earlier uses of each variable appearing in a node are present deeper in the tree. The required table indices are thus fixed by the tree and the table entries used for different requirements are independent, giving the product of $`p_C`$. Now fix the whole table. For each event mentioned in the tree the certificate choices in an initial segment of its visits are specified, deepest first, again because all visits to the same event are related. Whatever the interleaving, the probability of making all these choices is at most the product of the weights. For instance divide the indicator of agreement so far by the product of the specified weights already tested, stopping at failure or completion. This is a nonnegative supermartingale, and we may first bound completion by any finite time. Zero-weight labels never occur. This proves the tree bound.

The sum of products for trees of bounded height rooted at $`C`$ is at most $`2w_Cp_C`$ by induction. Indeed the factor from possible children is at most

```math
\prod_{C'\text{ related to }C}(1+2w_{C'}p_{C'})
\le\exp(2/10)\lt2 .
```

Let the height bound increase. Two steps yield different trees since repeated occurrences of the same root label include all earlier occurrences of that label. The expected number of steps is finite. Termination leaves no bad events. $`\square`$

## Probability of prescribed output choices

We will also use an upper bound on the output law. For any prescribed choices on $`j`$ variables the probability that they appear at termination is at most $`2^j`$ times their product probability. To prove this, put a special root requiring those values at the end of the log. Attach earlier nodes by the same rule, using overlap of variables to attach to the special root. The table and selection argument still applies, with no selection factor for the root. Its children have total tree factor at most $`\exp(2j/(10(m+1)))`$ by the hypothesis for the $`j`$ variables. This is bounded by $`2^j`$, as claimed. We use only upper bounds, including after summing over disjoint possible value prescriptions.
