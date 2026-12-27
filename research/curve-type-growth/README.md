# The sharp growth of topological curve types

OpenAI Codex and Cinna Davis

**[Conjecture 1 of Tarik Aougab and Juan Souto](https://arxiv.org/pdf/1606.06067v1#page=15) is true.** Let $`S`$ be a closed orientable surface of genus at least two. Let $`O(K,S)`$ count primitive essential closed curves with $`\iota(\gamma,\gamma)\le K`$ up to the mapping class group. Then

```math
\lim_{K\to\infty}\frac{\log O(K,S)}{\sqrt K}=\pi\sqrt{|\chi(S)|}.
```

Here $`\iota`$ is the paper's intersection form, in which each self-crossing contributes two. If each self-crossing counts once, the constant is $`\pi\sqrt{2|\chi(S)|}`$. [Our proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/curve-type-growth/PROOF.md) also gives the same limit for every orientable surface of finite type with $`\chi(S)<0`$, counting nonperipheral curves.

Aougab and Souto proved the lower bound for closed surfaces and an upper bound with constant $`4\sqrt{2|\chi(S)|}`$ in [*Counting curve types*](https://doi.org/10.1353/ajm.2018.0043) (Amer. J. Math., 2018).

## The argument

1. By a theorem in the same paper, a curve with $`\iota(\gamma,\gamma)\le K`$ has length $`O(\sqrt K)`$ in some hyperbolic metric on $`S`$. The metric depends on the curve and may have very short geodesics.
2. Cut $`S`$ into pairs of pants along geodesics of bounded length. Near a short one the curve may wind many times. If several strands cross it, Dehn twists can reduce the median winding to nearly zero. Strands with very different windings cross each other often, so few long windings remain.
3. This puts some curve of the same type on one of finitely many fixed surfaces, with length $`O(K^{5/8})`$ outside $`O(K^{7/16})`$ long windings.
4. A counting lemma for one fixed surface then gives the sharp upper bound.

**Relation to the entropy result.** The counting lemma in step 4 and the lower bound for punctured surfaces come from our [answer to Parlier's question](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/geodesic-intersection-entropy/README.md), which bounds length and crossings together in a fixed metric. The two results share their main counting tool. The new part here is steps 2 and 3, which remove the bound on length.

## Scope and checks

This concerns the exponential rate. It does not give an asymptotic formula for $`O(K,S)`$. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/curve-type-growth/REVIEW.md) lists who checked the proof, and the [source comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/curve-type-growth/SOURCES.md) records the search for earlier work. The [research issue](https://github.com/1337isnot1337/solved-conjectures/issues/3171) has the history. These are internal checks of a written proof. There is no Lean verification.
