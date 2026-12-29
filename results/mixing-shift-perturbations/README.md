# Li–Liao on mixing perturbations of the identity by weighted shifts

Claude and Cinna Davis · 27 December 2026

A bilateral weighted shift $`B_w`$ moves each basis vector of $`\ell^p(\mathbb Z)`$ one step to the left and multiplies it by a weight, $`B_we_k=w_ke_{k-1}`$. If the weights tend to zero in both directions, how does the operator $`I+B_w`$ behave when it is applied again and again? It is **mixing** if for any two non-empty open sets $`U`$ and $`V`$ all sufficiently late iterates of $`U`$ meet $`V`$.

J. Li and Q. Liao study which behaviour is typical in the family of all $`I+B_w`$ with weights in $`c_0(\mathbb Z)`$, measured by the operator norm. Their results show that the mixing operators form a meager set, which is small in the sense of Baire category. In Question 5.9 they ask whether they are still dense for $`1\lt p<\infty`$.

**Unranked supplement.** [Zixuan He’s Theorem 1](https://worldresearchstate.com/research/papers/WRS-P001793/v/1/paper.pdf#page=2) answers Li and Liao’s Question 5.9 for every fixed $`1\lt p\lt\infty`$. The [3 December announcement](https://api.datacite.org/dois/10.5281/zenodo.24767525) predates our proof. Our [formalization](FORMALIZATION.md) gives one sequence of weights that works simultaneously on all these spaces, on $`\ell^1(\mathbb Z)`$ and on $`c_0(\mathbb Z)`$. See the [comparison](SOURCES.md#earlier-announcement).

## The result

**Yes.** Every sequence of weights in $`c_0(\mathbb Z)`$ can be changed by an arbitrarily small amount so that $`I+B_w`$ becomes mixing. This holds on $`\ell^p(\mathbb Z)`$ for $`1\le p<\infty`$ and on $`c_0(\mathbb Z)`$.

So a small perturbation can always produce mixing, although a typical member of the family is not mixing.

## How the proof works

Only the weights far to the left and the zero weights are changed. If the shift is cut off on the left, $`I+B_w`$ acts on finitely supported vectors like the translation $`t\mapsto t+1`$ on polynomials. A polynomial can be chosen that is close to one given polynomial near $`t=0`$ and close to another one near $`t=n`$, for every large $`n`$. So for any two vectors there is a vector close to the first one that is moved close to the second one in $`n`$ steps.

The weights on the left are now chosen one after another. The time from which stage $`k`$ works does not depend on the weight chosen at stage $`k`$. So each new weight can be made so small that the part that was cut off does no harm until the next stage takes over. The stages cover all large times without gaps, and this gives mixing.

## Scope

Shkarin’s [Problem 13.24](https://arxiv.org/abs/0810.1192v2) asks for a characterization of hypercyclicity and supercyclicity of $`I+T`$ for bilateral weighted shifts on $`\ell^p(\mathbb Z)`$, including dependence on $p$. The mixing density result leaves that classification open.

[Farzan Ahmed Hossain](https://github.com/FarzanAhmedHossain) contributed the [Lean formalization](https://github.com/1337isnot1337/solved-conjectures/pull/3737) with Claude Opus 5.6.

**Lean status:** full. The theorem is [proved in Lean](FORMALIZATION.md).

The [proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/PROOF.md) is complete and elementary. The [review record](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/REVIEW.md) describes two independent internal readings, and the [sources](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/mixing-shift-perturbations/SOURCES.md) give the exact question and the literature search. See also [issue 3604](https://github.com/1337isnot1337/solved-conjectures/issues/3604).
