# Linear-size expanding generating sets for permutation groups

**Theorem.** Given permutations generating any subgroup $G$ of $`\mathop{\mathrm{Sym}}(n)`$, $n\ge1$, there is a deterministic polynomial-time algorithm producing an inverse-closed **set** of $O(n)$ elements of $G$ whose normalized Cayley adjacency has all nonconstant eigenvalues of absolute value at most $1/4$. The same linear size holds for any prescribed fixed bound in $(0,1)$, with a constant depending on that bound. In the generating **multiset** model one can prescribe any bias $0<\epsilon<1$ with size $O(n\epsilon^{-2-o(1)})$ and polynomial time in the input size and $1/\epsilon$.

This addresses the size problem of [Arvind, Mukhopadhyay, Nimbhorkar and Vasudev, §6](https://arxiv.org/pdf/1201.3181#page=11), including both solvable and general permutation groups. The order in the degree of the action is best possible. Independent swaps on $\lfloor n/2\rfloor$ disjoint pairs give an elementary abelian group requiring that many generators. The result makes no optimality claim for each individual group, for the dependence on $\log|G|$ alone or for the dependence on $\epsilon$.

**Status.** Partial Lean verification covers the linear-size constant-gap and prescribed-bias expanding set theorems under explicit published `Prop` hypotheses, together with unconditional proofs of the Gabber–Galil bound, cyclic-product bias and the $`\lfloor n/2\rfloor`$ sharpness lower bound ([Lean entry point](../../lean/Conjectures/PermExpandersMain.lean), [formalization scope](FORMALIZATION.md)). Polynomial-time complexity and variable-$`\epsilon`$ asymptotics remain written proofs with [author audit and finite cross-checks](REVIEW.md) and no independent review. [Research issue](https://github.com/1337isnot1337/solved-conjectures/issues/1639) · [Sources and scope](sources.md)

## What changes with the error

The elementary argument below gives a genuine symmetric set with an absolute gap. The [prescribed-bias argument](accuracy.md) and [matrix rounding](rounding.md) give the stated $1/4$ bound and any other fixed accuracy. For varying $\epsilon$ they give a genuine symmetric set of size $O(n\epsilon^{-4-o(1)})$. For groups of odd order or for directed sets measured by operator norm, they give $O(n\epsilon^{-2-o(1)})$ without repetitions. Here $o(1)$ tends to zero as $\epsilon$ tends to zero, uniformly in $n$.

## Why the bound is linear

The hard case for counting generators is a group with many related actions on disjoint sets. We first identify which simple factors can vary independently, then use one test in a product of cyclic groups to exercise many of them at once. The resulting cost is linear in the number of factors, even when their sizes differ. The permutation degree pays for the overhead on the larger factors.

1. [List operations](tools.md) give an absolute cost factor $C$ for combining a normal subgroup and a quotient. They also give a deterministic construction of logarithmic word diameter with logarithmically many generators.
2. [Synchronization](synchronization.md) handles subgroups of a product of $b$ groups of log order at most $L$ at cost $b(1+L)^{O(1)}$. It uses [the constant-bias theorem for abelian groups](https://github.com/1337isnot1337/solved-conjectures/tree/ef9344d62a60928d5cc29f72eac9df64bedff650/research/jalan-moshkovitz-abelian-bias).
3. [Alternating factors](alternating.md) are handled together by a different argument using Kassabov's line shifts.
4. [The block argument](primitive.md) uses Maróti's theorem to put these estimates together. It produces a good list of length $O(n)$ for the kernel of one step replacing all nontrivial orbits by systems of minimal blocks.

## Combining levels without losing a power of the degree

A good list has absolute operator bias at most $1/2$. Start with $G_0=G$. Repeatedly discard fixed points, form the above blocks simultaneously on the remaining orbits and take the induced action $G_{i+1}$ on the blocks. Write $n_i$ for the number of letters at stage $i$. Then $n_0=n$ and $n_{i+1}\le n_i/2$. Stop at the trivial group. Each map $G_i\to G_{i+1}$ is surjective, and step 4 gives a good list of length at most $A n_i$ for its kernel for an absolute $A$.

A loss of $C$ at every single step could be larger than the saving from halving the number of letters. Instead take a fixed integer $a$ with $2^a\ge2C$. Combine the first $a$ kernels in a separate group before using the recursively obtained list for $G_a$. More precisely, in $G_0$ take $N_i=\ker(G_0\to G_i)$. Each $N_i$ is normal in $G_0$, and $N_{i+1}/N_i$ is isomorphic to the kernel from stage $i$. These identifications are constructive by lifting along the action maps. The lists for $i<a$ thus give a good list for $N_a$ of length at most $B n$ for an absolute $B$, since the number of levels combined here is fixed. If the process ends sooner use just those levels.

With a remaining nontrivial quotient the total length satisfies
```math
 T(n)\le C Bn+C T(n_a),\qquad n_a\le n/2^a .
```
The bound $T(n)\le 2CBn$ follows by induction, increasing $B$ if necessary to cover a trivial initial action. There are $O(\log(2n))$ levels and only one recursive quotient per group of $a$ levels. The procedures in steps 1–4 work in polynomial time. Explicit intermediate permutation groups have polynomial degree, and generator descriptions can be shortened after each operation as explained in [computational details](synchronization.md#computational-details). The construction therefore has deterministic polynomial running time, with large absolute constants.

## Repetitions and the two-sided spectral bound

Given a good list $s_1,\ldots,s_m$, suppose first $|G|>4m+2$. For each $s_i\ne1$ choose a pair $x_i,x_i s_i$, avoiding the identity and all previously chosen points. At each step fewer than $4m+2$ choices are forbidden, so enumerating that many distinct group elements suffices. Breadth-first search from the identity with the input generators and inverses provides these elements in polynomial time. Skip identities in the input list.

Let $T$ be the set of points in the chosen pairs. Before skipping identities the mean of the represented pairs applied to a unit vector $v$ has norm at most
```math
 \left(\mathbb E_i\left\|\frac{v+\pi(s_i)v}{2}\right\|^2\right)^{1/2}
 \le\sqrt{3/4}
```
for every nontrivial irreducible $\pi$. Here left multiplication by $\pi(x_i)$ is unitary. The **same bound** holds after skipping identities since their terms in the mean square are one. Thus $T$ is nonempty and has bias at most $\sqrt{3/4}$.

For $S=T\cup T^{-1}$ and any unit $v$, each weight $`1\pm\mathop{\mathrm{Re}}\langle\pi(s)v,v\rangle`$ is nonnegative. Its mean on $S$ is at least half its mean on $T$, hence at least $(1-\sqrt{3/4})/2$ for either sign. This proves an absolute gap on both sides for the genuine symmetric set. If $|G|\le4m+2$ simply take the whole group. As in the source problem the identity is allowed.

For varying $\epsilon$, [Jeronimo, Mittal, Roy and Wigderson, Theorem 1.9](https://arxiv.org/pdf/2209.07024) applied to positions of the good list gives the claimed size for a multiset. Use the function taking a position to its represented group element for each irreducible. The word list works simultaneously for all such functions. Evaluate the words in the group and append their inverses, which preserves the bound. The subpolynomial factor is in $1/\epsilon$.

If you use this result, please credit the authors and cite [Cinna Davis](https://itsdavis.com/) and the [specific proof or source you used](https://github.com/1337isnot1337/solved-conjectures/issues/1639).
