# Augmentations balancing two chosen points

[Frankl's conjecture, ProofAtlas 308](https://www.proofatlas.ai/open-problems/#problem-frankl-union-closed-sets-conjecture) · [Issue #530](https://github.com/1337isnot1337/solved-conjectures/issues/530) · [Previous augmentation argument](AUGMENTATION.md)

## A local extension lemma

Let $`F`$ be a union-closed family on a finite set $`U`$. Choose two distinct points $`x,y`$ and write $`W=\{x,y\}`$ and $`V=U\setminus W`$. Suppose $`B\subseteq V`$ is missing from $`F`$ but every strict superset of $`B`$ inside $`V`$ belongs to $`F`$.

**Lemma.** One can adjoin between one and four missing sets to $`F`$, preserving union closure, so that they include $`B`$, each contains $`B`$, and each of $`x,y`$ occurs in at most half the additions. At most one of the added sets has intersection with $`V`$ different from $`B`$.

**Proof.** For a subset $`D`$ of $`V`$ put
```math
 P_D=\{S\cap W:S\in F,\ S\cap V\subseteq D\},
 \qquad I_D=\{T\subseteq W:D\cup T\in F\}.
```
The family $`P_D`$ is union-closed, and $`I_D`$ is an upper ideal in it. In fact, union with a witness in $`F`$ for any pattern in $`P_D`$ carries $`I_D`$ into itself. If $`D`$ strictly contains $`B`$, then $`P_D=I_D`$ since $`D\in F`$.

First adjoin $`B`$ and close under unions. The newly added sets are precisely
```math
 B\cup T,\qquad T\in E=(P_B\cup\{\varnothing\})\setminus I_B .
```
Indeed a union with a set of $`F`$ whose outside part leaves $`B`$ has a strict superset $`D`$ of $`B`$ as its outside part. Its pattern belongs to $`P_D=I_D`$, so this union was present already.

The family $`E`$ contains the empty pattern. Of the eight subfamilies of the two-point cube containing this pattern, only two give a strict majority to either point. By symmetry it remains to handle
```math
 E=\{\varnothing,\{x\},\{x,y\}\}.
```
Now $`\{y\}\notin I_B`$, since otherwise union with a witness for $`\{x\}\in P_B`$ would put $`\{x,y\}`$ in $`I_B`$. Choose $`X`$ maximal among sets between $`B`$ and $`V`$ with $`X\cup\{y\}\notin F`$. Add $`X\cup\{y\}`$ as the fourth set.

To check closure, consider any union involving this last set. If the pattern is $`\{y\}`$ and the outside part strictly increases, the union is in $`F`$ by maximality of $`X`$. For pattern $`\{x,y\}`$, any outside part $`D`$ strictly containing $`B`$ works since $`\{x,y\}\in P_B\subseteq P_D=I_D`$. At $`B`$ the required set was added in the first step. This proves the lemma.

## Consequences for maximal counterexamples

Suppose $`F`$ is an inclusion-maximal counterexample to Frankl's conjecture on its fixed ground set $`U=\bigcup F`$. Write $`m=|F|`$ and $`f_z`$ for the frequency of $`z`$. As in the [previous argument](AUGMENTATION.md), $`m=2a+1`$ and the largest frequency is $`a`$. For any nonempty union-closed extension by $`r`$ sets, maximality gives some $`z`$ with
```math
 2\,\#\{\text{added sets containing }z\}-r \ \ge\ m-2 f_z .
```
Here the extended family must be union-closed. The additions alone need not be.

**Proposition.** For every pair $`x,y`$ there is a third point with frequency at least $`a-1`$. In particular the third largest frequency is at least $`a-1`$. More locally, **every** maximal missing $`B`$ inside $`V`$ contains such a point.

Indeed, a singleton in $`F`$ would give its point frequency at least half by adjoining it to each set missing the point. Thus $`|U|\ge3`$ and such a $`B`$ exists. Apply the lemma. The witnessing point lies outside $`W`$ by balance. It must belong to $`B`$ since all but at most one addition have outside part $`B`$, and one exceptional addition is possible only at $`r=4`$. Hence $`m-2f_z\le4`$, which gives the assertion by oddness.

Suppose further that $`x,y`$ are the only two points with frequency $`a`$. Then $`r\ge3`$ is necessary. Thus the initial pattern family $`E`$ has size at least three, with $`\{x,y\}\in P_B`$ by union closure. Neither singleton pattern can lie in $`I_B`$. If one did, it and the pair would both lie there. In particular every strict superset $`D`$ of $`B`$ in $`V`$ satisfies $`D\cup W\in F`$.

## Scope

This is an inclusion-maximal statement. The familiar argument about at least three critical points in a **minimum-size** counterexample uses deletion and has a different hypothesis. See [Chenxiao Tian, arXiv:2608.25147](https://arxiv.org/abs/2608.25147) for the critical-point setting. Here the third frequency may be one short. The proof gives no extension balanced on an unrestricted number of points and no resolution of the [half-frequency conjecture](https://arxiv.org/abs/1309.3297). Written author check only, without independent review or formal verification.
