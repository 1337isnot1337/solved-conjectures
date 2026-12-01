# Characterizing exact block products at every modulus

Let $`S=D+bT`$ with $`b\ge2`$, $`0\in D\subseteq[0,b)`$ and $`0\in T\subseteq\mathbb N_0`$. Suppose $`T`$ is infinite. The set of high indices is arbitrary initially. Here is a necessary and sufficient condition for $`S`$ to be a finite-seed Stanley sequence, including when $`b`$ is below its largest seed omission.

* The high set $`T`$ is itself a finite-seed Stanley sequence.
* The low digits $`D`$ are three-free modulo $`b`$, including repeated end residues.
* Every missing low digit $`r`$ has an ordered modular cover $`2u-v\in\{r,r+b\}`$ with $`v<u`$ in $`D`$, or it has two reversed pairs $`u<v`$, one with $`2u-v=r`$ and another with $`2u-v=r-b`$. If any missing digit lacks an ordered modular cover, $`T`$ has only finitely many pairs of consecutive integers.

In all cases $`S`$ satisfies Type 1 precisely when $`T`$ does, and likewise for Type 2. The factorization can thus transfer an existing counterexample but cannot create one from a high sequence obeying the dichotomy. [The earlier block theorem](blocks.md) addresses the consequence at a scale beyond the largest omission.

## Necessity

Three-freeness of $`S`$ implies ordinary three-freeness of both factors. We first show that $`-1\in 2T-T-T`$, without knowing that $`T`$ is Stanley. Otherwise $`T`$ contains no consecutive pair. For large $`t\in T`$, the integer $`bt-1`$ lies in the empty preceding row and must be covered. Write its ordered pair as $`bi+v<bj+u`$. Its high reflection $`2j-i`$ cannot be below $`t-1`$, since $`2u-v\le2b-2`$. It cannot be $`t-1`$ by the exclusion of $`-1`$ from $`2T-T-T`$. Its only remaining possible value is $`t`$; by three-freeness of $`T`$ this forces $`i=j=t`$, and then the covering elements are both above the target. This proves the claim.

No low discrepancy $`2u-v-r=b`$ is now possible for $`u,v,r\in D`$: pairing it with the high discrepancy $`-1`$ gives a nonconstant progression in $`S`$. For $`r=0`$, a discrepancy $`-b`$ is impossible by the digit bounds. Thus every cover of $`bt`$ uses only low digits zero in both witnesses, and conversely every ordered cover of $`t`$ lifts to one of $`bt`$. Membership agrees as well. Hence $`H(T)=\{t:bt\in H(S)\}`$, using $`H`$ for the omitted set. It is finite, so $`T`$ is a Stanley sequence: start from its terms through any term above all omissions and continue greedily.

For a Stanley sequence $`T`$, one has $`2T-T-T=\mathbb Z`$. For fixed $`d`$ and sufficiently large $`t\in T`$, the integer $`t+d`$ is selected or covered, giving it as $`2j-i`$ with $`i,j\in T`$. This proves the equality. In particular neither sign of a wrapped low discrepancy is possible, establishing modular three-freeness of $`D`$. The same fiber identity holds for each $`r\in D`$:

```math
t\in H(T)\quad\Longleftrightarrow\quad bt+r\in H(S).
```

Fix a missing digit $`r`$ with no ordered modular cover. For large $`t\in T`$ the missing $`bt+r`$ has a cover. High reflection $`t-1`$ would require an ordered low wrap $`r+b`$. High reflection $`t`$ forces a high diagonal, hence an ordered low pair reflecting to $`r`$. Both are excluded, so the cover must use high reflection $`t+1`$ and a reversed low pair reflecting to $`r-b`$. If $`t+1\in T`$, that high reflection would also be diagonal, incompatible with the required order. Consequently $`T`$ has only finitely many consecutive pairs. Now cover $`b(t-1)+r`$. A positive low wrap is still impossible, and a negative wrap would require the high diagonal at $`t`$ with a reversed pair. Only a direct low reflection to $`r`$ remains, and it must be reversed. This proves all the necessities.

## Sufficiency

Modular three-freeness forces identical low digits in any progression of $`S`$, and ordinary three-freeness of $`T`$ then forbids a nonconstant one. For a large missing target $`bt+r`$ with $`r\in D`$, lift an ordered cover of its missing high index using the common digit $`r`$. For an ordered modular low cover with $`2u-v=r+eb`$, $`e\in\{0,1\}`$, choose a weak representation of $`t-e`$ in $`T`$, meaning an ordered pair or the diagonal at a selected term. Appending the ordered digits gives a genuine ordered cover in either case.

For a digit having only the two reversed representations, at least one of $`t,t+1`$ is absent from $`T`$ for all large $`t`$. It therefore has a strictly ordered high cover. Use the reversed low pair reflecting to $`r`$ when the absent high index is $`t`$, and the one reflecting to $`r-b`$ when it is $`t+1`$. The strict order of the high indices preserves the order of the completed pair. Thus every sufficiently large missing integer is covered and $`S`$ is Stanley.

Finally, for $`m=|D|`$ its ordered terms satisfy $`a_{mj+i}=bt_j+d_i`$, where $`t_j`$ and $`d_i`$ enumerate the two factors. This proves the growth equivalences, including the liminf and limsup in Type 1. ∎

For example, $`D=\{0,2,3,8\}`$ at $`b=9`$ admits no ordered modular cover of 1. The reversed reflections are $`1=2\cdot2-3`$ and $`1-9=2\cdot0-8`$. The other missing digits $`4,5,6,7`$ have ordered covers given respectively by $`2\cdot2-0`$, $`2\cdot8-2\equiv5`$, $`2\cdot3-0`$, and $`2\cdot8-0\equiv7`$ modulo nine. The six unordered digit pairs have reflected residues outside $`D`$ in both directions, so $`D`$ is three-free modulo nine. Any Stanley sequence with only finitely many consecutive pairs can serve as its high set, for instance [Moy and Rolnick’s Corollary 5.2](https://arxiv.org/abs/1502.06013). This illustrates why requiring every missing digit to have an ordered low cover would give an incomplete inverse criterion.
