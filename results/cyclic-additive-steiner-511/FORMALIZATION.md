# Lean formalization of the cyclic additive (511, 7, 1)-design

The target is the existence question of Buratti, Galici, Montinaro, Nakić and Wassermann ([arXiv:2511.01073](https://arxiv.org/abs/2511.01073), §1): is there a cyclic EA(2⁹)-additive (511, 7, 1)-design? The module [`CyclicAdditiveSteiner511.lean`](../../lean/Conjectures/CyclicAdditiveSteiner511.lean) proves the theorem of [PROOF.md](PROOF.md) with the construction given there. It uses no `sorry`, no custom axioms and no `native_decide`; its main theorems depend only on `propext`, `Classical.choice` and `Quot.sound`.

## Statements

`CyclicAdditiveSteiner511.IsCyclicAdditiveSteinerDesign G k blocks` says, for a finite abelian group $G$ and a family `blocks` of finite subsets of $G$:

- every block is a $k$-element subset of the point set $`G\setminus\{0\}`$;
- any two distinct nonzero elements of $G$ lie in exactly one block;
- every block sums to $0$ in $G$;
- some additive automorphism $\sigma$ of $G$ maps a set to a block exactly when the set is a block, is a single cycle in Mathlib's sense (`Equiv.Perm.IsCycle`), and has support exactly $`G\setminus\{0\}`$.

So $\sigma$ is a design automorphism that permutes the points in one cycle of length $\lvert G\rvert-1$. Requiring $\sigma$ to be additive is stronger than the source's definition of cyclic.

**Lean excerpt**

```lean
theorem exists_cyclic_additive_steiner_511 :
    (Finset.univ.erase (0 : Fin 9 → ZMod 2)).card = 511 ∧
      ∃ blocks : Finset (Finset (Fin 9 → ZMod 2)),
        IsCyclicAdditiveSteinerDesign (Fin 9 → ZMod 2) 7 blocks

theorem exists_cyclic_additive_steiner_511_of_elementary (G : Type*) [AddCommGroup G] [Fintype G]
    [DecidableEq G] (hcard : Fintype.card G = 2 ^ 9) (helem : ∀ x : G, x + x = 0) :
    (Finset.univ.erase (0 : G)).card = 511 ∧
      ∃ blocks : Finset (Finset G), IsCyclicAdditiveSteinerDesign G 7 blocks
```

The first theorem is the statement for EA(2⁹) $=(\mathbb Z/2)^9$. The second gives the same conclusion for every elementary abelian group of order $2^9$. The concrete design is `blocksE_isCyclicAdditiveSteinerDesign : IsCyclicAdditiveSteinerDesign E 7 blocksE`.

## What the definitions model

- `E` is $\mathbb F_2[X]/(X^9+X^4+1)$, encoded as `Fin 512`: the number $\sum c_i2^i$ stands for $\sum c_iX^i$, and addition is bitwise exclusive or. `mulA` is multiplication by $\alpha=X$: shift, then replace $X^9$ by $X^4+1$. It is proved additive.
- `pwZ e` is $\alpha^e$ for $e\in\mathbb Z/511$. A kernel computation, `orbitGo_check`, shows that $\alpha^1,\dots,\alpha^{510}\ne1$ and $\alpha^{511}=1$. So `pwZ` is a bijection from $\mathbb Z/511$ onto $`E\setminus\{0\}`$.
- `A`, `B` and `H` are the exponent sets of PROOF.md. `blk i` lists $2^iA$ for $i<9$, $2^{i-9}B$ for $9\le i<12$, and $H$ for $i=12$. The blocks are `blockE i t`, which is $`\{\alpha^{b+t}: b\in \mathrm{blk}\ i\}`$.
- The Singer cycle `sigmaE` is $x\mapsto\alpha x$.

## Proof structure

- **Zero sums.** `base_sum` computes the thirteen sums $\sum_{b}\alpha^b$ over $2^jA$, $2^jB$ and $H$ in the kernel. A translate by $t$ is the image under the additive map $x\mapsto\alpha^tx$, so its sum is also zero (`sum_blockE`).
- **Pairs.** The kernel checks that the differences of the twelve base blocks avoid $H$ (`blk_diff_not_inH`) and cover every residue outside $H$ (`blk_diff_surj`). For the covering, a generated table `witL` names a block shape and ordered pair for each residue, and the kernel checks all $511$ entries (`wit_spec`), so it never searches. Both sets have $504$ elements, so the differences are distinct (`blk_diff_injective`). This is the difference-family argument of PROOF.md. `exp_exists` and `exp_unique` give the unique block for each pair of exponents, and `unique_blockE` transfers this to points. The $130305$ pairs are never enumerated. The module checks in about 30 seconds within the 8 GiB per-file memory limit that `scripts/verify_lean.sh` sets.
- **Cyclicity.** Multiplication by $\alpha$ maps `blockE i t` to `blockE i (t+1)`. Every nonzero point is $\alpha^e\cdot 1$, and the only fixed point is $0$.
- **Transport.** Any two finite groups of the same order with $x+x=0$ are $\mathbb Z/2$-vector spaces of the same dimension, hence isomorphic (`nonempty_addEquiv_of_elementary`). `PreDesign.map` moves the design along such an isomorphism.

## Scope

The existence theorem of PROOF.md is formalized completely. The remarks in PROOF.md are not formalized: the block count $6205$, Frobenius invariance, and the fact that only the cosets of $H$ are subspaces. The model proves no field axioms for $E$, because the theorem uses only its additive group, the additive map `mulA` and the order of $\alpha$. That $X^9+X^4+1$ is irreducible is therefore not used or proved.

Compile with `lake env lean -DwarningAsError=true Conjectures/CyclicAdditiveSteiner511.lean` from `lean/`; it takes about 30 seconds.
