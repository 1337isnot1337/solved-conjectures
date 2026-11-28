# Conjecture 1 follows negatively from the earlier majorization construction

Jin, Li, Hara and Chen’s 30 August 2026 preprint gives a construction that implies a counterexample to the precise Lyapunov positivity conjecture in equations (23)–(24) of Han, Sabag, Kostina and Hassibi. The derivation below uses the positive definite matrix and encoder matrix produced in the distinct-eigenvalue case of their sufficiency proof. [Jin et al., §IV-C, equations (20)–(22)](https://arxiv.org/html/2608.29511v1#S4.SS3) · [Han et al., Conjecture 1, p. 6](https://arxiv.org/pdf/2406.17196v2#page=6).

## Feasible matrix instance at power 48

Take $`A=\mathop{\mathrm{diag}}(4,3,2)`$, $`B=A^{-1}`$, and two unit-gain channels $`H=I_2`$. The squared eigenvalue moduli $(16,9,4)$ are log-majorized by $(24,24,1)$. Their successive products are $16,144,576$, compared with $24,576,576$. Subchannel powers $(24,24)$ give the strict inequalities in (9a) with Jin et al.’s auxiliary parameters $(24,24)$. Equations (20)–(22) give $`X\succ0`$ and a real $2\times3$ matrix $M$ such that

```math
A X^{-1} A = X^{-1}+M^{\mathsf T}M,
\qquad
M X M^{\mathsf T}=23 I_2.
```

The first identity follows by inverting (22) and using that $A$ is diagonal. The second follows from (20) with $`X=ZZ^{\mathsf T}`$. Set $`\Pi=24 I_2`$, $`\Gamma=M`$, $`d=1/25`$, and

```math
J=X^{-1}-d A X^{-1} A.
```

The matrix $`X^{1/2}M^{\mathsf T}M X^{1/2}`$ has eigenvalues $23,23,0$ by the second identity. Congruence of $J$ by $`X^{1/2}`$ therefore yields eigenvalues $1-24d,1-24d,1-d$, all positive. Also $`X^{-1}-B X^{-1} B=B M^{\mathsf T}M B`$. Subtracting $BJB$ from $J$ now gives

```math
J-BJB=B M^{\mathsf T}M B-d M^{\mathsf T}M.
```

Since $`(I_2+H\Pi H)^{-1}=d I_2`$, this is exactly Han et al.’s equation (23). Its solution is unique since all products of two diagonal entries of $B$ are strictly less than one.

## Every sparse assignment needs power above 50

An encoder with exactly one nonzero entry in each column partitions the modes between the two channels. Consider a nonempty assigned set $S$, channel power $p$, and $b_i=B_{ii}$. The entrywise Lyapunov equation and congruence by the inverses of the nonzero encoder entries give the block

```math
(1-d_p)T-\mathbf 1\mathbf 1^{\mathsf T},
\qquad T_{ij}=\frac1{1-b_i b_j},\qquad d_p=\frac1{1+p}.
```

Here $T$ is positive definite because it is the sum of the Gram matrices of $b_i^k$ for $k\ge0$, and the first $|S|$ powers form a nonsingular Vandermonde matrix. For $`D=\mathop{\mathrm{diag}}(b_i)_{i\in S}`$, the identity $`T-\mathbf 1\mathbf 1^{\mathsf T}=DTD`$ and the determinant lemma give

```math
1-\mathbf 1^{\mathsf T}T^{-1}\mathbf 1
 =\frac{\det(DTD)}{\det T}
 =\prod_{i\in S}b_i^2.
```

The block is positive definite precisely when $`1-d_p>\mathbf 1^{\mathsf T}T^{-1}\mathbf 1`$, or $`p>(\prod_{i\in S} A_{ii})^2-1`$. The unordered products of the eigenvalues assigned to the two channels are $(1,24)$, $(2,12)$, $(3,8)$ and $(4,6)$. An empty channel costs zero. The least sum of squared products minus two is $4^2+6^2-2=50$. This gives a strict gap from the feasible power of 48.

The named matrix assertion is thus false as a consequence of the earlier construction. The repository's later [direct rational two-mode proof](PROOF.md) gives a different instance and the open interval of unequal channel gains.
