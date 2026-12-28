# Transfer identities used in the period proof

## A 3-adic limit of the counts

For each modulus $`3^r`$, choose a cutoff $`H`$ such that the product of the edge weights $`b(h)=(2h+1)^2`$ for $`0\le h<H`$ vanishes modulo $`3^r`$. A path reaching height $`H`$ crosses each of these edges upwards and contributes zero at this precision. Work with the symmetric matrix $`T`$ on heights $`0,\ldots,H-1`$, with weight $`2h+1`$ in both directions across edge $`h,h+1`$. On a closed walk each edge is crossed equally often upwards and downwards, so $`(T^{2n})_{00}`$ is $`L_n`$ modulo $`3^r`$.

Put $`W=T^4`$. Modulo three, the edges of weight zero cut $`T`$ into a first block of size two and blocks of size at most three. A size-two block squares to the identity. A size-three block $`S`$ satisfies $`S^3=2S`$, since both its edges have square one. A size-one block is zero. These identities give $`W^2=W`$ and $`T(I-W)=0`$ modulo three. Over $`\mathbb Z_3`$, the commuting sequence $`W^{3^j}`$ converges to a symmetric idempotent $`P`$. Indeed, cubing two commuting matrices congruent modulo $`3^a`$ improves congruence to $`3^{a+1}`$ for $`a\ge1`$. Apply this to consecutive powers and to the pair $`W^2,W`$ to prove convergence and idempotence respectively. In particular $`P\equiv W\pmod3`$.

Define $`S_n=\lim_{j\to\infty} L_{n+2\cdot3^j}`$ in $`\mathbb Z_3`$. Modulo each $`3^r`$ this is $`(T^{2n}P)_{00}`$. This argument also shows the answers obtained at different cutoffs are compatible, since they come from the same sequence of integer counts.

Write $`e_0`$ for the first coordinate vector and $`y=(I-P)e_0`$. The first block gives $`We_0\equiv e_0\pmod3`$, so $`y\equiv0\pmod3`$. We also have $`T(I-P)\equiv0\pmod3`$. Commutation and symmetric idempotence give
```math
L_n-S_n \equiv y^\mathsf{T}\bigl(T(I-P)\bigr)^{2n}y \equiv 0 \pmod{3^{2n+2}}.
```
For the last congruence choose precision at least $`2n+2`$. Each matrix factor contributes one power of three and each vector contributes one more.

## Exact comparison with the original counts

We can sharpen the comparison to the following congruence for every odd $`n\ge3`$.
```math
\frac{L_n-S_n}{3^{2n+2}}\equiv9\pmod{27}.
```
For any sufficiently large cutoff, let $`Q=I-P`$, $`u=Qe_0/3`$, and $`U=TQ/3`$. The scaled difference is $`u^\mathsf{T}(U^2)^n u`$. For its value modulo 27 it suffices to compute $`T,P`$ modulo 81. The symmetric edge at height 40 has weight 81, splitting off heights 0 through 40 modulo 81. Since the projection is a power of $`T`$ at finite precision, the computation at these 41 heights determines the answer. The exact certificate takes $`P=T^{4\cdot81}\bmod81`$ and obtains
```math
(U^2)^8u=(U^2)^2u\bmod27.
```
The dots with $`u`$ at $`n=3,5,7`$ are all 9 modulo 27. The state recurrence propagates the period six at every subsequent index. Thus $`v_3(L_n-S_n)=2n+4`$, with leading digit 1.
