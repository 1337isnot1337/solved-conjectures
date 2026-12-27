# A trace-one criterion for the Gaussian construction at odd discriminant

OpenAI Codex and Cinna Davis · 27 December 2026 · [Issue 3359](https://github.com/1337isnot1337/solved-conjectures/issues/3359)

This research note concerns one construction for the remaining case of [Elgamal, Conjecture 21](https://arxiv.org/pdf/2612.22046v2#page=9). We prove a criterion for that construction, without showing that the criterion always holds. An arbitrary symmetric integer matrix as in the conjecture need not arise from the construction.

Keep the notation $`K,O,D,E,R`$ of the [even-discriminant argument](https://github.com/1337isnot1337/solved-conjectures/blob/21f361e5758b22ef7fcc98141d75d6bc52b433ae/research/quintic-squares/EVEN.md), but now suppose the field discriminant is odd. This is automatic if the quintic has odd discriminant. Then $`O/2O`$ is a product of finite fields. We have $`R=O_E`$. This holds away from two by the discriminant of $`X^2+1`$, and at each prime above two the polynomial of $`1+i`$ is Eisenstein over the unramified completion.

Call a pair $`(I,t)`$ admissible if $`I`$ is a fractional ideal of $`R`$ and $`t\in K`$ is totally positive with
```math
 tI\bar I=D^{-1}R .
```
As in Section 1 of the linked proof, there is such a pair. The associated pairing $`B(x,y)=\mathop{\mathrm{Tr}}_{K/\mathbb Q}(t\,\mathop{\mathrm{Re}}(x\bar y))`$ is integral and unimodular on $`I`$.

**Proposition.** Some admissible pair gives the standard integral lattice of rank ten if and only if there is a totally positive $`\beta\in D^{-1}`$ with all three properties below.

1. $`\mathop{\mathrm{Tr}}_{K/\mathbb Q}\beta=1`$.
2. Every finite prime of $`K`$ inert in $`E/K`$ occurs to even exponent in the integral ideal $`\beta D`$.
3. $`\beta\not\equiv1\bmod 2D^{-1}`$.

A positive answer suffices for the quintic by taking multiplication by its root. If property 3 is dropped, a witness to the other two always exists.

**Proof.** Start with an admissible pair. It has a unit vector $`e`$ for $`B`$, either by standardness or by the short characteristic vector argument of Section 1. Set $`\beta=te\bar e`$. This is totally positive of trace one, and
```math
 J=eI^{-1}\subset R,\qquad J\bar J=\beta D R .
```
Thus $`\beta\in D^{-1}`$, and $`\beta D`$ is the ideal norm of $`J`$. Conversely property 2 is exactly what one needs for such an integral $`J`$, by choosing exponents separately above each prime. Then $`(J^{-1},\beta)`$ is admissible and $`e=1`$ has squared length one. Division by $`e`$ identifies the original form with this normalized form.

In the normalized form the orthogonal units $`1,i`$ imply that the lattice is nonstandard exactly when $`w=1+i`$ is characteristic. Indeed every characteristic vector of squared length two must be congruent to $`w`$ modulo twice the lattice, and [Elkies’ theorem](https://arxiv.org/pdf/math/9906019#page=1) applies. The standard lattice has no characteristic vector of squared length two.

We show that $`w`$ is characteristic exactly when $`\beta\equiv1\bmod 2D^{-1}`$. The test takes place at two and can be made separately at each dyadic prime $`\mathfrak p`$ of $`K`$. Write $`A=O_{\mathfrak p}`$ for the completed local ring, $`k=A/2A`$, and $`\pi=1+i`$. The codifferent at $`\mathfrak p`$ is $`A`$. If $`J_{\mathfrak p}=\pi^m A[i]`$, then $`\beta=2^m u`$ for a unit $`u\in A`$. In the coordinates $`\pi^{-m}(x+iy)`$, the form has squared length $`\mathop{\mathrm{Tr}}(u(x^2+y^2))`$. It is odd since the square map on $`k`$ is bijective and $`k/\mathbb F_2`$ has nonzero trace. If $`m>0`$, the coordinates of $`w`$ are those of $`\pi^{m+1}`$, which lie in $`2A[i]`$, so it cannot be characteristic there.

For $`m=0`$, write $`b`$ for the image of $`\beta`$ in $`k^\times`$. The characteristic test in each coordinate is
```math
 \mathop{\mathrm{Tr}}_{k/\mathbb F_2}(b x^2)
 =\mathop{\mathrm{Tr}}_{k/\mathbb F_2}(b x)\quad(x\in k).
```
The left side is the trace of $`\sqrt b\,x`$. Nondegeneracy gives $`b=\sqrt b`$, equivalently $`b=1`$. Taking all dyadic factors proves the criterion. ∎

There are only finitely many candidates because the positive trace-one simplex is bounded in the real embeddings and the codifferent is a lattice. The open step for this approach is to exclude the possibility that every candidate passing the ideal test has the same residue as one at two. Failure of that exclusion for a field would only obstruct the Gaussian construction there.
