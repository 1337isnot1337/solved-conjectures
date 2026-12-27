# Rank-three adjacency switches require nontrivial exterior coupling

**27 December 2026. Partial research for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643).** Combines a rank-three obstruction with the earlier [RANK-TWO-PROJECTIVE-LOCALIZATION.md](RANK-TWO-PROJECTIVE-LOCALIZATION.md). No general resolution, no independent review or formal verification.

## 1. Ternary symmetric rank-three differences

Let A,A' be simple graph adjacencies aligned by distinct recovered full fingerprints of the complete persistent colored deck. Their difference Delta=A'-A is symmetric, zero diagonal, with entries in {-1,0,1}. Its range lies in the common constant response kernel K. Suppose its rank is exactly three.

A nonzero zero-diagonal symmetric real matrix of rank three is indefinite. By a real rank factorization, Delta=Z J Z^T, where Z has three independent columns and J is a nonsingular diagonal form of signature (2,1) or (1,2). Each nonzero row vector of Z is isotropic. Two such vectors have zero J-pairing exactly when they are proportional: after possibly reversing the form sign, normalize the time coordinate of each to one; the two remaining coordinates are unit vectors, and their pairing is zero exactly when their dot product is one. A zero row corresponds to an isolated zero row of Delta, because the rows of Z span the three-dimensional space.

Thus the nonzero pattern between active coordinates is complete multipartite, with parts the projective classes of isotropic rows. There are at least three parts since Z has row rank three. There cannot be four: choosing one site from each of four distinct parts gives a principal four-by-four zero-diagonal matrix all of whose offdiagonal entries are +/-1. Its determinant is

```math
3-2(\epsilon_1+\epsilon_2+\epsilon_3),
```

where each epsilon is the product of the four entries around one of the three unoriented Hamiltonian cycles on four sites. Indeed the three pair-of-transpositions permutation terms each contribute +1, and each unoriented four-cycle gives two terms of sign minus. This determinant is odd and therefore nonzero, contradicting rank three.

Exactly three disjoint active supports X_1,X_2,X_3 result. Within each support the nonzero row factors of Z are proportional, and their absolute factors must coincide because every cross-part matrix entry has absolute value one. We can normalize three disjoint vectors p_i with entries +/-1 on X_i and zero elsewhere so that

```math
\Delta=\sum_{1\le i<j\le3}\eta_{ij}(p_i p_j^T+p_j p_i^T),
\qquad \eta_{ij}\in\{-1,1\}.
```

The range U of Delta is exactly the span of the three p_i. In particular each p_i belongs to K, so it is sign-balanced separately on every persistent color by the leading color-indicator observations. If full b columns are distinct within each color, then each nonempty support of p_i has at least four vertices: a support of two would be two opposite signs in one color, implying identical b columns from Bp_i=0. This also gives a simple support-capacity obstruction, independent of invariance.

The complete multipartite zero-diagonal rank pattern is classical; see Grood et al. below. The exact three-part conclusion here uses the ternary adjacency-difference entries.

## 2. A coupling identity without assuming invariance

Use the orthonormal basis u_i=p_i/sqrt(n_i) of U, where n_i=|X_i|. In the decomposition U direct sum U-perpendicular write

```math
A=\begin{pmatrix}S&C\\ C^T&H\end{pmatrix},\qquad
A'=\begin{pmatrix}S'&C\\ C^T&H\end{pmatrix},\qquad
J_0=S'-S .
```

J_0 has zero diagonal and offdiagonal entries eta_ij sqrt(n_i n_j), all nonzero. Neither adjacency is assumed to preserve U.

The aligned full diagonal resolvents a_i agree, so all aligned diagonal entries of A^2 and (A')^2 agree (the degree). For each support X_i let P_i be its coordinate projection. It preserves both U and U-perpendicular, and on U is the rank-one projection onto u_i, because these basis supports are disjoint. The lower-right block of (A')^2-A^2 is zero and the upper-left block is (S')^2-S^2. Thus the trace of P_i((A')^2-A^2)=0 gives

```math
((S')^2)_{ii}=(S^2)_{ii}.
```

The diagonal of S'=S+J_0 equals that of S. Subtract its squared diagonal contribution to obtain equality of the sums of the two offdiagonal squares in each row. With three rows these three equations determine the three individual squared offdiagonal entries: subtract or add pairs of sums. Consequently all offdiagonals must flip signs (since J_0 changes each of them), and

```math
s'_{ij}=-s_{ij},\qquad s_{ij}=-(J_0)_{ij}/2\ne0\quad(i\ne j).
```

The same relation can be checked directly from the binary cross-part switch and the sign balance of each p_i, but the degree argument only requires aligned diagonal squares and is independent of any particular color arrangement.

Put a=s_12,b=s_13,c=s_23. For symmetric three-by-three S with fixed diagonal and fixed offdiagonal squares, its trace of the cube differs from that of S' only in the triangle term: the six ordered distinct-index triangle terms change sign, so

```math
\operatorname{tr}((S')^3)-\operatorname{tr}(S^3)=-12abc .
```

The common full characteristic polynomial on the common diagonal gives equal trace of the cubes of A,A'. Block multiplication and cyclicity of trace give

```math
0=\operatorname{tr}((S')^3)-\operatorname{tr}(S^3)
  +3\operatorname{tr}(J_0 CC^T),
\qquad
\operatorname{tr}(J_0 CC^T)=4abc.
```

Here H and C are unchanged, so the traces from H^3 and H C^T C cancel. Since |a|=sqrt(n_1n_2)/2 and similarly for the other two pairs,

```math
|\operatorname{tr}(J_0 CC^T)|=\frac{n_1 n_2 n_3}{2}.
```

In particular, using the spectral norm of the real symmetric J_0 and nonnegativity of CC^T,

```math
\|C\|_F^2\ge\frac{n_1 n_2 n_3}{2\|J_0\|_{op}} .
```

This is a necessary coupling bound for any rank-three same-deck adjacency ambiguity, independent of whether U is a color-invariant space. It is not a sufficient condition for a switch or an assertion the quantities can all be computed without a candidate U.

## 3. Invariant rank-three switches are impossible

If A preserves U, symmetry gives C=0, directly contradicting the nonzero coupling identity. Thus any nonzero rank-three adjacency difference with the same aligned diagonal squares and full spectrum must have a range that is not A-invariant. (The corresponding range is also not A'-invariant since the exterior coupling is unchanged.)

In the complete colored deck setting with K color-invariant, A preserves K: for h in K, Dh stays in K, Vh=0, and BA=BD-V gives BAh=0. If dim K=3 then every rank-three adjacency difference would have U=K, so the invariant-rank-three obstruction applies. This does not need separate principal-minor recovery or a spectrum-simplicity assumption.

Combine this result with rank-one impossibility and the rank-two projective-localization theorem:

- If K is color-invariant, dim K<=3, full b distinct within every color, and each projective response class has at most five vertices, then the persistent colored graph is reconstructible. In fact rank-two localization requires at least six sites in one class, and rank three is excluded as above.
- The maximum class size can be replaced by other sufficient exclusion tests from RANK-TWO-PROJECTIVE-LOCALIZATION: e.g. each projective class supports an invisible space of dimension below two; or each supports dimension at most two and contains at most seven vertices. In either case there is no rank-two difference. This permits arbitrarily many large color classes, and the restrictions concern the extracted spectral response rather than graph order.

When the persistent colored deck was itself recovered from the ordinary deck, these are ordinary reconstruction criteria. They do not cover non-color-invariant K of dimension three (unless rank three is ruled out on other grounds) or higher-rank differences. In the purely monochromatic case, the projective class comprises all full scalar responses, so the direction-size criterion alone is restrictive.

## 4. Prior art and audit

[Grood–Harmse–Hogben–Hunter–Jacob–Klimas–McCathern, Minimum rank with zero diagonal, Electronic J. Linear Algebra 27 (2014), section 2](https://www.emis.de/ft/34536) classifies connected graphs allowing minimum zero-diagonal rank at most three as complete multipartite. That pattern result is explicitly prior art. [Wang–Wen–Guo 2025](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v32i4p33/pdf/) treats rooted generalized cospectrality and graph reconstruction by orthogonal equivalences. The distinct present steps are the ternary rank-three signed tripartite restriction with the nonzero exterior-coupling identity and its combination with the deck-derived projective localization. Search did not establish an exact earlier result; priority uncertain. The general Kelly–Ulam conjecture is still open.

Audit: nonzero rows Z span the nondegenerate real signature space, so zero pairing for all rows forces zero. Pairwise proportionality classes define complete multipartite nonzero pattern; the four-site determinant counts all nonvanishing permutation types, so four classes contradict rank three. The signed factors are normalized by comparing absolute cross entries to a fixed vertex outside each part. Each P_i commutes with the orthogonal projection onto U, owing to disjoint supports, so in the trace calculation the offdiagonal blocks of (A')^2-A^2 contribute nothing and the lower-right block vanishes. The three equal row square sums imply three equal edge squares; the nonzero cross differences force sign flips, not an arbitrary sign assignment. The block trace cube identity retains the coupling term and does not silently assume C=0. The lower bound uses the exact sign-independent absolute value of abc. Invariance is introduced only after this identity is proved. No new full solved-conjecture entry, no priority claim or independent audit; keep on research.
