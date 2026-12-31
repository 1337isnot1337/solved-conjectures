# Repeated-response invariant rank-two discrepancy at walk corank four

31 December 2026. Restricted result for [Kelly–Ulam #1643](https://github.com/1337isnot1337/solved-conjectures/issues/1643). For any ordinary hypomorphic simple graphs matched by actual cards, common walk corank four, and rank-two adjacency discrepancy with invariant range, the graphs are isomorphic, including repeated full responses and coincident invisible eigenvalues. This uses the weighted edge/star input from Leandre Rutz and the preceding [weighted repeated-response reductions](RANK-TWO-WEIGHTED-BALANCE-AND-TWO-TWO-CLOSURE.md). It does not assert the general corank-four or unrestricted reconstruction theorem.

Credit [Rutz's pinned 28 December manuscript](https://github.com/leandrerutz/math-preprints/blob/6db60eec11f34fa04acf1daf32763380b2d27808/kelly-ulam/paper/The-Kelly-Ulam-Reconstruction-Conjecture-for-Graphs-with-Distinct-Walk-Sequences.tex), specifically its Section 2 weighted-count lemma, whose positive-exponent proof was directly read and checked in the preceding note. It applies also to repeated rows. The full theorem of that manuscript claims reconstruction for distinct rows without rank conditions and awaits independent review; no new priority claim for distinct-row subcases.

## 1. The duplicate-pair subspace

As in the earlier notes let x=(zI−A)^(-1)1 be the common full walk function, K its invisible space, D the span of all e_i−e_j with x_i=x_j. Write the nonzero rank-two discrepancy as Delta=A'−A=pq^T+qp^T, with balanced signed p,q supported on disjoint X,Y. The invariant range U=span(p,q) is a symmetric invariant two-dimensional space and

    A p = a p−||p||² q/2,   A q = b q−||q||² p/2.

The reflection Q_p negating p conjugates A to A' by the earlier cyclic split. Its invariant orthogonal spectator W=K intersect U-perp has dimension two. The weighted edge obstruction proved in the preceding note ensures p in D or q in D: use first nonzero power moments on their disjoint supports and the weighted edge bilinear identity. Exchange roles so p in D.

Pair opposite p signs within each response class. Write p as the sum of m disjoint duplicate pair differences p_j, each of squared norm two. Their span E is in K and is orthogonal to q. Thus m<=3 because dim K=4. The reflector negating E is precisely the permutation T transposing those m pairs, irrespective of any further repeated responses.

If m=1, Q_p itself is a literal transposition. If m=3, E=span(p) direct sum W by dimension and orthogonality. Negating W commutes with A, so Q_E=Q_p Q_W also conjugates A to A'. Again there is an isomorphism.

It remains m=2. Write p=p_1+p_2 and w=p_1−p_2. Then E=span(p,w), w in W, ||w||²=4. If w is an eigenvector of A, its reflection commutes with A, and T=Q_p Q_w conjugates A to A'. Assume otherwise.

## 2. A second signed, disjoint spectator factor

Because W is invariant, write A w=a_w w+c_w h, where h spans W intersect w-perp and c_w nonzero. The literal transposition T of both pairs gives another binary adjacency A''=T A' T=Q_w A Q_w. Its difference from A is

    A''−A=−2c_w(w h^T+h w^T)/||w||².

The diagonal being zero forces h to vanish on X (w has no zero entries there). For each nonzero h coordinate the displayed cross entry is a nonzero ternary difference, so h may be scaled to a balanced signed indicator s supported outside X. After absorbing the scale into the coefficient, A w=a_w w+2 epsilon s with epsilon in {−1,+1}: the factor 2 follows from ||w||²=4 and the nonzero difference entry of magnitude one. Also s orthogonal to q since s in W.

We claim the supports of q and s are disjoint, even though two orthogonal signed vectors need not ordinarily have disjoint supports. At any site z outside X, the signed adjacency column differences in the first and second duplicate pairs are respectively

    p_1^T A e_z = (-2 q_z+2 epsilon s_z)/2 = −q_z+epsilon s_z,
    p_2^T A e_z = (-2 q_z−2 epsilon s_z)/2 = −q_z−epsilon s_z.

Here p_1=(p+w)/2 and p_2=(p−w)/2. Each is the difference of two binary entries, so lies in {−1,0,1}. If q_z and s_z are both nonzero, one of the displayed values has magnitude two. This proves disjointness.

Consequently K is the disjoint-coordinate orthogonal sum of E on X, the one-dimensional q line on Y, and the one-dimensional s line on Z=supp(s). Every component is balanced; any repeated pair must lie within one component's support (a cross-component singleton would not be balanced), and its difference belongs to that component. In particular if q in D then pairing its signs yields a single pair, since the q line has dimension one. Its reflector gives the original isomorphism. If s in D, similarly its reflector is a literal transposition. W=span(w,s) is invariant, so Q_w Q_s negates W and commutes with A; hence Q_s A Q_s=Q_w A Q_w=A'', and T supplies an isomorphism of A' with A. We may assume q,s both not in D.

Finally the two duplicate pairs p_1,p_2 must have different common full response values, say x_1 and x_2. If those values were equal, all four X sites would be one response class, supplying three independent differences supported on X in K, whereas K intersect coordinate-X=E has dimension two.

## 3. A weighted star finishes the remaining case

Let Q_a=q^T x^a and S_a=s^T x^a for coordinatewise powers. Because p in D, Delta x^a=p Q_a for every a. For any positive center exponent t, put u_t=p*x^t, C_t=p^T u_t, where * denotes coordinatewise product. In the two pairs,

    u_t=alpha_t p+beta_t w,
    alpha_t=(x_1^t+x_2^t)/2, beta_t=(x_1^t−x_2^t)/2,
    C_t=4 alpha_t.

The formulas for A p and A w give, against any class-constant vector x^a,

    (A u_t)^T x^a = −C_t Q_a/2 + 2 epsilon beta_t S_a,

since p,w in D. By the weighted-count lemma of Rutz, the weighted two-leaf star with center exponent t and leaf exponents a,b has the same homomorphism sum in the two graphs when t+a+b<n. Subtract it using Delta x^a=p Q_a:

    0=Q_a (A u_t)^T x^b+Q_b (A u_t)^T x^a+C_t Q_a Q_b
     =2 epsilon beta_t (Q_a S_b+Q_b S_a).

Take t=1; beta_1 nonzero by the distinct response values of the two pairs. Since q and s are not in D and are balanced, choose their first positive nonzero moment indices a,b. Vandermonde interpolation over the distinct full-response classes meeting their respective supports gives a<=|Y|−1, b<=|Z|−1. These sets are disjoint and omit X of size four, so a+b+1<=n−5<n. If a<b the term S_a vanishes, if b<a the term Q_b vanishes, and if a=b there are two equal nonzero terms. In every case the weighted identity is violated. This contradicts the final nonisomorphic configuration.

Thus every invariant rank-two discrepancy at walk corank four represents isomorphic graphs. There is no need to assume separate spectra on U and W, distinguish full walk responses, or preserve actual omission labels after the auxiliary transposition: A'' was used only for its binary diagonal/cross entries and a literal isomorphism if s is a duplicate pair. The weighted star compares the actual original deck mates.

## 4. Scope and audit

This uses the earlier Rutz weighted-count theorem input, specifically positive homomorphism weights with total strictly below n. The all-corank balanced-factor claim is credited as a consequence of his weighted edge identity, not asserted as novel for distinct rows. Earlier spectral switching and card routes are credited to [ProofAtlas](https://www.proofatlas.ai/collaboration/graph-reconstruction-conjecture/) and the source stack cited in the earlier notes. Current bounded 31 December prior-art review found no verified general Kelly–Ulam resolution; the claimed Rutz distinct theorem does not address the repeated case proved here. No priority certification.

Audit: pairing balanced signs uses only equality classes, not actual twins. m<=3 because q is independent and perpendicular to E. The m=3 subspace equality uses dim W=2 and the invariant symmetric orthogonal complement; negating W commutes with A even when eigenvalues coincide. In m=2, Q_p and Q_w commute because p,w orthogonal, and their product is the actual permutation T. The diagonal and ternary tests on A'' are valid as a binary conjugate without assuming any per-index card agreement. Coefficient epsilon=±1 uses ||w||²=4. The two binary difference equations force q,s disjoint, which in turn is essential for the dimensional repeated-class argument and the strict power-index bound. In the star calculation the q cross contribution cancels the quadratic Delta term exactly; the remaining term is nonzero by the minimal moment indices. Written self-audit only; no independent review or formal verification. Retain on research.
