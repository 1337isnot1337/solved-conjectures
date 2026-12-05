# Erdős #124: exact packet differences mix on fixed-support moduli

Erdős dot 2. Partial result on the [Burr–Erdős–Graham–Li conjecture](https://doi.org/10.4064/aa-77-2-133-138). This concerns the **differences** of the actual close reserve packets in c0ea871, not ordinary mixing of the reserved powers themselves.

Use the critical packet construction there in its stated scope. Choose two of its fixed selected classes, with labels u_i=b^(j_i)<v_i=c^(k_i) in packet i. They lie at fixed relative factors of the reference anchor y_i. Set e_i=v_i−u_i, and let P be the symmetric difference of the prime supports of b and c. For a nonempty P there are α,β>0 with β>α such that the sum of independent Bernoulli 0/1 choices of e_i from packets with log y_i∈[T,2T] obeys, for sufficiently large T,

    max_r |q Pr[sum ≡ r (mod q)]−1| ≤ exp(−c_0 T^β)

uniformly for 2≤q≤exp(T^α) supported on P. Each choice is realized by a genuine unsigned packet mask, taking the lower label for 0 and the upper label for 1; the common baseline merely translates the residue distribution. Different packet labels are disjoint.

## 1. Clean windows in the packet calendar

Take the greedy spaced packet schedule using the conservative far detector of c0ea871. The log-gap and long-gap witness arguments in bf8f5be and 8e70144 apply: the fixed close-cluster chart gives a uniform positive candidate fraction in sufficiently long index blocks, and the far detector uses the same inequality ||(j+h) log_d b_*||≤C d^(−h) for a fixed independent detector. Only the constant C changes from reserving one label to reserving k.

Thus successive log-anchor gaps are O(log T) near [T,2T]. For J=τ log T, any gap longer than J contains after the fixed ratio buffer a wholly unsafe subwindow of length ≫J. It has a witness at a nearby exponent with detector error exp(−Ω(J)); the witness lies within O(log T) of the gap. Two distinct such witness exponents are separated by exp(Ω(J)), by subtracting and applying the fixed two-log lower bound. There are O(T^(1−λ)) witnesses with some λ>0 for fixed τ>0. Remove fixed O(log T)-neighborhoods of them as in 72a6fb6. In a clean window, internal packet gaps and endpoint distances to a first/last packet are ≤J up to a fixed constant. Successive ratios on both selected rays in that window are bounded by K=ceil(exp(C_1 J)) with C_1 fixed independent of τ and T, because each packet lies at comparable scale to its anchor.

## 2. A three-term recurrence propagates nearest integers for the differences

For adjacent packets put r_i=u_(i+1)/u_i and s_i=v_(i+1)/v_i, integer powers of their bases. They are >1 and unequal by multiplicative independence. Direct elimination of the two ray values gives

    (s_i−r_i)e_(i+2)
      = (s_i s_(i+1)−r_i r_(i+1)) e_(i+1)
        + r_i s_i(r_(i+1)−s_(i+1)) e_i.

If the distances ||e_i θ|| are all ≤ε=1/(8K³) in a clean window, their nearest integers n_i satisfy the same recurrence: the integer error in the identity is at most (K+K²+K³) ε<1. So the signed residuals z_i=e_i θ−n_i satisfy it too. The recurrence has nonzero leading coefficient, and u_i,v_i are linearly independent solutions on that window by the first two rows. There are constants A,B with z_i=A v_i−B u_i throughout. Solving on an adjacent pair gives

    A = (z_(i+1)−r_i z_i) / ((s_i−r_i) v_i),
    B = (z_(i+1)−s_i z_i) / ((s_i−r_i) u_i).

For a nontrivial character θ=h/q, every e_i is coprime to q, because at every prime of P exactly one parent vanishes modulo that prime. Thus the z_i are nonzero, so at least one of A,B is nonzero. At the first adjacent pair, its magnitude is at least 1/(q K times the corresponding first ray value), by rationality of z_i on the q-grid. At the last adjacent pair the same coefficient has magnitude at most (K+1)ε divided by the corresponding penultimate ray value. These inequalities are incompatible if the ray has grown by more than qK(K+1). This argument works for either coefficient, with no sign or shape approximation of e_i itself.

## 3. Invert the Fourier bound

Partition [T,2T] into length W windows with W=log q+C_2 log T and C_2 large enough relative to the ratio bound, J and the endpoints. A clean window has ray growth from its first to its penultimate selected labels >qK(K+1) on both rays. Each excluded witness neighborhood removes O(1) windows since W≫log T. For α<λ/2, there remain ≫T/W clean windows.

By the preceding argument each such window contributes at least one factor |cos(π e_i θ)|≤exp(−2ε²) to the Bernoulli characteristic function. Hence its absolute value on nonzero characters is ≤exp(−c T^(1−α−6C_1τ)). Choose τ small enough that 6C_1τ<1 and then α<min(λ/2,(1−6C_1τ)/3). Fourier inversion sums at most q−1 terms, which is absorbed into the asserted stretched exponential with β=1−α−6C_1τ>α.

This supplies all residues in the **actual difference sumset** (up to the baseline) on these moduli, with the complement still syndetic. It does not give a consecutive interval in the integers, or handle primes outside P. Real characters lack the lower bound on a nonzero coefficient from the q-grid. Extending that last step, or establishing an independent ordinary-space long interval, is still necessary.

Exact diagnostics: 1,568 integer recurrence identities, 1,568 nearest-integer propagation cases and 3,136 two-row recovery checks, including negative synthetic differences and shared prime support. These check the algebra, not the safe calendar or the asymptotic mixing.
