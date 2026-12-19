# Frobenius reserves and a contiguous menu on the surviving power lane

Fix a prime $`p`$, $`m=\lceil\log_2p\rceil`$, and a multiplier $`x`$ of order greater than $`\sqrt p`$. For independent fair binary words $`W_m,W'_m`$ on the first $`m`$ powers, set $`E=-\ln\Pr(W_m(x)=W'_m(x))`$, $`h=E/m`$, and $`Y=|S_m(x)|`$. Use the full monic unit polynomial $`D`$ from the doubled-width comparison, of degree $`d_D`$. In its power-basis coordinates let $`A`$ have the first $`m`$ powers as columns, $`G=AA^{\mathsf T}`$, and $`V=G^{-1/2}A`$, so $`VV^{\mathsf T}=I`$. The kernel $`\Gamma`$ of reduction to the field on the lattice $`G^{-1/2}\mathbb Z^{d_D}`$ has all rank-$`j`$ subdeterminants at least $`\exp(wj)`$ with $`w\ge a_0/h`$. These assertions hold for sufficiently large $`p`$ and sufficiently small $`h`$ in an absolute range. Choose an irreducible factor $`P`$ of $`D`$ vanishing at $`x`$ modulo $`p`$, let $`\alpha=T\bmod P`$, and fix an embedding with $`b=\ln|\alpha|\gt0`$. [The original power coordinates and their modular relation lattice](biased-packets-inside-the-support-of-one-original-binary-word.md)

Fix an auxiliary prime $`\ell`$ and an integer $`k\ge0`$ with $`e=\ell^k\le m`$. Put $`n_j=\lceil m/\ell^j\rceil`$, $`\beta_j=\alpha^{\ell^j}`$, $`e_j=[\mathbb Q(\alpha):\mathbb Q(\beta_j)]`$, $`d_j=\deg(P)/e_j`$, and $`n'=n_k`$. Denote by $`E'`$ the fair collision entropy at $`x^e`$ on $`n'`$ sites and write $`h'=E'/n'`$, $`b'=eb`$. Factor $`P`$ modulo $`\ell`$ as $`\prod_f f^{a_f}`$ into distinct monic irreducibles. With $`C_\ell(0)=1`$, define

```math
\begin{aligned}
 r_j&=d_j-\sum_f\deg(f)\left\lceil \frac{a_f}{e_j\ell}\right\rceil ,
\\ C_\ell(L)&=\frac1\ell\sum_{a=0}^{\ell-1}\cos^{2L}(\pi a/\ell)
                   \qquad(L\ge1),
\\ F_k&=\sum_{j\lt k}r_j\ln\frac1{C_\ell(\lfloor n_j/d_j\rfloor)} .
\end{aligned}
```

Assume $`E'\ge2`$ and $`h'+b'\le1/4`$, and take $`q=\lfloor1/(h'+b')\rfloor`$. With an absolute constant $`C`$ one has

```math
\begin{aligned}
 \ln Y &\ge E'+F_k+
        \ln^+\!\left(\frac{\sqrt{b'}}{h'+b'}\right)-C-J_q ,
\\ J_q&=-d_D\ln\!\left(1-\exp\!\left[-\frac{\exp(2w)}
                              {4\pi\exp(1)(q+1)}\right]\right).
\end{aligned}                                                           \tag{1}
```

For $`d_D\le\exp(\exp(c/h))`$ with sufficiently small absolute $`c\gt0`$, one has $`J_q=o(1)`$ uniformly in these strides as $`h\to0`$. When the original binary equality partition agrees with that at $`\alpha`$ or in the full order $`\mathbb Z[T]/D`$, one may set $`J_q=0`$. At $`\ell=2`$ one may replace any summand of $`F_k`$ by $`t_j\ln2`$, where $`t_j=\min(r_j,\lfloor n_j/2\rfloor)`$.

## Adding the information from the nondivisible sites

Keep every original bit fair and independent except the last $`q`$ bits on the multiples of $`e`$. On those bits choose an independent uniform index in a list of actual tails constructed below. In $`O_j=\mathbb Z[\beta_j]`$, let $`B_j`$ be the sum on sites of exact $`\ell`$-adic valuation $`j`$, expressed in powers of $`\beta_j`$, and let $`Z_j`$ be the sum on all multiples of $`\ell^j`$, including zero. The inclusion $`O_{j+1}\subset O_j`$ gives $`Z_j=B_j+Z_{j+1}`$, with the two pieces independent.

Use the additive quotient $`Q_j`$ of $`O_j/\ell O_j`$ by the subalgebra $`\mathbb F_\ell[\beta_j^\ell]`$, and let $`\pi_j`$ denote projection. This kills $`O_{j+1}`$, including the constant term. The characteristic polynomial of multiplication by $`\beta_j`$ in $`\mathbb Q(\alpha)`$ is $`P_{\beta_j}^{e_j}`$. Its reduction is $`\overline P`$ because Frobenius permutes the roots with multiplicities. Hence $`e_j\mid a_f`$, and the kernel of Frobenius in $`\mathbb F_\ell[T]/\overline P_{\beta_j}`$ consists of multiples of $`\prod_f f^{\lceil a_f/(e_j\ell)\rceil}`$. The dimension of $`Q_j`$ is thus $`r_j`$. Each full consecutive block of $`d_j`$ powers supplies a basis of $`Q_j`$ on nondivisible sites. Discard the remaining cosine-square factors in the character formula for the return probability of $`\pi_j B_j`$, and apply Hölder across the full blocks. A uniform character has independent uniform $`\ell`$-grid values on each basis, giving a return probability at most $`C_\ell(\lfloor n_j/d_j\rfloor)^{r_j}`$. For zero full blocks use the bound one. At $`\ell=2`$ the odd powers span $`Q_j`$ as the iterates of $`\beta_j`$ under multiplication by $`\beta_j^2`$. Its first $`r_j`$ iterates form a basis, so the available first $`t_j`$ give a uniform summand of dimension $`t_j`$. [Frobenius quotients and their original-site bases](frobenius-reserves-on-the-original-binary-power-sites.md)

Write $`H_{\mathrm{Sh}}`$ for Shannon entropy. Since $`\pi_jZ_j=\pi_jB_j`$ is a function of $`Z_j`$, the chain rule gives

```math
\begin{aligned}
 H_{\mathrm{Sh}}(Z_j)
 &=H_{\mathrm{Sh}}(\pi_j B_j)+H_{\mathrm{Sh}}(Z_j\mid\pi_j B_j)
\\ &\ge H_{\mathrm{Sh}}(\pi_j B_j)+H_{\mathrm{Sh}}(Z_j\mid B_j)
 =H_{\mathrm{Sh}}(\pi_j B_j)+H_{\mathrm{Sh}}(Z_{j+1}).
\end{aligned}
```

The final equality uses independence and the injective inclusion of the native orders. Shannon entropy bounds collision entropy from above. Summation therefore gives $`H_{\mathrm{Sh}}(Z_0)\ge F_k+H_{\mathrm{Sh}}(Z_k)`$, including the indicated dyadic refinements.

## The last lane and its reduction to the prime field

The first $`n'-q`$ bits of this lane remain fair. Their native Shannon entropy is at least their entropy at $`x^e`$. In the field the fair Shannon entropy is concave in width: the entropy gained at the last bit is its mutual information with the sum. Dropping the independent first summand can only increase this information, and multiplication by a unit shifts the remaining positions. Hence the fair prefix has native entropy at least $`(1-q/n')E'\ge E'-1`$. The hypotheses give $`q\le n'/2`$.

In the chosen embedding, averaging real projections over the angle gives a projection with sum of absolute values on the last $`q`$ powers at least $`2q\exp(n'b')/(\pi\exp(1))`$, since $`qb'\le1`$. The square root of the full scalar square sum is at most $`S=C_1\exp(n'b')/\sqrt{b'}`$ by the geometric series. Traverse a path of tail words by flipping each bit once from the smaller to the larger projected value. Each step costs at most $`S`$. Keep the first word, then repeatedly keep the first subsequent word at projected distance at least $`S`$ from the last kept word. Each selected gap costs at most $`2S`$ and the final unused length is less than $`S`$. This gives $`M\ge c_1\max(1,q\sqrt{b'})`$ actual tails, with projected distance at least $`|i-j|S`$ between choices $`i,j`$.

The centered fair prefix in this projection has exponential moment bounded by $`\exp(t^2S^2/8)`$. Two native translates whose projected mean difference is at least $`|i-j|S`$ therefore have Hellinger affinity at most $`\exp(-|i-j|^2/2)`$, by exponential tilting and Cauchy–Schwarz. For a uniform menu index $`I`$, bound the posterior Shannon entropy given $`Z_k`$ by its Rényi entropy of order $`1/2`$ and apply Jensen. This bounds $`H_{\mathrm{Sh}}(I\mid Z_k)`$ by the logarithm of $`M^{-1}`$ times the sum of the pairwise affinities of the $`M`$ translated laws. The Gaussian sum gives an absolute bound. The resulting native endpoint satisfies

```math
 H_{\mathrm{Sh}}(Z_k)\ge E'+\ln^+\!\left(\frac{\sqrt{b'}}{h'+b'}\right)-C_2 .
```

The full native $`D`$ output projects onto $`Z_0`$. In whitened coordinates, the centered fair part has subgaussian variance proxy $`1/4`$. The independent menu occupies $`q`$ original sites and has range at most $`\sqrt q`$ in every unit direction by $`VV^{\mathsf T}=I`$. Hoeffding's lemma gives the whole law a variance proxy $`\sigma^2=(q+1)/4`$.

For a native vector $`Z`$ with this subgaussian bound, reduction modulo $`\Gamma`$ loses at most

```math
 H_{\mathrm{Sh}}(Z\mid Z+\Gamma)\le
 \ln\sum_{\gamma\in\Gamma}\exp\!\left(-\frac{\|\gamma\|^2}{8\sigma^2}\right).
```

Indeed, compare the conditional law in each coset with the discrete Gaussian having weights $`\exp[-\|z-\mathbb EZ\|^2/(4\sigma^2)]`$. The cross-entropy bound at $`Z`$ cancels its weight. What remains is the expectation of the log of the sum over $`\gamma`$ of $`\exp[-\|\gamma\|^2/(4\sigma^2)-\langle Z-\mathbb EZ,\gamma\rangle/(2\sigma^2)]`$. Jensen and the exponential moment bound give the displayed inequality. The Gaussian estimate for a lattice with the stated subdeterminant bounds gives $`J_q`$ at scale squared $`8\pi\sigma^2`$. The reduced output is the actual field endpoint, proving (1). If one of the native equality partitions agrees with the field partition, its output entropy for this word law is already exactly the field entropy. [Projected Gaussian comparison at the original sites](how-much-an-added-block-reduces-collision-at-a-slow-prime-multiplier.md#paying-for-the-degree-of-the-selected-polynomial)

Simultaneous fair returns on the $`e`$ residue classes modulo $`e`$ suffice for an original return. Each class has at most $`n'`$ sites, fair collision entropy is nondecreasing in width, and the classes are independent. Thus $`E\le eE'`$. As $`en'\le m+e\le2m`$, this gives $`h'\ge h/2`$ and $`q\le2/h`$. Together with $`w\ge a_0/h`$ this proves the asserted dimension range for $`J_q=o(1)`$.

Write $`g=\ln Y-E`$ and $`s=E-E'-F_k`$. Then (1) gives $`g+s\ge\ln^+[\sqrt{b'}/(h'+b')]-C-J_q`$. The original fair comparison gives $`s\ge-C_3\min(d_D,m)\epsilon(h)`$ with $`\epsilon(h)=\exp[-c\exp(c'/h)]`$. An upper bound on $`s`$ would be needed to infer growth of $`g`$ from this last inequality alone.
