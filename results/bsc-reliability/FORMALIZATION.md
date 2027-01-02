# Lean formalization: decoding and detection below the critical rate

**Status: partial.** The module proves the upper halves of Theorems 1, 2 and 3 of the [written proof](PROOF.md), inequalities (1) and (2), the exact detection identity, and the finite lemmas listed below. The lower half of Theorem 1 is not formalized, and neither are the parts of Theorem 2 that depend on it: its lower half and its exponent identities below the critical rate. The separate critical-endpoint argument of Theorem 2 is not formalized either. The lower bounds of Theorem 3 and the conditional Section 7 are not formalized either. No hypothesis is assumed: every Lean theorem below is unconditional, and its only axioms are `propext`, `Classical.choice` and `Quot.sound`.

[Lean source](../../lean/Conjectures/BscReliability.lean), with submodules in `lean/Conjectures/BscReliability/`.

## Definitions

- A word of length $`n`$ is `Word n := Fin n → Bool`. Distance is Mathlib's `hammingDist`.
- `W p x y` $`=p^{d(x,y)}(1-p)^{n-d(x,y)}`$ is the output law of the binary symmetric channel. `sum_W` shows that it sums to one.
- A code is a `Finset (Word n)`, so its words are distinct, and $`M`$ is its cardinality. A decoder is any function `dec : Word n → Word n`. `condErr p dec x` is the probability that the output does not decode to `x` when `x` is sent. `avgErr p C dec` is the average of these probabilities over `C`, i.e. the block error for equiprobable messages.
- `IsML p C dec` means that `dec` always outputs a codeword of largest likelihood. Ties may be broken in any fixed deterministic way. `exists_isML` shows that such a decoder exists for every nonempty code. `avgErr_ML_le` shows that it minimizes the average error over all deterministic decoders.
- `z p` $`=2\sqrt{p(1-p)}`$. `energy p C` is the ordered pair sum $`S(C)`$ and `pairSum p C x` is the inner sum for one word.
- `optErr n p M`, `optEnergy n p M` and `optDet n q M` are the minima $`P^*`$, $`S^*`$ and $`U^*`$ over codes of exactly $`M`$ words, for $`M\le 2^n`$ (for larger $`M`$ no code exists and the Lean value is 0). `optErr` also minimizes over all decoders, and `exists_isML_optErr` shows that an ML decoder attains it. `optErr_le_avgErr_of_card_ge` bounds it by the error of every code with at least $`M`$ words, which gives the formulation with at least $`\lceil 2^{nR}\rceil`$ codewords. `detErr q C` is the probability that the output of the channel with crossover $`q`$ is a codeword other than the one sent.
- In [Consts.lean](../../lean/Conjectures/BscReliability/Consts.lean), `tt`, `qq`, `aa`, `Rc` and `Ec` are $`t`$, $`q`$, $`a`$, $`R_c`$ and $`E_c=D(t\Vert p)`$, with entropy and relative entropy in bits. `Ec_eq` proves $`E_c=a-R_c`$ and `qq_eq` proves $`q=2t(1-t)`$.
- `Mn n R` $`=\lceil 2^{nR}\rceil`$. `Bratio n p R` is the energy ratio $`B_n(R)=S^*/(M\,2^{-na})`$ of Theorem 3.

## Main theorems

**Theorem 1, upper half** (`thm1_upper`). Fix $`0\lt p\lt 1/2`$ and $`\eta\gt 0`$. There are $`c_2\gt 0`$ and $`N`$, depending only on $`p`$ and $`\eta`$, such that for every $`n\ge N`$, every code of length $`n`$ and every ML decoder whose conditional errors are all at most $`2^{-n(E_c+\eta)}`$,

```math
P\le c_2\,S(C)/\sqrt n .
```

There is no size, rate or linearity hypothesis. The proof follows Section 4. Two distinct words have conditional errors summing to at least $`p^{d}`$ (`pow_dist_le_condErr`), so every pair distance is at least linear in $`n`$. The union bound then gives the binomial tail at each competitor (`condErr_le_tail`). That tail is at most $`\frac{1-p}{1-2p}z^{l}/\sqrt l`$ (`binom_tail_le`).

**Lean excerpt**

```lean
theorem thm1_upper {p η : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hη : 0 < η) :
    ∃ c₂ : ℝ, 0 < c₂ ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ (C : Finset (Word n)) (dec : Word n → Word n),
      IsML p C dec → (∀ x ∈ C, condErr p dec x ≤ (2 : ℝ) ^ (-(n : ℝ) * (Ec p + η))) →
      avgErr p C dec ≤ c₂ * energy p C / Real.sqrt n
```

**Theorem 2, upper half** (`thm2_upper`). For $`0\lt p\lt 1/2`$ and $`0\lt R\lt R_c`$ there are $`c_4\gt 0`$ and $`N`$ such that $`P_n^*\le c_4 S_n^*/\sqrt n`$ for every $`n\ge N`$. The blocklength and the message count $`M_n`$ are the same on both sides. The proof is Section 5's: every word of an energy minimizer has pair sum at most $`(M-1)(1+z)^n/(2^n-M)`$ (`minimizer_pairSum_le`). For large $`n`$ this is below $`2^{-n(E_c+\eta)}`$ with $`\eta=(R_c-R)/2`$, and then Theorem 1's upper half applies.

**Lean excerpt**

```lean
theorem thm2_upper {p R : ℝ} (hp0 : 0 < p) (hp : p < 1 / 2) (hR0 : 0 < R) (hR : R < Rc p) :
    ∃ c₄ : ℝ, 0 < c₄ ∧ ∃ N : ℕ, ∀ n ≥ N,
      optErr n p (Mn n R) ≤ c₄ * optEnergy n p (Mn n R) / Real.sqrt n
```

**Detection** (`optDet_eq`, `detErr_eq`). For every $`p`$, $`n`$ and $`M`$, with $`q=z/(1+z)`$,

```math
U^*=(1+z)^{-n}S^* .
```

The identity is exact at each blocklength and message count. For $`0\lt p\lt 1`$, $`n\ge 1`$ and $`2\le M\le 2^n`$, `optDet_exponent` states that at every $`n`$ the normalized logarithm of $`U_n^*`$ equals that of $`S_n^*`$ shifted by $`\log(1+z)`$. The statement of Theorem 2 that the detection exponents equal the *decoding* exponents plus $`\log(1+z)`$ also needs the exponent identities of Theorem 2, which are not formalized.

**Theorem 3, upper half** (`Bratio_le_one`, `Bratio_eq_det`, `optErr_order_upper`). For $`n\ge 1`$ and $`0\lt R\le 1`$, $`B_n(R)\le 1`$. This holds on a wider range than the source's $`R_1\lt R\lt 1`$. `Bratio_eq_det` proves $`B_n(R)=U_n^*/(M\,2^{-n})`$. Combined with Theorem 2's upper half, `optErr_order_upper` gives

```math
P_n^*=O\left(n^{-1/2}\,2^{-n(a-R)}\right)
```

for every $`0\lt R\lt R_c`$. That is the upper half of the displayed $`\Theta`$. `tau_eq` checks the two forms of $`\tau`$ and `z_one_tenth` checks $`z=3/5`$ at $`p=1/10`$.

## Numbered inequalities and supporting lemmas

- **(1)** `one_bit`: for $`0\lt p\lt 1/2`$, $`0\le v\le 1`$ and $`r=p+cv`$, $`D(r\Vert p)\le E_c+\lambda B(v)`$. Here $`\lambda`$ is `lam` and $`B`$ is `Bfun`. The proof follows Section 1: the relative entropy expansion at $`t`$, the exact remainder identity (`rem_identity`), the bound $`t^2/r+(1-t)^2/(1-r)\ge 1`$ (proved from an explicit square where the note cites Cauchy–Schwarz), $`\ln\frac{1-t}{t}\ge 2(1-2t)`$ (`log_ratio_ge`, from the series for $`\log\frac{1+w}{1-w}`$) and $`D(r\Vert t)\le(r-t)^2/(t(1-t)\ln 2)`$ (`klBits_le_chi`).
- **(2)** `chargedTie_le_avgErr`: for every code and every deterministic decoder, $`T\alpha\le P`$. Here $`T\alpha`$ is `chargedTie`, the sum of $`W_x(y)/k`$ over ordered distinct pairs and tied outputs, with $`k`$ the size of the shell (`shell`). This is $`T`$ times $`\alpha=\mathbb E_Q[1/k]`$ for the conditioned law $`Q`$ of Section 2.
- `tieMass_ge`: if all pair distances are even, then $`T\ge S(C)/\sqrt{2n}`$. Here $`T`$ is `tieMass`. `tie_prob` computes the tie probability exactly as $`\binom{2j}{j}4^{-j}z^{2j}`$, and `cb_lower` proves $`\binom{2j}{j}4^{-j}\ge 1/(2\sqrt j)`$.
- `shell_triple`: the counting identity behind (3), which is the same identity that `check.py` tests. The expectation identity (3) itself is not stated with the law $`Q`$.
- Pair bound and random subset bound: `bhattacharyya` proves $`\sum_y\sqrt{W_xW_{x'}}=z^{d}`$. `condErr_le_pairSum` and `avgErr_le_half_energy` prove $`P\le S(C)/2`$ for ML decoding, and `optErr_le_half_optEnergy` proves $`P^*\le S^*/2`$. `optEnergy_le_random` proves, for $`2\le M\le 2^n`$, $`S^*\le (M-1)\frac{(1+z)^n-1}{2^n-1}`$ by exact averaging over all $`M`$-subsets. At rate $`R`$, `optEnergy_rate_le` proves $`S_n^*\le 2\cdot 2^{-n(a-R)}`$.
- Binomial tools: `sum_W_kf_eq` gives the exact binomial law of the number of flips on the differing coordinates. `cb_upper` proves $`\binom{2j}{j}4^{-j}\le 1/\sqrt{2j+1}`$.

## Not covered

- **Theorem 1, lower half** ($`c_1S(C)/\sqrt n\le P`$). From Section 2, only (2), the tie bound and the counting identity behind (3) are formalized. Sections 3–4 are not: the sequential revelation of the output, the chain rule, Pinsker's inequality, the posterior second-moment comparison and the data-processing bound on $`\alpha`$. The parity extension is not formalized either.
- **Theorem 2**: the lower half $`c_3S_n^*/\sqrt n\le P_n^*`$ (expurgation plus Theorem 1's lower half), the equalities of the limsup and liminf exponents for $`0\lt R\le R_c`$, and the critical endpoint argument (conditioning the noise on a weight shell and Stirling's estimate).
- **Theorem 3**: the lower bound (5) from the doubly stopped random walk, $`1-e^{-\Omega(n)}\le B_n(R)`$ for $`R_1\lt R\lt 1`$, the liminf bound $`1/2`$ at $`R=R_1`$ and the shrinking-interval normal bound. Hence the lower half of the $`\Theta`$ statement is also missing. The numerical values $`R_1\approx 0.118`$ and $`R_c\approx 0.189`$ at $`p=1/10`$ are not checked.
- **Duplicate words**: the remark of Section 5 that duplicate codewords can be replaced is not formalized. Lean codes are sets of distinct words.
- **Section 7**, which is conditional on an external unverified claim, and the Delsarte relaxation it uses.
