# Lean formalization of the relay slope and converse theorems

The module [RelayInitialSlope](../../lean/Conjectures/RelayInitialSlope.lean) proves the slope theorem in [PROOF.md](PROOF.md), the variational exponent in [EXPONENT.md](EXPONENT.md) and the two-auxiliary converse in [TWO-AUXILIARIES.md](TWO-AUXILIARIES.md). No published theorem is assumed. Coding, binning, Fano-type bounds, Pinsker's inequality and the alphabet reductions are proved in the module or taken from Mathlib, as is the central limit theorem. All names below are in the namespace `RelayInitialSlope`.

## Model

Alphabets are finite and all entropies and rates are in bits. `RelayCode X A Y Z n M ℓ` is a deterministic code of block length `n` with `M` messages. The relay input at time `i` is a function of the relay observations before time `i`. After the block the relay may send one of `ℓ` indices, computed from all its observations. `RelayCode.success` is the average probability of correct decoding for a uniform message. Randomized codes are finite mixtures of these.

`prim W V` is the primitive channel, where the destination sees `W`, the relay sees `V`, and the two observations are independent given the input. `Achievable W V R r` says that for every error level all long enough blocks have a code with at least $`2^{nr}`$ messages, at most $`2^{nR}`$ indices and at most this average error. `capacity W V R` is the supremum of achievable rates. `CapacityAchieving W Ps` says that `Ps` maximizes the mutual information of `W`, and `mutInfo Ps W` is then $`C=C(0)`$ by `capacity_zero`.

`Degraded W V` says $`V=WT`$ for a stochastic matrix. `UnitSlopeTest W V Ps` is the test of the written theorem. It asks for an input law on rows of zero gap with equal positive divergences at the two outputs, and a likelihood ratio at the relay which takes two values on the support of some row of `V`.

## Slope theorem

- `unit_slope_iff`. If `V` is a stochastic degradation of `W`, the capacity has right derivative one at zero exactly when the test holds. `unitSlopeTest_iff_edges` gives the form with linear equalities and a positive difference, and `dv_eq_iff_edges` the equality case of the divergences.
- `strict_converse`. Otherwise there is $`0\le s\lt1`$ with $`C(R)\le C+sR`$ for every $`R\ge0`$. For every rate above this line there is a positive exponent which bounds the success probability of all codes, randomized ones included, at every positive block length.
- `capacity_concaveOn`, `exists_initial_slope`, `initial_slope_lt_one`. The capacity is concave in `R`, its right derivative at zero exists and is the supremum of the slopes of the chords from zero. It is less than one when the test fails.
- `capacity_le_add` is $`C(R)\le C+R`$, and `out_unique` is the uniqueness of the optimal output law.

The numbered inequalities of the written proof are `block_loss` (3), `block_gain` (4), `exists_compare` (5), `exists_six` (6), `exists_block_converse` (7), `bias_inequality` (8), `dv_mix_le_alt` (9) and `reportCost_mix_ge_pos` (10). The last two are stated before taking limits. `reportCost_mix_ge_pos` keeps the positive part of (10) with an explicit error. `reportCost_mix_ge`, used in the main proof, is a one-level form with a constant margin `κ` on an event. `exists_compare` is stated in an equivalent form for the original reference laws, with a term for the mass of the component. `achievable_block` is the block achievability argument for a deterministic report.

**Lean excerpt**

```lean
theorem unit_slope_iff (hW : IsChannel W) (hV : IsChannel V) (hd : Degraded W V)
    (hPs : CapacityAchieving W Ps) :
    HasDerivWithinAt (capacity W V) 1 (Set.Ici 0) 0 ↔ UnitSlopeTest W V Ps
```

## Binary channels and other examples

- `bsc_capacity_le`. For crossovers $`0\lt p_1\lt p_2\lt1/2`$ at the destination and relay, $`C(R)\le 1-h_2(p_1)+\rho^2R`$ with $`\rho=(1-2p_2)/(1-2p_1)`$. `bsc_decay` gives exponential decay of the success probability above this line. `bsc_example` is the case $`1/8,1/4`$ with factor $`4/9`$.
- `bsc_unit_slope_iff`. For two crossovers strictly between zero and one half, the initial slope is one exactly when $`p_2\le p_1`$.
- `identical_positive_unit_slope`. Two identical positive channels of positive capacity have unit slope.
- `bec_unit_slope` and `noiseless_capacity`. Two copies of a binary erasure channel have unit slope. Two noiseless copies have $`C(R)=C`$ for every $`R\ge0`$.
- `two_not_unit_slope` and `two_coin_unit_slope`. A destination with independent observations of crossovers $`1/5`$ and $`1/4`$ and a relay with crossover $`1/5`$ do not have unit slope. They do if the second observation is replaced by a fair coin.

The stronger relay is treated by `unit_slope_of_lt`, which needs no degradation. It uses an input law on rows of zero gap which charges every input used at capacity, whose relay output charges no letter of probability zero at capacity, and whose divergence is larger at the relay than at the destination. The written proof instead lets the relay decode the message.

The two edge cases of the [audit](AUDIT.md) are also proved. `capacity_eq_zero`: with zero direct capacity and a degraded relay the capacity is zero at every rate. `coinRow_unit_slope`: two noiseless copies of a bit with an added inactive fair-coin row have unit slope. `exists_H_eq_fmax` shows that the entropy bound `fmax` of inequality (2) is attained.

## One auxiliary, every finite relay channel

`exponent K r R` is the infimum of the objective

```math
D_K+\max\{L,\ r-F,\ r-R-B\}
```

over joint laws which charge no impossible channel transition, with an auxiliary of any finite size.

- `success_le` and `randomized_success_le`. The success probability is at most $`2^{-nE_K(r,R)}`$ at every positive block length.
- `exponent_isLeast`. The infimum is a minimum, attained with $`|X||A||Y||Z|+3`$ values of the auxiliary.
- `threshold_isGreatest` and `exponent_pos_iff`. The one-auxiliary threshold is an attained maximum, and the exponent is positive exactly above it.
- `Fq_eq_of_markov` rewrites `F` under the Markov condition in the form used by El Gamal, Gohari and Nair.

## Two auxiliaries

`twoAux K` is the bound `T`, with the stronger Markov condition on the first auxiliary when there is no self-interference.

- `RelayCode.rate_le_twoAux`. Inequality (2) of the written proof for every code with positive success probability.
- `exists_success_le_two_rpow` and `exists_randomized_success_le_two_rpow`. Every positive gap above `T` gives a positive exponent. `exists_uniform_success_le_two_rpow` chooses it from the two output alphabet sizes and the gap alone, before the channel and the code.
- `twoAux_isGreatest`. The bound is an attained maximum, with $`|X||A||Y||Z|+3`$ values for each auxiliary.

## Not covered

The remark that a separate pipe with strictly causal relay encoding gives the same rates as an index sent after the block is not formalized. The module uses the index model of the theorem. The remark on certified numerical approximation of the exponent for rational channels is also left out. As in the written result, nothing is claimed about the value of the slope when it is below one, or about achievability of either auxiliary bound.
