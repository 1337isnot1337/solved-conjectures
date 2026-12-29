# Lean formalization of the constant-weight strong WOM code

[Farzan Ahmed Hossain](https://github.com/1337isnot1337/solved-conjectures/pull/3801) contributed the Lean formalization with Claude Opus 5.6.

The Lean development proves the theorems of the [written proof](PROOF.md): the efficient code, its number of message bits, the capacity, the local labeling and the consequence for low-power cooling codes. No published theorem is assumed. Running time is measured in a small programming language defined in the development, as explained below. It is not stated for Turing machines.

Main source: [ConstantWeightStrongWom.lean](../../lean/Conjectures/ConstantWeightStrongWom.lean). Parts: [programs and running time](../../lean/Conjectures/ConstantWeightStrongWom/PolyTime.lean), [algorithms](../../lean/Conjectures/ConstantWeightStrongWom/Algorithm.lean), [local labeling](../../lean/Conjectures/ConstantWeightStrongWom/Labeling.lean), [correctness](../../lean/Conjectures/ConstantWeightStrongWom/Code.lean), [rate](../../lean/Conjectures/ConstantWeightStrongWom/Rate.lean).

## Main theorems

All names are in the namespace `ConstantWeightStrongWom`. The functions `messageBits n S W`, `encode n S W A m` and `decode n S W y` are explicit recursive definitions. States and written words are masks, that is lists of `n` Booleans.

- `efficient_code`: there are three fixed programs and constants `C`, `k` such that for all $`W\le S\le n`$ the first program computes the message length and all label tables, the second computes `encode` and the third computes `decode`, each in time at most $`C(n+1)^k`$. For every state of weight $`S`$ and every message of `messageBits n S W` bits, the written word has weight exactly $`W`$, uses available positions only, and is decoded to the message. The decoder gets $`n,S,W`$ and the written mask, not the state. It is total and always returns `messageBits n S W` bits.
- `isStrongCode`: the same code satisfies `IsStrongCode`, the definition of a constant-weight strong code by maps on finite subsets of `Fin n`.
- `card_message_le`: every constant-weight strong code, with any finite message set, has at most $`\binom SW`$ messages.
- `messageBits_bounds`: for fixed $`0\lt w_x\lt w_s\le 1`$, with $`S=\lfloor w_s n\rfloor`$ and $`W=\lfloor w_x n\rfloor`$, there are a constant $`C`$ and a threshold $`N`$, depending on $`w_s,w_x`$ only, such that for all $`n\ge N`$

```math
S H_2(W/S)-C\,\frac{n\log_2\log_2 n}{\log_2 n}\le k .
```

The upper bound $`k\le\log_2\binom SW`$ is proved for every $`n`$. Here $`k`$ is `messageBits n S W`.
- `messageBits_endpoints`: $`k=0`$ when $`W=0`$ or $`W=S`$, where there is only one message.
- `rate_tendsto` and `rate_optimal`: $`k/n`$ tends to $`w_sH_2(w_x/w_s)`$, and for every $`\varepsilon\gt 0`$ and all large $`n`$ the rate of every constant-weight strong code with these weights is at most this limit plus $`\varepsilon`$.
- `local_labeling`: for $`1\le L`$ and $`w\le u\le b\le L`$ one program labels the $`w`$-subsets of $`[b]`$ by $`j=\max(0,\lfloor\log_2(\binom uw/(4L))\rfloor)`$ bits, and every set of at least $`u`$ positions contains $`w`$-subsets with all $`2^j`$ labels. The time is at most $`C\,2^{kL}`$ for constants $`C`$, $`k`$. The program receives $`2^L`$ in unary as part of its input.
- `efficient_cooling_code`: programs for the low-power cooling code. For every set of $`t`$ forbidden positions the word is zero there and has at most $`w`$ ones, and the decoder does not see the forbidden set. The theorem assumes $`t,w\le n`$, and the time is at most $`C(n+1)^k`$.
- `isCoolingCode` proves that the code satisfies `IsCoolingCode`, the definition by maps on finite sets, for all $`n,t,w`$. By `setCoolingEncode_eq` it is the same code. By `coolingWeight_min` a weight bound above $`n`$ can be replaced by $`n`$.
- `card_cooling_message_le`: the two inequalities bounding the size of any cooling code by $`(S+1)\binom SW`$ with $`S=n-t`$ and $`W=\min(w,\lfloor S/2\rfloor)`$.
- `cooling_rate_tendsto` and `cooling_rate_optimal`: if $`t/n\to\tau\lt 1`$ and $`w/n\to\omega\gt 0`$, the rate tends to $`(1-\tau)H_2(\min(\omega/(1-\tau),1/2))`$, and no family of cooling codes has a larger limiting rate.

**Lean excerpt**

```lean
theorem messageBits_bounds {wₛ wₓ : ℝ} (h0 : 0 < wₓ) (h1 : wₓ < wₛ) (h2 : wₛ ≤ 1) :
    (∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      (⌊wₛ * n⌋₊ : ℝ) * H₂ (⌊wₓ * n⌋₊ / ⌊wₛ * n⌋₊) - C * (n * logb 2 (logb 2 n) / logb 2 n) ≤
        messageBits n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊) ∧
    ∀ n : ℕ, (messageBits n ⌊wₛ * n⌋₊ ⌊wₓ * n⌋₊ : ℝ) ≤ logb 2 (⌊wₛ * n⌋₊.choose ⌊wₓ * n⌋₊)
```

## What running time means here

The development defines an inductive type `Prog` of programs on finite binary trees. The instructions return the input, a leaf, or the left or right subtree, and test two trees for equality. Programs are combined by pairing, composition, branching, and a loop along the right spine of a tree. A program is a finite term of this type and cannot call Lean functions.

`Prog.time` charges every instruction the full size of its input plus the full size of its output, as if all data were copied, and charges a loop for every passage. Numbers are encoded in unary, so the encoded input has size $`O(n)`$. A `Prog` bound is thus a bound on a counted number of elementary tree operations. That such programs can be simulated on a Turing machine with polynomial overhead is not formalized.

## Differences from the written construction

The theorems are the same, but some steps of the algorithm were chosen to be easier to verify.

- The written proof minimizes exact conditional expectations with large common denominators. The Lean version uses integer upper bounds for them, rounded at a scale polynomial in $`2^L`$, and takes the first label that does not increase their sum.
- The block weights are successive differences of $`\lfloor W\sigma/S\rfloor`$, where $`\sigma`$ counts the available positions in the initial blocks. They are again roundings of $`Ws_i/S`$ with sum $`W`$.
- There are $`\lfloor n/L\rfloor+1`$ blocks, so the last block can be empty.
- The message length comes from the dynamic program with all values cut off at $`n`$. The proof uses the two bounds it needs for this value. The equality with the minimum displayed in the written proof is not a separate Lean theorem.
- The entropy comparison uses a direct estimate for $`x\log x`$ in place of the coupling argument.
