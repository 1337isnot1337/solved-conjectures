# A direct proof of Sobolewski–Ulas nonregularity

Let $`b(N)`$ count partitions of $`N`$ into powers of two. List in increasing order the indices $`n`$ for which $`b(2n)`$ cannot be written as a sum of three integer squares. The resulting sequence is nonregular in every integer base $`m\ge 2`$. The proof covers both the sequence starting at index zero and its positive-index tail.

Sobolewski and Ulas [define the exception set in §3](https://ruj.uj.edu.pl/server/api/core/bitstreams/d6d17194-c74d-4dd8-84c4-db75d7a76a42/content#page=6). They use both indexing conventions around [Conjecture 7.1](https://ruj.uj.edu.pl/server/api/core/bitstreams/d6d17194-c74d-4dd8-84c4-db75d7a76a42/content#page=23). The [written proof](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/results/sobolewski-ulas-exception-regularity/PROOF.md) applies a theorem about substitutions in the bases that are not powers of two. The Lean proof gives an elementary argument for this step. It uses the positions of consecutive exceptions to force a divisibility condition on the base.

## From binary partitions to gaps

The Lean definition counts multisets of powers of two with the specified sum. It tests nonrepresentability with three integer variables. The [existing residue certificate](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionResidueCertificate.lean) and the [Gauss–Legendre theorem](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/GaussLegendre/Main.lean) together show that the exceptional indices are exactly twice the members of

```math
S=\{4^j(8s+3+2t_s):j,s\ge 0\},\qquad t_s=(-1)^{s_2(s)}.
```

Here $`s_2`$ is the binary digit sum. Write $`g_i`$ for the $`i`$th member of $`S`$, starting at one. The enumeration starting at zero is $`f_i=2g_{i+1}`$. Regularity means that the integer module spanned by the $`m`$-kernel is finitely generated. If the enumeration is regular, the [bounded gap word has finite kernel](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionFiniteKernel.lean). Its letters are $`w_i=g_{i+2}-g_{i+1}`$ and lie between one and twelve.

## Equal windows

Evaluate every sequence in this finite kernel at the same index. There are finitely many vectors of values. Choose [two fixed indices](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockRepeat.lean) $`a<b`$ with the same vector. For every $`q=m^k`$, the gap blocks of length $`q`$ beginning at $`qa`$ and $`qb`$ agree, since every offset in the block gives a kernel sequence. Set

```math
A=g_{qa+1},\qquad B=g_{qb+1},\qquad D_k=B-A.
```

Summing the first $`j`$ letters gives identical offsets of the member $`j`$ steps ahead from the two starts. Each gap is positive. Consequently [the two indicators agree](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockWindow.lean) at $`A+i`$ and $`B+i`$ for every $`0\le i\le q`$, including both endpoints.

## The distance between starts

Every member of $`S`$ is zero or one modulo four. Membership is unchanged by multiplication by four. We [prove by induction](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockAlign.lean) that $`4^r\mid D_k`$ whenever $`12\cdot 4^r\le q`$.

The case $`r=0`$ is immediate. For the induction step write $`D_k=4^r u`$. Both windows contain a multiple of $`4^r`$ whose quotient belongs to the base layer $`8s+3+2t_s`$. Indeed those values have gaps at most twelve and the windows are long enough. Each such quotient is one modulo four. Carry the witness in the first window forward to the second one and the witness in the second window back to the first. After division by $`4^r`$, both $`1+u`$ and $`1-u`$ must be zero or one modulo four. Thus $`4\mid u`$.

## An exact recurrence

The [counting estimate](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockError.lean) supplies a constant $`C`$ independent of $`k`$ such that

```math
\left|D_k-6(b-a)m^k\right|\le C(k+1).
```

Choose [a scale](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockScale.lean) with $`q<48\cdot 4^r`$ and either $`r=0`$ or $`12\cdot 4^r\le q`$. The same power of four divides both $`D_{k+1}`$ and $`m D_k`$. Their difference has absolute value at most $`C(k+2)+mC(k+1)`$, eventually smaller than $`4^r`$. Hence [the recurrence is exact](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockStep.lean) from some $`K`$ onward.

If $`u`$ is the odd part of $`m`$, then $`u^j\mid D_{K+j}`$. At that index the scale above also divides the distance and is coprime to $`u^j`$. Since $`0<D_{K+j}\le (8b+5)m^{K+j}`$, their product bounds $`u^j`$ by $`48(8b+5)`$ for every $`j`$. This [forces the odd part to be one](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionBlockOdd.lean). The [power-of-two case](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionSourceLayer.lean) already excludes regularity in those bases.

## Statement review and credit

The [final module](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/Conjectures/SobolewskiUlasExceptionDirect.lean) proves existence of the increasing enumeration, identifies its range and proves nonregularity for every base in both conventions. The declaration `SobolewskiUlasException.sobolewski_ulas` takes no hypotheses. The corresponding universal statements apply to any strictly increasing function with that range. Regularity of the tail would imply regularity of the full sequence by the [finite-prefix lemma](https://github.com/1337isnot1337/solved-conjectures/blob/f9670cfdd2b83b1992b9f194504cbc1a96e33920/lean/Conjectures/SobolewskiUlasExceptionRegularTail.lean).

Independent Codex reviews checked the statement, the common pair of indices for all block lengths, both endpoints of each window, the divisibility induction and the odd-part argument. A separate comparison covered the imported integer witnesses and their hypotheses. These were internal mathematical reviews. The [earlier discovery](https://github.com/1337isnot1337/solved-conjectures/issues/433) and [formalization work](https://github.com/1337isnot1337/solved-conjectures/issues/1#issuecomment-8082572664) concern a single catalogue result.

OpenAI Codex and Cinna Davis developed the direct argument. Juan Pablo Traverso Gianini developed the [three-square proof](https://github.com/jtraverso/three-squares-gauss-legendre/tree/783ec66b0db2ff2acf75cc2cd22a9e69737411b5) with Claude Opus 5.5 in Claude Code. The five imported modules retain his [Apache 2.0 license](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/sobolewski-ulas-lean/LICENSE-three-squares). The adaptation changes the module paths and keeps only the needed sufficiency result from the final module.


## Reproducing the verification

The proof uses Lean 4.35.0 and [Mathlib at the pinned revision](https://github.com/leanprover-community/mathlib4/tree/56a005855ea17e0b0958f73ec801ae140b0a1679). The target check rebuilds 50 modules with warnings treated as errors, audits their declarations and replays the kernel.

Use a separate clean checkout of the [publication base](https://github.com/1337isnot1337/solved-conjectures/tree/f9670cfdd2b83b1992b9f194504cbc1a96e33920) with the pinned dependencies installed. Copy this directory’s 14 Lean modules into its existing Conjectures directory, preserving subdirectories, and place the license alongside the other Lean licenses. The earlier 36 modules are already on the publication branch. Run the following command at the root of that checkout.

```sh
python3 scripts/verify_lean_target.py \
  --root Conjectures.SobolewskiUlasExceptionDirect \
  --require SobolewskiUlasException.sobolewski_ulas \
  --require SobolewskiUlasException.binaryPartitionEnumeration_nonregular \
  --out "$(mktemp -d)"
```
