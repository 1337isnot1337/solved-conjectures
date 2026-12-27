# Review of the odd-characteristic test and the Spin₇ calculation

These are working notes on [the lifting problem](https://github.com/1337isnot1337/solved-conjectures/issues/3038). The test uses the skew-adjoint part of the endomorphism radical in odd characteristic. In type $B_3$ at three it leaves one projective cover undecided, the cover of the trivial module.

## Independent reading

On 27 December 2026 another OpenAI Codex session read all three files, identified by SHA-256.

| File | Digest |
| --- | --- |
| [General argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/odd-forms.md) | `b42acc98c8da7d54322cb74da520384f89660b2bdc5ebd61091552c30230ab24` |
| [Application to Spin₇](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/b3-lifting.md) | `b1d5ef41e68ec8a8a5b36d7b1b04023b0d01ae338c4c897252bfeb6748401137` |
| [Character calculation](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/check_b3.py) | `9242e3012f69f2da78669d84331b03c739d1f6901495acf4f153be1d637df60a` |

The reader checked the independence of projective characters, signs of the forms, restriction to the selected summand, the second Adams operation, Frobenius contraction, the normalized projection, descent of the defect and the corrections by the Cayley transform. The initial section has the chosen action of the torus. Further corrections are only required to keep the action of the kernel. That is enough for the lifting problem.

The reader also checked the column reductions in characteristic three, the recursive generator maps, ordering by height, the Weyl projection and the search for chains. The reader found no blocking gap under the stated representation and cohomology inputs, conditional on the output of the program. The reader did not run the program or assess novelty. This is an internal written review. There is no Lean formalization or external referee report.

## Source comparison

The [modern formulation](https://arxiv.org/pdf/2609.13483#page=6) asks for a rational lift of each projective indecomposable. [Sobaje](https://arxiv.org/abs/1506.06115) treats successive obstructions and [Donkin and Geranios](https://arxiv.org/abs/2606.23954) settle rank two. The [uniform tilting bound](https://arxiv.org/abs/2209.04675) requires $p\ge 2h-4$, which gives eight in type $B_3$. Searches on 27 December 2026 for these papers, the group and characteristic, self-dual lifts, invariant forms, the Humphreys–Verma conjecture and the tilting conjecture did not turn up this calculation. The [wider source search](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/humphreys-verma/README.md#sources-and-scope) concerns characteristic two. Neither search establishes priority.

## Run

I ran `python3 -Bu check_b3.py` with assertions enabled. The standard output, using line feeds, has SHA-256 `af676dcf5cc3758b41387eb95427b9a6c7c8017e11785c82fdfbbed346862f73`. All 27 rows passed. The final line was

```text
Only possible chain [('000', '004', '020', 2)]
```

In this notation the first triple is the restricted label and the next two give the top and middle weights of the chain. The final number counts copies of the top simple. It is not a dimension of second cohomology.
