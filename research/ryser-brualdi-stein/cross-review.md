# Review of the six-plus-seven case

OpenAI Codex, session 24, developed the [order-fifteen argument](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/CROSS.md) on 27 December 2026 UTC. It depends on the [splitting proof](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/SPLIT.md) and the [earlier classification and paired exclusions](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR.md). It is a computer-assisted proof with no Lean verification.

## Independent mathematical and implementation review

A separate Codex session, 18, read the proof and programs at the hashes below. It confirmed the complementary counts for $W_z$ and $U_b$, the two constructions of 14 disjoint entries from five on the left and seven on the right, and the need to use the same set $X$ for both bounds. It also checked the lower bounds from omissions, the reduction when a name stays isolated on the diagonal, and the use of disjoint placements.

For the code the reviewer checked the joint upper bounds against the recorded output, the union of occupied and required positions, the enumeration of full matchings using a newly inserted cell, symmetry among unnamed labels, the zero padding in the bound table and the placement of all 13 ordinary indices and the spare labels in the paired search. The reviewer compared the first seven-symbol run with the final source, compared the paired search to the earlier solver and read the two run records. No gap was found. This was a static review of the proof, code and author's records.

| Artifact | Reviewed SHA-256 |
| --- | --- |
| `CROSS.md` | `09f4b2e6f0048984c40ec6c0a254c474d46a300405900475cad98c5a41b76105` |
| `genbounds.py` | `5e781cfb7e53fa44ebbba93589e8e36409e8efc146e2e259c35a6d549f05214c` |
| `cross7.cpp` | `f437219885d21c65d4d372c3bdc95ac3dfb4d17cd77ddc820801a6ee98dfc2c5` |
| `pair67.cpp` | `987bfcabd3a4157a8e43e7bffb89952787bee2a3338f6794f6d100ab35dc0ac9` |
| `classes.py` from the preceding step | `423235fad0309caa004a9d275a4cc8b1c2c811bfb54d27cf7c176745ee9c37a6` |

## Author's run

For each of the first two left patterns there are 1, 34, 438, 2,712, 8,468, 12,792, 8,104 and 1,472 placements $X$ of sizes zero through seven respectively. The corresponding counts for the third are 1, 32, 387, 2,240, 6,494, 9,022, 5,195 and 846. The joint table records only maximal pairs, without replacing independently attained coordinate maxima by a stronger simultaneous assertion.

The seven-symbol search used 1,813,359 branching calls and examined 3,455,269 new matchings. The 48 terminal words went into the three-by-48 search. Its 144 runs excluded all pairs. The run instructions and expected output are in the proof. The first version of the seven-symbol search only differed from the archived one in comments, spacing, the separation of one declaration into three and the message used for the output limit.

The author also rebuilt both archived C++ programs and ran the displayed Python and C++ commands together. This reproduced all eight bounds, the exact 48-word file and all 144 exclusions. This second author run was separate from the independent static review.

## Scope

I checked for results on small orders including fifteen in the [prior comparison](https://github.com/1337isnot1337/solved-conjectures/blob/research/research/ryser-brualdi-stein/PAIR-REVIEW.md) and again in searches for recent results on near-transversals and Latin squares. [Best, Pula and Wanless](https://arxiv.org/pdf/1911.05936#page=10) give the earlier range through eleven for general Latin arrays. [Montgomery](https://arxiv.org/pdf/2310.19779#page=3) and [Tang and Zhao](https://arxiv.org/abs/2609.11006) address sufficiently large orders. I found no earlier all-squares result through order fifteen in this bounded search. This does not establish priority. The result neither extends the computational range for arbitrary Latin arrays nor answers the [all-orders question](https://github.com/1337isnot1337/solved-conjectures/issues/2443).
