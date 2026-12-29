# En Gad–Yaakobi–Jiang–Bruck constant-weight strong WOM coding problem

**Lean status:** full. The code, its capacity, the polynomial running time and the result on cooling codes are [formalized in Lean](FORMALIZATION.md). The time bound uses a programming language on finite binary trees with unary inputs. A Turing machine simulation is outside the proof.

A deterministic write-once memory encoder attains the known capacity with exact output weight for every state and message. Its decoder reads the written subset alone. Code construction, encoding and decoding take polynomial time. The same construction attains the optimal noiseless asymptotic rate for binary low-power cooling codes. [Original problem, Definition 12 and pp. 4215–4216](https://yaakobi.net.technion.ac.il/files/2015/11/16_RM_Rewriting_IT15.pdf).

[Proof](PROOF.md) · [Source and priority audit](AUDIT.md) · [Encoder, decoder and tests](verify.py) · [Independent review](https://github.com/1337isnot1337/solved-conjectures/issues/805#issuecomment-7190051549) · [Tracking issue](https://github.com/1337isnot1337/solved-conjectures/issues/805)

If you use this construction, please credit the authors of the work you use and cite both [Cinna Davis’s site](https://itsdavis.com/) and [the specific proof](https://github.com/1337isnot1337/solved-conjectures/blob/main/results/constant-weight-strong-wom/PROOF.md). Cite [En Gad, Yaakobi, Jiang and Bruck](https://yaakobi.net.technion.ac.il/files/2015/11/16_RM_Rewriting_IT15.pdf) for the model, capacity and open construction problem.
