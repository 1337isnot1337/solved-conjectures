# Ma–Tang’s random subset-sum threshold conjecture

**Prior work.** Ma and Tang's Problem 4.1 was already answered by Akihiro Koide, figshare, version 1 created 15 October 2026, [doi:10.6084/m9.figshare.34528845.v1](https://doi.org/10.6084/m9.figshare.34528845.v1), which determines the threshold to constant accuracy at every order. Cite that preprint for the answer. This page records a later derivation first posted on 24 November 2026. It is unranked and is not counted as a new resolution. [Details](PROOF.md)

The original question, [Erdős 543](https://www.erdosproblems.com/543), concerns the size of the error term. [Quanyu Tang and ChatGPT-5.2 Pro](https://github.com/QuanyuTang/erdos-problem-543/blob/34a9ba5def898fe2881543cc48ff4017bbbe3e34/On_Erd%C5%91s_Problem_543.pdf#page=1) disproved the proposed bound. [Ma and Tang](https://arxiv.org/pdf/2602.05768v2#page=2) obtained a quantitative lower bound along primes. This later proof gives the second-order coefficient for the limsup over all orders and a bounded remainder along orders three times a power of two.

- [Complete proof](PROOF.md)
- [Lean formalization of the original conjecture](FORMALIZATION.md) (separate bounded-remainder strengthening not formalized)
- [Bounded remainder and elementary refinement](BOUNDED-REMAINDER.md)
- [Independent audit and scope](AUDIT.md)
- [Discovery issue #490](https://github.com/1337isnot1337/solved-conjectures/issues/490)
