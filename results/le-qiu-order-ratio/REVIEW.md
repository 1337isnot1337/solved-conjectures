# The order ratio problem and the scope of the proof

## Source and attribution

Thái Hoàng Lê and Christopher Qiu, [*On the order of additive bases in finite abelian groups*](https://msp.org/involve/2025/18-4/p11.xhtml), Involve 18 (2025), 737–746. I used the [author-hosted version dated 1 July 2025](https://home.olemiss.edu/~leth/papers/Additive%20bases%20in%20finite%20abelian%20groups.pdf), SHA-256 `017ddf63120de27ff6403720f92ad699d4f74116a49401a3ed3b9834e8bdc3cc`. Its definitions B1 and B2 allow repetition and include the zero-term sum in weak order. Equation (6) maximizes the ratio over sets with both orders finite. Problem 3 in Section 4.3 asks for the asymptotic over all cyclic group orders. The authors report values through 31. Problem 2 on elementary abelian groups is separate.

Codex developed the proof for Cinna Davis’s Solved Conjectures project in [issue 1426](https://github.com/1337isnot1337/solved-conjectures/issues/1426). The contribution is the comparison with **all larger sets** and the resulting classification, including a strict comparison with noncyclic abelian groups for every order from ten onwards. The formula reduces the exact maximum to a minimum diameter over a single step parameter. Evaluating this minimum in closed form is a different problem.

## Published inputs

- Kneser’s sumset theorem is used in the quotient. The quotient may have just two occupied points even though the original set has at least three. The pair estimate in that case is essential to the stated bound.
- The general two-step lower bound is due to Wong and Coppersmith. The upper bound uses [Rødseth, Theorem 3](https://doi.org/10.1016/0012-365X(94)00239-F), with unit weights and one step equal to 1. See [Hwang’s survey, Theorem 4.1 and the following construction discussion](https://ir.lib.nycu.edu.tw/server/api/core/bitstreams/6caebc28-3332-4f2e-b545-5f808e03449c/content#page=8), including Hwang and Xu’s earlier construction. The diameter estimates are credited to that literature. The proof explicitly translates the set of three allowed steps including zero, which explains why the unit-step upper bound has the required application here.

## Priority search on 11 December 2026

I checked the journal metadata, [Lê’s publication page](https://home.olemiss.edu/~leth/), the authors’ paper, available forward citations, the double-loop diameter literature, and related work on the order of additive bases including [Plagne](https://doi.org/10.5802/aif.2064) and [Bienvenu, Girard and Lê](https://doi.org/10.4171/JCA/67). Maximizing a single order, fixing the weak order, or minimizing diameter among pairs alone leaves the comparison with all cardinalities in this problem. [Issue 1395](https://github.com/1337isnot1337/solved-conjectures/issues/1395) concerns the uniform order after deleting an element from an integer basis and the finite periodicity criterion. Neither result depends on the other.

I searched by title, DOI, author variants, weak and strong additive bases, order ratio, exact order, finite abelian and cyclic groups, consecutive steps and double-loop networks. I screened the two repository branches, issues and pull requests in all states, arXiv and web indexes, DataCite records covering Zenodo, figshare and ResearchGate, Semantic Scholar, the Omega tracker, Principia Math, Lee Marshall’s catalogue, personal GitHub repositories, formal-conjectures and Mathlib, Open Math Agents, the Justin Sun Prize, Hexagon, Palomar, aiXiv, MathDiscoveries, OpenAI’s math index, and the graph and open-problem catalogues. Some checks used metadata, index paths or full-text search over available snapshots. The direct OpenAlex queries were rate-limited and some search pages were unavailable. I found no earlier answer to this precise ratio question within these limits.

## Verification

The asymptotic proof, with its explicit error term, needs no computer search. For the additional all-orders conclusion, run `python3 verify.py` here. The script checks all subsets of size at least two for orders two through nine. In the range 10 through 4,095 it finds a strict pair witness for 4,084 moduli using cyclic shifts. At 17 and 25 the best pair diameters are 6 and 8. It checks all 2,980 triples at these two moduli. The last line is

```text
strict=4084 triples=2980
```

I also used a separate C++ calculation with cyclic intervals instead of bitsets. For each length $`i`$ and steps $`a,a+1`$ the reachable interval is $`[ia,ia+i]`$ modulo $`n`$. I split intervals at zero, sorted them and tested whether their union had a gap. Checking all possible lengths in the larger-set bound through $`n-1`$, I found the same two exceptions over the wider range 10 through 12,287. For these two moduli I normalized triples to contain zero, screened the last required proper sumset, then checked all translations for weak coverage. None competed. This was an additional internal check. Only the Python verifier is needed to reproduce the finite supplement.

The later [Lean formalization](FORMALIZATION.md) proves the whole theorem and does not rely on the script. No independent mathematical review or external refereeing is claimed. The [owner’s temporary instruction](https://github.com/1337isnot1337/solved-conjectures/issues/156#issuecomment-7632580264) permitted the original written proof to be published with this disclosure.
