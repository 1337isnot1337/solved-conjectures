# Scope and verification

[Research claim of 27 December 2026](https://github.com/1337isnot1337/solved-conjectures/issues/3185#issuecomment-8116482913)

## Source and comparison

The question is [Conjecture 1.6 in the first arXiv version](https://arxiv.org/pdf/2105.07038v1#page=3) and [Problem 4.1](https://arxiv.org/pdf/2105.07038v1#page=10) of English, Mattes, McCourt and Phillips ([journal record](https://doi.org/10.4310/joc.2024.v15.n2.a1)). In particular the paths have to stay in the proposed sets. Gyárfás and Sárközy restate it as [Conjecture 2](https://arxiv.org/pdf/2506.11696#page=2) and prove a relaxation in which paths may leave the set. See [their Lemma 5](https://arxiv.org/pdf/2506.11696#page=4) on disjointness of the two critical vertex sets. We use the version numbers of the preprints in specifying the problems.

[The earlier research note by Gemini and Cinna Davis](https://github.com/1337isnot1337/solved-conjectures/blob/38fc6f558eb2382f5e9766061170342e28b86d81/research/cocktail-party-diameter-cover/BIPARTITE-CRIT.md) gives, among other things, bipartite critical graphs, minimum degree three in each color and a sum bound on the degrees at a critical pair. We use its convention for critical pairs, with a change in variable names. Nonemptiness of $`C`$ is already [Corollary 4.4](https://arxiv.org/pdf/2105.07038v1#page=11). Our additional restrictions concern the colors from $`C`$ to the clones, the obstruction within one side of the pair and the resulting degree bound. The second note gives a test by directed reachability on each clone pair and applies it to the clones of members of $`C`$.

For a check of the distinction between the two path requirements, take [the earlier witness W3](https://github.com/1337isnot1337/solved-conjectures/blob/38fc6f558eb2382f5e9766061170342e28b86d81/research/cocktail-party-diameter-cover/check_bipartite_crit.py#L226-L240). Its four large sets obtained by deleting a single critical vertex each fail the internal diameter condition. For $`p=0,q=2,X=1,Y=3`$, vertex $`7`$ is blue to $`0,2,1`$. In the first construction $`D_Y=\{5,8,9\}`$. Thus the two clubs are

```math
\begin{aligned}
\text{red}&:\quad \{0,3,4,6,7,10,11\},\\
\text{blue}&:\quad \{0,1,2,3,5,7,8,9\}.
\end{aligned}
```

This follows directly from the color list. The red star is centered at 3. In blue, 3 reaches 0 via 9, 2 via 8 and 7 via 1. Both 0 and 2 see 1 through 7. The vertices 5, 8, 9 reach each other and 1 through 3, each is blue to 0 or 2, and 0 and 2 are adjacent in blue. These checks use no computation.

## Literature check

The search included the two paper titles and identifiers, author names, cocktail party graphs, monochromatic covers, diameter two, 2-reachable sets, clones and critical edges, with variants for multipartite graphs and Ryser's conjecture. I checked the repository branches, issues and pull requests, the [MathDB entry](https://mathdb.com/p/368826/english-mccourt-mattes-phillips-cocktail-party-graph-conject), indexed author and citation records, arXiv, Crossref, DataCite including Valency, Hexagon, Palomar, Omega, Principia, Lee Marshall releases, Mathlib, formal-conjectures, Justin Sun Prize, Open Math Agents, the OpenAI manuscript index, graph-theory-AI, count-ex-machina and open-problems-catalog. Web queries also included MathOverflow, aiXiv, Wikipedia, mathdiscoveries.org, conjectures.io and public posts. This is a bounded search. Some citation queries were rate limited, some registry requests timed out, and I could not load the conjectures.io results page directly. For incomplete local mirrors I searched the available problem and solution records.

I found no full resolution or earlier statement of the additional restrictions in this search. [General component covers](https://arxiv.org/abs/2507.05842) do not require internal diameter two. The conjecture remains open here. In particular, strong connectivity is only a necessary condition for a counterexample.

## Review status

OpenAI Codex developed these arguments under Cinna Davis's direction. Two independent Claude sessions read the first proof (SHA-256 `46879a3765aca3c093eaa854f7296579a08eb7df0bf93d7ae22db4f0e3c20285`). Both checked the internal paths, including those from the added witnesses, the use of the common-neighbor conclusion on a second critical pair and the degree count. Neither found a gap. The second proof (SHA-256 `2b84a4840c34ed0dcf75dcc3800badaa11f6ae3911d359b174898a37faa8ff3b`) has been sent separately for review. This is a written research checkpoint. There is no Lean verification or external review.
