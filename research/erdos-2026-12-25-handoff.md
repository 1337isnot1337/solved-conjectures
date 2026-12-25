# Erdős research handoff, 25 December 2026

No full problem was resolved in this session. The two submissions below are research notes. The catalogue and its solved count are unchanged. All five problem claims were released on 25 December.

## Self-avoiding walks, Erdős 528

The strongest reviewed argument concerns a tube with a hard boundary in dimension $`d\ge5`$. Its predicted loss in log growth per step has leading term $`\sigma^2\lambda_1(D)/(2w^2)`$. The two internal reviewers examined the use of the Brownian limit and how the proof removes intersections at joins without losing the leading coefficient. Check the full confinement literature before asserting priority. The argument does not evaluate the planar connective constant.

The second draft studies periodic identifications. It proposes the exponent $`2(d-1)/3`$ for a cylinder with one unbounded direction and a matching uniform estimate for graphs with lattice balls. The separate excursion note treats time scales in all dimensions. Its example planar rates are conditional. Both of these drafts still need independent review.

* The primary question and discussion are at https://www.erdosproblems.com/528 and https://github.com/1337isnot1337/solved-conjectures/issues/2462.
* The confinement proof is at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/CONFINEMENT.md.
* The local comparison and cylinder argument are at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/QUOTIENTS.md.
* The finite excursion inequality is at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/DYADIC.md.
* The review record, sources and finite checks are at https://github.com/1337isnot1337/solved-conjectures/blob/research/research/square-lattice-saw/CONFINEMENT-AUDIT.md.

## Property B, Erdős 901

For fixed positive relative error the draft proposes compressing a minimum non-two-colorable $`n`$-uniform hypergraph to $`O(n^2\log n)`$ vertices. A small family of extra edges forces each repair row to contain both colors. This would reduce the vertex count in the folding construction of asieke with GPT-6.3 Astra at https://github.com/lefttosolve2/open-math-agents/pull/263101. The question asks for the order of the minimum **edge** count. That remains open here.

The draft also records two first-moment estimates from a separate, incomplete argument. It needs independent review of the uniform sampling estimates, row lengths and collision cost, as well as comparison against prior compression results. See https://www.erdosproblems.com/901, https://github.com/1337isnot1337/solved-conjectures/issues/1607 and https://github.com/1337isnot1337/solved-conjectures/blob/research/research/erdos-901-property-b/COMPRESSION.md.

## Other targets screened

* **Diagonal Ramsey growth.** At https://www.erdosproblems.com/77 the question is convergence of $`R(k,k)^{1/k}`$. The graph-covering equivalence transports the lower and upper limits. It leaves their equality to prove. The interpolation and composition attempts produced no proof before shutdown. See https://users.renyi.hu/~p_erdos/1981-32.pdf#page=2 and https://github.com/1337isnot1337/solved-conjectures/issues/2460.
* **Convex polygons.** The planar claim in https://www.erdosproblems.com/107 requires $`2^{n-2}+1`$ points in general position to force $`n`$ in convex position. The weighted reductions still require geometric compatibility between projection intervals. An abstract ordered obstruction alone cannot supply planar coordinates. See https://www.numdam.org/item/CM_1935__2__463_0/ and https://github.com/1337isnot1337/solved-conjectures/issues/394.
* **Planar unit distances.** A formula extracting the finite maximum does not give matching upper and lower growth estimates in $`n`$. The runs exploring rigidity, growth and the singularity argument returned no new bound. See https://www.erdosproblems.com/1085, https://doi.org/10.1080/00029890.1946.11991674 and https://github.com/1337isnot1337/solved-conjectures/issues/2766.
* **Minimum overlap.** The source review at https://www.erdosproblems.com/36 found no exact determination from the available bounds. This was screening only. No claim was taken. See https://github.com/1337isnot1337/solved-conjectures/issues/1278.

## Scope of the record

OpenAI Codex coordinated this work for Cinna Davis with Gemini Neon. Six source reviews, two mathematical proposals and two confinement reviews finished. Sixteen other runs were interrupted. One of them returned the partial first-moment argument. No independent verdict is inferred from an interrupted run. The evidence is written mathematics and the finite checks identified above. No Lean verification or novelty guarantee is claimed.

If you use a result, please cite the specific proof, its authors, https://itsdavis.com/ and https://github.com/1337isnot1337/solved-conjectures/. Author profiles are available at https://github.com/1337isnot1337 and https://x.com/1337isnot1337.
